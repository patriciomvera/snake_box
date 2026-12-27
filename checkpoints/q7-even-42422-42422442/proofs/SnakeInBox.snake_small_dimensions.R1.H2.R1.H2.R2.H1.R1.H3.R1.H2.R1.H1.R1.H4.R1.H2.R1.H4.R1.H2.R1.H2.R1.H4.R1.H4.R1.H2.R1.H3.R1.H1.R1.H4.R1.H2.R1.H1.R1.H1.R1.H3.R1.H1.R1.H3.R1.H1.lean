import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s26206 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864780748853870616) (lf 57349) (lf 57349)) (node (lf 101716705222793) (lf 7084306415907579953182) (lf 101716705222793) (lf 101716705222793)) (node (lf 7969930299079227113608) (lf 9126903816) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 131957302001836) (lf 792723698397610020) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 110510650499205) (lf 107214598504502) (lf 110510650499205) (lf 110510650499205)) (node (lf 16040419471) (lf 7600833269868454576168) (lf 16040419471) (lf 16040419471)) (node (lf 132505178546321) (lf 134150350864396) (lf 132505178546321) (lf 132505178546321)) (node (lf 991351) (lf 101166881407024) (lf 991351) (lf 991351))) (node (node (lf 936845489248256136) (lf 7084261372214724771856) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 101717107957927) (lf 954857684640301100) (lf 101717107957927) (lf 101717107957927)) (node (lf 680011) (lf 1098959682468478990) (lf 680011) (lf 680011)) (node (lf 3162407) (lf 1044939574134423612) (lf 3162407) (lf 3162407))) (node (node (lf 1802388) (lf 7822131139562495524888) (lf 1802388) (lf 1802388)) (node (lf 12819325087) (lf 8855446063959214129210) (lf 12819325087) (lf 12819325087)) (node (lf 15906709733) (lf 17181261866) (lf 15906709733) (lf 15906709733)) (lf 3375457))) (node (node (node (lf 1335443) (lf 864780749256523806) (lf 1335443) (lf 1335443)) (node (lf 15772115115) (lf 774706005379743774) (lf 15772115115) (lf 15772115115)) (node (lf 51132458639373) (lf 9127297032) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129856946225) (lf 1062939679261163556) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11476787339) (lf 927847087293972544) (lf 11476787339) (lf 11476787339)) (node (lf 62125695639569) (lf 864783492532666408) (lf 62125695639569) (lf 62125695639569)) (node (lf 102762089264516544363790356) (lf 765702099425329164) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 25502253148) (lf 7674728336952530599984) (lf 25502253148) (lf 25502253148))) (node (node (lf 954846693886673028) (lf 7379472327789397770256) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105565532897448) (lf 7822257256844736544822) (lf 105565532897448) (lf 105565532897448)) (node (lf 1810525) (lf 792711603769704462) (lf 1810525) (lf 1810525)) (node (lf 3391797) (lf 140753058463804) (lf 3391797) (lf 3391797))) (node (node (lf 1351843) (lf 7822194189957278826520) (lf 1351843) (lf 1351843)) (node (lf 140750441922736) (lf 8855365002464456196160) (lf 140750441922736) (lf 140750441922736)) (node (lf 16577798375) (lf 16376021042) (lf 16577798375) (lf 16577798375)) (lf 3375473))) (node (node (node (lf 13221666949) (lf 107213658619944) (lf 13221666949) (lf 13221666949)) (node (lf 33538393350157) (lf 7379562407478526738462) (lf 33538393350157) (lf 33538393350157)) (node (lf 8781650092566125297806) (lf 6494001586253917896712) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192074449) (lf 8560081975002093977638) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 87420906365063) (lf 113262784528460) (lf 87420906365063) (lf 87420906365063)) (node (lf 97318390276241) (lf 8265096200508301541416) (lf 97318390276241) (lf 97318390276241)) (node (lf 12618104419557378146326) (lf 96761050169356) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 141303352131776) (lf 1153052358302613552) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 10330573011789929414664) (lf 837748703581650960) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1126004372998078634) (lf 927841584031563830) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 193520556802136) (lf 114359142055956) (lf 193520556802136) (lf 193520556802136)) (node (lf 3506497) (lf 1153049061109858372) (lf 3506497) (lf 3506497))) (node (node (lf 88859811120682653817520134) (lf 7822257240352062128152) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1026930679425286276) (lf 8265096218100487585864) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789159081) (lf 129755123646526) (lf 132506789159081) (lf 132506789159081)) (lf 3375485))) (node (node (node (lf 7305658333200028598407) (lf 1080971124496269356) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 129754184655012) (lf 1080950779504328734) (lf 129754184655012) (lf 129754184655012)) (node (lf 44535388905489) (lf 936823494652952584) (lf 44535388905489) (lf 44535388905489)) (node (lf 9445818464106941382832) (lf 792726996932493354) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 44531361898505) (lf 131954482544752) (lf 44531361898505) (lf 44531361898505)) (node (lf 1089971177395601554) (lf 7822257251347178405932) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 5973385241) (lf 129749620326412) (lf 5973385241) (lf 5973385241)) (node (lf 3522833) (lf 16376070204) (lf 3522833) (lf 3522833))) (node (node (lf 2080595979) (lf 79172890886160) (lf 2080595979) (lf 2080595979)) (node (lf 4362592315) (lf 8855301948771138011194) (lf 4362592315) (lf 4362592315)) (node (lf 1925351) (lf 129753378816036) (lf 1925351) (lf 1925351)) (node (lf 3457359) (lf 140753864867950) (lf 3457359) (lf 3457359))) (node (node (lf 57727112241161) (lf 900803496411463704) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259970569) (lf 1080977168320561230) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 130857722298476) (lf 16040943787) (lf 16040943787)) (lf 837759150552727568)))) (node (node (node (node (lf 1106053) (lf 927848735823216664) (lf 1106053) (lf 1106053)) (node (lf 8560118009301034123428) (lf 8264898036627138740254) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8560262142083443753096) (lf 882780298318807048) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449927759) (lf 8707655926492527198244) (lf 7449927759) (lf 7449927759))) (node (node (lf 110512261243017) (lf 900827140340645946) (lf 110512261243017) (lf 110512261243017)) (node (lf 855780697633505422) (lf 774711502937882664) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1080978823360086160) (lf 11811553292) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 7986798647) (lf 1062950678941237296) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013707411) (lf 8855148803294062952464) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 7822347323339725979692) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810643) (lf 104463134605326) (lf 1810643) (lf 1810643)) (node (lf 3326247) (lf 936856480001851452) (lf 3326247) (lf 3326247))) (node (node (lf 1288063580369010702) (lf 6346436649659320827928) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 1441187619047702576) (lf 7600959383852160712768) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443613413) (lf 104465416306736) (lf 16443613413) (lf 16443613413)) (lf 3490145))) (node (node (node (lf 872488965) (lf 927848736225869854) (lf 872488965) (lf 872488965)) (node (lf 33538393350187) (lf 7822239229252087496734) (lf 33538393350187) (lf 33538393350187)) (node (lf 100344827939109294114947084) (lf 127552476479496) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722695761) (lf 8707718976887310499876) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 42332338626571) (lf 1008913531800387648) (lf 42332338626571) (lf 42332338626571)) (node (lf 91882494649641645356941328) (lf 864783495485456424) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 8117540287063797563540) (lf 882795691481792524) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 208914457788476) (lf 1153029268558086192) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 3691241495) (lf 774698308798349328) (lf 3691241495) (lf 3691241495)) (node (lf 105565532782744) (lf 7379562420672666271798) (lf 105565532782744) (lf 105565532782744)) (node (lf 6241820749) (lf 882783596854083598) (lf 6241820749) (lf 6241820749)) (node (lf 3408183) (lf 140753461166140) (lf 3408183) (lf 3408183))) (node (node (lf 1351717) (lf 6863008534118911098904) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 954868682172563520) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 15570763880) (lf 15503777959) (lf 15503777959)) (lf 3482023))) (node (node (node (lf 2617319431) (lf 1080971124227833896) (lf 2617319431) (lf 2617319431)) (node (lf 59927477723173) (lf 8265006123018195828766) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535523156041) (lf 1153014972222357512) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057856721) (lf 101166210318374) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13892722831) (lf 131954482479180) (lf 13892722831) (lf 13892722831)) (node (lf 106114751733905) (lf 6863008545114027376684) (lf 106114751733905) (lf 106114751733905)) (node (lf 1728711) (lf 1071953475719790604) (lf 1728711) (lf 1728711)) (node (lf 3293443) (lf 1062947375842558002) (lf 3293443) (lf 3293443))) (node (node (lf 1261056275853246472) (lf 7822284257551779889168) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 4362575931) (lf 100063611813942) (lf 4362575931) (lf 4362575931)) (node (lf 9445746397716005191888) (lf 134152767832084) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3227973) (lf 8781695128555888640080) (lf 3227973) (lf 3227973))) (node (node (lf 15503532199) (lf 7379562404179991855128) (lf 15503532199) (lf 15503532199)) (node (lf 5302198343) (lf 1008916275747618888) (lf 5302198343) (lf 5302198343)) (node (lf 1049465172316979368) (lf 129755526299716) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3473789))) (node (node (node (lf 40133852274697) (lf 878304194132918326) (lf 40133852274697) (lf 40133852274697)) (node (lf 16040468651) (lf 927828392710619166) (lf 16040468651) (lf 16040468651)) (node (lf 62128917192777) (lf 140746615652360) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577896691) (lf 8707664936990316838954) (lf 16577896691) (lf 16577896691))) (node (node (lf 44533509398541) (lf 6862873421732043227152) (lf 44533509398541) (lf 44533509398541)) (node (lf 3422855189) (lf 7379562415175108132908) (lf 3422855189) (lf 3422855189)) (node (lf 8120901705) (lf 1062953972912341004) (lf 8120901705) (lf 8120901705)) (node (lf 3490073) (lf 1044939579503476798) (lf 3490073) (lf 3490073))) (node (node (lf 1269899) (lf 954842293893496848) (lf 1269899) (lf 1269899)) (node (lf 34638576148511) (lf 7822320309438543102010) (lf 34638576148511) (lf 34638576148511)) (node (lf 1925315) (lf 96768163708966) (lf 1925315) (lf 1925315)) (lf 3424597)) (node (node (lf 57727649128457) (lf 1080947480969445400) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527523827993837576) (lf 9127485448) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7584194637) (lf 17181818990) (lf 7584194637) (lf 7584194637)) (lf 107212048007184)))) (node (node (node (node (lf 1597573) (lf 89620399194136) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 6862963501421172195358) (lf 1400875) (lf 1400875)) (node (lf 15772278987) (lf 6051171642093026263048) (lf 15772278987) (lf 15772278987)) (node (lf 132507192058063) (lf 1098976176619536420) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7379454317793297612932) (lf 1008908582051905594) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1450033) (lf 8264961092519480180776) (lf 1450033) (lf 1450033)) (node (lf 696403) (lf 12751192076) (lf 696403) (lf 696403)) (node (lf 1693419988264484952) (lf 936845484885508144) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 5704458261) (lf 7084306408210998558736) (lf 5704458261) (lf 5704458261)) (node (lf 9076626847213796245654) (lf 8855392013067104190508) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056415) (lf 17181032462) (lf 2056415) (lf 2056415)) (node (lf 3309867) (lf 1044949469739221052) (lf 3309867) (lf 3309867))) (node (node (lf 999903581552459926) (lf 7822176175558769311768) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 175926223011888) (lf 900825486644019264) (lf 175926223011888) (lf 175926223011888)) (node (lf 16443547813) (lf 129754184122416) (lf 16443547813) (lf 16443547813)) (lf 3342691))) (node (node (node (lf 2483134469) (lf 1008893184392585246) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 7084387480700872769566) (lf 24741897609229) (lf 24741897609229)) (node (lf 12322785372643846045710) (lf 17180983304) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 13577312605488510992464) (lf 8707800041680603316260) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9887797121270329483274) (lf 107215269593152) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 16174686381) (lf 8855337967672552390696) (lf 16174686381) (lf 16174686381)) (node (lf 974937) (lf 1071946878649925644) (lf 974937) (lf 974937)) (node (lf 25636487230) (lf 1098992670099505200) (lf 25636487230) (lf 25636487230))) (node (node (lf 10671546515) (lf 8264961079325340647440) (lf 10671546515) (lf 10671546515)) (node (lf 33539064487979) (lf 8265006136212335362102) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843421) (lf 140747018305550) (lf 1843421) (lf 1843421)) (node (lf 3391803) (lf 1099005865178759230) (lf 3391803) (lf 3391803))) (node (node (lf 125905692598437) (lf 7822239225953552613400) (lf 125905692598437) (lf 125905692598437)) (node (lf 46734412161093) (lf 954873077803089992) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642313) (lf 12751192124) (lf 66528037642313) (lf 66528037642313)) (lf 3408249))) (node (node (node (lf 9597689991) (lf 864785690750451747) (lf 9597689991) (lf 9597689991)) (node (lf 97318390292645) (lf 7600959365160463040542) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750412361) (lf 7674638242969750470664) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057660081) (lf 936839987327369254) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 13892706439) (lf 113262784872526) (lf 13892706439) (lf 13892706439)) (node (lf 1466419) (lf 7600878308063751618604) (lf 1466419) (lf 1466419)) (node (lf 2023623) (lf 12348522508) (lf 2023623) (lf 2023623)) (node (lf 3211529) (lf 1098982774628925490) (lf 3211529) (lf 3211529))) (node (node (lf 828746454143238280) (lf 900799095412162576) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4094124077) (lf 954863184614424630) (lf 4094124077) (lf 4094124077)) (node (lf 1153045214564909264) (lf 93469494558756) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3424585) (lf 140753864622160) (lf 3424585) (lf 3424585))) (node (node (lf 15503646887) (lf 8265006119719660945432) (lf 15503646887) (lf 15503646887)) (node (lf 15503843527) (lf 1080977167783411788) (lf 15503843527) (lf 15503843527)) (node (lf 7449976939) (lf 129756331606096) (lf 7449976939) (lf 7449976939)) (lf 3383707))) (node (node (node (lf 84122371432583) (lf 107214598144054) (lf 84122371432583) (lf 84122371432583)) (node (lf 12819243151) (lf 8855446048566051340318) (lf 12819243151) (lf 12819243151)) (node (lf 123709085573321) (lf 1153035862943596552) (lf 123709085573321) (lf 123709085573321)) (node (lf 9224480056519836713138) (lf 140748897353770) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 97316511015049) (lf 7822104113566684741648) (lf 97316511015049) (lf 97316511015049)) (node (lf 169328146415636) (lf 8265006130714777223212) (lf 169328146415636) (lf 169328146415636)) (node (lf 14564368585) (lf 134153572483084) (lf 14564368585) (lf 14564368585)) (node (lf 3440927) (lf 1062977067757174888) (lf 3440927) (lf 3440927))) (node (node (lf 12550660251) (lf 6198817661073102192664) (lf 12550660251) (lf 12550660251)) (node (lf 106115691405495) (lf 954865381221695546) (lf 106115691405495) (lf 106115691405495)) (node (lf 1597603) (lf 96768432144426) (lf 1597603) (lf 1597603)) (lf 3359063)) (node (node (lf 128104447402149) (lf 8855392002071987912728) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147973) (lf 14161674320) (lf 128106595147973) (lf 128106595147973)) (node (lf 110016382146554406048989228) (lf 747687702123823140) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 734173610880778264)))) (node (node (node (node (lf 1597575) (lf 878296495940796446) (lf 1597575) (lf 1597575)) (node (lf 11611234443) (lf 7600833264370896437278) (lf 11611234443) (lf 11611234443)) (node (lf 42336231399437) (lf 93467615510536) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080995317913796814) (lf 134152767963172) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 2885787659) (lf 107214866939962) (lf 2885787659) (lf 2885787659)) (node (lf 62126769446957) (lf 837761894768394280) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728707) (lf 15972810764) (lf 1728707) (lf 1728707)) (node (lf 206716307046488) (lf 134152230240304) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 10268876933) (lf 756683910288834576) (lf 10268876933) (lf 10268876933)) (node (lf 106115288719513) (lf 1080958476622889004) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056395) (lf 8707601871202370748430) (lf 2056395) (lf 2056395)) (node (lf 3211569) (lf 140751447654460) (lf 3211569) (lf 3211569))) (node (node (lf 303139) (lf 7084324427007554584600) (lf 303139) (lf 303139)) (node (lf 141300197695665) (lf 1080969471202000960) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047274535) (lf 12349489202) (lf 7047274535) (lf 7047274535)) (lf 3195245))) (node (node (node (lf 10000343173) (lf 107212987891742) (lf 10000343173) (lf 10000343173)) (node (lf 59926403964941) (lf 7822257243650597011486) (lf 59926403964941) (lf 59926403964941)) (node (lf 131405666967695) (lf 7231862342004387381256) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192107241) (lf 140753864261668) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9961593089371192508422) (lf 1008916280780783688) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12953460881) (lf 1008898681950797864) (lf 12953460881) (lf 12953460881)) (node (lf 679959) (lf 93462515236876) (lf 679959) (lf 679959)) (node (lf 17248944352) (lf 1153049059767681072) (lf 17248944352) (lf 17248944352))) (node (node (lf 12282159239) (lf 837748700628860944) (lf 12282159239) (lf 12282159239)) (node (lf 11584825526706189451290) (lf 7822320307239519846454) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1826975) (lf 90169885884436) (lf 1826975) (lf 1826975)) (node (lf 3350935) (lf 1153052359242137662) (lf 3350935) (lf 3350935))) (node (node (lf 1026913085091496068) (lf 7084387477402337886232) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 117111478853765) (lf 7822347338732888768584) (lf 117111478853765) (lf 117111478853765)) (node (lf 108807751488355205487820840) (lf 15838576700) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3506553))) (node (node (node (lf 11208351879) (lf 107213927055404) (lf 11208351879) (lf 11208351879)) (node (lf 96768634470564) (lf 900806794946347038) (lf 96768634470564) (lf 96768634470564)) (node (lf 53331750412305) (lf 855785093397463048) (lf 53331750412305) (lf 53331750412305)) (node (lf 141303419117745) (lf 140748628918310) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 9346855575561) (lf 116561319755860) (lf 9346855575561) (lf 9346855575561)) (node (lf 133603213631667) (lf 7084387488397454164012) (lf 133603213631667) (lf 133603213631667)) (node (lf 1777753) (lf 104457765879820) (lf 1777753) (lf 1777753)) (node (lf 3195149) (lf 104465953177660) (lf 3195149) (lf 3195149))) (node (node (lf 972878684850667656) (lf 900799098364952592) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 499757) (lf 7379562422871689527354) (lf 499757) (lf 499757)) (node (lf 1925349) (lf 11006345252) (lf 1925349) (lf 1925349)) (node (lf 3490125) (lf 1153052362060709992) (lf 3490125) (lf 3490125))) (node (node (lf 22542605918217) (lf 7600959361861928157208) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120453701) (lf 116556286296140) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040960235) (lf 129757942218856) (lf 16040960235) (lf 16040960235)) (lf 3506559))) (node (node (node (lf 110511187370119) (lf 1008913531129298998) (lf 110511187370119) (lf 110511187370119)) (node (lf 11476983951) (lf 6862963506918730334248) (lf 11476983951) (lf 11476983951)) (node (lf 123709085573265) (lf 9529573388) (lf 123709085573265) (lf 123709085573265)) (node (lf 134706416615636) (lf 1153051258388316202) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 96766755192968) (lf 6198817656675055681552) (lf 96766755192968) (lf 96766755192968)) (node (lf 11437260579116744491030) (lf 7822320301741961707564) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14564270233) (lf 1062977062656868364) (lf 14564270233) (lf 14564270233)) (node (lf 3178789) (lf 134156257788012) (lf 3178789) (lf 3178789))) (node (node (lf 14765211796) (lf 7084261376612771282968) (lf 14765211796) (lf 14765211796)) (node (lf 106115691372703) (lf 927843785873408058) (lf 106115691372703) (lf 106115691372703)) (node (lf 7047258149) (lf 114360618450986) (lf 7047258149) (lf 7047258149)) (lf 3359067)) (node (node (lf 128104984289445) (lf 1080947481506611224) (lf 128104984289445) (lf 128104984289445)) (node (lf 128106595131529) (lf 2097375) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080994218402152620) (lf 765702100633337892) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 878296495538143256))))) (node (node (node (node (node (lf 90117) (lf 878307490654584856) (lf 90117) (lf 90117)) (node (lf 128105521225897) (lf 7379454321087469649950) (lf 128105521225897) (lf 128105521225897)) (node (lf 8560226109437932765320) (lf 738665108095467528) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1957999) (lf 7010555471708161441828) (lf 1957999) (lf 1957999))) (node (node (lf 92919001391241) (lf 864793393975787578) (lf 92919001391241) (lf 92919001391241)) (node (lf 12819161231) (lf 7822194198753371848744) (lf 12819161231) (lf 12819161231)) (node (lf 132506252353681) (lf 11006148620) (lf 132506252353681) (lf 132506252353681)) (node (lf 8121147447) (lf 855785096081817648) (lf 8121147447) (lf 8121147447))) (node (node (lf 114361021636744) (lf 711647911062257680) (lf 114361021636744) (lf 114361021636744)) (node (lf 101717107957911) (lf 1008900880974053420) (lf 101717107957911) (lf 101717107957911)) (node (lf 679963) (lf 90169483231246) (lf 679963) (lf 679963)) (node (lf 3211559) (lf 1062953972912341052) (lf 3211559) (lf 3211559))) (node (node (lf 1302559) (lf 8264852997332330070040) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 1008908579166224442) (lf 12819292319) (lf 12819292319)) (node (lf 16443580645) (lf 97868346441776) (lf 16443580645) (lf 16443580645)) (lf 3408225))) (node (node (node (lf 1597587) (lf 878307491057238046) (lf 1597587) (lf 1597587)) (node (lf 8633913990596238000266) (lf 6863008537417445982238) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 59928551661581) (lf 104462731952136) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856913489) (lf 1071946878650122276) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11476885643) (lf 927848738507571264) (lf 11476885643) (lf 11476885643)) (node (lf 62126769446929) (lf 7600923341861002149928) (lf 62126769446929) (lf 62126769446929)) (node (lf 12544200349672429731860) (lf 792723697592205324) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 25502253116) (lf 8560172052492199690288) (lf 25502253116) (lf 25502253116))) (node (node (lf 1237015) (lf 774698305845559312) (lf 1237015) (lf 1237015)) (node (lf 105565532897432) (lf 8264979114614571089974) (lf 105565532897432) (lf 105565532897432)) (node (lf 6510321749) (lf 1153018271159943182) (lf 6510321749) (lf 6510321749)) (node (lf 3424565) (lf 1071986461069115452) (lf 3424565) (lf 3424565))) (node (node (lf 1368227) (lf 8264916047727113371672) (lf 1368227) (lf 1368227)) (node (lf 1153027620231119024) (lf 927847084408291392) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15638257863) (lf 1507388) (lf 15638257863) (lf 15638257863)) (lf 3408241))) (node (node (node (lf 13221798021) (lf 927848736896958504) (lf 13221798021) (lf 13221798021)) (node (lf 59927477755949) (lf 864777994974527518) (lf 59927477755949) (lf 59927477755949)) (node (lf 8781650092566125265038) (lf 828753600028393480) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 141303419363537) (lf 8707655927592038826022) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 9731956871) (lf 116561319460940) (lf 9731956871) (lf 9731956871)) (node (lf 106114751766673) (lf 954855488033030184) (lf 106114751766673) (lf 106114751766673)) (node (lf 1777863) (lf 882802288551657484) (lf 1777863) (lf 1777863)) (node (lf 141303352131776) (lf 140753864359984) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1261056275853262868) (lf 7379562399781945344016) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1126004372998078618) (lf 954863182198439990) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 193520556802128) (lf 16375775252) (lf 193520556802128) (lf 193520556802128)) (node (lf 3522881) (lf 1153051260133146692) (lf 3522881) (lf 3522881))) (node (node (lf 10847144912192639614982) (lf 8264979098121896673304) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412670170696942895236) (lf 8855392028460266979400) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1080992019110461640) (lf 16376119358) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3391869))) (node (node (node (lf 1122313) (lf 94568939716652) (lf 1122313) (lf 1122313)) (node (lf 11879669927) (lf 86869472280606) (lf 11879669927) (lf 11879669927)) (node (lf 62128917192781) (lf 1044909887320457224) (lf 62128917192781) (lf 62128917192781)) (node (lf 9445818463007429755056) (lf 8707655929791062081578) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 44533509398543) (lf 5829855753602429288464) (lf 44533509398543) (lf 44533509398543)) (node (lf 1089973376418857106) (lf 8264979109117012951084) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6510288969) (lf 130849266171916) (lf 6510288969) (lf 6510288969)) (node (lf 3375385) (lf 17181376572) (lf 3375385) (lf 3375385))) (node (node (lf 3959676955) (lf 927820696129224720) (lf 3959676955) (lf 3959676955)) (node (lf 35738356211743) (lf 864793391090106426) (lf 35738356211743) (lf 35738356211743)) (node (lf 1990887) (lf 130852890460196) (lf 1990887) (lf 1990887)) (lf 3539279)) (node (node (lf 26940786647049) (lf 927825091357147160) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729796874249) (lf 1008922872817385556) (lf 57729796874249) (lf 57729796874249)) (node (lf 16846250155) (lf 16376496236) (lf 16846250155) (lf 16846250155)) (lf 878304191582781456)))) (node (node (node (node (lf 1138821) (lf 1008913529116033048) (lf 1138821) (lf 1138821)) (node (lf 8560081976655523119240) (lf 8855193846986918133790) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1663051) (lf 1062924286097981448) (lf 1663051) (lf 1663051)) (node (lf 13503521126143666995278) (lf 8781442902787499622436) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 6198790635083801870468) (lf 107214866579514) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1071961176731369638) (lf 6863008542915004121128) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1080987069898670224) (lf 11945787404) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16577880247) (lf 134152768061488) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013723795) (lf 711647914015047696) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 8855364991469339918380) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810635) (lf 114358739402766) (lf 1810635) (lf 1810635)) (node (lf 3162411) (lf 1044942872669356092) (lf 3162411) (lf 3162411))) (node (node (lf 1288063580368977934) (lf 6862945483724127797272) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 175926223028284) (lf 7822320312737077985344) (lf 175926223028284) (lf 175926223028284)) (node (lf 15906676933) (lf 107763951239216) (lf 15906676933) (lf 15906676933)) (lf 3514795))) (node (node (node (lf 1409359877) (lf 954870333990141982) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131661) (lf 8264961087021922041886) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 129751499767816) (lf 1695823) (lf 1695823)) (node (lf 62129722695729) (lf 1153025969217847332) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 42334217707533) (lf 1080969474624847936) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879686313) (lf 900812289551695912) (lf 11879686313) (lf 11879686313)) (node (lf 9003002018649834406036) (lf 936838887815544844) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 208914457788476) (lf 8560226095687728234544) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 10671562903) (lf 6863008529720864587792) (lf 10671562903) (lf 10671562903)) (node (lf 1531963) (lf 864791189114060854) (lf 1531963) (lf 1531963)) (node (lf 761941) (lf 936826793187835918) (lf 761941) (lf 761941)) (node (lf 3424567) (lf 17181868092) (lf 3424567) (lf 3424567))) (node (node (lf 3020234789) (lf 7084369463003828371480) (lf 3020234789) (lf 3020234789)) (node (lf 1630403) (lf 8855446067257749012544) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266164902) (lf 15839199340) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359091))) (node (node (node (lf 4764803079) (lf 107213658980392) (lf 4764803079) (lf 4764803079)) (node (lf 59926403915789) (lf 8855301933377975222302) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750412365) (lf 828759097586614280) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057856689) (lf 936849888703545382) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10671480971) (lf 13087211596) (lf 10671480971) (lf 10671480971)) (node (lf 132503030800529) (lf 7084369473998944649260) (lf 132503030800529) (lf 132503030800529)) (node (lf 1728663) (lf 134152230141964) (lf 1728663) (lf 1728663)) (node (lf 3350935) (lf 134152364458034) (lf 3350935) (lf 3350935))) (node (node (lf 101715094462613) (lf 8265006115321614434320) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362575931) (lf 927841586850152502) (lf 4362575931) (lf 4362575931)) (node (lf 1013431976714764496) (lf 134150351192084) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3293509) (lf 1153049061915164752) (lf 3293509) (lf 3293509))) (node (node (lf 100616656707719) (lf 864774696439644184) (lf 100616656707719) (lf 100616656707719)) (node (lf 13893181639) (lf 1080973869785677896) (lf 13893181639) (lf 13893181639)) (node (lf 1080992019110232232) (lf 16376168516) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3506557))) (node (node (node (lf 40134926016521) (lf 864791194952532022) (lf 40134926016521) (lf 40134926016521)) (node (lf 12819243175) (lf 8265096195010743402526) (lf 12819243175) (lf 12819243175)) (node (lf 53331750363153) (lf 1153025967338799112) (lf 53331750363153) (lf 53331750363153)) (node (lf 16846332147) (lf 101166478753834) (lf 16846332147) (lf 16846332147))) (node (node (lf 44533509398537) (lf 7084234350616960499728) (lf 44533509398537) (lf 44533509398537)) (node (lf 4093943829) (lf 864785691555921964) (lf 4093943829) (lf 4093943829)) (node (lf 5973286937) (lf 134153169780748) (lf 5973286937) (lf 5973286937)) (node (lf 3522841) (lf 1071961177267748926) (lf 3522841) (lf 3522841))) (node (node (lf 1532059) (lf 8855446040869469945872) (lf 1532059) (lf 1532059)) (node (lf 4228341815) (lf 8855337977568157040698) (lf 4228341815) (lf 4228341815)) (node (lf 1925283) (lf 11140562982) (lf 1925283) (lf 1925283)) (lf 3473749)) (node (node (lf 97318121824421) (lf 83570937397272) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135754527527676485877768) (lf 11811840048) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7584194605) (lf 2097396) (lf 7584194605) (lf 7584194605)) (lf 1008913528579162128)))) (node (node (node (node (lf 1138823) (lf 83570937323544) (lf 1138823) (lf 1138823)) (node (lf 10994520700901422022666) (lf 7084324430306089467934) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 13893197963) (lf 6493893499862860808200) (lf 13893197963) (lf 13893197963)) (node (lf 16175194343) (lf 855785095276511268) (lf 16175194343) (lf 16175194343))) (node (node (lf 7379454317793767399558) (lf 1008913531397734458) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 35737416605737) (lf 819747499211669544) (lf 35737416605737) (lf 35737416605737)) (node (lf 680003) (lf 13959299084) (lf 680003) (lf 680003)) (node (lf 206716307161192) (lf 1044931877553012784) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 5704425477) (lf 756683907336044560) (lf 5704425477) (lf 5704425477)) (node (lf 9076653869361651826838) (lf 954857687056285740) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826971) (lf 6125057700878335901710) (lf 1826971) (lf 1826971)) (node (lf 3326251) (lf 1062963868517138492) (lf 3326251) (lf 3326251))) (node (node (lf 999903581552459918) (lf 8264898033328603856920) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115691389105) (lf 927847081589702720) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369543845) (lf 130853695766576) (lf 15369543845) (lf 15369543845)) (lf 3228009))) (node (node (node (lf 4630618117) (lf 1008913529518686238) (lf 4630618117) (lf 4630618117)) (node (lf 59926403964965) (lf 7379535385880762466334) (lf 59926403964965) (lf 59926403964965)) (node (lf 12322920481182758551566) (lf 6125057697579801018376) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 13577312605488510795824) (lf 8781587017975575740452) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9887797121270329483268) (lf 109964249628744) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12953460905) (lf 900812292504485928) (lf 12953460905) (lf 12953460905)) (node (lf 729111) (lf 140748494503948) (lf 729111) (lf 729111)) (node (lf 210014640652350) (lf 1153035865627951152) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 12282159251) (lf 8855256889685120040976) (lf 12282159251) (lf 12282159251)) (node (lf 34638576115755) (lf 8855301946572114755638) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810645) (lf 1153025967741452302) (lf 1810645) (lf 1810645)) (node (lf 3440955) (lf 1153049060707205182) (lf 3440955) (lf 3440955))) (node (node (lf 774711505958748292) (lf 8264961083723387158552) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 97926681079912863791333380) (lf 1008916274136842312) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642281) (lf 13153894460) (lf 66528037642281) (lf 66528037642281)) (lf 3424633))) (node (node (node (lf 11208302727) (lf 864785697394393132) (lf 11208302727) (lf 11208302727)) (node (lf 130304007577771) (lf 7822320294045380313118) (lf 130304007577771) (lf 130304007577771)) (node (lf 62127843434569) (lf 8560081958509419560968) (lf 62127843434569) (lf 62127843434569)) (node (lf 141303419314385) (lf 1044926379994873894) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 13892837519) (lf 1008922871206674467) (lf 13892837519) (lf 13892837519)) (node (lf 3959873587) (lf 7822239236948668891180) (lf 3959873587) (lf 3959873587)) (node (lf 1630359) (lf 104465953177612) (lf 1630359) (lf 1630359)) (node (lf 3227913) (lf 1098986073163857970) (lf 3227913) (lf 3227913))) (node (node (lf 972861642219094152) (lf 7822320286348798918672) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362575917) (lf 8855446061760190873654) (lf 4362575917) (lf 4362575917)) (node (lf 876647) (lf 96768029491236) (lf 876647) (lf 876647)) (node (lf 3457353) (lf 8781713156148537688168) (lf 3457353) (lf 3457353))) (node (node (lf 8486322021408760414342) (lf 8855301930079440338968) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13893165191) (lf 113257751363660) (lf 13893165191) (lf 13893165191)) (node (lf 7315742795) (lf 130855843250256) (lf 7315742795) (lf 7315742795)) (lf 3408255))) (node (node (node (lf 92918464454791) (lf 927848737836482614) (lf 92918464454791) (lf 92918464454791)) (node (lf 16040583345) (lf 1008893186003435550) (lf 16040583345) (lf 16040583345)) (node (lf 132505178595529) (lf 8707908112678497615880) (lf 132505178595529) (lf 132505178595529)) (node (lf 134706416615636) (lf 8707718980185845383210) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 114908697059465) (lf 8264825971336519286800) (lf 114908697059465) (lf 114908697059465)) (node (lf 169328817504276) (lf 8855301941074556616748) (lf 169328817504276) (lf 169328817504276)) (node (lf 14564368537) (lf 140750642249740) (lf 14564368537) (lf 14564368537)) (node (lf 3473695) (lf 134155989352552) (lf 3473695) (lf 3473695))) (node (node (lf 12550627475) (lf 6346391613663047041048) (lf 12550627475) (lf 12550627475)) (node (lf 12953575611) (lf 1008908577555447866) (lf 12953575611) (lf 12953575611)) (node (lf 8929278100447367282850) (lf 97867943788586) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424599)) (node (node (lf 97318121824393) (lf 954846691940007960) (lf 97318121824393) (lf 97318121824393)) (node (lf 119311039013061) (lf 14966980688) (lf 119311039013061) (lf 119311039013061)) (node (lf 132507057873069) (lf 8560036937906308562980) (lf 132507057873069) (lf 132507057873069)) (lf 878288798956634136)))) (node (node (node (node (lf 1204363) (lf 878301993499017246) (lf 1204363) (lf 1204363)) (node (lf 15772000427) (lf 7822194193255813709854) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162629) (lf 96766150443016) (lf 59928820162629) (lf 59928820162629)) (node (lf 1974385) (lf 140749837729828) (lf 1974385) (lf 1974385))) (node (node (lf 2885804043) (lf 900827140743299136) (lf 2885804043) (lf 2885804043)) (node (lf 62125695672337) (lf 7822257249148155150376) (lf 62125695672337) (lf 62125695672337)) (node (lf 1990867) (lf 1998860) (lf 1990867) (lf 1990867)) (node (lf 16846315707) (lf 140749300006960) (lf 16846315707) (lf 16846315707))) (node (node (lf 14295441557) (lf 6715389541134645952528) (lf 14295441557) (lf 14295441557)) (node (lf 101717107875993) (lf 7084387493895012302902) (lf 101717107875993) (lf 101717107875993)) (node (lf 1663131) (lf 8781388847497343172622) (lf 1663131) (lf 1663131)) (node (lf 3244337) (lf 1062977062656868412) (lf 3244337) (lf 3244337))) (node (node (lf 319523) (lf 7379472332187444281368) (lf 319523) (lf 319523)) (node (lf 106115624272048) (lf 105561169952832) (lf 106115624272048) (lf 106115624272048)) (node (lf 7449927719) (lf 11945869362) (lf 7449927719) (lf 7449927719)) (lf 3162479))) (node (node (node (lf 11074084997) (lf 878301994170105896) (lf 11074084997) (lf 11074084997)) (node (lf 33538393350181) (lf 8264979101420431556638) (lf 33538393350181) (lf 33538393350181)) (node (lf 113813078204559) (lf 8560027915313891016712) (lf 113813078204559) (lf 113813078204559)) (node (lf 141303419363565) (lf 1153014974235623462) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 87420906365067) (lf 1080973874818842696) (lf 87420906365067) (lf 87420906365067)) (node (lf 16174817457) (lf 1080956277062467624) (lf 16174817457) (lf 16174817457)) (node (lf 974919) (lf 1062942977795899404) (lf 974919) (lf 974919)) (node (lf 17248944320) (lf 8781713125362212110384) (lf 17248944320) (lf 17248944320))) (node (node (lf 1253401) (lf 7822257235954015617040) (lf 1253401) (lf 1253401)) (node (lf 105015911211163) (lf 8265042165009354391606) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843297) (lf 97866467393556) (lf 1843297) (lf 1843297)) (node (lf 3375425) (lf 8707800059272789360708) (lf 3375425) (lf 3375425))) (node (node (lf 1026915284114751620) (lf 7379535382582227583000) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125907571875973) (lf 8265069196502723313736) (lf 125907571875973) (lf 125907571875973)) (node (lf 108807456308923179341512744) (lf 1998908) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3539321))) (node (node (node (lf 13355835527) (lf 927848737165393964) (lf 13355835527) (lf 13355835527)) (node (lf 1062946280693907620) (lf 927828389892030494) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62127843434513) (lf 1044936277747367944) (lf 62127843434513) (lf 62127843434513)) (node (lf 9445818464107210014896) (lf 1153025969352065062) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 26939175854093) (lf 1080987068958376032) (lf 26939175854093) (lf 26939175854093)) (node (lf 133602945163411) (lf 7379535393577343860780) (lf 133602945163411) (lf 133602945163411)) (node (lf 6510288981) (lf 107756703416332) (lf 6510288981) (lf 6510288981)) (node (lf 3244301) (lf 107764488110140) (lf 3244301) (lf 3244301))) (node (node (lf 972878684850651272) (lf 954842291477512208) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1564735) (lf 864793388137316410) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 107763145932836) (lf 1990885) (lf 1990885)) (node (lf 3359055) (lf 140753864818792) (lf 3359055) (lf 3359055))) (node (node (lf 57727112241189) (lf 7822320290746845429784) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259986953) (lf 1080987063388209228) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846266603) (lf 130857453863016) (lf 16846266603) (lf 16846266603)) (lf 3539327))) (node (node (node (lf 110512261111943) (lf 1080963977066709046) (lf 110512261111943) (lf 110512261111943)) (node (lf 16040419495) (lf 7084324435803647606824) (lf 16040419495) (lf 16040419495)) (node (lf 132505178595473) (lf 738668406630367244) (lf 132505178595473) (lf 132505178595473)) (node (lf 134706416615636) (lf 801737494722134064) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 114358941237384) (lf 6346391609265000529936) (lf 114358941237384) (lf 114358941237384)) (node (lf 11437512784544503578646) (lf 8855337969871575646252) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 761939) (lf 1071986461069115404) (lf 761939) (lf 761939)) (node (lf 3195173) (lf 140753327554668) (lf 3195173) (lf 3195173))) (node (node (lf 14765211796) (lf 7379409281792660979736) (lf 14765211796) (lf 14765211796)) (node (lf 12953575583) (lf 8265096210403906191418) (lf 12953575583) (lf 12953575583)) (node (lf 7315693637) (lf 127554758180906) (lf 7315693637) (lf 7315693637)) (lf 3391835)) (node (node (lf 101716168319113) (lf 6346436652957855711262) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107132035209) (lf 16376070227) (lf 128107132035209) (lf 128107132035209)) (node (lf 1080994218402152620) (lf 8707628904894762926116) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 878301993096364056))))) (node (node (node (node (node (lf 90119) (lf 89620398833688) (lf 90119) (lf 90119)) (node (lf 128105521160329) (lf 756691603917439006) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262138234951729288) (lf 792708304429219848) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7584211023) (lf 7231916400593078714404) (lf 7584211023) (lf 7584211023))) (node (node (lf 110511187435657) (lf 878307492936286266) (lf 110511187435657) (lf 110511187435657)) (node (lf 16040386703) (lf 8264916056523206393896) (lf 16040386703) (lf 16040386703)) (node (lf 1080987069898670280) (lf 11140382732) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 7986896951) (lf 936849889374634032) (lf 7986896951) (lf 7986896951))) (node (node (lf 10134659219) (lf 7822131135164449013776) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091751) (lf 1080958476085723180) (lf 105015777091751) (lf 105015777091751)) (node (lf 614427) (lf 96766553096206) (lf 614427) (lf 614427)) (node (lf 3227943) (lf 134153169780796) (lf 3227943) (lf 3227943))) (node (node (lf 1288046537603203086) (lf 8855148807692109463576) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 1581121) (lf 1080966173204283450) (lf 1581121) (lf 1581121)) (node (lf 15638241477) (lf 12349472816) (lf 15638241477) (lf 15638241477)) (lf 3440993))) (node (node (node (lf 7158066364012550996100) (lf 900827138461597726) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 7084369466302363254814) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947140) (lf 107761266884616) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129856913457) (lf 134151424933924) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13624500363) (lf 954870336271843392) (lf 13624500363) (lf 13624500363)) (node (lf 11215908654132547092496) (lf 7822284270745919422504) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 134704470204565) (lf 90163980304396) (lf 134704470204565) (lf 134704470204565)) (node (lf 25502122044) (lf 8707746005082144538672) (lf 25502122044) (lf 25502122044))) (node (node (lf 2080579607) (lf 7600833256674315042832) (lf 2080579607) (lf 2080579607)) (node (lf 101717040758936) (lf 8855274924974350483510) (lf 101717040758936) (lf 101717040758936)) (node (lf 6510321741) (lf 1098976175143141390) (lf 6510321741) (lf 6510321741)) (node (lf 3522869) (lf 134156257165372) (lf 3522869) (lf 3522869))) (node (node (lf 1400995) (lf 8855211858086892765208) (lf 1400995) (lf 1400995)) (node (lf 140750441873584) (lf 8265096213702441074752) (lf 140750441873584) (lf 140750441873584)) (node (lf 16040911015) (lf 12752191550) (lf 16040911015) (lf 16040911015)) (lf 3441009))) (node (node (node (lf 1105927) (lf 954870334661230632) (lf 1105927) (lf 1105927)) (node (lf 59926672416781) (lf 7600923336363444011038) (lf 59926672416781) (lf 59926672416781)) (node (lf 8781650092016033906830) (lf 8560036922513145774088) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507191877809) (lf 1153018272770555942) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10671497359) (lf 123156241842252) (lf 10671497359) (lf 10671497359)) (node (lf 132504104607917) (lf 1008898683561574440) (lf 132504104607917) (lf 132504104607917)) (node (lf 2023641) (lf 1044931877552914444) (lf 2023641) (lf 2023641)) (node (lf 3227907) (lf 134152768077874) (lf 3227907) (lf 3227907))) (node (node (lf 10330573011789929414664) (lf 864770298393133072) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1126004372998013082) (lf 1008906378532192310) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 193520556769360) (lf 1098968478964285460) (lf 193520556769360) (lf 193520556769360)) (node (lf 3547567) (lf 140753864523844) (lf 3547567) (lf 3547567))) (node (node (lf 12282306727) (lf 8855274908481676066840) (lf 12282306727) (lf 12282306727)) (node (lf 1026937276495052932) (lf 954873080219074632) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1080992019110461608) (lf 17181425726) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3416479))) (node (node (node (lf 40133852209159) (lf 107213927415852) (lf 40133852209159) (lf 40133852209159)) (node (lf 12819243179) (lf 7822347315643144585246) (lf 12819243179) (lf 12819243179)) (node (lf 53331750395921) (lf 1062924286098374664) (lf 53331750395921) (lf 53331750395921)) (node (lf 1990771) (lf 1153018273038991402) (lf 1990771) (lf 1990771))) (node (node (lf 26939175837705) (lf 6198790635077291409424) (lf 26939175837705) (lf 26939175837705)) (node (lf 4094058533) (lf 8855274919476792344620) (lf 4094058533) (lf 4094058533)) (node (lf 8120967257) (lf 16375054348) (lf 8120967257) (lf 8120967257)) (node (lf 3408153) (lf 882809992917844030) (lf 3408153) (lf 3408153))) (node (node (lf 1302683) (lf 8265096187314162008080) (lf 1302683) (lf 1302683)) (node (lf 4362592311) (lf 900822185156345914) (lf 4362592311) (lf 4362592311)) (node (lf 1892547) (lf 16375906340) (lf 1892547) (lf 1892547)) (lf 3375445)) (node (node (lf 57727649128485) (lf 954846689524023320) (lf 57727649128485) (lf 57727649128485)) (node (lf 99135754527527676485877828) (lf 1080980466855444564) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15772246187) (lf 17181802604) (lf 15772246187) (lf 15772246187)) (lf 878307490117713936)))) (node (node (node (node (lf 1204357) (lf 1080971123154092056) (lf 1204357) (lf 1204357)) (node (lf 8560118009301034123400) (lf 756691606870229022) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5302231115) (lf 134149545492488) (lf 5302231115) (lf 5302231115)) (node (lf 132507192090831) (lf 1153018272636338212) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7379382255801213173892) (lf 927848738104918074) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1071961176731369614) (lf 819747496258879528) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 8855446076609906933904) (lf 1507340) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16577781943) (lf 855780690384879664) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 6346436645261274316816) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 927836089292013612) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056413) (lf 130851414065166) (lf 2056413) (lf 2056413)) (node (lf 3195179) (lf 1062957271447273532) (lf 3195179) (lf 3195179))) (node (node (lf 10551816850382935736334) (lf 7084306412609045069848) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1441187619047702576) (lf 8265042170506912530496) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906676901) (lf 114361021104176) (lf 15906676901) (lf 15906676901)) (lf 3539297))) (node (node (node (lf 2483101701) (lf 1008893184392323102) (lf 2483101701) (lf 2483101701)) (node (lf 59926672416811) (lf 8855256897381701435422) (lf 59926672416811) (lf 59926672416811)) (node (lf 61028331806735) (lf 130851011411976) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129722499121) (lf 8781532974780047196196) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9887652990688889487364) (lf 1080971125838446656) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12953460909) (lf 7600959370658021179432) (lf 12953460909) (lf 12953460909)) (node (lf 9003002017000365523092) (lf 1044925280483049484) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 25636552814) (lf 8707800048277673082928) (lf 25636552814) (lf 25636552814))) (node (node (lf 10268893319) (lf 7084369458605781860368) (lf 10268893319) (lf 10268893319)) (node (lf 34638710399027) (lf 7600923349557583544374) (lf 34638710399027) (lf 34638710399027)) (node (lf 761933) (lf 1044913185855340558) (lf 761933) (lf 761933)) (node (lf 3506487) (lf 1153029269497610302) (lf 3506487) (lf 3506487))) (node (node (lf 88255274378863047984037892) (lf 7379517368183718068248) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663171) (lf 1008911877701107776) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 1999032) (lf 1908841) (lf 1908841)) (lf 3252619))) (node (node (node (lf 2617368583) (lf 837764099630121004) (lf 2617368583) (lf 2617368583)) (node (lf 59927477723149) (lf 864777997927317534) (lf 59927477723149) (lf 59927477723149)) (node (lf 62127843434573) (lf 792708305234821128) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303419347153) (lf 1044936279760633894) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 13892706443) (lf 954876383787122766) (lf 13892706443) (lf 13892706443)) (node (lf 132504104607889) (lf 7379517379178834346028) (lf 132504104607889) (lf 132504104607889)) (node (lf 1827015) (lf 140749299908620) (lf 1827015) (lf 1827015)) (node (lf 3547567) (lf 140749434224690) (lf 3547567) (lf 3547567))) (node (node (lf 101715094446217) (lf 8855301925681393827856) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094124077) (lf 8265096208204882935862) (lf 4094124077) (lf 4094124077)) (node (lf 1153045214564942040) (lf 140747420958740) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3375433) (lf 8781713142954398154832) (lf 3375433) (lf 3375433))) (node (node (lf 127005875314855) (lf 7600923333064909127704) (lf 127005875314855) (lf 127005875314855)) (node (lf 15503794375) (lf 954876376337989708) (lf 15503794375) (lf 15503794375)) (node (lf 1080992018976014504) (lf 17181474884) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3539325))) (node (node (node (lf 40134926082057) (lf 878307492667850806) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879637135) (lf 8855392005370522796062) (lf 11879637135) (lf 11879637135)) (node (lf 62127843385361) (lf 8560226073697495678984) (lf 62127843385361) (lf 62127843385361)) (node (lf 16443662515) (lf 936842186350624810) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035389073414974177288) (lf 684626313297985552) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 169328817618980) (lf 7600923344060025405484) (lf 169328817618980) (lf 169328817618980)) (node (lf 8120901657) (lf 140750239547404) (lf 8120901657) (lf 8120901657)) (node (lf 3359007) (lf 134153170780222) (lf 3359007) (lf 3359007))) (node (node (lf 10671579283) (lf 1008885489422041104) (lf 10671579283) (lf 10671579283)) (node (lf 4228341791) (lf 900822188109135930) (lf 4228341791) (lf 4228341791)) (node (lf 1990851) (lf 129753513033766) (lf 1990851) (lf 1990851)) (lf 3490133)) (node (node (lf 101716168335525) (lf 927825094175735832) (lf 101716168335525) (lf 101716168335525)) (node (lf 99135754527527676485861384) (lf 679996) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315693645) (lf 6494001601647080685604) (lf 7315693645) (lf 7315693645)) (lf 1080971122617221136)))) (node (node (node (node (lf 1204359) (lf 107212585238552) (lf 1204359) (lf 1204359)) (node (lf 10994736873683535806474) (lf 7379472335485979164702) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 44535388921925) (lf 90169080578056) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194319) (lf 936849888569327652) (lf 16175194319) (lf 16175194319))) (node (node (lf 7379454317793767399556) (lf 1080971125435793466) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 26941055115281) (lf 7084387486198430908456) (lf 26941055115281) (lf 26941055115281)) (node (lf 942163) (lf 15570108428) (lf 942163) (lf 942163)) (node (lf 206716307161176) (lf 1062946276330930224) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10268876947) (lf 7600815242275805528080) (lf 10268876947) (lf 10268876947)) (node (lf 9076653868811560468630) (lf 8855446056262632734764) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056403) (lf 738668408241160206) (lf 2056403) (lf 2056403)) (node (lf 3391789) (lf 1071971067906097212) (lf 3391789) (lf 3391789))) (node (node (lf 999903581552427150) (lf 6715389545532692463640) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 141300197744825) (lf 954868679756578880) (lf 141300197744825) (lf 141300197744825)) (node (lf 9003074085041038983332) (lf 16376004656) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3309929))) (node (node (node (lf 2483200005) (lf 1080971123556745246) (lf 2483200005) (lf 2483200005)) (node (lf 33538124898317) (lf 837756397210255390) (lf 33538124898317) (lf 33538124898317)) (node (lf 12322920481182758518798) (lf 6493992579054663139336) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 13577312605488242360368) (lf 8707908128071660404772) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1171471) (lf 927851487487967304) (lf 1171471) (lf 1171471)) (node (lf 11879653521) (lf 927833887450169384) (lf 11879653521) (lf 11879653521)) (node (lf 680007) (lf 91263491948556) (lf 680007) (lf 680007)) (node (lf 210014640652350) (lf 8707908134668730171440) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10671546503) (lf 819734305072136208) (lf 10671546503) (lf 10671546503)) (node (lf 11584834534455804051482) (lf 864791192066850870) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1843423) (lf 1153029266276384782) (lf 1843423) (lf 1843423)) (node (lf 3506491) (lf 1099008064202047550) (lf 3506491) (lf 3506491))) (node (node (lf 1026915284316102818) (lf 8855256894083166552088) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 97926681115941660810297348) (lf 1080973869248512072) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129453998121) (lf 13959299132) (lf 62129453998121) (lf 62129453998121)) (lf 3449251))) (node (node (node (lf 13355786375) (lf 864785690951942188) (lf 13355786375) (lf 13355786375)) (node (lf 130303739125925) (lf 8265042151815214858270) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535523123217) (lf 8707655911099364409352) (lf 44535523123217) (lf 44535523123217)) (node (lf 141303419314353) (lf 1062940778772791334) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 7600770206283894702214) (lf 1008922871206674499) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7717969971) (lf 8264961094718503436332) (lf 7717969971) (lf 7717969971)) (node (lf 2023575) (lf 129754720993292) (lf 2023575) (lf 2023575)) (node (lf 3293449) (lf 1153051258925187122) (lf 3293449) (lf 3293449))) (node (node (lf 972878684850667668) (lf 8265042144118633463824) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 532541) (lf 1008906380142968886) (lf 532541) (lf 532541)) (node (lf 106994141370981130044981282) (lf 97867541135396) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391821) (lf 1099008067020619880) (lf 3391821) (lf 3391821))) (node (node (lf 1384489) (lf 864774699392434200) (lf 1384489) (lf 1384489)) (node (lf 8486430125394151096454) (lf 1008922871206674508) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742763) (lf 16376266832) (lf 7315742763) (lf 7315742763)) (lf 3441023))) (node (node (node (lf 110510650499207) (lf 954870335600754742) (lf 110510650499207) (lf 110510650499207)) (node (lf 16040468623) (lf 1080950780041494558) (lf 16040468623) (lf 16040468623)) (node (lf 114912858284177) (lf 1153049057083326472) (lf 114912858284177) (lf 114912858284177)) (node (lf 16443654372) (lf 1153029268155433002) (lf 16443654372) (lf 16443654372))) (node (node (lf 114910844559503) (lf 8855121781696298680336) (lf 114910844559503) (lf 114910844559503)) (node (lf 1499191) (lf 864785694508711980) (lf 1499191) (lf 1499191)) (node (lf 15101272265) (lf 1062963868517138444) (lf 15101272265) (lf 15101272265)) (node (lf 3490079) (lf 140753059119208) (lf 3490079) (lf 3490079))) (node (node (lf 12550627467) (lf 6715326495137909162008) (lf 12550627467) (lf 12550627467)) (node (lf 106115691405471) (lf 1080966172667117626) (lf 106115691405471) (lf 106115691405471)) (node (lf 7315726437) (lf 11408998442) (lf 7315726437) (lf 7315726437)) (lf 3473751)) (node (node (lf 101716705222821) (lf 8855446045267516456984) (lf 101716705222821) (lf 101716705222821)) (node (lf 128107132035269) (lf 1999059) (lf 128107132035269) (lf 128107132035269)) (node (lf 132507057823917) (lf 8707610890496253411364) (lf 132507057823917) (lf 132507057823917)) (lf 878294296514854936)))) (node (node (node (node (lf 1335435) (lf 837759151492251678) (lf 1335435) (lf 1335435)) (node (lf 102815948431499) (lf 8264916051025648255006) (lf 102815948431499) (lf 102815948431499)) (node (lf 44535388872717) (lf 97865662087176) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856946281) (lf 855774093315112996) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5033287691) (lf 105564055633984) (lf 5033287691) (lf 5033287691)) (node (lf 35737416572945) (lf 837761897721184296) (lf 35737416572945) (lf 35737416572945)) (node (lf 1744981) (lf 2097164) (lf 1744981) (lf 1744981)) (node (lf 16846250171) (lf 8707718983484380266544) (lf 16846250171) (lf 16846250171))) (node (node (lf 117108257235077) (lf 6862963493724590800912) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115288604825) (lf 7379535399074901999670) (lf 106115288604825) (lf 106115288604825)) (node (lf 2056347) (lf 747675607495917582) (lf 2056347) (lf 2056347)) (node (lf 3326257) (lf 1071984262045827132) (lf 3326257) (lf 3326257))) (node (node (lf 352291) (lf 774702703892070424) (lf 352291) (lf 352291)) (node (lf 1153027620231119024) (lf 7822347334334842257472) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6912794663) (lf 104465550524466) (lf 6912794663) (lf 6912794663)) (lf 3244399))) (node (node (node (lf 13221568645) (lf 837761900606865448) (lf 13221568645) (lf 13221568645)) (node (lf 26941055082509) (lf 8855274911780210950174) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092566125297862) (lf 8707601867903835865096) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192107217) (lf 828759099599880230) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 9731956875) (lf 109962102505544) (lf 9731956875) (lf 9731956875)) (node (lf 16174686353) (lf 92367030419496) (lf 16174686353) (lf 16174686353)) (node (lf 581655) (lf 140748897206284) (lf 581655) (lf 581655)) (node (lf 17248813248) (lf 1099008063262523440) (lf 17248813248) (lf 17248813248))) (node (node (lf 13745439023113) (lf 8264979093723850162192) (lf 13745439023113) (lf 13745439023113)) (node (lf 138001528610987) (lf 8855337975369133785142) (lf 138001528610987) (lf 138001528610987)) (node (lf 1585320401323098192) (lf 12349243412) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3408193) (lf 1153035866970128452) (lf 3408193) (lf 3408193))) (node (node (lf 10847144912192706764834) (lf 837753098675372056) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1026937276696404162) (lf 8855365006862502707272) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 132506789404841) (lf 2097212) (lf 132506789404841) (lf 132506789404841)) (lf 3187075))) (node (node (node (lf 11208417415) (lf 954857689941966892) (lf 11208417415) (lf 11208417415)) (node (lf 129754184655018) (lf 954849988058906654) (lf 129754184655018) (lf 129754184655018)) (node (lf 53331750395977) (lf 855758700152324104) (lf 53331750395977) (lf 53331750395977)) (node (lf 8892402629997261095088) (lf 8560226090190170095654) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 44531361898509) (lf 123156242038880) (lf 44531361898509) (lf 44531361898509)) (node (lf 133603213598867) (lf 837764093791649836) (lf 133603213598867) (lf 133603213598867)) (node (lf 5973385289) (lf 114354578489356) (lf 5973385289) (lf 5973385289)) (node (lf 3293453) (lf 127555697705020) (lf 3293453) (lf 3293453))) (node (node (lf 1269787) (lf 1008885487811264528) (lf 1269787) (lf 1269787)) (node (lf 35738356244535) (lf 7822284280641524072506) (lf 35738356244535) (lf 35738356244535)) (node (lf 1876163) (lf 114360215797796) (lf 1876163) (lf 1876163)) (node (lf 3408207) (lf 1153052362329145452) (lf 3408207) (lf 3408207))) (node (node (lf 26940786663433) (lf 8265042148516679974936) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729796874309) (lf 131949449314380) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726091) (lf 16376463464) (lf 15906726091) (lf 15906726091)) (lf 878288798419763216))) (node (node (node (lf 84122371432581) (lf 1080971125167358006) (lf 84122371432581) (lf 84122371432581)) (node (lf 12819193999) (lf 7379472340983537303592) (lf 12819193999) (lf 12819193999)) (node (lf 132506252353737) (lf 78069352218636) (lf 132506252353737) (lf 132506252353737)) (node (lf 16443539668) (lf 7231925414389403238448) (lf 16443539668) (lf 16443539668))) (node (node (lf 936845489248256136) (lf 6715326490739862650896) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 11437512780695877238806) (lf 900814491527741484) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 761931) (lf 134156257165324) (lf 761931) (lf 761931)) (node (lf 3227941) (lf 140753461772398) (lf 3227941) (lf 3227941))) (node (node (lf 1802394) (lf 711652309108768792) (lf 1802394) (lf 1802394)) (node (lf 12819325111) (lf 8855392020763685584954) (lf 12819325111) (lf 12819325111)) (node (lf 7315693605) (lf 129753781469226) (lf 7315693605) (lf 7315693605)) (lf 3490139)) (node (node (lf 128105521160357) (lf 6715371534432717832222) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107668906121) (lf 17181376595) (lf 128107668906121) (lf 128107668906121)) (node (lf 131957302050988) (lf 1153014974101405732) (lf 131957302050988) (lf 131957302050988)) (lf 837759151089598488))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 107212584878104) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6789194545579406164104) (lf 7822176178857304195102) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560262142083443769480) (lf 74770817318920) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449960527) (lf 8560081973902582349860) (lf 7449960527) (lf 7449960527))) (node (node (lf 110512261177481) (lf 900822190994817082) (lf 110512261177481) (lf 110512261177481)) (node (lf 16040583311) (lf 8855211866882985787432) (lf 16040583311) (lf 16040583311)) (node (lf 1008921229322158224) (lf 11408850956) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 974903) (lf 1044936280431722544) (lf 974903) (lf 974903))) (node (node (lf 10403094675) (lf 8264852992934283558928) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 94566053675052) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558296054108602394) (lf 9529950222) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3309863) (lf 140750239547452) (lf 3309863) (lf 3309863))) (node (node (lf 1288063580369010710) (lf 711652312061558808) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 35738356260913) (lf 900825483691229248) (lf 35738356260913) (lf 35738356260913)) (node (lf 15638241445) (lf 11811651632) (lf 15638241445) (lf 15638241445)) (lf 3473761))) (node (node (node (lf 1089541) (lf 107212987531294) (lf 1089541) (lf 1089541)) (node (lf 26941055131685) (lf 819741998700740638) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344237589254090412032012) (lf 114358336749576) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129856716849) (lf 140748494700580) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 909820593553129611) (lf 1008911880586788928) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 11216124835161333661736) (lf 8855301938875533361192) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 9003002018649834406084) (lf 855774093314916364) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 208914457788476) (lf 1098986073029640240) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 3691192343) (lf 7822194185559232315408) (lf 3691192343) (lf 3691192343)) (node (lf 864792845495894168) (lf 837769594302578742) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 794717) (lf 134152767782926) (lf 794717) (lf 794717)) (node (lf 3359031) (lf 140753326932028) (lf 3359031) (lf 3359031))) (node (node (lf 1466531) (lf 774702706844860440) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 8855392024062220468288) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 13960151120) (lf 16577781927) (lf 16577781927)) (lf 3457393))) (node (node (node (lf 1006706695) (lf 1008913530189774888) (lf 1006706695) (lf 1006706695)) (node (lf 33538124849165) (lf 7822284265248361283614) (lf 33538124849165) (lf 33538124849165)) (node (lf 1712209) (lf 765686707470549000) (lf 1712209) (lf 1712209)) (node (lf 141303419347177) (lf 1098976176753754150) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 113810124972175) (lf 123158389325900) (lf 113810124972175) (lf 113810124972175)) (node (lf 132503030833297) (lf 1080956277599633448) (lf 132503030833297) (lf 132503030833297)) (node (lf 1777815) (lf 1062946276330831884) (lf 1777815) (lf 1777815)) (node (lf 3252619) (lf 855781789896507442) (lf 3252619) (lf 3252619))) (node (node (lf 1261056275853262856) (lf 7600923328666862616592) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1126002723126591642) (lf 1080963973643862070) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 141302345441489) (lf 1098976175545794580) (lf 141302345441489) (lf 141302345441489)) (node (lf 3195205) (lf 8707908152260916215888) (lf 3195205) (lf 3195205))) (node (node (lf 11342766215) (lf 837753101628162072) (lf 11342766215) (lf 11342766215)) (node (lf 1630279) (lf 8855446071655795523656) (lf 1630279) (lf 1630279)) (node (lf 8855486620552901755048) (lf 114362363281476) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3441021))) (node (node (node (lf 22541666230281) (lf 837769597188259894) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879669903) (lf 8855364983772758523934) (lf 11879669903) (lf 11879669903)) (node (lf 62127843418129) (lf 134149545885704) (lf 62127843418129) (lf 62127843418129)) (node (lf 1666396741031313458) (lf 801734196187250730) (lf 1666396741031313458) (lf 1666396741031313458))) (node (node (lf 44531361882121) (lf 6715299469142098378768) (lf 44531361882121) (lf 44531361882121)) (node (lf 4094058517) (lf 837764096744439852) (lf 4094058517) (lf 4094058517)) (node (lf 6510288921) (lf 17180360716) (lf 6510288921) (lf 6510288921)) (node (lf 3424537) (lf 936853188446388286) (lf 3424537) (lf 3424537))) (node (node (lf 1269907) (lf 8855391997673941401616) (lf 1269907) (lf 1269907)) (node (lf 4362592287) (lf 7600959380553625829434) (lf 4362592287) (lf 4362592287)) (node (lf 1990891) (lf 17181212708) (lf 1990891) (lf 1990891)) (lf 3391829)) (node (node (lf 57727112224777) (lf 1008889885857775640) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135164195684672269221896) (lf 1080987063925211232) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1941613) (lf 16376512622) (lf 1941613) (lf 1941613)) (lf 900827137522073616)))) (node (node (node (node (lf 1335429) (lf 83570937061400) (lf 1335429) (lf 1335429)) (node (lf 8560118009301034107016) (lf 6715389548831227346974) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 7181279307) (lf 78074452492296) (lf 7181279307) (lf 7181279307)) (node (lf 16175194347) (lf 801730897652367396) (lf 16175194347) (lf 16175194347))) (node (node (lf 7379454313395251101828) (lf 954870335869190202) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1071961176731336846) (lf 7822239234749645635624) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1080987069898621072) (lf 491532) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 135805928259766) (lf 882802288551755824) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 5704425491) (lf 6715371526736136437776) (lf 5704425491) (lf 5704425491)) (node (lf 9076653869361651925142) (lf 8265096202707324796972) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810587) (lf 16375726094) (lf 1810587) (lf 1810587)) (node (lf 3244331) (lf 140750642249788) (lf 3244331) (lf 3244331))) (node (node (lf 999886538786652302) (lf 756688305382555672) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 175926223028272) (lf 8855337980866691924032) (lf 175926223028272) (lf 175926223028272)) (node (lf 16443547845) (lf 127555160834096) (lf 16443547845) (lf 16443547845)) (lf 3309923))) (node (node (node (lf 4630585349) (lf 1008895937332641822) (lf 4630585349) (lf 4630585349)) (node (lf 33538124898341) (lf 819742001653530654) (lf 33538124898341) (lf 33538124898341)) (node (lf 12322920481182758551622) (lf 16375676936) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 62129454063665) (lf 8560226089090658467876) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9887797105876965343236) (lf 105564055994432) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11879686289) (lf 7822320299542938452008) (lf 11879686289) (lf 11879686289)) (node (lf 729159) (lf 1062939679260966924) (lf 729159) (lf 729159)) (node (lf 25636552766) (lf 8781587024572645507120) (lf 25636552766) (lf 25636552766))) (node (node (lf 12282175639) (lf 7822239221555506102288) (lf 12282175639) (lf 12282175639)) (node (lf 34638710399019) (lf 7822284278442500816950) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101305045) (lf 1062927584633257998) (lf 15101305045) (lf 15101305045)) (node (lf 3359035) (lf 1153035866567475262) (lf 3359035) (lf 3359035))) (node (node (lf 95119098552453) (lf 819738700165857304) (lf 95119098552453) (lf 95119098552453)) (node (lf 1613893) (lf 1080969471739166784) (lf 1613893) (lf 1613893)) (node (lf 66527500738633) (lf 2097336) (lf 66527500738633) (lf 66527500738633)) (lf 3375481))) (node (node (node (lf 2617434119) (lf 878304193461829676) (lf 2617434119) (lf 2617434119)) (node (lf 90673421238059478307602444) (lf 900806791993557022) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535523155985) (lf 7231916385199915925512) (lf 44535523155985) (lf 44535523155985)) (node (lf 141303419347121) (lf 855775192826740774) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10671480967) (lf 1008919579315667022) (lf 10671480967) (lf 10671480967)) (node (lf 8855301943827363070096) (lf 819749695282135084) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1826967) (lf 134152364376076) (lf 1826967) (lf 1826967)) (node (lf 3178761) (lf 8707718984583891894322) (lf 3178761) (lf 3178761))) (node (node (lf 119309428007049) (lf 864770301345923088) (lf 119309428007049) (lf 119309428007049)) (node (lf 499771) (lf 8855392018564662329398) (lf 499771) (lf 499771)) (node (lf 1153045214564942032) (lf 91270471270436) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3408201) (lf 1153051260938453072) (lf 3408201) (lf 3408201))) (node (node (lf 12282290311) (lf 7822284261949826400280) (lf 12282290311) (lf 12282290311)) (node (lf 13490512007) (lf 1008919572671742028) (lf 13490512007) (lf 13490512007)) (node (lf 1925227) (lf 127557308317776) (lf 1925227) (lf 1925227)) (lf 3359103))) (node (node (node (lf 79791760605864921497911300) (lf 900827140072210486) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040468647) (lf 954849990474891294) (lf 16040468647) (lf 16040468647)) (node (lf 62128917192721) (lf 1098992667415150600) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846315699) (lf 1062942977796046890) (lf 16846315699) (lf 16846315699))) (node (node (lf 10035389090457605750792) (lf 7600743184681767469072) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 169328817618964) (lf 7822284272944942678060) (lf 169328817618964) (lf 169328817618964)) (node (lf 15101272277) (lf 1062957271447273484) (lf 15101272277) (lf 15101272277)) (node (lf 3408159) (lf 134153573433412) (lf 3408159) (lf 3408159))) (node (node (lf 10671579275) (lf 1080943083460100112) (lf 10671579275) (lf 10671579275)) (node (lf 4228309023) (lf 927843783054819386) (lf 4228309023) (lf 4228309023)) (node (lf 1990819) (lf 17181229094) (lf 1990819) (lf 1990819)) (lf 3539285)) (node (node (lf 92919941079177) (lf 8265096191712208519192) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455614661) (lf 13154017348) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315497005) (lf 828753601907441700) (lf 7315497005) (lf 7315497005)) (lf 107212048367632)))) (node (node (node (node (lf 1335431) (lf 774708756708950046) (lf 1335431) (lf 1335431)) (node (lf 12550774955) (lf 774706002426953758) (lf 12550774955) (lf 12550774955)) (node (lf 59928551710789) (lf 91268592222216) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943823) (lf 1044936279626416164) (lf 16040943823) (lf 16040943823))) (node (node (lf 1006739467) (lf 102265521111098) (lf 1006739467) (lf 1006739467)) (node (lf 35737416605713) (lf 7379535391378320605224) (lf 35737416605713) (lf 35737416605713)) (node (lf 1745107) (lf 15838576652) (lf 1745107) (lf 1745107)) (node (lf 1693419988264484952) (lf 1071953475719888944) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 14295408787) (lf 7822176171160722800656) (lf 14295408787) (lf 14295408787)) (node (lf 106115288719529) (lf 1008900882584829996) (lf 106115288719529) (lf 106115288719529)) (node (lf 1728667) (lf 7231862345302922264590) (lf 1728667) (lf 1728667)) (node (lf 3178801) (lf 134154377887804) (lf 3178801) (lf 3178801))) (node (node (lf 8191210140077751713934) (lf 6862963498122637312024) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 141300197744817) (lf 1008911876090331200) (lf 141300197744817) (lf 141300197744817)) (node (lf 7449944167) (lf 17181311024) (lf 7449944167) (lf 7449944167)) (lf 3342697))) (node (node (node (lf 4630814725) (lf 89620801847326) (lf 4630814725) (lf 4630814725)) (node (lf 59927477723179) (lf 7600896314765679738910) (lf 59927477723179) (lf 59927477723179)) (node (lf 12322920480632667160590) (lf 738665109706276872) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 13577312604388730732592) (lf 1153051257985663012) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 43432789811215) (lf 1008916278633300040) (lf 43432789811215) (lf 43432789811215)) (node (lf 16174686377) (lf 954855485617045544) (lf 16174686377) (lf 16174686377)) (node (lf 974931) (lf 792726996127137804) (lf 974931) (lf 974931)) (node (lf 141303419248833) (lf 8781695110963702595632) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 12282224791) (lf 7084387473004291375120) (lf 12282224791) (lf 12282224791)) (node (lf 11584834534455803985946) (lf 900819986133090358) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1827023) (lf 8781713106670514438158) (lf 1827023) (lf 1827023)) (node (lf 3522875) (lf 1153051259730493502) (lf 3522875) (lf 3522875))) (node (node (lf 8412490009117514285188) (lf 819738703118647320) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115943859833552900) (lf 109959216463944) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 66527500509225) (lf 15570108476) (lf 66527500509225) (lf 66527500509225)) (lf 3473785))) (node (node (node (lf 10134610055) (lf 878307491996762156) (lf 10134610055) (lf 10134610055)) (node (lf 130304007577765) (lf 8855337962174994251806) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192783) (lf 1153018270757289992) (lf 62128917192783) (lf 62128917192783)) (node (lf 132506789224625) (lf 134151559151654) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1187857) (lf 1008922877850550356) (lf 1187857) (lf 1187857)) (node (lf 102816619585683) (lf 819749698234925100) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798002143725928598) (lf 16376070156) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3178765) (lf 140753864376370) (lf 3178765) (lf 3178765))) (node (node (lf 7969822186296669536392) (lf 8855337954478412857360) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362575917) (lf 1080963974181027894) (lf 4362575917) (lf 4362575917)) (node (lf 1892581) (lf 12349374500) (lf 1892581) (lf 1892581)) (node (lf 3457357) (lf 1153051262549065832) (lf 3457357) (lf 3457357))) (node (node (lf 26940786663461) (lf 900803493458673688) (lf 26940786663461) (lf 26940786663461)) (node (lf 1646665) (lf 1080980466318344268) (lf 1646665) (lf 1646665)) (node (lf 7449960491) (lf 17181573200) (lf 7449960491) (lf 7449960491)) (lf 3473791))) (node (node (node (lf 92919001325703) (lf 1008906383028650038) (lf 92919001325703) (lf 92919001325703)) (node (lf 12819194023) (lf 6715389554328785485864) (lf 12819194023) (lf 12819194023)) (node (lf 132506252353743) (lf 140753864032264) (lf 132506252353743) (lf 132506252353743)) (node (lf 16443654356) (lf 1153049059365027882) (lf 16443654356) (lf 16443654356))) (node (node (lf 114910844559497) (lf 684626316250775568) (lf 114910844559497) (lf 114910844559497)) (node (lf 34638307680295) (lf 900814488574951468) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101272217) (lf 134154377887756) (lf 15101272217) (lf 15101272217)) (node (lf 3522847) (lf 1071986466035187820) (lf 3522847) (lf 3522847))) (node (node (lf 1261716) (lf 6862900447727854010392) (lf 1261716) (lf 1261716)) (node (lf 12953575607) (lf 102262635069498) (lf 12953575607) (lf 12953575607)) (node (lf 7047258181) (lf 104465013653546) (lf 7047258181) (lf 7047258181)) (lf 3490135)) (node (node (lf 97318121808009) (lf 1008889887468552216) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912455598217) (lf 2097235) (lf 114912455598217) (lf 114912455598217)) (node (lf 131957302051044) (lf 6494019616045590200356) (lf 131957302051044) (lf 131957302051044)) (lf 774708756306296856)))) (node (node (node (node (lf 1597579) (lf 878304192522305566) (lf 1597579) (lf 1597579)) (node (lf 129205167038635) (lf 8855211861385427648542) (lf 129205167038635) (lf 129205167038635)) (node (lf 59928820162573) (lf 12349145096) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129856946257) (lf 936838887815741476) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10403045515) (lf 107215269232704) (lf 10403045515) (lf 10403045515)) (node (lf 62126769446953) (lf 7379562412976084877352) (lf 62126769446953) (lf 62126769446953)) (node (lf 12544200349672429731908) (lf 747687700647411724) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 138004951548090) (lf 1098982774494707760) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 14295408773) (lf 7084324422609508073488) (lf 14295408773) (lf 14295408773)) (node (lf 864792845495894168) (lf 837769591349788726) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 9224371956932425629850) (lf 1153014972625010702) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3375413) (lf 134155988697148) (lf 3375413) (lf 3375413))) (node (node (lf 417827) (lf 7600833261072361553944) (lf 417827) (lf 417827)) (node (lf 140750441922744) (lf 8265069192104676802624) (lf 140750441922744) (lf 140750441922744)) (node (lf 16040927463) (lf 114361155321906) (lf 16040927463) (lf 16040927463)) (lf 3342703))) (node (node (node (lf 11074183301) (lf 900827139132686376) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416805) (lf 837756400163045406) (lf 59926672416805) (lf 59926672416805)) (node (lf 8191291231262545068174) (lf 8781388844198808289288) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192107185) (lf 792724797909237798) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 113809185431691) (lf 109964249989192) (lf 113809185431691) (lf 113809185431691)) (node (lf 106114751766697) (lf 927833890268758056) (lf 106114751766697) (lf 106114751766697)) (node (lf 974871) (lf 101166881308684) (lf 974871) (lf 974871)) (node (lf 141303352131776) (lf 1153051258790969392) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1261021641035644936) (lf 8855274904083629555728) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 855786745484361882) (lf 900819989085880374) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1585320401323098192) (lf 9932603412) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3440961) (lf 8707908145663846449220) (lf 3440961) (lf 3440961))) (node (node (lf 10847144904496058220550) (lf 7600896311467144855576) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 954873085387358340) (lf 927851482454802504) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 132506789388457) (lf 114361960628286) (lf 132506789388457) (lf 132506789388457)) (lf 3219847))) (node (node (node (lf 13356032135) (lf 954870334929666092) (lf 13356032135) (lf 13356032135)) (node (lf 129753983303844) (lf 1008893184392658974) (lf 129753983303844) (lf 129753983303844)) (node (lf 62127843418185) (lf 882780298319200264) (lf 62127843418185) (lf 62127843418185)) (node (lf 9445818464107209818288) (lf 140753864278054) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 26939175854089) (lf 123158389522528) (lf 26939175854089) (lf 26939175854089)) (node (lf 837769598262853778) (lf 7600896322462261133356) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8120901717) (lf 127550328635404) (lf 8120901717) (lf 8120901717)) (node (lf 3293455) (lf 129754720993340) (lf 3293455) (lf 3293455))) (node (node (lf 2080595987) (lf 1080943082922934288) (lf 2080595987) (lf 2080595987)) (node (lf 35738356244511) (lf 8265006138411358617658) (lf 35738356244511) (lf 35738356244511)) (node (lf 1876131) (lf 127554355527716) (lf 1876131) (lf 1876131)) (node (lf 3440975) (lf 140753864851564) (lf 3440975) (lf 3440975))) (node (node (lf 57727649128487) (lf 8855337958876459368472) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535120437257) (lf 8855392031758801862734) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726059) (lf 17181769832) (lf 15906726059) (lf 15906726059)) (lf 878301992559493136))) (node (node (node (lf 92918464454789) (lf 100066497855542) (lf 92918464454789) (lf 92918464454789)) (node (lf 16040583339) (lf 774711499985092648) (lf 16040583339) (lf 16040583339)) (node (lf 123709085524113) (lf 1062927584632881164) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023543) (lf 1098976177424842800) (lf 2023543) (lf 2023543))) (node (node (lf 114361021636750) (lf 6862900443329807499280) (lf 114361021636750) (lf 114361021636750)) (node (lf 105015777091763) (lf 927836086473424940) (lf 105015777091763) (lf 105015777091763)) (node (lf 761883) (lf 140753326931980) (lf 761883) (lf 761883)) (node (lf 3326245) (lf 17181868216) (lf 3326245) (lf 3326245))) (node (node (lf 14765211796) (lf 7600770210677578252312) (lf 14765211796) (lf 14765211796)) (node (lf 105015911309471) (lf 954865383637680186) (lf 105015911309471) (lf 105015911309471)) (node (lf 6778560549) (lf 130853293113386) (lf 6778560549) (lf 6778560549)) (lf 3318163)) (node (node (lf 128104447385737) (lf 6862945487022662680606) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262142083443769540) (lf 17181597880) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 130307833233580) (lf 828759099465662500) (lf 130307833233580) (lf 130307833233580)) (lf 878304192119652376))))))
set_option maxRecDepth 524288 in
private def p26206 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x92805c4e50a4e402a7dcc4971f7129de53b90d713f604a486a8a850a62436c4c490df218205ea86fca77151213b4341810d21bb050c7fc8f74a1b74354542853121ae27ec53b8a892162057427f8503208205ec82187cf021a2a0c3e884df0eca128a86cc4e50a4e15043c4878b0f72434a86bd0d521922a1286aca8909ca149c2a087890f161ee453b90d38d061a52394c2fb066a1ca4398c7c50e61434654190cf8922137c29584a28e4f1f4439350cd8ece1f14865c7b10d29432629890c782ca05f2862c5332085430e0bd9017821a2a242729043150612442919016a18329dc83dc36f02ba41ea7ebc6951fae1c9a85fd04d0f5d1dc63e88771098141c61b1903320e13ede24b8fb6a17b14d423e84f50a9140ce376834b206542ee1728d56a033148c80c50b9a10e42da3a1c7450e8542de3719049028542d63eb87618f521d82859c069028d42c61b7907aa15f1a0c7bc50ad8d5e42ae8278540a153120c2a750a789d242962d88696a14714d484a503f9f3a40fa850c3710735427e0b28378a13b138c234853ca137126c28f503f86fa0d0c1a282d9207d42662358069184d425e01c80711f2e05f284ac13707063dc2849c0cb0049424623d8442a11f12ec1f5508d80d20502845c3b11b8d3dee29c8f7aa0f741ec7b7508989c611ac29f4f7b86ea3dea843c7d10f9e412a842d039024a1e340c386f78e8a1bda841c2fb0e571ed439550818f0a41fe3da86e6a0fb14c425550618716058c830873aa0f7056c8205001a002061a83cc73b0e821f443c586ed0f12061c83bc4ff0a8140d61b2903520953ff67fe87ce87131cec1c450758a720e047bd50678a723fee1c08ffaa0af419c3764f839f06061a37ac6f520ae0e32839c0c7087d12ae24b84aaa0e304a481344a7892e129a837c78b0f1141b608482de9f073e0c0a14095824a409a049c09300120252835c111094541a61a586a4a03b0d5480e50678fa21e021bcc53906f204dc0c85065869e1a92831c5410f0241863e886ed0f9e40322e6c1350b99417e0b780bb031d4176298817aa01f1384248900ea0b73dcc82cc38b0f12415e3c58740a0ab0d543525011a0221d9a829cf7320a34104827c781209b1f443e7504b8d0e0d943575049821a05ea823c1710a723dec1a18131026e0b82822c7811ee5410e08d817aa0831a1c1b786aea07f08842b9503d86fe04dc7bd503b89fe1a9281cc4e70a8140de35790358f9e40ce3e8873b071540c61b385270d4a40543e184b10f8a1e0c2a0502f82c604a41698369066a1cc43e286ef030d40b608c8115004940ae3e287c2a0531384248852b0222403a812c4e10922148c812502786be058c0c350258222405a811c2d305dd40863b6878b0f961a9280fc3ed0e9f1d9c3e2874ea03b1a947c78f72a0370b4c19a47698f6a1da280cc49109b6405e2518f931ee5405635286af20271f0c808c7c50fa5403e25181430dcb1d9c3e286e4a01b3e2c0c3500b8d4a15047c7cf8f0f8540263c586f4a00f0b4c6cc50058d2a400e3c4878b0f7140061c58fff8dda3ff63e8873a9ff704ac7bd41ad8a6a180201bc03703591c062788533095116a603787010f7a1b3a2d3c5a90b4e135a02fc1a30b52017a7fcc7b91fef1e2c3744ff58b0217127e7cfcf0df53fce051851e9f97069c7e54ff18bae3fbe04d82149fdb04847f5c53302f93fa62d18400876f0e9c21183b69fcf069c33682e09fcb069c33782e08e971dfc3a54fe38f221be27f0c5890ce93f7e04b80db01593f7630d85f69fb7186c2e24fd989e2135a02fc05f03a53e6e0208f9a8f271eb43c9417382ea05cc01246d98f7e1b627ebc7d10f5d3d960d08f648dd7051c366c6cd0dd506e60d0858703713f562c68fd3834206e202dc05b09ad0f161d483c49fa3017c26b4fcf8f7e1c620dac1a103693f3636b80ac9f9704247d947918f7a1c02382c1a10086164c0dc46c78d8e1c12365c5550d961e422edc5f70bb6177428f4fc9854e1c043de87169f8f026411582129f8b1c0c386c7bf0e193f0e32785f8837706840dd4fc18752010c2c983c0837b066c0de4fbf8342161c0da470b8f7a1c2a7dec4c706253eee7cb817e8dbb1dfc36e4fb989e23ede29984aa9f6b1b6c3a4c7ad0e913ece33682e2836706840d94fb18342010c2c981b68dfb1eb437e45e58bca029411146018a5e13bc2a545fd8bfa15643004faf833a01340df4fad8fa21bb27b0cf611eb53eae0248599037d3d867af861d1ec13ea616380fe9f4f1edc7d2c7a90ea53e8e29a84f508fe152a2e6c0c11f41172e2e685570b9530ee0ef81d718753e860b2818e9f1314dc7c44f9f868e3e7634e869b0ae510260b780248807102426184029f370ea4252858f07893e660d0859303753e5e0b3816900493e5627c81589f271e0c7c8c7c50ecd3e3e3e28782884f10342134f8d882611127c5c4bf0d5d3e261e584429f0f0f2c29a8471087d3e160a38f838dda1f443714f8182c606241a0c6af02b71bd43c587d882a3056c2638150867f0d0428e833e9eff160c2e14f7d86920e2a7bdc17103213de616982fa9eef02242024f7589da1a527b9c4db0a4615027b8c16503213dbe09481869edb11bc7b5c4e70a893da629284651ecf139c29e4f65807e06ea7b1c10905c132a60cc81ac981332a4018802d181132a665480291871) (q (ReplayFast.packedGroup 6 0xb3c03382a10292315c75c84f507f615222a3caf50dda2bcc2d985310a6a215c2a68fa309de2ba42e58aef00da31d457583b10a8e3d021f4caf50dda2bcc2d9899907d2247c167806705421e9404985cb18a51e9627685310a6a13d434c87b30f6a1e942a58aeb088e17a431b4547807a0efa1f4c6ed0a623e8c57485cb15ea2bcc2d983e90a8e373c22f8aea87d33e8c57486ed15e616cc4cc83e91b9144de0b29113826e0e0c0cbc539032d443e291900ea12b14e484a4f718a723dc2835c5e91b553d3e23185e91e9d3ec60c28efd8a0a10c277dc3cb08ea101a77ac5e91bc9386e00a812097fb049c3c4c4e7028e42047b346eb8dd61e323b3c0c50dd305c41c081938a72064a29ec3290a791b9e85f869483a307442d5453d8dda266457a8af10a7a1b9c574852722251b9e376899915ea2bc42788aef0dce1d9c70d46e789e22bbc57a8af113321bb43b386c28a7b1bb44cc8af515e21ba429e86c30a4e1d9c5778533092e1bb427385410f121e143c587b50f721b9c34a8699097e16b40a18147021a018c03381e70952247c5758fb109023854203844b221d1d9e248852709ce3dcc3c187890f0a1f143c587b50ece1ee437391368a7b1bb457a84e70a4e2ff457985b31dea3bfc34c85830f6617143da85610b3e1e142fc8efd0a7a187c77d4e1b95ea1bb457985b31dea3bfc2c186730ac617125ffc76720d52ff63768bfd17fe149c27385410f061e243c287c50f161ed43b387b90dce44dc57785330d2a1a6425f8143028e04340f384a91f62386a89bc49f0d2a1a641d784bf0b5a051c0318067226e100a89ec111201d1ba6376899915ea2bc457485b70dd22bbc29983e8a27716dc1f446e995d22bd44cc86ed0dd23dca82fc53920bd44d61d784009b931bb45748af30b6a2bbc42b8aeb0bd20ec42fe8dd9226a37223acc78b0eb144e63b687caa22740e4374c7890f0a1e2c3da87b90dce444a1f4c06d09da0fa425f814701831ba43c587b90d3102ee05d80c1004944de240891ea22713b403685b7222544d62c283bca26713948955131861a1a92821c12520850fa624b84ed0b6e44bc34b84bd0f6e1ee43d4878b0ea61ba41f4813f075e0434254512f89da01b42db912d828e3fe434b512b8f861a92894c7b10d21061e09281869ffb3ff41c751278b661a0434b47518f6a1d42892d081027d444e8898146a24704ac0428152a2430314080511f8d2e1ebc3e7c7d10f9d44768018696a2370dac88cc6870d5d418e83184b309620d02854c5352151445e272836d20c541ce29c83cb08ea41ca88ac6830d2d128624884a0a22712fc34b511187920faa887c3cb15d9443631b910b8f661ed43d2510988c62baa364c0070efe1b22883c125028544160338146a2070dbc7b7510188ca2baa87fc67f0d06135c0978acaa1fb100426981528edb1e2c3b650ef8b96377a370c7450dc1052637680930292315a3adc7d10eb50526033806b133504fe0a484b3027d3fee29a8ffaa1d341fc39f50dd8b6e13a403583c908aa0faa3d3c7a90f4d42b66e283871b79410e3408a868f871a54186c30d0f8537067be9065151340ac39e4a8786da0d02541c4ed21b92a0629c813702e2065a53cc34b201529de27290051ee527ee29390ac8f9f1f3c3574989869e36f2376cdc1131229e43768a77213e27ec1b6834f1b6126263768a77213e27ec540853115120dc40b5817b021a1a04874839f0d6e2a1c8618a8320862622861c52b218543a63768a77213e27ec54483191313262486bc4ed024a4372868cff90d290c363e287b086170c2c26a830ca1871a0424884df21ad2a16092900e95032a2454284e5150229e4847c5270a8240f63c190338f8a1f0c8325017a11e1a421a0c341030d29fe08d8a7e9b831bb41bb8a7695031bb453b909f13f62a044c48125150a2a2427285270a821e143da86e702d6050c086811102f614cc5414a818dda29dc1b88319150229f429982d90cee36b2540c16b02f6405c5424a7f825e13cc0aa4a7d8a1a143c1a144a38922128a53dc53920791bb653d90ef13f643444c481250dda29e41af9033204d243606181008ddb43bc4fd90d11312049486186ed09de40a454146ed94f643bc4fd836721d2430c29a854b14fa24340b590ef13f643444c48125151213b453b90b70fa21bb40c580b715020df423b8a7f0bfa2a1c2f48dc0a1a343bc4fd8a7b1512434453c835f1efa1cec39f87d10f6a1bb43d9902721f712cc87cc4bf0d29434653d90ef13f60d5487990e902d61cf43e2876702f22a24086811b21a143be8618535212a29da861d0e914f62a2454284e50a4e15043c087850fa21ed437687cf0dce430c4c490ef13f60494813814314f243de08690f582d605ea879c367071543be53b813721dd430e54484e50a4e15043c087d10f9e29dc09790ef13f6430c8798a78a18705ac86150ef8a7243bc7b850f394f60d7c54484e51efa1cfc83c87b5097e1ecc34a50c3a1d2430a878c68106c240da7ffc1871ffe0e3a53eca891f46120c53e85cb150e29fc2fe85b10bd23762877ca8921db0d6c875c6810d5d43a62988533150a2a0c54490e79ee6439627290e38f121e2c3dc90e18d021a5286fc0851f29436e29a86b72151435e25187670eda1f143c587b10fa61f2c86ac6910d5a187435050c19f221ec2038c07d00e2) (ReplayFast.packedGroup 6 0x2b2c0a3834f024a2b6453d8a128d931b24003891f133201a457487a515e2149c7d8c53f0f0a1df48708af48d931b242968aea90a3049405b81410f1341fc7d846c98d922bbc299878909de42a23c4c85113322bc457a853f0f0a1df434a84bf0f1121463648aef10a22664003891f00d22ba4278853321531aec2a646c9933214ac8a786c9022245248548f91024a1e0c5098f6702ca2bc48a9c53102f91b262958007123e26640348ae90f4a1b228a8c53109ea152a854d0a90945453608890a922911b268a68af08ba7174c364514f95e62bac2f485fd093a01946f1514d8a7e1e0c7c891498a5604442515109875e043425445aba2120f9a0e6c1cd0d1a16aa01ac16300693d0e340914882c312741d881611e85452e3b086f2a1f343e40a151498c0a1ab2372c6e5027d451e8269040a28b044454147ad89de1eb28a1c5730822183421e51418d021ab289fd041217e3d8a7fcd0431ff2445289ac03901191d3e3a7849e9f631bc43af8fb0a267410c7fc8f62a24344d424f4fcf86de3f3c8205109897a051a865c3b11f25410e0938146829341340a44fa38d0227ea29ec3c90861058601e83be82930e0c1c08acb22362b62003caeb000e05242239043133214f40d68aef0a520b2c0d68aef15ea13842988fa302c22ba2821c53d000e2bac579845f15d23fbe2988fa2826704e4099416182c21a043b28f910ed241343d887c70d5a1a4435086030b5a179c32e4fcf8fb240240c54fab82d62b620b0c52b02c2127a3dec0c9088114f60038af115d6117457484470292021c29e85c108962bb44cc84e708060ebc77d84f115de2bac29285410f063e443de4f938a463dcc7c0cf93093d14f6578853d000d10961d884a1084a1d5c3b54853a2122ffa003c00710a6120c579847f15d617f42f48af315d22bd42d88dd91bc63dfe2c18f7f1deb158c33a48578a623eea428c85115d52156098802490a72bc44cc8af51f561e143be84e721c1214657985fd0d863bd23dac5e90c6519f62998677895212ac2d7c58f07810aa6860849e82c30ec457540658cfa156c33b400780ca001c4cc81ad15de2bd40afc4e10a5604f6251900f1f2212fc86541018a62152a032c007035a3e0201ac3690681001e578800700ca284c42988571b4e3504899810115dd001e0038af50292035c0ea8da7184e08140fd8201010e373c6ae8d8d15d216bc01a85b119523f3c154400795e2001c0328a130f6a2bbc42988571b4e3504080c5cd023e045c0128323026e417a032c99909ce04947f78142800f018c0a480071426375c36182cb2241001e3da800715dd00ae2bc8ca8800f00ac4cc813d00c62bc427380d70292075442a88510a4e14fc6eb87810d863eb430d82cb208636340808ae9055202d4032871b030a057c0b080068f6b2bc43da91338a4626642739116a247148c88bc53f1f26128a884c0b508611b26364855487b70f6c3b850dd8b0a0f02854c6e5028142460e2828ea0db0714189504385961e043ad84f10b823bec2038aed15d60f1c2068431016a03f27f8c77d1fe140762f082229f33010c7cc4fef93322bd4276907f1fdd3fc62d886989fdf1e142a24fc79f5a1e042a24fb387ca12ec34b4fab89da15127d0c40d085d3e063da8aee987701041e047d1818a18023e2c605085d1efe2c283bc8f7b044425047b5822226623d9c039007a12a202ac13900aa135a3d6c52f0a9104ce09980248f57149c89947a98a4e40723cfc16320851e6e0b191168f330db47c047978a6e424201bc57f006d1e3e0cd8fee876f15ec1db478b83ba30ea3a2c1e11f5506760ce8fc6837f066c0df41c38336070a10ac19d0429084e0ce821287670e9c1d943b5874e0ed224fc491093d1cde3a287368e4b1d1439245078f16141a362c78b0d89001e3d680068da71eb436947478f7e1d1a37dc7bf0df51dfe3df87988eaf1ea43ab47738f6a1dca3bec7b50f651c8e3da87228eeb1f143ba47558f8a1d52390c7c50e411c563e287148ccf1f4433347778fa21dda397c7d10e5d1ce639c879e8ef71ce43cb46df8efe1b7a36ac77f0da91de63de879a8ccf1eac33345558f1e1552283c77d0a0d1dde3bc85068eeb1dec28344c18eea13023b9c77309811b163bb84c0800f1b140034a878d020c0e0b18a868383066c0e0410b8cda042c18182e09f1b059409581909ec71a0c7ba4f4189f2448a6e4c1a720d91c0624b870098eb06747f845cd8a7217325ffc5391f412a060d38fb28ce314dc7c643bd87520ef21e1c3a90785126e24d8670836f06840db41d38346074a2a7c5350a9d153629a854c8a9714d42a545498a6a1522256c497095912a624b84a8877f0ea41df43c187520f0221fc537087d154629a855087ab0eac1ea4223834a088a220c537088110f629b843c888714dc22144458a6e1112171c1a705c50b860d382e085bf069c16f4753834e3d8a0cac5390329063e29c818e832314e40c8460186fe2a022f2c1a50bc914f68848af28293052429e43e98a6242a20a4c9990dda2bd40a483e9123e1e9457485b709da14d434086970f621edc3e287a90ea6437457684770c022bbc248852b17fd1e96298853509ea11f42a545478d0243421f4c4ed0a6214d47d1848315d218042db8aef092214ac34c87b10f8a2ffa0a4caf50a6214d44cc86ed15e616cc1f48547123e))) (q (q (ReplayFast.packedGroup 6 0x148c542510f89ca443a7c1c1251f05475602083c4a3a71a1c4db485180d2214289cc129024e261a887c4df09da27ba2d1c529094516862d185a109ad3b5e29184a29c7327cc2738be294fb08bc11d8e648f9f38e476b8f2a8ea71f3c29f42ef824e443a025c5232271009e1b9804b063a05ac086831703aa05f4290853114fa0b443a981090cca048401382eea37b1e1409391bc85df473c34082ef09ca45728dfc127028546de6dd91bf1b41235629586812271012e18b831d021a012c03288d506e6370a46ac19106de261c8cc8a6e832326dc8cc8b5080970c740b58375032204c4090800f002205f4286853114fa411c46a855b0ac6012c27091b68097043402551d19b620e546de51cf8d0246ea8e6c4df239714a489c44a1876212828e4d01120811b9e37386ae85df27bc5a6812705dd471e837853e80972f8c273804aa36f0c5c3a9856d0ac6156c0d3810d0095235618e83170ea615b42b1855b034e14c408689f313ee136c02548d38d2a0bc6801853e85df1a042769139169a23544698f630f5e1ec4393904d0e4240ac17e86ad05de0bc4350859b06b215f465485d1236d471615983a0a33314ac8cc900f2387049451751c18a5646628dfc2e51ac946be23b854ea34313fc1a0404b809614ac2968bd880970c7418b91af234201940254ed785ca3b5a8dac5310a9942a61b98725842e0d12025c31d02d60c5c02589f3136e1a1c25187650ed241343e386af0d4a0d6c1ac8345042e269a025c31d062e012c5a88725044a0afc8548109024200fc10b8258a1532d44093816b237e4702392cb1306b242a439286a6a153049c3b7d1b50f951c962f78bd880970c740b5831703aa12448a487650ede1da4393904d0e4a1b343e386a50d420d642f391c105a204241788121035215f40138ca90df21e448e18ad7024e42a434382fd0ee2012c2ce81bea3870afc13051c1868e0d0c1ad86af0cfe1a1c24d8ad7043f087c2b951af863a0c5c7ce91a9234f469c8d0cdc900ca468408691af09c214ac8a487690f8e41948cc8b26a34f043434091a72377137c2959138a34f1a0418e8317237626c459084ed0d2a1ebc3d8904d2056469a8dfc7d5237b41fc0a151bb8d02043418e871f1382049c541471fa046446c826871ea3731f1c83251b78d961bfa811c34f204546d67fb8142a36713d42a651b187c23732841d11b0d0e0dac84151a1938e0d3c8d047c38f8641928d7cb7f16a246b688d836b024e0b4c8d5c687210546a628e850d02f5469e832911b0a5a2d0a8d2c12723471a0c88d836b05a6420e84187d4a34326dc1698eca8e1b1c3438c519f98f2303c0728d04a33b022418d812f1f29466e1dc811f0e011f3e3e78780a333049c807442589ba10928cbd02b0d4946560508024a327034c222519188ee1854330518fa29610d28c6c50b0a913e167c286aaa31700f41e25189875a147a8c3c52723071a048aed0050a8145167b190031ee5440603580eea1ab1d2c564506385760dcc1ce4bfd8a4614fa57ac4c308792bce1d88f0895e31a048a2474b82c60db483145558aaa1d2c1d94aef84ea10f2576c067224e1ee47fb814695d71a0486a4ae99f6a0eca509c0b722ba10ca355c163220105260338bfc800f001c0a4811b23050f561ea84d6806b04a401a41498d56284c5778aeb0a522bc4298816502f2043457a80070d56284c7c681490ec91aae5758aef23060434294800715e213dc298854b0d562bb4238847715d22bcc26e85e91333266425146ab8a521aac57ac4a309be2bd28c2d15b123f1f0435046ab881a001c57884f70a62152c22387650eb61aac2f48af3090611f448f8ae91f5702dc29e46ab8ed21f1c57885310d560d3c7d5817ca3072bc429881808eb31d643ec51818efa1a5a362c6990d8a1ee287fd0ff03091cde19a87370f9945fe83785408cd719ac33a4af195e2001c8bec11b22f919f608d84f30cf945f62998180a2f73e5c86251798efa1a528bbc12f02b145d61e5843c9f671df43a88fb2a2e717a43505171a0de150a8b7c08502a145b626a8154a2d702dc0c4516987923e828b3c1970196033c0124efb8b6e4452578cefb15d22bc4577852309b62bac7c0c45d07623e0429f501780d616dc80b51658c2a1e5a8b1c08302a14586095905f0b9a40b28aac5c109020b2c201820f008245462c983c49f6304ac5ff4efb800e2bc477d8085123e2bbc29184db15d611947d8514f8ec21e1a87fc4bd08613bee577852309b62bac87f914f1f221ec457a800709f2136c8a8846508961a6448f8aed0b5a3bea87fc00709f243fc2239154a1ff148c26d8af5000e13e40a984cb099e134c87f84010d2a0ebc1544f6f86d2058c7b7515f8c0a10d421984bd22bb14140c2515ba09a1d6c8acc60522af1ab425d8434a2ab454457a50af86d242ba8a8c52309b6001c29f91230f0a04343be81530996133c26990ff0d29453e08684a28d671d843eb86b2a03f0ec4294901f094144e686684a2a2030db40c350a9824e0512337c66f0ea5266689c86a08d93049c34386c50fb21ab2003c6c913322bcc003891f21522bc43d28ae908c22baa854c0072202247a56cc615087926662238007123e11bc2368af122a22ba2364c9990d9213b457a4acb885e42d435646c98d922bd4575852d0d021a543d887b920563fdc35289992086) (ReplayFast.packedGroup 6 0x4a063238ff4899b133426781cf0186018258dc36d163549fe291879aa25b0494896527d87ae121293dc4e3171549e61b3836506c2288a93bd1b9015949d61b7836b146149be024926e838301240e045bb8bae08522cbc5970b7549ce026926ea4e30b1435c526f8b3606fa936c61b24a149ae02692698b3206fa933c5430a8a13f4257843097fb136c5fe5265a09a1ac23bdc1bf0b761dec384470d81361c34152526389ee15327dace191de6079474540af80660ecc7da80aea4c300b4654525f8b1a09542ff46ff8b2e15e437f925d806232a2386c70d0429496e1bd90aea4b302dc22c8fc70311495e1e484510861495627b8154a4a70ae41cd52518bb217da308c61107a210f2927c4e308a214fa04fc107013e0092926c4e30a8910be3eb87d90ec241bc21784af0a7d492e30287c50d0e1aca08ec4f300fa04740a95249998238041258e9487f300f42c283f9078117ee2ef858d04aa17ea923cde11b2618ac6ed524584aa06d2921c681240548ee08d84a8a45f1e9c3c34cb387ae170a620cc4103ca077c0f48c32988332cc0f381db188132ce9178c3495872b0c55b92411581024601c8090845f08bc6fe8cbd048e39c2117d23b046a08bc659523ba476389a91bcc9d048e359a65cd243246e32e41198ca4a46f08e491b524399c238841188e6e997732ec11a82471bf532ee65d822f195d4906272846311a53a7646f85b11171380e7018e9d1c52090c70e4e9d847608fc7814e039c063a741248e8ca22f136c88b523f855a096a91ec2ad04b148ee67382311ce148e6643822f190548de1258df8a46b009c192523385e21a5a918c2b3074548be0f08deca45b13942d9911d0a8147768ee8a2ea4572e0c1698b54836b16340da52298a5e13bc2a651d38d02474a913c43309fa14fa912c4c706f63dc2911c5250a7d488629284630a7d487e06f8d10a43b139c23580690a8a4204821502f8b5a40ba90dc03f008612a290cc533094d485e094868309ca0dbc8d0d1a120a341442a052158efa3d8a0cfc19b033e0bf2909c53321e948460b5817ca41f065428d84d3088948363e9920ba0561a823acc40d0c0a10a43ac86aca41319b47f05093a3de47e47b881650326047c09a9092a40f19d42c784a88a1f14342878344a40b085c12d52038d2a42fc3565201882600920c0c533023e06028ffc07323fb030c07c40bba3de02ea337c3450cde0cfa204cf971fd502ee05d91ef032a064c09a8408a3f702f40618024a3f314cc8f851f780fe01cc012417782ee143c0c051f5818e03fa37fc5bb0ef61bfa8ccc171032540be26384d3080935562bc8ca91fc606fa09ec111027934ee2b386789a731a040254113822634e417482e71ab1044e69d8d9b05d6355204ec35b0dcd009e18e8113004e443c8c39198804f009c8fb809d062e0c740898e3916a24664537836f05df1a1c4fd4131869e40ba04ec02723ea4664013831d062e019404e811102620bbc5934131869e352a04ec9b7138e02741a78131072a3caa098c9c7136e0b4c1b5813085f71a1c17d51dd85a628fa8ccc113004e0c7418b91dd13ee47dc5f1811123313b4624081029cf7089c73d41319ee23b4409882dea3bb044c013831d062e47744d991f71306141c4e1831d0226009c032816b21ea36ec28683592152268a8fbc16502ed4776089802723ba47d60b58176a3bb47745bd806523d947be0988f70a3bb04440328d428f2b16ec03786d50f29471621c848aa387112c8e0c40d0865141e40985071edd463e10b833ea19b049c8e14855826a21523e2c45f081a0f243e250af818a064a83dc37b018a0652763c4f508fe154269fcfa50981203e2d88dde8e6b17a4353468589ea11f42a8419181a6064a089c31d004e06440898685101e1cd24d8d0cd093d204e09490ae901f1a0c26f852b0f851cd68f9853121ea137c341872d12ee1cce35486948e5b04448e0472ba22a1aa68a387ae8d0b0c7401391f30d0a14c487a8191022626042768a390d131a0c8ee46858322009c298907b02f5174e1698369069e3b1a283d0090e59044e089831d004e14c48f9819121ea2dfc537836902c60b4c4f991390d0e0bec3969009030d044e18e80270226064217cd18f0319044e032853121ea47cc8f7809c821f059c0bd409d892244e4409880f138e261c169816306d214ac1a783350e661cd439787230e56402428387c120460bb417c82fb031a1aa4089810f0d0a1a2404e804d0afa174a0c8c31713622d4418e89b70222009c8f981909363009c8f9853121ea0c5c69f8b21145226c41ca806506da0d3c78249b1862e0c7401391f31a7e14c487a8b21238a0d6c51481630d0226c45148125068147ce29891f182ca05ea69fc0270a6243d48f84d399a7e0b9469c51f1804e019418e831723da26a48f7c1111a8547b61a78dbaa01f044480751eb8a4e1f0a807c1250a56403a8f4c0651bd521461e48850a3cf14ac810d0210945479634191baa3731bf436d51a789c214ac8a487692371009e013831d062e469a8f1c34f201547761b586e6996f47748f291e31cc2091c65b51e5844e08f411d8cb8a3c708bc1188cc0a3bb47747008ca3046a37da8eed1dd194209046fc51e1844e08fc11d8e6ea3bf08bc1198e94a3bb08ac1148ca49c37002470d51db807e47662c881baa3af002c00d8120950b)) (q (ReplayFast.packedGroup 6 0x4134815852d0d7243ac350835b0bde0e841568b1483a3427c0e88301218d0f3627285410f0a1df483f90f886031394285853313e22d3c7b187b920de488c7b4844b12ce41cc5ef41d1893a427c03292351b59055e8728301175613942928a4b26562ccc09781d1171e11747c0853f174e1e1491d853309e6046c33e83af0f663ecc0ab85b706362a9a0e8c52509f2439c5d3923b25b2163c34084e5115a22ac2a0879b0f021e145b0904d0efa05ac3568691207e180c2d6868d079a0742997c77d21a54cae341830117561394292915ca1cb0c044e98301175643949874301a6560c02996c46522454cae35c917d23d14ca62c591d4a64f2d3c7c08b3c882f40ac7c8852d09be127c20b92e6a64b4b747cb43018a5a0c044c28a71230713b48c1439d8b2219d2180c52d1f2627d4276913f16a61ae434086e7248644ac3e1835b0c060d645c08b15055a085c1ce833f06020a2a991c7c106da4c8682690ea9f2714b427291828eef14b4272854109223e4c3c1902b0f0214b40b18777082f105c350531fa0564c76296931b8bde1a8298ccfc109594c5e22392eea62b1a048e6495788ba255a989c4f325b1494e1bb9252a623111c8e3530f8a4a40e2986c31705924282985d1072613420481c430d861a1a4a878c34921e14c1e0928302a60b0d541c5873d260740ac82a513da59212fc89e514b881a02dc0c2914b086144368868696a5f30d2c39a8a8907214bde34092f9209a4bda980c353052e0e4297fc367206d4bf60938143228e1b8a7ffc16306be3ffa89ec52922794bee08b811f00494be627687af0d294bde1b390ea9ffb0d847fe92c2a5eb13b434b512d89da44b2979c6810a5a17a4978c6911d9f0c343504ec9881a0f2496a4857834a215a739c4770c2a152c26184429cc738248a48e628e4b05ac3924e6f82d205f2734ce691ce63b3c1988f029cd33b24737832d1cd13b26199832f1d914ace1d5849909ad12161e98484a2db030c0e792b2882713148b640a782d2104c05352db8d024b6a959c3cf00c1101604292b308094bbe203840125db16141e252eb89be1a5219ac7d30e620cd2974c54d0a9611f435d52e7892214a43ba51cb89d214b41d8874f8e9e0f92890c4df23961a5408687b102a63e4426991208d271a4c2588698a5cb18548ba52e38d0214b41aa9014855314a426f82a89faf2ce42838b68855316c41d882a90d31204e3418fd710254b86097808306360562817c4df093e1a641d7902ea5bf137c3da4671819a19c296ec12d00f2054a96dc4e925954b6608d8fb6a5a70d841a592d29a77156469d52d78d020d9c80a52b18a5a139429f878320564ac24bfc45d12f6111c231844b130a25fc06486151f114b56340860515954b4e340852920294b4627a84710a954b3e2f485ef143d4b361aa912aa59714b41d889b0a59313b408891ca9f4f12941d786991f4e0f92250c529094147fe15a91fe9a73139469c47358a5a1cd28a6c4e122994b1e2769104a26713b489950cb89c6432a93ac4ed224d3fe62768ff89f9f04a47e7501f89ba407a92fc36524e9445e2919116a3bf177c92f5149844e477a71cd10f1c713e4e26d8f92a08713b488a466789da410a24ac4950ccd266629889988787163c1e1419989c2452201bc199006d0ede01983b6a58b04ac7bd44a589de1292961c36121d54b0618c812f24a9480630286b08deb1bd40c44787888611041e992008c6f427423487870f4e18da7ecc4971fb144ae340912aa0bf04ac0ac905f00e14a861d4856d0aba14cc95052bf881a495a95ec2c304b94aee1a58734a57336941c38d84a15f059485752b782ca496a95ac0ff01f2021c24252a987520eac2b2855d09e24aa2942c2c304c121061d4923b0ada157433d884105864a12420c3a9247615b42ae867b10820b24942d2851f6b0dcc1cd4841875248ec959855d0ad217fc2b6867b10820b344308ef8908315742b485ff1f6a1bb442085ef1df13ed62ae801103763ed2959c5650aba172462285c4a50b4acc15c80110aba06ec7e99285063a020c1d281030c9a15a42ae85f6a56715b401182e3236d4a16008855d058609741308fd3063a020c942839aa56314b43504861a56217a42f78860a56323242f588588eb311343ac523b8a6648ea957c4ef0a5e129a956c3ad075611e4064843ea5570ea41d585650aba13d423f92a987fe100404385c4a54f0ec42f78ceea54b32ec65c52a3875215b42ae84f3254319d4253529f8d3e147a94ec4dd09d223627a4d03d24993d1e7a38eab0c423d2294dc6810ea549060fb81b69d3b14949204e079d3a236a622c48125251e2e6208e070f1637cc0f18c44880b0ea41d584f908094a661b6900ca52f06a465c824919750cee19d851ea52b0ddc1d04e7b9cf6383a7bbc4f907520eac2e08f76a2d70db48b548b5a52a112c22e88b4a52b230422888b2a47713cc91d529387520eac04284f908012bce2248af29c0f31046298e0703b23902948c89f076222924ccc4790a9d1ed629589988953119c3da44a58a5e12a21e1c4a507854a3e2989262a2471394891528d932e2b2489f8ae69f8f3f1c0c5525989ca4962945c36f06da2b22309c58b0789183e309860f0ae54a260d381a5068d1d160cd8744a50f14943a5528584fa03e2941c163030d144e1b383611469144628985110e49) (ReplayFast.packedGroup 6 0x1ed2872cb690b663bca77cd1cd266a2df20f9c4f7251e4b0408a812f06320564214839703e641b25b4d33515352b0699a8b6885e74dd403282f31bd529962228643087d0bce77c816b26ea0b84532839506320c743408177021a19bc8dd8ac105e6085c5874ef9a6ea0b845328065063248f498c441782c6105a532c6b926ea0194532837307360b143278177021a3be434085ef239a2c3a532d37500ca29941ad8eed9dda2f0c5bd4eed869e3b82532d37500ca0e6c16290e50a5a0b847768a65021a4cd45bd84df20412996097852d14c9104e0978413022a0714836c31306161a2c1714413825e104c8364eeda47a3bb2768c0851da14dd68be82e0a6e7046c91d831d02a2022401e867ca25b16cc8965151808645429b8c3bf26df01040bb536d80d230c29b5c68106da447a9b3c5b300ce44b29a7c3fb0b9506ee01f81baa69715642ad869ea1a30424171414589da43440a245af89de41f42d784a4a6870fdc3d983c0a6733be4745862b1de53ed615c8fb4a6330e546e1414589da04940a243cf879e3f6271bc23b1c6d4a962ef8222a51b06840d28258a5030b9470c523d86da0dbc59150dd86da0dbc5904ff980ce16cc7fc4aaf8b662aba34ec6b9074917762ee858b0a3e1a742fb499187ea43723b7c1cf06290b860bb876f0bd214b4170923d021a4b7c35087c70d021df4996869309da16cc4c8523d804e41ae0328dac9fcf137c2514ed585660e923e7c0270f9d378e2c0932b25010b860bb876f0bd20b849148ed507320e548358fe71bc6047c2999211266209847e5933126b617a40be816904464a9473486ed132e16cc27692f29fcf1dbc76a906b0bd2378c76a83170ede41ac91483950a66045c2f48fe7247a463c2f4852d0d024d2c1b6836f265a13b44d4523da422476c9ad817d02d2088c9528e69251941ae91483950732186c2fe9355255e162c92885f70bbe096438281ed05153b5676a811f20d61dbc30d85fd26aa3f54957858b0bee177c91e45dd8b1617742fb506b89de4a840d68117023e14cc3b785e90c364d9c9578de30bfa162c15f8e6f0bee0f042b583f507ee4d3c0124ed5a0d61dba3e7c2b3073516468ff802485c305dc08b811f0a661dbc2f4861b0a5a4dac9a182e12422186c2c8861b1ebe4d1c1718fd50f9d16469aa93311f963c9c76a82e51c6d0b8608b810d062e4c6499c816b05c20d6c9a542e18cde16447af85fd268e095417087ce8b234d547f38f271daa0d0c172866b0b2238da99ccb232672270a98cc3170a0e4c644d9536b9b5a05dc9b3c76f0c3617a49b353698bbe17da9b3d3551b554d962c18ef50b894d662c085c3265715842fb476f83061dbc9ac8531021a4caa9b1c03f0241487e618921f1b2d4d8635b82c507494d669ac81830ede1adc6f5532ba4224caa9acd35900c94d7e1568428962314b49af85ef15ca058c588535fa5be2df41b6934aa54b17bc952535d838e082a9adc5590ace19d29acc1830ede48a435b810d2656060c3b793578a6248429a6c0b708614cae296932b26994d569a38fe0a6570494995535380a2022a9a8c5e91bc52cf6340932c96230db459e8b10a5971a04965534f838e083277bce891de2189477b534d962a27129a5d20d21d54d26336839ca68f156c2b385f6a68b0ab41cd53438d72060c3b793418d6e4cfe91491e8a67b137c2748bc0a2570dbc5e1c4df0dcd29960aa84d9225525fe0d58e188edf05dc7c9876f021a4cf453284e50a4a25dc4bf88e308ca2f0a4bfc4e50a4a41943e5906f12fe488a532c68123761a0427292430d2a180c3dc906f2446111c22e844b266e294c53292110a1645d299ec10d0a4a0f323b7c76f021a1a048dd933714d51dbe4c1810d147614b427687c320ca12fc3b7533b8896488a8aac08722a906ee2c681baa67304a4541c68315053e4e7c989eea65b3b3c34a4723888e040a179c359263a06ac3e3872305e527be0bb932d0d02043499a89c3239a27bc99bc53324214cd62968b14a65b4cb40bb533382d6484428690a8a66316447e9531989da4c62996c125021a4cae3408a82a64f13b4373c6810dcd43961a790e4a63341943e58ff7220d3ee67dc9318a5cb162433947338d061cca732ce711cca08ec6fe46f18de241fc96343d387a6111294dc5330a3d481e10b828c974313b42968ba0a38f0b341cd47bd88f618543de50e586b22b8a839c21705153ede29992071f6d0276340809c9f7b1a048974fb381420a3a7b4c0d100493d06871853e97bf07141454bc3a07a14fa5c7cb8f20c92e8634087c2971f1f2c22591c697034c843e04b3d882e1f4c8754b15a64641922f9c5f30ae524ce2628fbc91570db4875442986ee0e6a178c5ef015610a20e8c47325c9055e0ab81d1126622ac5d588ad05e2043408d9161174e4cb44a642f18a4a3e34178845d08ca2e3c7a0894c926724cc34192c51f1a0d6c58a8b81234612cc3734b1592663e341ad868309ca1b9a499d09f1f1a0d6c5a9887b10fa149427286810ea611742328b3d12661e6e8b08f4083a3055c0e88f9317550c062258ba085e313941ad929a83a307441808b150f3605947f584e50a4a0bc258ac79b213e2d3c553c533218d0bc64f88bc31ec61174178479b89ca14947c0909f0f3645144ef479b893a1394292932683a30744180c9f5213e2d4c7b187af0f62)))) (q (q (ReplayFast.packedGroup 6 0xb0c0bb810d022a448c223844b02062d9c05f80fe80fb2b6c98e87cb0eda433c086815122c601f454b81b312fd2c7618c8b1d0d064e348e64ac1858e149c09e8ac1263641b458a8b70a6370c648be8fd79686141c5b84ac1858e149c272813d1fae41b4560853f0f021e0c826902b20ca4c745709319858643b6876839a958311745604fd78a4e139418c917d1fae117495fc53f11a61e0c341902b20ca2c828c1c68111a534e61668ed0973b020c9cc42c7827a3be40bb810d0236046469c82c6817f02fc03842c78a4e13945ca82c7171613e40429319173a112c29f87830f0a40ac3be931d21a6001c597919d26362a9480b8ba6858f149c272845d0a7e1e043c187850eb64134815877d263a001c9bf8aa501060b1c5758ba6858f0b1c08180f908f602d495f8b9c87b31ebc1ec8770861b16dc18647ab8d06234a09ec7ab25b2279c3d592d909da4e9c5ea852b0279273696c8b968f574e548c187ab13994e9e99b9394a417482c3c147aba6661eaa9d2d0eb2022433a3d5cf93133a1a041ac87aa939b460c9ca8ef913994e8e3e593a1a0de4e024e6c1771396043429384e5266e273c7c090cf224627243b28447089641344e692110a1645d43019140a7330b2c0815395a72a4e649cfcf9313cd4e669ca8f9327314e7628d817ca73747ec07c53998a4e2c544de5395a3063e4c9ca53978a0e21e29cac4ed16e60db437351838a4e460a9c9c4ed21c14e161ac9384a7230d44353510b8a56442a9c7c35b07354e360868176a10b149c84251e5968a47945ea532d88364cb2985c527261545ce29691729df713a477d538b8aba00929c4cb4302622dc28b5c16322d50a5e1ab829707194e1e08691baa70b17ac3515383937e11244dd5169889245a283bc78120ee0d029c0c4e526094dfe2db86929fcf1a4c29584e90f621edc7c88fa51fce4444086806302a51b164d883d90d894df628389bca6f7172c7795379a6f22ed42db8abaa6f316cc2d88aaa8deb0a8c05b86f4a6ef11fc0d65375840a373a982c5270a814ace29388d389ca234a0afc11102bd3cc698284ff20013be61aa92b28d3316c434c47878d7a37aa2d1c68325d507ce3c3917d1df2168c0f98f3126ae4b6296bc4f725ad41b691d867d023600f40a84aaf8b622aba58dc6bb251d27be27486e68d2b0dbc58d45a38d021e1c4f792d909ee14c42a5928f03e61aec29484df093a14c423e86950f621f0c2d1906ca6570ec499549ef89be27ba99ac4df2599168e0b584df1f2241242d1532b89be14a424f532586fa071415b828ea5bb05ac862519b8b160ef28bdc4f90236466c96e923b075245ea98dc2c71da14c661e5847525dd4bce1be8724a0d314b483452d99df24bca951d23b0a6613cc08d92d92546163c33a856f23364c9486252f383e61af43c3933516be05ac86291e893df0d9c373440b88161dd23c3c1f30f0e27ba978c6c70db546160e2820aa2f313d42388548a02f16cc3494427889e109a25ac0b7081a14b40b1835f031212d437784b90ee91a663be84e90d313eae29692cc9b830d7c6e047879df224dc296869111d61e1c4e984670bd23eac4e680b723093eae29887871f5613d423886bb0a913eae49b878713a627245efc5b109d24bca3c3c7a50f0d2cf622784308f0f24dc3489335137223ac29689c909d211843408b3d042e0ac43c389cf0762127c3b2876b1f2241347d287b121d64104356901706b626ac3018bdf13191e1e49b869111d64cd44dc8681139213a40b58801100641743c389cd1f1245e43af4787822e047c23b86150f0e034406692fa967b24dc59e89c89f1311842068faa967b001c2748b3c8f331a043cc4691926e14b47f789c90d22274c2f485b11fde2724274868125e11a4649b8fef139213a429684831f121a044e783b1093e1d947c88769209a1ec43e386ad0d221a8498d86030b5a16dc2f380070cba0aac4c6507d89de41f298ac29906a60e4297fc06506aa36ea2a3c4ed0a8d4ba60b5905c926f24dc0b585310d02412486b52df89ea4b5e29892e8a5971a042768695263e1ec259ec52d0bde2cf2959c68125fd480e36c86d09ce70324739514b8a5a13b49664937a5ee24da25ac40d016e113c8a58185096a44f63ba86eea0db2d749658b58926f41b409284ed227a3cc47c4923f0bce17a499a89370d02480c34a86030f723fdc0a392c700d22a545ac8b61253f0ac423e85c10cb948fe29684ed1679442e0889020a1bb089c713506d800e17bc296906d09de001c1ac86a70f963fdc09284ed02860434252907d26b6163c2ff8db8a0db3cc408892de9f1348a40d684830d753cc699a8b5c8b531d1402485a89df314b41aa92d69deb0df41474e19838a0ad41444de388ea3e22318c693221618c25b4c55f0ade19d239bc5571de90fee77082eb1c310bce39b906485c315742b6867483e70b84179853124224a3c836917d00ca0e5418e81f30d6e05dc0868ef9262a0fec6f18b6921ba16cc79850e58aae4caa77cc6811df1215e42b8f970abe06842b585f7247d41b68be906a9e6b15942b6868f25652c462b68569075a4a7a214c55d0aca170a1fdd0dd0bd23cd20f9c53124224b0408c8115021a0c6453f8065025e13dc0ac85310a964a3c35b81f308520e5c07b906d00a6023c1fd82ad21ca2c42214c3190851439687284df0bd2) (q (ReplayFast.packedGroup 6 0x1ace1218ca48b4f382465782411c4114166c281e51b510f562d383d4897714942328542886f12ec356443389a6063a0c6c5810b91062e35787d50fb21dcc80485030319030622c90290f0210cc06041898316062425e84bf0a0a1acc21b45678ace0b8a9d4c16b1fd93df61ae8f7ca04318146f05015a04212c480a50f386aa43ca9d3c4e523d542fe85f904aa743058c1af8188a6ff0d9c8268fad26fd40a63ad8fad142510d637990290ec212bc21a40c18a86151427e80c0a733149c2a15235a46a0c8a76bc4db1dad4cf6272933c89431374250539589d24602576c4ed15d905861eb8160a1f313b487c440983021022025c4df0095411e1869046a57714b495d501b86d2406a905c52724154a660b1904d1f5a4a629c8d0390f063e440cc538f86ce181493240c189660302219c4ff0a85030605b80c108654cb68a3932ca5df1164977537f9f16062a83cc3670e7641e48268f8aa6f70d5481a46378b6a18da9b1c25d1faa0962652c24519494cb63c08542a643008c0088120a63704249b15319a10205020c3c6e320fe3eb43c28186a62f41bc8048187a07213fc0c351a189ce04941b7868723414c26273930aa2e345c43ec52ef8eb63eb405b8efd8316062425e8efca5b304940c552bf89ce4c12958c4e51dad41de09284e50d024c8483b52a389ca441a944c4c70629489e2939054a31312648c45207824a3ffa902c5270d4d47962378544a39b3e5c28f517f88b22e228b7c55d0ada19e28b6c527260a45967c786a6a2bb17ac9c851218d02447e272852722b944562e083fe9fe302dc8af4b3989ca2ce47f887849ed303347b450ff89a20182509c0b7142612f421a50fd8a8a1e0c81590df8a4e419284dc5370c2215cc7ce909aa19f02dc87f502f830a284c27f875b0f023d9a814c6f31f5a1d843c09226950b0444542500397fa400c9bf4e5da29e493a717cc6d1c5e076472e490d856a24327f3c2b527353f5e28d81789f4f0abc9024f838b6e1a5a0adc15b03193e0629f8f55a006405a180c46306013bee2d991149deb02d48484ef38a4604441e64eef838a081a74ec16b251134e62258dd697f7071477a43c380820f0a0e5c1cb00c12d9e3608dbc967311a42a24b1d9f06441c27f93088e731ce43844ab983e62ae258ac60315830df49034aafa2fe1d02546c681223d06ce01f81b2939b30c46b381d91add25fe07c8103016a111c218481389be204a31ad22f0c69221e0f989d68f570774937472b80ea04e48b6430d834e069419f42c7807e4cc204ec0c922c901f603e8ef9013a0c3416389cb172a137c7f78b870d522e642d887ab0e562caa3d5cb990b6213dc097810109ee111c23c8fe717251aa627b848302011a461e4844907cd0c3604e807d1df206b4223847f090611e41638b9913962e1c5c985b109d20f2408d8fa6858f027429d81f2827b162c2c484a681831d8c37b818480fb3be403e830d013a04f423c847f088e3be403e82c70d2213b40928937170e2e4c2d883c91f4e04340608142861b403c186469183e62e62186c1f317290b1e04e8483027b3be404e81ad024a04f48148b94827b04ec348407d8a7601f205fc1e71acd027605f807d25b204f4462809d22f60b1c8b790df021a04bc8f242c7918a45ec18c938d23c9027605f807d25b204f45d982c720da019404e8bdb0b621a74164937a813b2ecc274809c858f02fc03e92d9027a0c6418e8b4515721aa477d40bf9df2273403ec13d017e01f4042868112fd01f609e80bf010a13e403e816b218a0b1c2938ef9110e05dc08c830d21be134c09792ef1686111c3d548878a4e460c2318886817f04f403e816b218a0194163852709ca02fc1ec8aaf162a2b0459b8b1d0a7e448c3c2810d0efa458c9bf8a8c963b139459b8469168e027604e91c6962b0dc498691c70b964de47794aaf86320c745578ac18d064e348dd4aaf966e2a349bf93a10f710f661ec8a97a71a448a1ecc52709ca1a0499689b0817f04f403e816b218a0b1c9b880650a4e139405f8bb1061a2a5c5a186830252434c4698bfb07b23bba54bcbb10a4e0dc498690a1238e0a441618bd726f218dc2f58b00861b139418c8733168502fe09e807d02d6431403282c70a4e139477c830d152e02fc29f87810f061e14826902b0efa4c74869931915a52a5e1b8930d2142471c16181570b9617f42f48aaf1ea90c3629384e506320c7405f853f11a61e14341877d16724dfc54740bf89ca11743998b3880fb0b1c09e8ef900fa13e404292a3017e0c3454b916f21be043408c84d3262e448a54bc4f90a4e139418c897f0d062c7c1a7906520421f2c3e3810d0eda1df4817815292ff13e429384e5237626c4469810d075e111c87e430d817e149c18692b10bd2221e69c8156861b021427c84470d02448205fc30d063202fc7eb430d810a13e429384e522de437c08c84d3025e4bbc22392be817f149c58a8319010a2c843418e9d11a6055c22382cd020501f61638527027a2b0424e806500fa02fc1868527162a149c27288870a7e448c3c2810d0efa458c9bf8a98910f11a45ba82cd0eef1394362d38f0dcd0c3658a8b64817f149c18c831d017e0c3458f86c50f550c362839065061a2a32362c4910a4e139458f8a990d0604a42db86c4817f2d942838b3680fb149c2728f810eee22244438b1d00fa) (ReplayFast.packedGroup 6 0x145c0be512780720482882c4e7024e4412849c37b21251ca61698163069e1ca225ec47322e90c1e18383090979449627984a6a0c319643614c878bce321a3bdc2251f3101360ed8599009a1dea643d061191e321c11b8c969aeb00ec9204d51883a039c4a84231846235441238d74846308d41188d58a17f35ec11a8db6a0c341846be82351b71418612682391ae908b61169061048a08e46b850619afa08ac6c8422d9912325c1168c86897b073c1ea4495897a027a16ac68305aa125225cc6bb236912de1b39264868312e425b83408de71bdc3ed86f30ec202dc8ac502789ea11c48c691749f171f4c3778f8b204d3bf63ae86ef1df94096062913692ff0f24206897e9feb0b2404180f885e310341784b579fea2ff25a9c45116a6495c3b087d721d52d4e272868109fa1d4a5a7c533023647c25a3c539212a3cd2599c12b01a62ffa592c0c501761ecc07c4a2d8a5e4b424dac291073521f60468c2681df0a74077487b818a2ffa138c12b17fe09c47c64179a04a05e43618b330edb0d546de41798a6205e49088b2482f34094599834b02f22d4c8058b5682f34184516902516660d2c43d887d02f226d45a387cb0f9a1db43a1819907162d3c1ad9092968f40945999069168d05e6298816510f621f40958bff0196033c8168178a0c34094599834b06be4182842c1632109409681290bf1459409643e887b06f6424c5a79125136a43248128b52a24b42fc6a38a2ca17f2d1c85f853b070a055c5ab50bf83e62d5a33ed17b0cf93ffe28792109f5f069c0d1830a8f1f166c2eb93428aa71e443858faf0aa61e3a7f9c5b70d0248ca604c02f18113e562c085f6811302247ca4fbfa24a15027d0c5e50bbe3fcc1114effa33a434c5074ecf86960d5c5734e6182523ffa700c5290bd237e676792ea9a9316d46ee418f8256063a541c6210d4524ee49d892892d32e6452581f3175d259e48081f31289259664480d91835256e948889a92a707cc9bc49498d024baa49dcef911f524be27b92e0924f249c8f091491cc1249e7008e21045a37e21fdc3fb1a91245e0fc8fbe8c1b18348ba41c1805a07047f18ca8920b181422d84a90f4210de3ad904d086e3e82478c92711e214c44b248f192d2139448b893b12a62524032895b11e24b1448286e71dfe0dbc18c892e92b7149c85f4927a42224ea48bc917124e259248bc96909ca245c4978953129224ec4ad92c50e6624124add38d12d2245c49788f1024e2a0a493d3571275245e4b4893b224e29ec482891721ea14c47c9895a922f24ec4a98949124e29ec4828027122e449c478810d12cd249e49d8953124e2522893c93b12a6252418c892780ca4e2c49383591dc1420e18c90a092cf25a4276895312924c2c88389650d9a1adc3dd912712cd1a1635b86849f470dec1cd493b9f46241449d896923c625a40f9895a9f473e8c4a9909f12910cd61b583349f473e8c841890512a6351c4a45083925e24ec28389689f4724bc478812712760b4c841433585a60cd488d4e2589ca3e8a4a9c3551c4a24144a9903112c938964a989650a4e389447890bf89ce15043c2877d21c225a2712cf8d07024e9c49d495392a638944824953a76642fc4a953b3a76614c48d993b5870a1aea85fc969214624bc9d989670d0642fc85353b392d2428c49787a512a613a49d8c3650dcd214e1e4840d10a54e9e8788968955f149c2738aaf1ef94ae634193a6a0f313dc0804ff5998e1e02712cef912d135de27290ab2585359639d9079209a1abe25886ae9a970dfc7c646e587061b926a3c37b1f1901e609680791f2919de1b38389a4ca0e222d7c7b30ced155629787b30b5d0e9e1d385549a8b4ae46d1466d86e6088a1d9c41b07be0eca085c5cb0b06042c33685c50b4213c433c4cbb898e0c1c02e42e985d23592198c05f1b620cb41998d7480bf0cb41988d7680bb017c0e9805d09ad32863258ff48e272e3422a8b9e8dbf328436f871305ca351a650cd451c4a0b9c70847139a961b7e17582e91d950ff606e8c88829f32e465d824d046e328205cc14f07fa024a04dc09b18ea02e436f87108e131c243899343837e001410a409f89d642ca040c10301fe05f40bb808100ea027a8d7c6b7235d06461bd8190a0bf120c35b85508e8f3e443a3416d8256056482f80f302da063a372c13701a60652088c1110dca06620a8d3132476163c08d853309e605449a181aca75f0e0c7c642ff85fe0b7a9d6cc6907c23c3a940c41108893d76312862b1eb9002e0059280a7572aec55e90c3156d4e2e1b99344a50302849b1525d8342068c18e8206a493224c43c88df0a0e20ca919c4e5246547ae34192b2a39b28248f589fe8a0b14146ab41bd84263f140de401d803e00740098408a23b13942d8911d213946263e5906f17f9455e0d0938b1fa51d1e82484a08e0715dc3a283b30e8e1c0a359c6b304fa0962359c03f1faa09f412e45a78d66169a25ec4b3097a0faa804c06b08c2309a7d9cfb30445178e2f18222899f3b149408ee0899705440ac81190996133c09691cc9c2f14e40b291889b5304640bb4ce189ca1512663c75b209a455a53fc31914fd32be01d81b8994b079492e4ca39bfe385c0ef8dee832705940c946b38d66328c11d823d19c1328e3598cc7048e4922359c249049608fc66045a78b4e1acc651824d2491))) (q (q (ReplayFast.packedGroup 6 0x236c2288527249a4c0c3c1443183a610c446f88bf08ae49343c1902b2576232a218c34b08520b847ad900b1c0d0b2e29a832b093214c4165834182ca2c42165c53b011e0b2c41a88e103e62322165c79903a60b2c45f88a30fae1d843e288ca8597074c165882508a63b2441342cb8ad2023c2b2861908520b2c0e985b10c0a376a165c53b0595023e3cc81d3011e0d04218448780d231da218c53103a60cac2b4856d1cfe1a7c70b843111961fbc25a8838886314c42b6832b0ad21a7c70b8ef9090e209a1a0c4830a6a0cac24c8431081a14c458881ad02ba059426088d9068220e2260c07d090f4b4c4154431865614d424c85311622232c03e8165104d0b2e0f988b2811f1e6404788b914f222fa0cac1370329023e0e982cb011d0f9e05a8b52859711442938f48811f231c46f81d307921e641d4844905961fac243808f08620f9c1f084c101be0adc75044c18fd6074c20688df09822cf21f3c1d311be121c22487eb0022006443e8449081a0f241f3934d0e9a20ca1f3c4e907521d7c3a883e7076248ec46b474d825611244294431889213a41e4843107d61d3482692c288631fac1d48069101648ec46b85290e9d023e3f588df002215942ae80190b92211c04785b700d631b2165c5650aba0b2c2e4884711be10c4260c7610fae4b0a218c8df0b6e112420683c9086202d40f9883317fe377c6e7865909810b2e16588df03e620cc43d84c191be13a42638123026e21e434184c119c34a8446b486d811610023ccc86d1162074c3cc88a90d0213943f288cf88b240146704799919e21b43f288b103a6208c05b879890db22c443688a9119e3b82436c8b103a642fc77090b910d942fe225889ea173149444f486d91621a04272875306d6409443650a789e24a82852c4e521f940ce0958f349dc301f44114ec5894a476c9574e7f89de4a82723c6a5205644a26cec3a9075613d423e911480bf36c402f8d9c87470ae41d14e11a0661f4a5a3d17122350d062948340919f0cac466c5690ada1a7c2988e1691470d8490046919f4a1a421a0c3611f160d043ba4829a362377a404c7ed25761fa20e9c1d3114620a440488cf119a234627083552215233e1d488cf05c24aba467c1d3114620a440488cf1183139c982885b8f0640ac913482983a6228c468885b1df220a242dc85b119e223627b887382562d1a42dc8d103a6228c77c882910873e341ad8e2483a7074c46888cd1086233c1ec88c083a7210c46788d109ca074c1d4923b2542484c40484c7021a4c2c7bd88289087074c46883a90ada157429890f5021a19d434092af237623320e9c88d03a623342b6855d0cea23441d492af23c6233a0e9c0230ada0b8c44680110aca157400c849d22de3b8443982d31d8a009c42181d31fa6391c70881d7035639fc156885a9dc322341a790a5093a45bc77050a5911a0d3c46884df0632442c4044caf83fe32ba0a7d297029d42362239293116917ce2fa85f2a0f707ec99850458a4e46248324ff7a17e32527f1c4dd214934fe06d8c0092ff0f2469f86908b4b1abc98243e98d6e0fa2260c3c909220ec43b884c10e9a1d844bf416f8c0a37a202ec37b05ea14e4062876724b641ec15c8fe30a2e05bc26384d500ba15842d2822305193f8e062876724b60ae4144828f02de40727e8c605086d2d5e22b860516ad1ee6874809e80ab01543d9808a892b01a42d8846d214e1edc3dc8fa51fee12527bccb1903e62c121edc1270d06410c1ed8666861f049c7bc42d98d160b641874eff8576420a025c683009535b618c9176959b12dc822493b89ee1adc8da4677818e2ffa257c45b159907060e08fd126ae41e4223853125a23fbc29d893b1ada431c25786770de645ac56e81f315cd19de33b8afe895f3fbc6b6893b20f2111c29892d1142e2864510840d0c0a241496a8437054212bc3d78eff0dd935b629d89a5934a432447d4af7934a23ea566c3670311269649181f3125124ee29d87a516322c140f990c9143d19de29d8b0d219207cc50c41898c0a1bcc05b8188838314c484680070382266c57e84ed0a762bdc0f98a1502ca19dc5668a7b21e22b6a33bc12721710e2606986e88383269484681c0840309d4139819283833fbc30d85fd0382248c2f480071276425433b41c19fde14c49688389000e0a8c30d85fd0bd2364416781d50cee0bd40e28d6d1b56080c0fa82011bb2358461585990af2070233bc3231b550e2657f8007054618141aa8677142e0e241ad83651ee204dc56747459fc61d124d2d08d0f4a2694582915f212a287c49b8b18a2bf001c4d28179163248543ea904aa11b3f44864908d142e14c43d2852d25a2288450f92cf143248347a1508d89ea42342988fef0f4a4b442a58b0712462c1457f844722bd42368ba908ca2bf02dc7a186f30fae1d848af517589ea14ec2988fef0f4a07cc968854b12522c645868447016e1bcc4828fcf0d560a441508ad715ce1bb48acc3172141423629d899d03e6269a7e8cfd1219228527e8cafd0a7607cc57b497f8d22018c4bf45038a061dca742c4eb21191e2605b8455079204943c4809e9c97486c8ec43d59fa20f523a7c4dd076211241e4874e8e5304a439444a38a56128a1d1c377074538567428e4b03ae385285dcd992176368a8a4ce4d03ca38f2251c4dd09453b5e7c88ed6a26f) (ReplayFast.packedGroup 6 0x1a243f3845125651a26272845910b61512281c0950d02074c2608381215e23c422c92b28983439c04a44998f0a1df44a4435f8932074c04a88330a4e13941af8f40895f14ac99a4499811e207c04a8e7f0a6220ac87a848789be043446a418988b6062221ac45b0de510be1588ac086f3103421784370d5a1e04258853e85970ac48a384b7162a1f7a14ad057273105be30286870d5905262da9110812b02540478899119605240b788df211a14948338839052a22fc34f932d11010a560b781d302920254465808f1132237c271829511c218141654295857a138c1e483d7081a4cec3c087850f1a3eb43ad874324ae45a405a8603052a220409486870a06440a14ac0110aca15749928ac11096172443281b70a0a0c64458836705260e3a0b7c14911960254047889903a60ea42b2855d02de419c45f883908920a54440892f109617241bc8483035a422c46c437983a615a42b288e10c3218142da8dda852b05bc45f836f24961aa4470416f988a4aaa0a4c8cb03a6023c44c935711be20542738149117e4cec3c18f91102a0ea40b78701033223620b7c3a9002215b4011855d0cea12d4090414982924cdc46c4149a6ae237c86588ca812b023c44c9357011e22640b78839012a02d4374409582de20e404a81d3011e226440a88df0fde116414a83810a4e3d9c3c0878d209a1d0c370915b11c210d445882bb070205c41bc8fa31ee2220426381492542009c4254435a096220421a884b01df019c0774435838a0adc839930110c90a5630185271ece1e043ad91c1119505be04a81d3011e226400f8019030603543f7881511be0a5430180b702de0bbe35e8d10852b049405b8459086a40ba0b7c7ef01821fbc40a80b70c0a23841b982bb051a085c432816f17f64684440416f902a1fbc00880191096022c0338295182502563f7808f1132074c1d48095107205bc46f8459247623645fe878120524bbc177836f11010bbe302836711c23bfc458416f83a61fbc04a8839016e006400f80d50ada157473f86731a1d02560478899012a3fec46f4095811e226496288b1025614e404a88811e6a0d9426c82ee812b023c6a58898811f025404781d302de237c29384871072427c44092b70fde11645a34487812a05bc46f829d8a4e1d2a0b7c08f053a24ec04a88e103a615a42b2855d119617dc2f48619204102560b780951cfe0044011812102ed02568f1843101290f661ec85b10b6e21221ecc8bb0b6620fa14ec08f1cfe0cac008856d00461574171916f264236846a182e91b5a009c7e9416f812a023c1d485650aba48ec0b7829d10820c742e2840522de0f6429d89531bb90f661d4923b011e0a74420831d080a0c640b7809503060cac0e9924907b24ae443a43d9902605e441d886f08ae400a14ec0950306023c0e9801f0032035414e8319075248ec2b6855d0ce636b214ec131053a1f7a1aec0b71a1d0a7605b83a9247645bc687416f811e24ec1d4923b012a058c0e9836d053a05bc92c836d12760ea491d816311ae231c05b840d089e4b9c77e429d811e24ec1d4923b012a3114420933d06324e5c84688ab209e214a0b7c7eb24fe23c204ac08f03a605bc04a829d127620cc1ae835f8896209a1aec3a9247620ac49d904510650d0635b9262853b05bc04a87f309da023c0e980110ada157400c829d0fba0d0441984af1cfe1adc412808d0ce6121a1a0c68109da233a14ec8270a5a0fa45c78832812b05bc0478095053a427c0b28539065612645888533221e0d04344887886831b9c1b5887507b221c2187c44b11850a7604786b7244a46d20b7c32b093205bc29a853106820d740b7c1d302de20cc41a8457214905be04a808f213e05bc19286b91b5d05be14e816f25410a7604786b9004e0dec918416fa44a023a04acd47011f02543cc81d3011e05bc05b93a10dee1f6c961416f861e0a740b7909506bb209c41a85690ada157473f86730bee4d420b7c30f09821f32047c30f09820a7404a808f03a615a42b287ed06ba0d7c30c86c102dd0d7e95590a30fb90d760f988c725561fa2187c4c1053a0254047879903a60c3c1ae81f3118e4aac83887de86bb0d74283817886bb058c1af834b0de90c3e260829d011e1e64187817910f24aac3ef82a325f221c2187c4c1053a025404787990d060d7439a883511b6059427a85310f8a20342768127216e1c9c18747358f32023c04a829d098220241ae868310da1cfc3be92df0e6a4bac26c8ce090131fb47be873d2056202495592bb118d1fb63f692ab11b521b6151838e90a7488c5fe88c28e9b116422b87ec8d3f13e49708404853b1e6404a8a790e9a0254047829d0d3e202c34093070f9b4254419429d812a023c3cc87a51eee311442387eb053a3ff23a6c095011e1e64260874d09f21e947bb8c4510f2211c3f5829d0f8a398441947c58a7240ca3a6c69f10f2202c27687359efa4cbc39f469f9fde12ba260c09514f21e6225ac4f1243112be1d480110756006427a8d9d08fa21b204ac09511be074c257844b119512be04a88df011e429c82288d8812b074c3cc808f012a20547f787a50fde238444684af107102563cc808f096a1f043e68fad0e86025441c90951efa220225ac34b0f4a238439a88ca88a720cc218c1f3118d0b2e910914f22d1023e3cc808f05961b0c0e984311176)) (q (ReplayFast.packedGroup 6 0x140436444378c0a14b42f48437123d22ae1b69200912b13ac0368148912714bc908430fa4361d3c9988fb882db157c5b4883a823b04741ca816c859713bc9aa813d107500ee165830f00763f52446c1a703421b7a3cbc4e71f7d10ce30a80c708f611043cb851b086516be279814d0b5d1a3e334868e91170c748b14795809216643ca488987c216a2442c60f051521f6732887d21ba3a6a43eca7d0452383243ac3ab075a10f400f4873924e21cc43a8229048637ea43ace09046e37da439c92723c20924731487190e221cc65f824319a921ce12682411d1121c67408cd1048a3b7a437c3ab075a007c23d8ad890db48f4515836b1475183e30a801f0c1d21966438d7c90b72b841b68a1a894f392c25345a18b421722429c58d0bed21460b58344852b11bc14a484b80d2280a423ca0b2186281a409d229251e0482173c2e7102636b47e588469027204c173cda31b3242ec1738d3d058e36b2424c33f1fca0d12423cda31aae0bac69e48139b5a2a040069330866300fc868855b1fa5017e02f833110260cbc6b946b58a62153a21fc6bb0a9d0386070883282b710f421f8603016a056c35a48458a561a0441fd13125d50e361c6873b0e821696826906f0b4920ee9578c3b20f916ae275875120fe16aa070c0e101c603ac60740e19836038468248339b1a309c0728c9283cf15e40f38ca88b53078401485a88b8b161c0fc85c490572bd42a544e19c72443c26d84e113ed204e1988d9a901b3c1c4068ecc901f068c0d2828a901b0ccc738480b8bd22eaa404d1650a7d1fd62c28583094d077e7278e8d03ae077c0ee8e1d1e02317401d87c48fdb0e048b3432785ea0c9a3f1c1df24d51f7e0ef92f124d51f6e31e92508f9b00fc0bf47c583fa06e23ccc64d0bed1dce1eb80928ee3053489346a987c21aa23b3c04701be01ba3aac7390c151d3e7e082c7094d1d361f186fe8e6b11ac2378bb48e07125c94d47018e02119c23189548e0325442378bb28deb142c21e46f387be354221dc537099210ec28f433d8bae02649378fc504290cee19e833a8c8b19148e246e986ce3592360c4d519751aa601787028a7314ac29c42f189d60bc22aac4ef0aa90ece2bd83b28d3f08f4652460d80c63022208c4110c1902e610280b88d2b4ab400f4689807641ea2a2c45b1fe114e626f89b08a0713a47c1443189ce2c72212c529084910a62959064880b01cc48643e786ce1a521afc31907350476095811d01750d7629983c4861f0c3c6218e3d03d23932187c30f03ba077c62d430f9896078474342cb861e0b2c651430fa29237ba165c1d703b63a1a0e9c57d24c1025692380950c4218946ec40959b2218746c7408f9bd234442168dd6803f0b2c00f835f011e0c3c04a81d306ba484c950810d09e222d427285270a7e1e1483f92a31f26201a1aec095061e074c00f835f06ba3e4c461435d9f262a1440341d386be0c3c2188094803f0d7c047809503a64b7400f8841004e10141ae88d7118e211c45c852d0b6e1d3a1aec08f25ba02541af801f1082009c202933d211a438c429401f811e4b741af830f030602540e9801f003203541ae87eb11e20f9c54b435d8ada157496e867306b90d7e9ab808e85e3115442842cb861e0254165842903e6227a165c429012a0c3c16582ef03a6149c03e87e5270211643c1875505e2227a165c0950a760c3c2b4855d05961b0c21488ad00fa17dc44f848b1e9d0bbe77c800685970254272853b011e0c3c0c181d3003e006403e80d507ce15143c082ef016e0b2c3f2408f811e02541af85030d0214e435b911f112514e62b4808f06be074c2b288950d7218643028e7f0ada15743398de68a07023c4428429861e3be404a435f88520d7c04785031126074c29c8889090234e44454539812a023c2818893061e074c29c87ff0752373444583b12476223a29cc88b024a0f24272933b0f0a2fdc34087728a0715b42ae92290ce637aa1afc095011e0d7c0bb810d011e225404a81d3075215b42ae84511126115c33a9123096a223a228c4f523690d7e1af889488530c3c0c1808f03a6007c00c80d50fc602dc688435f911210a4407430f811e11441af830f119a224a228c30f06be02542818451213e3dec43c84c70d064a8446b938706be11441ba856d21ea143482344518a060c3c04a8451101613b44548539276221e229cca7b06bd140e2288503098e004401185312542048487a4503a0ea0d7a228c35f20ce0d7c187808f111a224a1edc7d51e850c3e1af83db1a8e023c18784510ffe222484f8869243a4adc3f144c18d06049c3b844519ef6131c950837523321d9c53d830f00320044046853b012a074c2b2855d08a20acc15d826d055a172426083d9091a1d340db8e2e8983211441d91450fe9114691a839a87cf116422587e8861f429c84f809503a6130443a86830a4e0c3c46943db86be025404781d30a061a243ff83db012a139404785270a821e143be85390756434c7ba88690cfe04dc7ec8ef3111d0f6e3ff888908a249343c2907f0efa1e0427283a907b621a409b8f7117fe0d6c1f343db8cce410c1ed83e117dd1a26047835f0a0602540e9812b1f1a2ffc1ad80b50d122d4c444468986be13e44394503812a074c28186890d02149c27292a109e2226c802924e8d13140c04a81d3254213c41c090af0d02) (ReplayFast.packedGroup 6 0x15e434f441188e61042260c4ed098101362bc804c8e630db47c547299df2238a38ed19f12ca037c69f46c98d1a134434591428d833e6476246a59cba14f6206853c8c1f15742b6860e861f0eac1d6830e8d331194996447b803e11ec43a4697824a400229ec4490a79176e9bd817880e301c49cd4055892e01522a1c44b0a86470a09ec497027a176a2a1d14f0a8514162f485048d27007c8fd468f86c20d9c51f460f8c1e0eb48c9801e8c63092c647460994660ec451a43ed8b6a0fb2303c3b114b117b68658b6c8b5f42b46cb4555a70626f2282c4630c65140e22691c08a0317a419b4159825a056227ec62b1b9d12c628c851b0685056e0b1836d02b5124e3118e9287cb149c1a7880886074a643c091e5096612c418143db86c20d2c0c543d581ca3612187c445003d0b2e86c8b1284234b1c25f922c83c7115c663419f821a3a1208ec11d17aa44845ec411d823a432452e411d833e2e540f189e51276078c4f2928f17ae0b2c0cf8b95023a23c40f189e500ca08441568e99069e2dc48418b4306de3a7c1ca8e8a84230a441508211156d0b2e5eb8b010bfa17ac03283591e4904760cf8b9503c6279427b905f17ae2f640f189e50d023fbc83c8bb108f216c408e8bcc83c72f640cf8b9503c623c41f481e311e20c3c7638bb105962adc2db90ee861f0b2c55b819f172a078c47886b717b22f5c34084ed0b662a349b5869706de2dc43d787b11686413481582b922823d0c3018bcd270a03245608b00859704940cf8b9517b22a1c5b884ed03c623c4298930d21ea2d0c08692fc83c7067c5ca81e317ae0b2c55b830f160217f42f5829b05663642187c30f05962ada187c19f172a0ab4108c02707364e2c10842cb80ce078c5eb8bd90d0244b2108c3772711078e0cf8b950d6e078c5d88bd9024a1e7c3408b71225e2adc013906283c7078c5e6819f172a1adc30a902683c7067c5ca86b70f1211445d8419f9df22f620c5c4e720b24c1208ed39507b502ee05d93770a5e436c0b682cb0d2a06b491484ef033e2f740c5811d14ea4dcc1878ac703c60c641ea817916321a1c1b787291f4e2e120f1d37720da062e29790db0176067c5ee9377059613bc0c5830f158e4a141ea8b18831714bc86d80bb03161a1c0bc831724a5062e16480bb0a5e436c9bb819f179627e427581ad08f22f841e48bdd081a05b434a84471596180c8498a75024a224c5c291ad06da05e40c583771de9067e05d937702da14bc86d8695035a11e4277853b03c608440cf81f3218e299a0cfd3770a5e436c05d81e3033e13a4276937313bd067e9bb84ef0a5e436c34a816d0176078c108852d05921a040cf83c907ca05e418b87c321422daa1f2c6e706de431c52b419fa6ee13bc29790db035a1a540b680bb03c60844206852d059207543408447070a035c56586070c121b9c870835b0f5e1ec4393904d20564c7435085ed07360c7418b817920820b541f281270982067c24986cb0e3a0a945f543e5964a2612108cbb509d20b24373835b164a29841b7836d02f245645ba41e38d0202ec9bb852f21b606b423c844703c62aec5da8bd126f213a41e485030f6e3e9488883e500da0ebc91d89e883c74ddc27781ad0a5e436c23c80bb061e1a04165852d03c608445de84e90b6e391c1ac9285161508460f1937709de14bc86d80bb061e0b2c108928515f60f561ac85ef03563882108c1e326ee13bc0d6852f21b611e4187868105f2111c24b853509d20f2428185b70dce1edc1ad8fa522220f9403183af255e1cdc15c839b0f161b041ea83090d1d078e9bb84ef0a5e436c34a816d017614ec55884e90dce0d6c15c8b2503e6282a05dd37709de14bc27e830f0176084486d82f9059606b423c8447245214049bc86311de218141cc8ab51e36078c1a785550f6616bc5b781172751140629684370d421f1c3be8699202e2ab227ec0bb04221a049bb852f21b60be416581ad08f2111c91482c909fa0c741ca83170a0214b421b86a10f8e1df434c8f7513b11406340850509da3dd492187af0c0a41345a090af2082296a05dd37709de06b423c852f21b60be410885e905961a9436485eb02da1a5405d85b10c3a2cdc0e09243096613b48d189d716ca0c749c540bb8bd21404349921b0f5e41347a190eb16820d6c1b780bb14b51b2616492e1062e141427692430c42187474345058d02278c4eb84e90b621412352c5e9061e4de42804505a3020f6a280c5e90bd61a4c3d7904d1e864a1457f44fda6723bdc9ad87370c31078e2d98eb518e6078c71a42f98a5e13bc7bf87f5107508469bb816d0a5e436c1658695035a11e491484ef0422047417c8bbf17a629a429685e9066e2d2c18c8d6d25c24d3c55f85b51de10cde906904085f306b49bb8211088e181421b8bb707920be45a4868702de2b2c3e984fd20561a941a792dd16ed0be60d68447086e4ddc277852f21b6084415c8319258235b4970874f269e141455e4211835a111c9bb85010d9210dc5db89eb11262ddc1a78211204a298a108c3c90c0a04941b6816311560be43e987d5016a0ddc3988751066e22541088e1915791b260d6847917a617a4280852f21b64ddc165902506ee29a44498b79069e0db478145018a5e4ddc0d68479088e14044f68b4b235a48445bc45018c0a10dc5a48bb713d61a1c1e484eb1596))))) (q (q (q (ReplayFast.packedGroup 6 0x5dc6d4928d021a372408a814d26c603e408180a1088e0da441f8a8f208a2d42547c2d300ca0d3c765483fa2464ae40bc8a8f0a4e304a1b4c369113201c21b4d12323d62c82179cbff194620fc5aa922b14e62f8c1a7816306d214ac179483f827620fc4878179169a16cc1a7875c907f1a0c1a78507107e29aa651ca3b19232e0c646c1f316e5321e03291ed00ca0c745ff8c8712822a745c282a11bd60e646ca4c87863a2ffc86c892b151605e4293846f182531be4c18c6d9366141c4fb4a9196d222324c9cecd1b923532487c90f062e0c744d9490f93260c6454848e591ca0c644874c638b6e4daa630c36d115523d647a88f70b661d72378c6ab024a1bc262fc34f1e5512ce1b591a309661b9a62dce9926ca3a4a625c34f17a93116840930489bf485c0bc421d89be490a0bac1750036087261dc3751875310e0338110923f247c5044bff97fe0dcc15682170a1e43d49b1803f04b130ee10b8ffe9577055c55d4c1f9dae1f4a609c4e51f01303e3408df8981b04a41b791ab20810cde4fc833713d5302655380268d3326dc4f5869911ed2ffe99b802697f7119495943378bd20cda375c4e7024a1bac81c4bef89ce049498c903897d7436458f4be78bb218625e5c5410f022f2c94c9147164d2f2e51f8bcb145d2f868288ad6842328f451f821113fd2f76150863497b30a8488044d789ae3b8a0a4c06b02910fb603583ec97af11749264635a13a11a42da863497ab0a8441d4bd38c3a3aba359c6b301f121266188d9701ca327210ec21d10912f464e390d9135120ee41d8d86979b250488d893494bb11347e8470183ba29720e9c1d903a5183e06b87008b2f15d42cb41cb8272072a2b8c5710c1d1e560f0879488270c6c20945438a4a150a01dc1d500750a2684881c5203a0a22164c2c3059201725e5d0ab22352ef630a87ec976b04c45aa4bb3844a32dc95285a68b4b1f042d287ca976303246f14b9589b649ea5c7c46b08ca2e1a3dfc5ef19f9198e3df919b0cc52dc61b2817896df04947c24927924e25da41fc52b107d0f9e93c83e696d70494034914c958b14ac5624b6588f23cea5a9c53b11ad1f1e8f389f2814f086405347698a5a12843b487c70d4d2d1e08690c2968707cc08e4b4199ee31bc0728eb085d30ba46d04b3d84f21e2a59bcd89192203946114a9594020db454a43378a5a0cda4b3c967129d0f5660f83d519192c9648088f1201e23aa58eca4706da2d721f3c3e716392a0e54187b0962b2c544c34a83a0562a0a58ed25f14492c561b689c6962317a42f58a171df22c1a544d31515124e124f4c9e913f12c067bc8a1e95eb404c21449e9930a07cc4f44ae981d2303256cc0b525b12b2e60d8d8b07c2363a34bc3670d2e43cc27f91970e792b1e05b8b78958b14b408e48db91b625e255fc54b09a61bd2221c4430882130c55ec50b0a952ae655c806700d6278255cc95900da23da46bc8d711c51d7629584df0eb92ade1eb85c8950b2a1455b45618aae15842ff4ab79e2231841f08f08956b2adc55a8ab8956f2adc63e4ab99a4203747484ab79982038c66e4ab581d2036c69540b18162313466080e71d212ac6007802102411c2e1188c8e8b770a9c38d87170dfa1c2c2dd46698cd20e72555caab1841074e11981d289ab135487f4aad80d230822a9c3d7091d074e2a986f903a52aae64780d91a0d29763108a5c8e0311b4380491392262aac034898e950b2a1478583e318bd2a161ee83df18c5092e6978c7d0496345242ac24b19b10c467898e1f04963372058c0b11509065e42a8bfe816721540cb40b181d6039466e405b82660c42001c0b1000602ca02bc0d500ae016a546c02900dd2a166038a7d81d2309a53cc1252165299e0b3812088a34a3c228809280af015c06a478f8e161e3a52ecfc90f5512261eb848894b708fc6dc43c187ae0f023aac59b0eaa49ba2f1c1a51f3a178a0dfc001037d02460a68090941700b493b81e694070fd47e045bb8b76000c6544951a45e48823a7c9510e6b119439a47398f561ce43a745978c3a165a4ebc9d724061d9a4f6c58d04ae35d2057c097015d255e57480b2815f0374057495192a2118c4ab49e58a164e724f1c14d02ed02be1ee841d0aee02ba4efc2250bf925464af846912a1275e04b80d9015925ee2c28c3b02fd221e443897a936301a452a42cf844a0b3a4b2d3ad1e41254e22f895c910f221c4f0492f91d62724035898c9097212c4bd806b12e1212e033884a924f271c0f989bc923f2ae4562490d968a07cc5aa460794c6181c53746098c1228e246dc9cb03e6275246bc8f703e623b246ac15717cd234e2f48a428ddf103437747b791a623541b08a330f6e23fa46ac89312f1234e1b3889306da26e2467c1632279202e4058b96919b279c4c181f313ed1d763408e468ddf1dd4377875d219d230e6438db8917308f46ac46319b7218c46ac48b58bd617bc5cc48aba3a2368a44ad271073d140e30285029127224c488806d1285224e0348067153d1fd67ce87f490770e646de4437889a10da3f6c37b0322034c90744d7872a0e5c740449787323a32242c65b02f105c60b887ec879f125c1e7848509ad078e30281e29013072444247f5843e0d123dbc06900d6262a3a7c59b0c15191607a86448a13142489b460f8756183a0f3c02d03cd0ece01783b28d3f) (q (ReplayFast.packedGroup 6 0x24d4098890a8123024402a82c517fe075409d8325013e328c34286b7012648a41d08065060a3b0c63b81dd1cbd027e27393050f0a41fc3be8527013e019c375814721f628fa04fd3931281024602a8bff012214c48d7868512761adc4df89bb0aaa271c91489bd079216dc8e589c081232ffc0488319138e44844e1409197fe328c2938091164e24ac58f8465230502460ef809108ca027c150c5272659077e4a0921711fd027e8f58a3e812343645bb405580aa2ffc04f809105a60c747c68b4f153a0e540328c5e813f027c02a81df05a5027e02a809f05420b4e02a909f154e48d2150c385063a3e345a78abb06b62b143408bc31585077e7c68395251d051684f8d470649027e02a8091a13e351c0ea832480ab051404f831717fe015454e8339141901561798145013e0c5c18c8bff00aa14c4161817701763fbc946817d2642386c2e58f97012200fc07c8b3d04b1015602a8b8514ea0da4630405586320b4c24b84b5069e48a41cc83190a620c5c02a890b00ce0a8441f8093189901565ea922907320e542778535062e0c641b681df061201541768c5d145a2ae225ac1ad24520e641ca84ef0a6214d418b83191282019c1508c1b012601543d983f70116014c516868d26a612d4147935b0c31125e24b834f234e2f5447844979282310c5bf42d3938e27e447b82a1069e0b4c9148b15072a125a169c34f00ca0b4c62f44c189ce423a1b4c34f17090bce0a2809f06322ffc0bb810d05e60cc61a782df8d7236f20a2c2df028a05dc08682c3251a027c18b83190a7602ec2988fef2642386c0be85cb1f2e024401f80f904b209e43c593ab03e6211a16fc1450586027c1bb86b90741084608b83170e0a4cc48ab8331243204e426283770edd051610884ed028a027c18b831917fe13ec91481ad07320da416f879f0d021f0c2968a0485bf13b416f84ff09821a043e1852d14c113fe03384ef0a6214d409292c70d9a1eec1a78f75184219fc02a42df89da13fc484834f0b66405c9218a8305bd13fe29d81f309fe16cc4af44ff89da4daa1b4c53b09fe151c4ff81f30d020da22a3c44709da151c51e85b305421a0488685e91469151e0928547258d13fe29d88ff03e624e227dc211013e0c5c5ff806523da13ec51c88ff188627fa27dc4ff09f6057c54d44ff82be2df227dc12515da23c493a90c1033108460a2809f062e0c645ff821111c626144bb8971069e13042d983990eba48a44c04211828a14ec04f831706322ffc0f9821124520e644de8b5309f613044c744fb8a7627a2260c5b305420b7e1a78c5a8423051429d81f3013e0c645ff8065042226f44f4853b03e60c5c18c898f05420d3c79582d387323a62108c31706320bd447888e511d20d3c47a4145813e05145ff831704220b4c51d8a71120e312c50442d397fe0c5c10881f317b607cc092831712ba2bb448f421189da0b4c8f1852711fe311410842d3a71a4c220a2c09f06320bd45ff814511e6243c4e18c4b13e905165ff809f06320c5c8f184e5131627147aa9304813f2ffc16f8a8f028a027c16181770302007405d928d021a045c6e482f305a626dc517930916a90b4e19282d3069e264c1ca85d310721642179c2f31705027e0a28bff013e2c9c517833986da0a561a788aa813f051454782df17fe0a5416a8bff227246b404f42ed92c210dc4b1409f92822e1451f836f228e06243718b79013e28b45b642d5938e04c44c34295828a2ffc14a8a7514e6242c51f852708de40f49cc429597fe0b7c0a2829502622e0c5c284e7260a1e0c815917316ed0a564e3898713f223dc4fb82951edd051654782df17fe0b541618177003a02ec946810d022e0c940a2833909da13045158a231036149c86f91f705d913065ff82df05aa0b0c547801d01764a340bb8117064a04340a28339261221e48ff8408867326a43fd89b321be47dc272852705db1f2c9888102828b14cc0c082ed028a1a0c19c90230e421ec47ba43399476207c95991f70e4505163419309028a49240318fe685db2a645908507138a1a0c28392b30a4e1ffc88e8447010302044dd42d585be2ffc16a82ed067213b42608a230d021f0c2968a26898314ec0f9879f163d0ce629d82fd92ea07cc4d742ed85aa2ffc1768a2b23c6288a176cbff05be0b540bc82ed09da0bf4847890c85fb2c8c4958f6d0f0640ac8b98bea85db26a48f189b285ab2ffc16a82ed227e3d8c3d8902b234a28f48b98a3485db0b7c5ff82ed096625da176c53b05be2ffc0f9937c85ab1a0c5ff8225169a049c27690d9182628ec416883114e2241c63781d50f860b4c1a790d309fe13ec3d787b109821c9c39782d50e4240ac17e833905da1a8c2ce85d50e1215f43654c6f9ff22822609d0d917fe141c6464b4d85be2ffc86c8a9896434ae44bb4a9998de270a547c2df246920fe29892d114c62414534436992722a649b38b7485e7271c9848a3e85bf45f418e8bff05e614ec298928f1cde0e541cc810f05be05dc6d48695251a045403842df80ca0da441f8a8f126a2a4c0bc82a1069e3a62087cdc9021e0b7a41fc4b302f20d3c74c8f0506da23f415089fc86d3019441f8941153a2c9c5c28369147d20fe032883f144607cc58f483f8d0620fc51e8a391c0228d241fd12b153623c45be836985420dbc74f42f3863a2ffc1798c870586) (ReplayFast.packedGroup 6 0x102403284e102e645547e0805b0dce041a02dc527028a474c02d875308ba276c4d6804b13c1067e1698091006a0b0c005888b010649741d28841173a3fd4329864d041a4af402c80a1205906261b6829482a302440059360828b41dc8d081450a4a2d220a2c4e7030e40e409281410f02018c7d68ad901f1016e4d7811d183e4102011c00d0046042402d412181921a4a083c06523ba181c76940918122002c01a817705864a3434a853102fa146c28e8145020e3fbc05d839b024200fc01c92850d664d6410741458a6213dc84b84ca812300d4161800b0d3901e623a92a880e301c43a7895512a625aa03bc4f30e0a486c998912480e31cd43078bc708c22f6a02ad07f0efa43e201ac211057e01c4005803526c201540bc853100ee433449a8a2f00f22cfc03484eb27163e145934079a5a22d245a589050122062203bc00b03be01c6005803526c201540bc85311cde0544440887f136e36a427b814500e2046c03c807700ca2cfc54985cb1a91054601a805500164d840bc85310a760bf46d48151033e430c086925521ea05140918869150e206a0cfc11d03e628a20a2d255025a051202ac2bf00a901c6816814480ab00d402a80710a620ab416a933305ba049c82090b10faa04c40ae907f16da067c0bd42d585aa01c2156c03500aa002c9b0853125a20bb434382ad27160e6c1ad91190fae1d841828a6314ea29a429685e90a0620fc06d8758860b3f3c0988ac685db00d429892d100e2002c9b0933309da1a0c7ba91ad0e661ebc51a8a3d14ba28da16ed1ad147d01c601a800b26c201c416e8337130d0b7601a853b00e205dc08693330e3e26f40f9897680e300d42988e6f00164d846d484f702a201c499982dd022a01945628da9001605cc0d082ed004a0bce03b82e685db232c470850110710b7692a812d028a20e40988898828b41745488f9680e300d400581510a764ccc038810d028a0d6c9d2811d03e612cc51c4071801600d4999815124aa048c0968071028a0d6c88c87d50efa468c2d1888e80e3002c6d4936110ae417202ac0350a764ccc03888d700aa0b5600581df89da0ab43624071a666002c01a936102a22b1447882ad07360d6c88c87d3205601c435085e912de242420b893e80e301c4481409186b626d2038c131127100d615f803480ab46b44a0403580e200d402a81df16aa29cc098809083bf01c401a805503be139c2938bca80ab00d402a8b5505ba29ca02ac071006a015429382d509ce4c140b585332416179c15683732152085c34d866f04b60e747dc42d58d32261a0efc2d5136d00d615f81df006a28ac0f98b44806b077c02a82ed006a241c993835b10da05ac85482170d3605ac3378fb7226613c44d8403583be01c434082dd006a0242176c1df00e24e7c4c141df801638941ad81de857f002c15f42dd86e6463c1688c0c857f0ab47d14055855a002c7d18054811302245aa8b83235a27da02ac00b07360d6c1b9805519460b145da8a7280ab389402a407180164ccc16982bf07360d6c9b98071025702245aa8be317062bd488c408980ca3bb2038c00b057e4dcc1cd835b05ba0204176805502560224179830522322d440388b48860b1f4c3ec902b20de10a408e8bd717890bce5bf85ed16ed015603291ed00a90bb65e68e1112810b7600582bf0eed0b4e999800b05cd0b1687587d50efa0b140f98a2b0b4629aa162cb450b46047214ec8cf250505ce2678dc907f505660ba8f9d02e600941a182dd0fe901de03b8158852b2e0486f421180164d7a0efc89507350516005934481031494291811c80ab2dfc26d85231795002e0058c0900a901c6232904480ab0514005c00b00aa2ffc0388319062e02044b88a0d13fe0d3c34084ed108a473404f8a068103015403882c5066a2ffc0058071062e247c293874b22422a72038c05517fe01c4013831d0102077c04f8a7305da28ea0efc5270422077c27391e31795084651190d9147d02060388027063a01545ff8081013e48f414a809185a62c8c89f8b8281034e34040930903bd02069848bd080e3002c02a8bff064a24ec040891f053a01c2040ca0d141227f495c89fe80e32a2c86c8a9c801702440bb810d00aa0b1494683e917fe002c18c821101020bcc1828071234e478c5374305930e473c4c042f3947e473c51c408187d21384086808105e623341b691a70dce2f8a179c10d07d24c24086836d05e50846162928d02ee2ffc2998181003a045c0be851b04224a141bb87bd0742007c32691fb1f510bce270834f0dce1f1a040cca32612271c3ff89bd0d02473c95989c1088e117429980808017024402a81d500160c92038ca73239e29aa005c2c5251a05dc0ea8da9022a05349b180f900160a0423d807085a731b44e1409f8d6e48a2048c09100aa2ffc04f82d306320bcc1a78c61130e29cc8d386b7245229ba179c2f303aa0c1418443358d6e4a52184c34f06121a1435b8451109631a2184c9831742297a182c3050d6e2622182c6f111990bce0ea88d705e625b434286b708a20d3c55c8c6885e713b434086e70f860db4296890285a7027c0ea832512760b4c5aa8a7324563032169c93b05a60bb62598a2a85a707cc0988b44813f027c18c84c103bf149c8f1874b130d027e0ea832523c6027c14e8a2f14c60d3c2328335208a05748628a6e813f))) (q (q (ReplayFast.packedGroup 6 0x148c3a58a0f02ca06445688459208902ee04f80bb1592052448d8303141e05941bd8230829302ec0a2c145256e283a0a2c09f0a46062205dc09f055a02ec48e92b720a6284205dc2ad013e136c291846f20a614fc508878102ca41340c8816f15bd01ae0a486ed00d60514144809f0a4602ec84e8781209a136c24e829522361f3c1bd905114210a5604f891b15920c0c507837b0f9d052603581450512027c29180bb213a1e143a8846909b60a5448d8ac917ba0524181860315a21fb45074295813e148c84e87850efa1e0482684db1df6446c573406b8512027c29180bb213a1e04826861b07ae127429d816b06e61f3c376806b208205bc15f92c50322024c246899f21322492035c49d0176027c291909d0f0205141b9875b05121e3437087cf0dda1e143a88fad08d2136c48d8295141e15145ee83ed0c060ec403542958176027c0a2837302d608c60c98191016a2d5c5684145828a0dc404f852301764274118829106be12640e0423184621bb404f84db0a4602ec84e82890f1a1b843c287510c6e18d42f486030c0a248c035c5b5013e11a40358bd907d602d41e389e5088a2bfa118c145093a009c15990a0828b427c14480bb052a0afc376814504610afe47d809f0a4642743c2875108d2136c1f683b1142d0a5605d809f0a460a243a5809f0a4642743c2907f0ea211a426d891d052a1bb41f683b115b90a5604f84db028a29e44cb4289852a027c29180bb213a1e0482682bf15ae410414442bf813e14ec05d861b0d720a540e0831907450a5604f8523017642743c2877d0d023f8a05dc0bb0d0229dc04f4289a56e2882118c28912e502ee05d81c1813e148c9c889a68313435404f40bb8176070404f831921962c1c5e1836f159d02ee05d818903823ed4118809f21962c1a118c09f09b6406408690cb11162b7463186ec8313070404f84db0a4606243a5908908d64cb43c08785209a1df411882bb21da2f848508ae684630c644a48ad6831307040c4891b1252027c26d873283130aec04f90831252062448e41c19a8e027c8658a1682bb027c086901881772c6404f853b070a055c582409f846202ec04f848702ed02ee118815d000e14c415f8a210176269c0e092c121ea2b5c0988ae6838308c40ae80070a6202ec4d3834116320b0c0638295021a1ed42f48b06817708c415f8a210586031c14a80bb16d60702161c2310586432451042c3852a02ec11881c122fa269c034853116de484457342958462070426e84e909d6031c8be89a6817708c40ae8007038214c416580bb21b6031c864829505862c040f985b126d6430c87b8adc8597269411842c38462057400381c10a62288447d8a17013e436c1548a1e852b08c40ae800703820f5c29889290176436c5808b070bfa4dc4063845f0bd210dc1d88b65161905761188531052a0b2c16983d702ba24a424181ad160e4dc406383b11b8e11247398b0c82bb0b4c16582c306ce08c414a853105aa269c83c917d088e11dc0638b07158a2c3424880b70dde3bf40ae874685ab0b0c16981250f7243ca169c1c104610b2e14a838504621aec2988dbd24223b3a162c3551dc50b0e14a8a21057f43241184295846212bc04f4289a34e2842118c289000e08c457190f1162d0a261448ad5052a268c11891ad15c50a2684f8288852b08c45718295143a2d3c84f80c715aa0ab657a911a852b08c45718b170a0e2b5453f80c7264610a2118c23113460a5496282898512287214acb17052a0bbc50e42958462419c4d14289962e07cc5814231962e1a0458b8f750f623e440cc80c724262a9c08690d71439087e55380c6813f031c11880c703820f5c0d6809f0a762bdc24180bb0bfa2c0417c80070b622c441aa8f1a813f027c0e0416d86aa308204fc21f02da13a48648a1f013e001c966852d142d08c629790c682db186c91486bb07ae05b427792a1043e424c5ef8a16843f14ec77c800703e6070404f917d160a26743408494818f031c587821f2192286a10fc21f018f031c1188a1b14f60a22063cae1018e268414a83db000d0a5606389a10462286c84f91ad15a50a261658ad2818f08c450d8fb11f1a02d41ad8289000e031c478829516121164156838b05120d2400342ad8e761d043ad906f24cd0a561188b331435031e1188a1b1f6202d442f885d0f36031c57c811d01021a9458442898462351c50d42319626139434089fb0306216c90b8ad306ce001c29d938100ca1e146f5877d0d724e4c15d90831341087e5a18b12833f0a440cf81de8423069410f420f841e3aac75a861f1d6d083e10786290c463aea107cbd31d59077e7a386270c5a3d4a0cfc6250c5e3d320b9c17318f6093468c41738492091c63f415182a209241238c9682a3320c1268d60828b0ddc209412b80160acc1444107848209146dc40919912323c11d8c8281133e64253405b846248e4385403584d2099c187400b82a200d404882c30016016c0bb91c7251a0d6c0838433213e173461d801f081245840444107806a002c9298091006a002c8e3835b05864a3402d82d302a2041c92491ff081204aa083c091006a002c8e3835b02ee043402d82d302a2484429982c517c645545e48a7316aa4724251405b806a4adc9998091006a002c8e382c302ee067c169815124a60d6c08689e5251a37248ff87bd003e) (ReplayFast.packedGroup 6 0x4e043c686e10022006495084f1011a007c77c87f3104a1f74076936c80e321bc00fc07100f2031c0448035003e4a8473f84c70cee04ac03e8825167220d203cc03500f2007a038c035075248ec01a8e7f018e00d43618143254200d41d480110aca157400c84d909e2023403885c3091e3d2c79e8c7110ea381c1f086030fce22cc45d82a302a9050e06386c30aba15a42fb80351152227c4568f4f214e123a063c143006a39fc063812a828702249c08783205600d41d4923b0286002c003931d100d050e01a853301120ea40a1878505c212b4086805482874e0404440c7954e00d2044c0350a660ea417084ad021a39fc46f8527254213c445f84c72476205400f93090f2e20e403486770fdd00d600f8149018e26649478011003214c48bc808d0aba159404485c3006a15b433983a91eb631dc7a28f2b07c222ec45f87e707b20d5c151800705563b0a063c035070a1aec044c143029100d60a4801f011200d40a4856d0aba19cc00885690d2a227c2fb88c90fd2002c003829b10c2031c75e40358ada157433980110ad2056c2fb818902ba002c00388611e4a33f401a8241036e0acc75e41898aba15a42fb8149003e0eb42388f8710ea09d40b7c281013d057645888a511360aa4456415b8292007c23b88750c06056c0ae86b71162229444d914120224caa0aec15b003e052423b856d0aba19cc1d485691e8a3d4420d8f5f0bfe002c4ad415b8f4a05260a4856d0aba19cc3c3415592a214120a4c14902aa4adc095415582921fac0aa800b000e15b42ae86730ad2231c2ff80ab19f9055600580070bde231a0a4c00b0ad215740a485f90d7221842b6855d0ce63d7a0a4c86f003e0eb40e881550016001c2b4855d0bfe056c1d488d9119605243f7415b82b623c486587e882b74a74293846b0a7e1e0c0ad8a970239056e005931f000d055600580070ada157433985690fce17fc45980ab0f7d052605592a68287007c044c4770111031e06380348257114c46f4123855e001a076c01f075a0eac53280b50022006404683a9104a01a4235909901da3094413864d084630aa090c2491c19031e15981b6806b001c03680350b4d027e116825d000d022630a887480db097c0a7800680d7048407c405d830219f200ec0df01d63f1a003c00700ba031c00e811b00d605bc4d3406ba242027a00ec007013e149c3a5805d018e14cc0bd816b00d5001e0a48a21013e1a049598149000e23ec04f8465142d001e0a4801d1442027c0a4801d000e0174063853321ea478c508401d813e0074293874b00d74484573401d800e017490980c6800f0174063811b021a052404f800702460074273806b028641fc3c285410a4a285a035c05d018e046c003801d021a027c035806d0112102409c928b0861022604f884f250e2162036c09f109a0db4842406b80ba4cdc063401d82920174063809f12e61fe43fb8409027201aa003c00700ba031c08d801d134e389404f406b932a485c4d3401d803a001c0868431013d0076003805d018e046c0a4809f12e6139c00e85410f0241340a490eb14410076293809e800f052400e812b000e01ac02e80c7023625cc40c835b02aa056c0868533013e14ec20481cf0e56285c50a85250f2e018c03684cd00c21bb426184d1056a10148488089079e1904105412b813e052402e80c7023600744b984e710320554086812b0812285c29285410f0a41fc0ae91bf141d057604f8149142e149498686ed0f2e01b43958a148257052400e8a11013e478c510401d86b605540ad805d018e046c1b3836d06de001c0ae899715920494427805d018e0074204812b0e561bb45738fbd15b505760aa805d018e046c0ae816f813e0434984415d80ba031c04f87f9132a2674204872b261a14944cd86ed08ba3fcc4d341558292069c0d2881702aa0db41ad816e82b705240ae835b02b6069c0d2881706da05be19f884c82bb01740638117023e0554090415b80ba031c08f81170241055602e80c70236052404f87f7102e41dc431414980ba087a05dc4db0a464b3202ec05d000e1ea404f406b86ce0d94507405d80ba01ac04f84db0a4615043c2877d12922bf202ec05d01760c6409784f902ba055205dc09f21ce070202ec49d02b61a1c0b78781209a052405d904122321ab41ad8603176206243028191238e1264013805d1441064695b8a1e83134adc50c40bb82b6027c26d852320a202ec0b787850efa056c34392eb144102ee05d92c502de062424c89a68313056c0b780bb06ea1e1483f877d093a3d8c04f87cf0dda4414494414982de1e1483f815b017601ac24e809f031224848298a15258a0dd44cd9105029106260b78781209a056c03592b7208228520b7cf73013d056e04f8f7309322b5a0a4c7cf0dd905163c2877d0f0640ac3c0904d15d502ee05d8149028a056c1568687013e136c291816f0ea6112c56e416f86de4adc508415b80d6027c26d852302b614fc3c0904d22362b9456d82cd090205ba0adc06b013e148c248844703122bec5728b0b22360f2c3e9815b143e0b248fa415b8d0e056a0c4c44700d60b34156816f813e2b6c56f91f5142246847688996829302ec04f814902de2b9448e9053142206245de8ade8313027c22c809f0a46136c29f849915cd05be156814882b704a40b1840b02b50526564891b013e)) (q (ReplayFast.packedGroup 6 0x9e413e80a10c2a11dc11281d1042e197c32e86b7044210f4285851b02861f340dc41438c2a11dc06880c904fa09e40698267044a074405082170cbe197435b81430436069416581af03fa16f40ff8fc1003e055417682db06150bb61f3821199a631641088ee6844314d426184d309920f2c2d081fd09a2134c18983e71b4908463798ee48287099c30a81d104f209f40a184111f820bb469d80a10422085e170825483a311dc30a8267044a04ac11082b9025611dc30a8267044a197410b850b0c2207442e481fd10e1085e095861504ce11dc110822504fa069410b84b12692084210bc47702d6085a112c58d04490c462629288861f32746f282451b2d0c366da8c93048e3572184ce2d07c230fa181c0e9083a0c0c01b4305a4ee32a2181d1b90005036e6c68c9301b6342a180c2a906022e62107c73b0e7a3eb4826902b207640320efc5df0571067e107819f0c56077a112c5870cb905462bb83e10f2904c6112898502a22714098817905f614ac181415182a2274c2ed815113a608944c2836706aa0df46d8428986aa0a22181c225130a05446e089d285570bec0bc4225844a432415441518556054217dc2fb0552054458d89f105fb13bc25c42fb85f627c417e93af14d90bf629d86b917ca3be45d383191c4a0d6c1cf42fb844a4ebc53f82fb0a76055c03c903114e90bee29d835502ad089611282ab80160d6480589f8844b274c03c89f882af2e640ab8bae8287089415540a7844a050a003c0a7000d0046008800682b3056400342f9a31e001a0bac175000d002e00580068463089411842f7844a1b02177c42f000d0bb61128ec485d308947d042e1844a4a9210fc21f000d06ce11281b285bb089476742d5844a245a169c2250cd90b36560800685974a7c00341bb844a06ea164c511000d06d611281b4858708947b242c19f52001a15fc2250bc9095e12b8006835f06bc003425584aa001a128c251000d094e12980068437086c00342198432001a0dbc225036d0ac61588006857308942ff4223844a088a130c261000d06c60d88006855b17d4003425984b2001a138c2c1000d0546154853102a20ab413890c9130909c61389262855b0ab48648a74855b4324530800b2596001a0a8c18305520ab40f982b913d245f40a8811c85730aa415681f3055214c43cf921116e90ab629882ad24222e12156c36d02c6002c003835121620ab46d842af8016001c1ac8dbc85532f6c154838511a90ab61bb817885573ecc14542a98d7e1db45d5429ba5e6001a14ac36505f50a262958367202909c61388d4716361b0a138d3b5149645f45368a7502a3002c0a8800684bf090c67c425d9912090c64b421184220974120824319f9097675e824d1995096e3c8878e84233a6467282451e490046008821082b300440ac423380223da2118c0110bc5065e008819681670044059422d80221b220b8c01102e1087e00885f2842f004484d41c180224bea099c0110265069e008840883230044816418d802240fa0c4c0111f7505760088f9682b700447cf4155802215ca012c011004905461ac8844811b0c440468249049a32aa0a4ceb51d26093466241438ac20632095c217000d03b61eb85c6811b38c41238cf48117054431840899b6a0934649405584f203e201ac46f179d003e02a800f115e003c02a80ed100200d40d081a716d2149c17483cc80f3149c27292cc80ab2a442b781a10abe069c02a811b0cf646da02ac03500f22a44086805523c6230440840558ffa139c982878500aa225a03cc035061a0d6c0d281a106aa169429386a7071a179c1488016806b003c01a807901160234410808911390236007808d07020c32046c88304e2003c40091ad214621aa01ac07901160234864800f006a04ac3f89079251e196435d412ba64e20da01ac08d00f20a440d0855f034e04ac0a18e9d071e00d4086866b0dbd050e90392f7112d04ae076881103e62012076c56f0342157c0d391b70226046c33c40c78556001a046c1a5034e022c1ad833f001e0234441836b06da21ac8518820811b06940d3835b067e0d9c1b28361103a428c433408b801e022a03cc00f00f2022e453808d001e022c453408d86ce0d941b0882f10ee29ec448408b918a4b8c46e4079834a068403c408983e622ba03cc0170ade157c298807909ee13bc33a8ab1111901e62b5855f0a961e642a64067834a06849468cb7000d005e12d8873000d003e0058007034a069c00b83590ad606842af8067001e0224046880d1c1e08cc7e18e68802f002c003856f034a06840d3807910e6005c1ca8fe1099d005e0058017000d01e60058007072e005e1ac801680cf002c003856b034a06842af85ff10e5005e0058007034a06847138e7110fa089c1c984d6801f01e40d281a7067e002c00381a1001e068c00b82b905661f8441e81ab1c3a37c417b88671f5e0c643fe808b00ce30da03cc1a5034e0cfc00580070342399c707807903560acc41e408d8112002c003834d06663b641cc8f068113002c003834d034a069c7358399101901e60d081a71cf501c63928006806b1cfc83f873b209a1abc883401f802206948ca40198022454c0bb81191f2d004600f857100e200d41d4923b254213c473f80c70256149c00887e51046226c40180690dd5004601a83a9247601c473f80890256) (ReplayFast.packedGroup 6 0x194431f82bd056e0c941a98ce71c4e3ca478c8d3101ba06ac2168914845f099c117432593ca1102190c08b05610c761ab894e86333c7c63381e11cad0c5e15881b9837208ba189c6a91db50ae615c8313049a0924653431390aa38720e6c1cd12210c460498143184d0c2e389846b22fd0c0e06e8d0285db08d46c042dd86aa0d3c5ac41d783ae23ac005835903ae23ac00582dd0bde23b216ec6a30f820b74474904d2236239c0eb88eb2532427c47142dd8d460b7447788f727460e2446b42dd8d461f2c83787c1209a0b74479938111ed0b760eb88eb05da04c47a188f683af4dec47382dd03ad0bb600586b711da08ec2f78f2685c30e7c110839a85bb040485188f2820304041aa80792062242a080c2dd02022d3c3d488f085bb0e1429d86bd05ba0b844a082e9869636f2170c52705ba38946bb835b1f1a23a216ecd4b00f223da16dc93d21e225b2169c5e10cb50b361aa86a684b30884830423b8016277c15d800b012209642ef823b001509660058259059706340bb42c18406328215fc51d218a019215cce2919d2091c781422184b20882159cd5f192a091c6db422184420acc00582ad836605da144c03f02ed08861cc82910016355c11082491b55098601c815c84b3002c15d89de8497163401f81b6847f177c11dc58d057108de11b8cfe80b7147402d82e9011505ce0b9824a8463195c32480c8845b02d4889422786ca0e3c843873a844b139c8de92be8047048c166401b8036008a110c83b1b4505460178150819b14ac6074007819a001a10bc2d30015084665b825883bb089c2dd41bba336454406441978ed61a443b587570eca1d6c1d88529084e036429e4101a6f6239a064c5a704c1029e15881c50376221410f81b1002d027629892112192029c2418fef035a02741b383610d1e182451c86810a7102760ee92e3014e120c08084c3035a3fbc9b881dd019228fc52c8a6f06962bcc04e8a688193077405384831fde06b49b880c9069614b40b187311b662fb46da84150ee903265bf8b6d0762371c6d9844905ba2de406482c0814f084405381dd041e08449718987147e242c0cb834b206e0e2c25f87b88423083c0ee836706c21a3c8a58976841f45f497f41dd83ba432408e938d239e0a2453141dd8f4a43248be852f03ba484428941dd83ba083c993897c841f077429d836725ee27bc44341dd93d6298c0ecc3550d2d065e3d290c914b20d9c053418f801e05940c791d7032d075e39488f683872e449d28b8a8377158c2ab82b7101106e665b864f00d9063604f81bb196d050e449892e81c7014400f40db81b6038c63c80e91a09038e07183fc814f0d5410790f2814306bc130403b88ee1854221847704f2099c0a190790386028401d81d506523852050c531235d00ee30a80c904ce050c01d85310372034410b81d7038611dc613907901a609e413e80a1034a029c2de85bf040e08c40ec843b087a0afc0c6832283b314c428d882a814f11dc83c853b1226029c47c81f31231075e85e86470b4d029e23b90790a76212c0538e0306ce07cc55441b988ee1854133803b014206e20e1c4770c2a099c01d80a1038606e20e6ca9f08c22a820e1c1cd0a6200ec0a182670192034405086150856186c10b81c303b208ec11f81d70172319479180eb00921eac39c802d0e0e173c36a822300de05ac1eb83df12f63c320ecc1c30076073405c861501a2032413381430076085c21581dd03b231541248c4c83bb3a5c1248eba83b3076430d87550ba20d6474a41c38c2a03440648267028600ec10b81cd08ee41e4215861b03ba30d470580490b36383435b86471c12174430587550f3a07543638dff064e070a0eec61501a2032413381430076085c0e680d304fa10ac30d8211186e388c0ee87550ba238843238e26842f14c423b907901422ecc2d3816b0c8e05fc81391348423090c23b853b0172197c7018c3d0d6e0e1c0758966839b00ec0a1826704f211dc0e68211042e37c46f682431bea191c35a4217842e38fc1248e430c8e391210bc23b047e39543238e58842339046f9823b1ca5073623b861504ce00ec05085ad037319749ab82e0812306e40488241117106e60488d87048e354a05cc5df0b020ae201dc12b01a602e401d814304ce09e413e800b07ce075423b90790646081c1048e831c263b9c1fc8ee50606334a05cc03b0436099c30a8477034a06e40e6868b0172130c23b8100817309f413c84770c2a099c01d814301a6032421e850b04221704005847704c2191c3d685490cc613dc49980b9042e08846668eb318ae01943798ea6844308841c38f0f1e32339c3798c68844301945928b4101d62ba210bcf2f1e5a31ac3798cec8423185423b843d0a32142c0d2803b0372099c10d81cd04fa050c13c80d10142082c1088311062a126c09987b300c9084616d801f007205da0dcc3d10371073610f81550b7e19720dcc5bd039900ee0a1826704f209f40d2803b04c206e430a8477055a08b4005832912662afc18941d1982e306c0eb8c14837311dc83c403b801604ac06983e70286099c13c827d0192185423b861b064206e432e803b03a208447098cd318b23ba4773874d1dd5084683c809283a311dc25e84f5157906e6130800b0c8e409c15684770f5a0c841de85c90c22142c2a484f7012608420a1c26701a6)))) (q (q (q (ReplayFast.packedGroup 6 0x4642161c63b13ca11dc298882a857f052c19142bb85da3272157c14b0d79044e0bd811302ce05ac5404297809a277a149c219013d02160428018843b100c00c41839bbe375c1ee8dcc82e3052c161409b92ca19345424023813e214c108401d88ae228c8278f6a8033052c00e80190d761db200ec0230032027400e4023813643240a5809b00461aec914801902e229645198a4f25a6294a0b8c0191df205c46de409b82960b7404d417180320d2c5b6409b82962d9c011c14b0032027401186bd05d22db203ec3831e0d016e0a5809d013500660a5801900b601f42998b8b172a3dcc3c2877d21c22e4203ed0c7029600640b8807d1286290402d8b87171e12ec150878516521df435e814b1b7a2e449c983591bd6272415f829a82e3052c5ac801900b6478c5c8407d8296290403e8b908033052c5c390c9148200644e489371721051e1a88db8803b0074011c07900b5007602d88bd02e229641b3801d028e256402e8081178a136c7b98acd20a21e043018b3f26fe02d41be802306a636c20a3c3670dd2051c3c0937f096e451c05a8603167e0a5c177414789762eda00eca5913c20d9c02d93170fb21ac430191a1167e061c09284e7055e051c00e8959176e4c3c3c0937f016a008c9928293156505c60a5805b06aa060c4f086bd02e20ca47714171a06a2cfc1bf87d112b2087416b813709ce22f48b692bf0bce1e343a1804d02e24c04050421d867e4afc3c68743059d060e02d8b4f1f1a2f141ad905a80b7052c5c6805b14aa3be45e4405b8296060c5e48b8d043a2cec372805a843b052c5c68365043a0b4c5e4421d9792087452a8b4f1f1a0aec5e0421d82962f2477c8b8c81970b4417c405b843a016c03c8a5480b70874162807913ba0b4c1ad83651676065406580cf00b6057c5e0405b916e016a169d32713b90b3e980812a858b3e341ad8b4f10862f0c5e042bd9f1a0aee1ad8bc2843b0af486482bb14a6027410e860514ad0b0e04e86ba857b052c04e82fc8577052c5df82bb177600644ec8b89057a4bdc52842bd82962e2415d8bbb013a1aec5df91f3021a48a48e78bb8857744845df42b18c8e192415842b79d36039467342b384320842158cf0f18d20f7c78c40b382ca02ca157c3670dd20e3a0c5c35503150ab60a5831e84bb052c35e876c846f143428e817c824308dc12e812114b6389a090c1211c6d097674d81211d7d052e0a582ae837f066462a412184860482096ca9506ce04b2015c5990dfa1b1c0df802a846f08dc0ef887c846b33cc11a8e74811b4d0404641e782961aea06ec74503cd026e00c8130800331d438886dd012e10b406e80ad0002026a124c3d70785091e1c28323058908ee1aa8f1682ab003c0aa42378b1237aa117cdbd045e39e41268cbc845f08d411b422388ce119415442219f3637aa10bc0970399070e0e18f591eae188475c41cd80620c120e1cf5d1d7e18743158ec0836700fc3e2414f9d22124c74b400b80160062052c2d3013d016e0e08176804f05dc533817c801714242988027001614d40bb817d24220b0c02d40278296002c05282f702ee06cc0138ed4814b08ec0a5814f245214c4284854f00ca165411880a4829f48a429891b326e102960a592292366002c29a85cb004e0b84052814e8373052c36140a58ab2085c05180a506764d2c28f41ab8482302a0ccc243049a30120a5c00b044208ec0a2c1451b7236441208c96828b0514126825c828b361c1228c8e8267066408e405584c60152096c36113fd004e00980150ace088a08ac133062902de02682ce80d7048c0354019a51e41e427b8531163602dc326812d022a48441798018825b06840d28016822b45f4032812d02ee04543b88c2e825b018c0a2835b16364b5c8be937120f24a3c32984f700ca04b40a9810d035606e40a58dca83734b5c8be8355038506ae8be80651b75051629892110289052e1f08ddc828b05148be806502ee043408a877117ea41e458d90c907ce0c6c96b917d00ca11dc947865309ee14d4183814b152a2c748e78319069e2d8a0a5c09d163505168be80651b8504b6298812f025a052c0bd816b02ba043c14486de819b0514478917d019905ce82492b0828b05144a584db1ee61e143be90e1129d051629d81aa828708cc1e98024819b050c0b280cd1fd623c20a1c94f02e6050c29d8966819b253c0a2894f019a02348f98b47129903364a59095125a03344a241ab929643244b34173811a44844a5414583ae24040928af0819b1a1c066853908362a5a0a1c94d1296149c272814524422512026c04d05620adc156408f8ab2088a046d0c90a76023a026c04d011a02de83c8659251d023602682bd219214ec15d808d011f02744b3408d809a027402683170076099c29882bd21920ac415d82b7011e023485e83110126050c3288173016e02ac1248ce6811b1964327808c811f013418b803b04ce14c415e90c90a760ac415d82b7011e42f432788db02e602dc2278a45126e2e8a05bcb93016e290a047c44701260734047900908aa2e4a047cb87089e2e22026c2b1037206ac15882bb0c3609a41338263045e0c843258651064a36f418682b3011e0c2c1eb824718f232140268c82848f091c18143279a22037464e408f857a0aec04789468493302c1248c02845f0ac4327808a83570ac4190864f045e) (ReplayFast.packedGroup 6 0xc448d682c2817313e400c40b7905230c2058c16b068d02ae63983df1e7d028e91b8dbc813705940bb80391fd9022e0c48293038101be15f820c805f3a841f08eaa802702c40458013013601bc01781ba80df026c05580b703ea3342017c44701360a440d480b90bce02ac12787150f4630840518cb50092004c66d802f01ae03d463e80d919be05441f081e100de1b3c3c892730c65036604d81f9036902ae04d8c210146036416a80130136033406e80b703ea392476e801d01560c4a06ec0d701ea34a469688891a39036661080a301b2007406e81d103ae35ac06c85a91fed037605c809b056a491205cc0b905be004c0e880cd1186026c0ef801908fe03720efc1d103af004c0eb41d18136074432a8dbc83a3026c0fc80b700260b7c0fc85cb0b8a11fc27a8fe88147026c13180a3118506ee16a80cc8147026c0f581b48027323c051809b0026037600e82671555028e0588db90472219202ac04d05bd004e04d804d26de004c1df8dbd1fde06e2009c5330162026c06e80f5218e48440be800f0ef632e4051815d00aa004c13284d5057204541c740dd835a0b7a05cc04d013502c614b809b828a0b2c4ef80b9016203740dd8481003204847e0809a837703f4140866081bb02e4058864d03760332058c145003a277c06e80b10c9a0ada06ecc4d180e074411e822b1b7230dc11f8c468127024c32c864d03be169c6ac8d6b184203746db41df81260abc23e80191f82075e6108db707c236ca0a8ccdb02a2337a0e8cc4d048a301a0ddc0fd063a162c0ef4093855e01340668093035a06ea049c04d1fde02c400e405780ae0abc0498dae836f03242c4815e81b703fc06d801c8127024c4f182f6812706dc17b8092836f015c0bb811b00ca061e1578dea829719340dc40f984fa0842049c09300ce069c835409387aa023e8fe801c80d703e40a54057a2a6061c06480570a62002c033817700720574028808f012601ac0af409380161e942418092811f03fc2a584f50125015e8a9818702d2432402b808f036e040c241815e836f007438e80d50076057a047c18701921624005808e832b015413c814b8e3a0072047c2f71b59015e29881870192002c004805700d716242c5814a80af019c8a9808f02ce002403581870a2e05ac29890c902d2002c0bb8813003a084429a871d04fa2cdc06882790192177c0ca805709ea04b41c281d0832b13143cc854a830f05dc14482c71fa60a2400585310b26052e9578026811f05ac0b4817717660a2412581b7011e027a094c59903b63552080c5e9062d026e158809a819b100c54280188197120400c408d87c2006200ec01d019a089c04680cb11f9023606680cb020202340b5812911e214cc0a58101044e241c0bd810d044904a63968100811b0404066822711fe2abc046890682030334080812903ad057e0649369042104a6113800b120e00744988129019a0d8c1aa8f3080f701ec00c401d819a00740ca81870199052e00e815f029623c2113c0cd26f642541a48355219224c41138100852b0d5416f4227803a24c49c0878d0e860d241c882910f0a1df43c0904d09ca0abc340916d22824bd42f3862b0c0616b424241e3879600620cac195011b02340f3933e832b3be44838a7b05b5061e29d825c829713bc04681e72369032e77c801c80fb13d400c401d80fa242c864801c80fb0074005807d03ad00761a6896d02020074485807d83b20d3200ec34d06aa052c00e896f12da032c273807d128245b42f3804d0256027a03ec187126a0d34157836100f9061e81a834c8297052c093c2af1b79032e080834c803b186c4b6834d020206e44b6896f069a04ec09380cb12c6115c00e81e31ed6250405a87810c024e3c48540cb837204ec1a680cb030e0d9c0ca890a830f04ec0dc812712da139c372890b030e4e348834195816a25b44b7819503c7115c0f18396832b034c4b14127857e36ba065c96f12da0e6c0eb83990f0241343938195126a032c09382a11215049e1c0911b1281032e0eb8127069a089c88d82950532032c4a0419583ae25bc4b683990f023eb41a6839f032a242c1b38dc4873f075c1ad86e506fa242c94189408737118c4b0439989ce48844b043978f023daa1cac28104ea084218ec16f0cb9052e0a5831c819b052c0664393829625a2180c14b0601055e0a58156871f052c1f3412d829604b21c6c14b11b50e2e0a588d28713052c405438582961eda1bdc14b11690dde0a5843e86eb052c49b43738296228205bc14b016d0dc60a5880086df052c550436b82962e4a1b4c14b14850d960a58b9a86bf052c595435782962e5a1a8c14b11390d360a5894e8693052c496434382962e8a1a0c14b15450cee0a58a448673052c596433782962e7a19ac14b16b90cce0a589ce8653052c597432582962e92191c14b17510c860a58a00863f052c552431982962aa218bc14b13950c560a589d48623052c4e8430b829626aa183c14b13190c160a58b628607052c5ad42fd829626e217cc14b16bd0bde0a5832885e7052c52642ef82962922176c14b14950ba60a58a2485c3052c52342dd829628c216bc14b12f10b4e0a58b3485a3052c5d742cf82962eb2162c14b16c10b0e0a58b3080770b0c026803b013d0b0e23b82c30c8e18e416742c385860b12167c5510a9e130c37a42c5809a)) (q (ReplayFast.packedGroup 6 0x2ea027cc2b013e306c6108c0104822fa401c81d9185215d431580bb0c8606540cc8c170b36174406d849d02da0a9c38d87170e321e4c36387490ef21dfc2cb85b924d20edc30585f109d21a04027897e81b7019461740459852306c6108c01048200e40ec8255183230c404c8599048201ac033864d017618940cc8439050e2cdc19780ef033a06f438782f50d8e05d49348045004a47bc06a404998420b946179209183900e6044823d01ce03ac00e400183720002010c2a9055d000e15482af000302240008d97000603a464e40038002015c5fc8177046e2794033801d01fe00e4028808702ba1c0c1078183040a36ba000c0db009a00046188003193a03ec01482671b0208d404c825f04ae02b46b386db0dae282c3698ddf0b0209b46b789cd04b601245468de90b3e03b2001c08901b637940008c311b7a32740bb824d083e000c36d8749076608846e6400181b636f40448c9d000237941268122800332740788d11012e27b46b380a30062094c0568d810db600046f4826f1ade00846ef859f058236ba06dc295011211b4233846f0d6a116c5e781e313ca2bbc193408d810e0072044cdd703ce02346ae80db1b8e15fc0448d790c3601340ec8d8d002e375c31d8dd3005607720d9c32f01dd036e0468d5d1b6a0bac6ea8f9b1a81023606d808d03ee05dc1638dd4811b369c0ff808d036605da0ffc0db03ea1c12046cdcf184e02346e340db80ae0ad40fd8da68113042c04480bb009a036c15a805701220a0415b410b9b6a0c3409580ef03fe094c0638269009a09946e88dd3017636fc30e832d1b9e367c1738bf117e6042c6ea41ff861a35746498db503b2363406d82b501f2015c1ca8dbf03fe374c1c386fb0e320a9c6d3862526e907fe34f8dcf040a369a044c61b0112094412a8d8d056a374402b81ff0555022604485fb1ba10ade12a81ff033d0ad6419801c855718b427e4091828a02448ef82ca855314c403e854a847b300460d8a7d003908b61ce8d9481cf039c00e420d82e2027a0a6c109029a3fb20ecc1d500ad067e0cf865d0175017e02f833f01dd055e29881568227142c7eb40ef82260ad411e92bf0f0a1df49c981d905520ad411e937b055e0aac05d8b27009a02ec0b2822d018a149c08992bf16ee11943c686e10f0640ac3c0875b01de2a743728b79041a179c166420d8a8614f4301820d0cb5076615582a9056a02ec15781d9047a38941ad804d0b5d0ad615482ab0563027405d42a9860a0ac429d90c905520b72158c305022613b48c3823c83b328fc0ec811285570aac1828113060617a491f42ab8c36079c3b642a983e60c0a107c03d0489055e03e815682270aa4089800b0479044e154820f22fa0aac19a4077823614cc03b811285574e3480c42a9938e0bf4154807904790aa629d90c9124d0a760d78eee8197032c05d42998c2a02ea047c123011d054e05c808502a50a5602680ba847b08f44e18b8309da0be4966852d16e508f66488a3b169e2dec11e87af12922e0a11ecf8d06b641341c191191645077e091805682f300e4039802482af077c2a54131816a01aa05dc0bb052a04c200cc01925da08f205dd0c9017504c60ab80bb001604c414c82c5214646b40bc4299817629ec16881790176432486c82a881af035c244429781ae154a149c0d70915035606b80d48207035c3b9401d8206007207dc0fb003903fe07f801c8197032c00e4087810e007203ac07500390216042801c8247048c00e427188f20072131c483003903ce079801c81ef03dc00e407f80fe007212fc271003901ce039801c849f0ad400e40c38186007205ec0bd003903c6078801c818b031400e419789ba065a11ac2bb1b79076e11a8f0e82e3098c0ca402b82e20aba010c1db0055006e010801a84970f5c1de424587ae0efa00cc407003108fe1ff8018847b100400c423987720062117c473003108ae1fa8018844f0fdc00c422587e2006210dc3ef003108362e08018810f021c00c4201877600620fcc3f3003101d603a801883d705947f641e186da0a7205dc1eb03c202ec00588d1026107ae0f580ba83c302ec0f081eb8a760e4a0f0c1e10176002c0ec813083c329b405d818b83ce48a205dc25d055202ec27393050f0a1df49c982d081770aa405d81e1031629d417d8b711c49078605d82a905da0b4417d84de8177055c154818b017629d20c5c2a906ce1ea49bd818b055507460e88c7083bf006423f801c83af11f400c4083810600720ccc1991b2503f613c80e181c203f400e4199985a039464c40e7983620cc0738c88805f100c00c819903ae00bc62841d787ba0f8c6274199880600647558c5307be3a8a009c199002507467a583e11e7906fe17186de835706ac1a9830108ae11341ab41ab86a60c041b58463066d041e0e881d7020e3a3a0a4c149020e097c66f4199837e06640d541d783a2041c1268ea483a3330c677824319b50236201808c837711c400c418f8436084209fd07f0b56442409f41518a7602741c640dd995a31ec3f18c9e818b279406290af10f6134c06e8151031e111206ec0c5009a03fc06e806a836b048411f830e835304cc18b418f84fe185c100802282a342bc062816522a606e40a8812304ca277c117415182ca454c95a805681eb36bc3e2865a81bb05940be853302ee00e4079818e81b3) (ReplayFast.packedGroup 6 0x24026800d0001005697480ee8013011c012828b001a002400b880f051e015c00f82090416278c01e80e306ba00540134009803e011c012828b101e0a3c10c8009018603240bb81c12651002601f8047004a0a2c10c828f101e01440148225003e0324994800d002e044c21e80d500120f12028c00d002e092c0238025051e203c014c1a700a200a201fc047004a0a3c01f8176804b0094029800d002e462a012c053007a14cc00f82b3001a005c0338211002a04ac13e802501de0f0403a834f1569014e006801f042209f40704047803e0034023803d01fa0842023c1a3001a005c00f835d042209e4023818900a60382023c01f001a005c1ae82b30346015c0e381c10322009a00bc58b0b0a067a006c017008e00340eb81e6808f00340fc91b5002d010e129802d82e203a200bc00d0456089c00f801700aa00b4020c27901d100b602a8041005a03b4006822700f60282016c017003e0154006822704560104105827b005a184c023404180aa03b4006822700be0a4c0208017003e015402f80ed052600b4006812b00c2184c077822b044e013c021801f001a089c00b8055017e03b4095806104320694059812d00d9017e006822f00aa03b4113805e80db362461180df1a11018611382010192487c326815e80ab005c1348267009a03b4006821b00da0a4a016c017025603b4006821b044e00b402a829300c2099c036c9e50889018600680ed00aa0a4c00f81f9044e08ac00b8219025608e401681a5043601b41058533011600540bf82331f360182036c00d01da0154113801704f2017e0dc921e80ab003411c8017017e03b41158227003e013430d8219025600b40d28533019200543268025243e4d74067827d025a0272023c2af009d010e13b834f012500b61348281005a0106321921e805b0cc40774017803e03b4023801700820034115822704220134137827301ea06e472d802d1e6e34cc63581d31c55005e02186450c7a005a023c01f008e162c0364047808e47540bb404781da03fc0268293008e034400781a6808f003c006821b01da03fc0268293088a146c2858671018e089c0fc805500be011c0308f9b02f5018625593130382018409c82ad1b59017e00680ff009a02ec115858b0b1e09647b04055801a03fc02680bb008208ac13580550b1606e47998f390c3a3cda02ac00d043603b407f804d0526111428c851b04d60d14285804700be069c0e7810e808f146c28591d502fd010600f8041008e063c00b858b0f3236f2023c0550083007c020804701ea005a023c04101f6007c006822b044e013413a826f037200b66fe8c491cee347c71d802d008e04a2020c0fb01fe003c02680bb001a08ac0208d7b1afa18746bf4041801a086c076804d052619c42c5807100824ca408d808b06ba00547f640718b1603b40268293018e0d6c05f800d043646a403885f7009a4a04069812c81ff007c10840fb865e03bc00f821106b6214428a816b0a1e0b2400f804d0bba01b207ac58b0fb5034e0698292817f02fc02681d8817f00341158227003e06e46ef80bf186103b60068227003e03b40ef825f032a0842076c01f001a089c115812301d3082c02b407b8296487a006c00d024601ea06dc5330489022e28d816702850036006807b803e01ec064400d809a0a5c006807b8b160f040c0824a801b00341248176801b01ec298801f048a092c00680410ab643d40df4027804e05da03dc07b03161964914407b803e0322037c0db029e18bc3138f1c808710e4149401f803e095c0d080430b2645441e08705034e01ec014808e803f1c14076825f013e0684021859306ba454400a801f0e0a03b412f809f01160684021859306ba454400a83c101d20384501821b043200940e581c700dd03b638280c701d9005600a8117031103b6014808ba2a2164c02183c106ba1c140d081f700f6022a075c073003903a68be915081cf08bc05d401f8186007a072c1d7017500fe069803e813700fc0698192807f00fc02680c521920a4c01a90c90372375a01fc09b042200fc7b881051f1a07aa04dcf71026a04dc0828f8d0326007c04d803f02e2099c02b82bf040d036e0a78f110c4a3c5204ecced1c563ce437f8f32806b02ec111845b0069012614080e0807700ec05d4045825603ba01cc09d06d5009e0208026805300e402b80450092036c0738199005203a40a281b1035e039407681d707822b2c329884881cb015c0a281af01ca325c642870101ea027415740e9805203ac01c402980ae011401c80bb01ce066406d804901d2051404a81b1035e03ec6b48c891b22066c2cd80290ba226446c584230af603fc1d38665045903fe65987371b2903ee0728621192d03a62fd80e901ca4d5464d40e98596076407440ed855e2122075c64d109103a66b88d69067a3222073c0490072039c2c687da81cf05bc03540db80d60a14424806b00ae01240f880450072066410682790b1a193416580bb035e036c6c38d7100d6016403382830392071459b81590365036e07286251929013e0e1865b017501260248d530192361c1728d952412360a024c0c9008a03946478c8305ca326c9048c8a808b015c02280c900923052022cc1b1842300412081af009e036c0228c1703da0f5206dc1fd07a9013e6188c2b013e306c01c806b009e0a0432981990c42))) (q (q (ReplayFast.packedGroup 6 0x8602a80511b21006e02a8051088e16b41d783dd003636e401080351d7e039c15480d2806b000c2d683af088e0f7410e801b009a014407882691a6e02bc67d40218036111c1ee857700a200d40108cfe80370f742bb8055009a033c12980350036332201ac003083a00cc4ab401b819e094c1ee83af088e16b414080eb01ce111c1ee801b006a0232075c055199a02bc691401b87ba006a073c1e3021e0aba034c58b00d102ee29880be800302ec0004017802e0002072c1070001038e082800081af035c000406f80de000201ac0350001038607e800081bf03ec00040d582020002011c0230001034e07a8000819f038400040cb87160002064c0cf0001030e06480008183030c00040b38166000205ec495000102e67a180008127024c00040b5886a0002058d15d000101b6036800080c30184000405f80be0002053c4a90001025604a8000814b49b4000409d8c4a0002048c2a30001020614f800080f7181400040798bd20002034cfdd0001016e316800080b3117c00040558c5e0002028c629000101363118000808f119c000403d88de000201dc047000100e67ed8000805716d4000402988d20002012c4570001007601e80008037111c154401395120002001c001088e11b400140018002004c273908f003a14cc05f4013804a00e400d835700020b3c34092c9064a425400940258072006c05c40138586006c01c82cf00023d8c3d7904d017243ac1ad8012803b019400d81868027026c8fc400180020094009801d062a27ac29390551f1e12ea00ec681004a0004009807917f60c5a000c001003a0d3c0714025807614cc015801b005227dc0008165009a009404d817e807700a400d84e1007500ae00d8029062200ac123404d803600a48788310807727dc4f38fab062100a60008029169e4bfa014c01b059e2d3c00d82bd0649000602d80390001007600d81268003006c05c801d0002004c1b484650a4a0bcc272853f263e1e0a000c01d000248ec170801306d211945fe8783205610a4009801d06d21194000923b05c22ff43c0904d00760d6c014911905d100ee022803f00aa05f2000c01306d21194292801b0076000419d860306f10076034803f1fd60164009804d09761e0c7c88781003a01a414a81d900a2451c00984bb0f063e44169932b06510146022803f001e00a40288055063205cc18f405980260134232805901ce022202cc013009a12ec3c08465003a01a414a82a100b20ce40ec834106e6014202cc045052a004c06092ef0c060d6c1458055051a016473780d4809b00740348351052a0d940ec921706de01341af4069a2fa02043a5405b8036004c01c831105ae0c5c1b8852508ca12ec3a582a10f060a54185902b03b20c1c02885ef06b24812028c029008a037c02880a68077006c14c80008073097400dc53b2192002c00d805b0719006e01d801b0072004c3c482a88077432401d82b106d100ee00d80390026113c0444039a19200ec01c82b1067500e601d803905620d0a01cc03b0a7607cc01c401b8562039400590c90076004c00d836906d61e2418b401b8076006c29d90c9022d006e072800b2192004c03d8f8905ae13ac00d87bb0121006e864801301ca01ec7c486cd052a002c16b806909d645a4301853d016a111c29882f3003613bc333913b05d20c84848835b21d604fc3ea407b8ebe1df4072800b219201ec16b84eb01234384179407b8ec6002c86480ff0dee004c35582f1002b043400a404d808a00a4097831b01a6029a00dc36900260b8429483b1032e127a009c0eb04ba007414a801b0026084200dc01d052a013404f8013808a004c00d834f057e368a026c28901d6004c062801b0bce477c02680b9069e031490287c10f961cbc83792bf05ae0c2c0b1901a809b08dc0bb80b1021201ea00ec2950121004e04e829500ce017402b8177010604640c6801d036a032c02682450025027614a806700ae020c0358177011e02f40c8401b852a006c07780eb055d006e0bb80eb052a019c02b801b05660abc04e8073038247a204ec295003a03b48c2401b846e037c14a80c501d602e400d801d0196138c847401b852a015c0d8828900ce32bc00d868d0d1602740aa82af014903be0908dbd1b2e08a41218d8123be3792075c29501de019c02b817722a600740758260803705dc041807303f607bc0ae801b1fd9023604680568173044c177401983c602e40a980850232006208bc33b03e60d0a089c35703e60b3a087c07d047d02ee30d8be68027004c05d41078c360a5a082c61b24f9035e30d80d6806b186c01a4039807202ea077c263017502c605880ee81ff054405d40fd8c3606da07dc61b02bd008e30d802281eb186c0d540a5814a02ea076c2310175029e05380ba81c7419c07740e18c36277a06fc29b01dd034e16c80ee8023004407740d18656043a067c61b0711032630d837a8187186c09e40bfa42203ba059c61b06ed027610f80ba8127186c7ca407ba75203ba03ace9d01dd01c619582fe80db186c87240618c364d1a02fc61b26a9015628780ee80a7056c07740518d3603ba026c64d0175011e30d8618807f05ac077403d8c36079a014c37d01dd009e1c080ee804b0dfc07740178bd6051a009c013020e0c3c1f0865302910026000936f001a00240d682448013000400682a88003) (ReplayFast.packedGroup 6 0x5409180c70016040c00380cc802b004403680131d2201bc04880810b02024c55b80df0bbe07c400d40058022000c00080091e12004c30180a50bb21604788801707620054091800500450066748809102ad005e00080a50b023c442c680091e1233741ca8d2b012e00340078269156a0012007c001001e39b2004c01100260022007c0110006004c109821520d2173c2eb87c900461e9c14880a702450036008803300c2004c38787110e921b7405680911d22095c70f857f076a1274972823a8003005c00880210026000406b812300ce00b400e808f00d6007c0ae8d45051203e2003c581156d000600880030002004c006802100f209c4003800f00320d2c9c68768803302ec010400f80060084005853b003207cc4f9800f0021006600880190042002c4c0800f86aa0044010800b0122004c6c380c702062ab2003c0110026001c01085310a6a13bc252811f001e022c0604015800600440108531012214d405387a3205641a401f802709de0302000c0110026003403680210c0602942ec8589255e009400a800104e2009e01380030022024405387a1003212dc53740278006004404880a70f4241348a04025804206ec01d401580060044301806d004200041388091014e1e8c7c8902b094241a400a401da2a6008200dcf151cda3c2466e8e51013200cc12d8fcc8033432401040118022008429d90c900160e32008c0192192004200cc011212a004409d801901b2000c03c8011018a011c27383e48033009c04d81768023004400e8021000614c41ba92290a9a0b8496d807c8023004400bc0210a6201f400e854c8023000c0088059002e038c04440178022000c02c801d068601e40bb9229081a0434212832280230bcc00880190041004629b8017000601641578025003604ec0448bf7046e27940bb8c9d005200346e680b70846108420c8de503c201b40308581007e01d40088053156e1c0c98d825f01bd00a606780c31bc90096001805901ca022200bc531016609c45b58017064500660dd82a88007000c1aa801f1b45005e00e9228800705dc086801706be007c00c8317000614c405d80d1200d000e00180c506d24c241ab4019821a005c1af8351001601741ab811d00960d9200bc00306a2005c18b800b00ba04bc1ab811d02ee043488b84470052009400c836a802f00ac05d802f019e005a017c02f000600ac1a891530246023c02b815d003e0a72017c00300560d44031802d035a044408e402d81ee454c0bb805702d2059c0bc402b805613ac00180c506d204941ab852720721e1483f802d00c64e340a0402d86ae149c81c87831f2204cc299802c8057000c0ab83570a4e40e43c18f91027600ac29981a88057000c0ab83570a4e03140158368805b000c062836906ae149c81c878320561e047d68125017e058c0588185024604c2015c74b017d000e015800321920da2001c02b00160c5c001853106ca007434080bd00fa15240dd836b00f602e405a90b5142500ae1ab803d0a4e460c1b24021803e0abc6d7401f803a007c6f540098b160294004401f803e160c01082030e6e00e2010c01f0b061cdc01c81fd01c1007e016802b049e019401781ad005e017c15780e10d120c3c00f8020805f003c032805d057e4d6c39b805f005600bc01882af01c219a49a481ed061e028404f803b000e09fc08a4031805a4d6c39b8271007500be02f8094805b007401780a3005900be015868903ea017c9ad8023243e0a04027402d8056031c070402b85ee01dc0324021805e008410e805500b602aa010c1d10439006e0448063018a03dc079806700ae05dc0ea8087010601fc039810d02ba454c0be852101b614cc00d80211b9a00ac1d8836917de0c5a015c33317de0b82010c063064a0d5c80f83b1084a05840028ea91a6a076c207870d1ce9006e06a80cb17de0322002c0cf008a033c0158579004207940028217013a006c018802d19c633740068cdb006e1be43c887e304f632d2018c0cf23be094c070402d819e00ac2bc802103ca001410b801b19ee0034067802b0af200840f28005042e0bac1728c8119ae333c6788109006e01c437d8ceb0e320e1c15240058042027401a802d01e6343401680350056010401a802d01e6008401581e50af2033c63e8031039a001413d81291a390106067825323be038402b807f00e603cc0d282eb05ca349c6808d2502ba0532016c0cf23be094c2d6802c806b477c00d810a8057006c8ef810b004202748ef8d630bbe01a48ef8d5b04f6008406791df0056353c0248c828057477c01580f31a0500ae010809d019e477c12985ad005600d4006830900d60a140744035804202748ef801b006900ae010809d23be006c0158035806a38ca015c021019e477c12985ad001a00ac020827b1882010c6088c39180630cc024c0330fbe3f7a021c5ad0c1a010c63d8d131112345a021c7670d9e1b443c886d91fbe0372020c09d1c5a30fc68d8cb1006607a44eb402b819e477c12980408043033c129802123be354a010c0cf04a632242d68021019e477c0214021819e094c8ef80e10af2033c1298021012e07340ea802b010a0bdc74540218036033c1298d05019e094c0798eb08037015400d8021019e094c2ef91df00d2381474782e51d4e482473e4035819e094c024402180a2013401082691bc1)) (q (ReplayFast.packedGroup 1 0x1e41aa8db8800300441aa8011000200840028007003200440018001000a001c66e80091e12004c09182530152003400740078022002403680210026) (ReplayFast.packedGroup 0 0x300420004023805902ad000600180110002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26206 : (runProg 6 (evenMask 217) (s26206,get4 s26206 0) p26206).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [27, 57] [40] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h58 h62 h63 h64 h70 h78 h80 h87 h90 h94 h102 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u62 (R u45 Z3108 45) 62) 63)
  have good : Claims4 f s26206 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4082,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1032,Z5198,Z1032,Z1032⟩,⟨Z1885,(R (R (R Z6715 u16 16) u70 70) u80 80),Z1885,Z1885⟩,⟨(R (R Z2786 u102 102) u126 126),(R Z7425 u94 94),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨Z180,(R Z4504 u124 124),Z180,Z180⟩,⟨(R u87 Z1190 87),Z5320,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2094,(R (R Z6915 u58 58) u70 70),Z2094,Z2094⟩,⟨(R u63 (R u43 Z3005 43) 63),(R (R Z7643 u28 28) u94 94),(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨(R Z404 u80 80),Z4774,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1388,(R Z5482 u102 102),Z1388,Z1388⟩,⟨(R u45 Z2306 45),(R Z7051 u58 58),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3498,(R Z7771 u94 94),Z3498,Z3498⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),Z4931,(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94)⟩,⟨(R u87 Z1612 87),Z5743,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2549 113),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4214,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1083 87),(R Z5219 u124 124),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1961,(R (R (R Z6770 u16 16) u80 80) u94 94),Z1961,Z1961⟩,⟨Z2844,(R Z7457 u94 94),Z2844,Z2844⟩⟩,⟨⟨(R u65 Z232 65),Z4562,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1220,(R Z5374 u102 102),Z1220,Z1220⟩,⟨Z2177,(R Z6933 u70 70),Z2177,Z2177⟩,⟨(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z7667,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z509 u90 90),Z4804,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R (R Z1461 u90 90) u124 124),Z5657,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨Z2329,(R Z7109 u94 94),Z2329,Z2329⟩,⟨Z3564,(R (R Z7790 u64 64) u94 94),Z3564,Z3564⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4960,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1675 u80 80) u94 94),Z5770,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2603 113),(R (R (R Z7351 u16 16) u58 58) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4284 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1109,Z5268,Z1109,Z1109⟩,⟨Z2046,Z6794,Z2046,Z2046⟩,⟨Z2872,Z7507,Z2872,Z2872⟩⟩,⟨⟨Z331,(R Z4624 u102 102),Z331,Z331⟩,⟨Z1239,Z5403,Z1239,Z1239⟩,⟨(R (R u43 Z2225 43) u47 47),(R (R Z6973 u70 70) u94 94),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7686 u64 64),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4856 u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1514 u94 94),(R Z5680 u102 102),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z7182 u16 16) u80 80),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3618,(R Z7826 u64 64),Z3618,Z3618⟩⟩,⟨⟨Z960,Z5006,Z960,Z960⟩,⟨(R Z1780 u102 102),Z5802,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2673,(R (R Z7373 u16 16) u80 80),Z2673,Z2673⟩,Z3873⟩⟩,⟨⟨⟨Z139,Z4356,Z139,Z139⟩,⟨(R (R Z1147 u70 70) u94 94),(R Z5288 u102 102),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z2062,(R Z6850 u94 94),Z2062,Z2062⟩,⟨Z2891,(R Z7569 u94 94),Z2891,Z2891⟩⟩,⟨⟨Z360,(R Z4712 u124 124),Z360,Z360⟩,⟨(R Z1304 u90 90),Z5458,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2246 43),(R (R Z7005 u70 70) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3399,(R (R (R Z7739 u28 28) u58 58) u94 94),Z3399,Z3399⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4880 u102 102) u124 124),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u63 Z1576 63),Z5713,(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u113 Z2511 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3684,(R (R Z7852 u58 58) u64 64),Z3684,Z3684⟩⟩,⟨⟨Z999,(R Z5026 u124 124),Z999,Z999⟩,⟨Z1853,(R Z5847 u124 124),Z1853,Z1853⟩,⟨(R u113 Z2720 113),(R (R Z7392 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4096,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1037,Z5203,Z1037,Z1037⟩,⟨Z1889,(R Z6724 u70 70),Z1889,Z1889⟩,⟨(R u63 Z2804 63),Z7430,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z187,Z4520,Z187,Z187⟩,⟨(R u87 Z1195 87),(R Z5324 u124 124),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R Z2098 u102 102),(R (R (R Z6920 u16 16) u70 70) u80 80),(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨(R u43 Z3019 43),(R Z7648 u28 28),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u65 Z440 65),Z4780,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1395,Z5488,Z1395,Z1395⟩,⟨(R u109 Z2314 109),(R (R Z7060 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3506,(R Z7776 u94 94),Z3506,Z3506⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4937,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R (R Z1647 u28 28) u64 64),Z5754,(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u113 Z2553 113),(R (R Z7335 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4228,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1097,Z5252,Z1097,Z1097⟩,⟨Z1967,(R (R Z6774 u16 16) u80 80),Z1967,Z1967⟩,⟨Z2852,Z7464,Z2852,Z2852⟩⟩,⟨⟨Z251,Z4572,Z251,Z251⟩,⟨Z1227,(R Z5379 u124 124),Z1227,Z1227⟩,⟨Z2203,(R Z6939 u70 70),Z2203,Z2203⟩,⟨(R u62 (R (R Z3183 u58 58) u61 61) 62),(R Z7672 u64 64),(R u62 (R (R Z3183 u58 58) u61 61) 62),(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4810 u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1465 u90 90) u124 124),Z5663,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u45 Z2334 45),(R Z7138 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3574,(R (R Z7795 u64 64) u94 94),Z3574,Z3574⟩⟩,⟨⟨Z883,Z4991,Z883,Z883⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5776 u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2617 113),(R (R (R Z7357 u16 16) u28 28) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4300,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1113,Z5272,Z1113,Z1113⟩,⟨Z2050,(R Z6817 u64 64),Z2050,Z2050⟩,⟨Z2878,(R (R Z7522 u28 28) u94 94),Z2878,Z2878⟩⟩,⟨⟨(R u87 Z336 87),(R Z4636 u102 102),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1244,Z5443,Z1244,Z1244⟩,⟨(R u107 Z2232 107),(R Z6979 u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3325,(R Z7701 u94 94),Z3325,Z3325⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4862,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u26 Z1520 26),(R (R Z5684 u102 102) u124 124),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨Z2482,(R (R Z7255 u28 28) u58 58),Z2482,Z2482⟩,⟨Z3635,Z7834,Z3635,Z3635⟩⟩,⟨⟨(R u87 Z969 87),Z5012,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u43 Z1789 43),(R Z5808 u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2678 u124 124),(R (R Z7379 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3877⟩⟩,⟨⟨⟨Z159,Z4472,Z159,Z159⟩,⟨(R u87 Z1178 87),(R Z5295 u124 124),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2066,(R (R Z6855 u64 64) u94 94),Z2066,Z2066⟩,⟨(R u113 Z2921 113),Z7584,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z369,Z4740,Z369,Z369⟩,⟨(R u26 Z1315 26),Z5464,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2250 43),(R Z7012 u70 70),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3437,(R Z7743 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4891 u124 124),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1584,Z5719,Z1584,Z1584⟩,⟨(R u113 Z2516 113),(R (R Z7308 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3710⟩,⟨⟨Z1008,(R Z5032 u102 102),Z1008,Z1008⟩,⟨Z1861,(R (R Z5965 u16 16) u80 80),Z1861,Z1861⟩,⟨(R u62 Z2748 62),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u62 Z2748 62),(R u62 Z2748 62)⟩,(R Z4020 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4110 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1042,Z5211,Z1042,Z1042⟩,⟨(R u109 Z1930 109),Z6733,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2819,(R Z7442 u58 58),Z2819,Z2819⟩⟩,⟨⟨Z191,Z4534,Z191,Z191⟩,⟨Z1201,Z5358,Z1201,Z1201⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z6924 u16 16) u70 70) u80 80),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R Z3073 u58 58) u64 64),(R Z7654 u94 94),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z475 26),Z4789,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1410,Z5495,Z1410,Z1410⟩,⟨(R u109 Z2320 109),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3524,(R Z7782 u94 94),Z3524,Z3524⟩⟩,⟨⟨(R Z773 u80 80),Z4946,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R Z5758 u124 124),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2557 113),(R (R Z7339 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4235,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1101,Z5258,Z1101,Z1101⟩,⟨(R Z2018 u47 47),(R (R (R Z6778 u16 16) u64 64) u80 80),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R Z2861 u64 64),Z7475,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z271 u14 14),(R Z4580 u124 124),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u87 Z1231 87),Z5386,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u43 Z2213 43),(R Z6943 u70 70),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R Z7676 u58 58),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u107 Z551 107),Z4844,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1471,Z5667,Z1471,Z1471⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z7144 u64 64) u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3591,(R Z7810 u58 58),Z3591,Z3591⟩⟩,⟨⟨Z922,Z4996,Z922,Z922⟩,⟨Z1742,(R Z5790 u102 102),Z1742,Z1742⟩,⟨Z2645,(R (R (R Z7362 u16 16) u80 80) u94 94),Z2645,Z2645⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4329,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1122,Z5278,Z1122,Z1122⟩,⟨Z2054,Z6823,Z2054,Z2054⟩,⟨Z2882,(R Z7533 u94 94),Z2882,Z2882⟩⟩,⟨⟨(R u87 Z345 87),(R Z4664 u124 124),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1254,Z5447,Z1254,Z1254⟩,⟨(R u107 Z2238 107),(R (R (R Z6992 u28 28) u70 70) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3352,(R Z7710 u58 58),Z3352,Z3352⟩⟩,⟨⟨(R Z612 u80 80),(R Z4868 u102 102),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u62 Z1528 62),(R Z5695 u124 124),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R Z2486 u80 80),(R (R Z7294 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3654,(R (R Z7842 u58 58) u64 64),Z3654,Z3654⟩⟩,⟨⟨(R u87 Z980 87),Z5016,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u107 Z1827 107),(R Z5819 u102 102),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2682 49),(R (R Z7384 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3881⟩⟩,⟨⟨⟨Z172,(R Z4484 u102 102),Z172,Z172⟩,⟨(R u87 Z1182 87),Z5303,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2080,(R Z6873 u64 64),Z2080,Z2080⟩,⟨Z2942,(R (R Z7604 u64 64) u94 94),Z2942,Z2942⟩⟩,⟨⟨Z385,Z4745,Z385,Z385⟩,⟨(R (R (R u26 Z1331 26) u28 28) u58 58),Z5468,(R (R (R u26 Z1331 26) u28 28) u58 58),(R (R (R u26 Z1331 26) u28 28) u58 58)⟩,⟨(R u107 Z2270 107),(R (R Z7020 u58 58) u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3463,(R Z7759 u28 28),Z3463,Z3463⟩⟩,⟨⟨(R u109 Z660 109),Z4921,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1599,(R Z5726 u102 102),Z1599,Z1599⟩,⟨(R u113 Z2520 113),(R (R Z7320 u16 16) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3716⟩,⟨⟨Z1019,Z5043,Z1019,Z1019⟩,⟨Z1866,(R (R Z6270 u16 16) u80 80),Z1866,Z1866⟩,⟨Z2757,(R Z7402 u94 94),Z2757,Z2757⟩,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4196,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1071 87),Z5215,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1950,(R (R Z6766 u16 16) u80 80),Z1950,Z1950⟩,⟨(R Z2834 u127 127),(R (R Z7451 u28 28) u58 58),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4544 u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1216,(R Z5365 u102 102),Z1216,Z1216⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z6929 u16 16) u70 70) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R (R Z3078 u28 28) u58 58) u64 64),(R (R Z7658 u58 58) u94 94),(R (R (R Z3078 u28 28) u58 58) u64 64),(R (R (R Z3078 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4796 u124 124),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1445,(R Z5503 u124 124),Z1445,Z1445⟩,⟨(R u109 Z2325 109),Z7078,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3546,(R (R Z7786 u64 64) u94 94),Z3546,Z3546⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4956,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1669,(R Z5764 u102 102),Z1669,Z1669⟩,⟨(R u49 Z2579 49),(R (R (R Z7343 u16 16) u28 28) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4244 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1105,Z5262,Z1105,Z1105⟩,⟨Z2032,Z6786,Z2032,Z2032⟩,⟨Z2867,(R (R Z7488 u58 58) u64 64),Z2867,Z2867⟩⟩,⟨⟨(R Z323 u23 23),Z4604,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1235 87),(R Z5392 u102 102),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u43 Z2218 43),(R (R Z6962 u70 70) u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R Z7681 u64 64),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4851 u102 102),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1491 u61 61),Z5674,(R Z1491 u61 61),(R Z1491 u61 61)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7173 u16 16) u80 80),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3613,(R Z7816 u64 64),Z3613,Z3613⟩⟩,⟨⟨(R Z933 u90 90),Z5002,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1772,Z5796,Z1772,Z1772⟩,⟨Z2650,(R (R (R Z7366 u16 16) u80 80) u94 94),Z2650,Z2650⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4340 u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1142 u70 70) u94 94),(R Z5282 u124 124),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z2058,(R Z6840 u28 28),Z2058,Z2058⟩,⟨Z2886,(R (R Z7538 u64 64) u94 94),Z2886,Z2886⟩⟩,⟨⟨Z354,(R Z4684 u124 124),Z354,Z354⟩,⟨Z1293,Z5454,Z1293,Z1293⟩,⟨Z2242,(R (R Z7001 u70 70) u94 94),Z2242,Z2242⟩,⟨Z3373,(R (R Z7733 u28 28) u94 94),Z3373,Z3373⟩⟩,⟨⟨(R Z616 u80 80),(R Z4873 u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u62 (R u26 Z1537 26) 62),Z5708,(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R u113 Z2507 113),(R (R (R Z7298 u16 16) u80 80) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3677,(R Z7847 u64 64),Z3677,Z3677⟩⟩,⟨⟨Z992,Z5022,Z992,Z992⟩,⟨Z1838,(R (R Z5825 u102 102) u124 124),Z1838,Z1838⟩,⟨(R u113 Z2708 113),(R (R Z7388 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3885⟩⟩,⟨⟨⟨Z176,Z4496,Z176,Z176⟩,⟨(R u87 Z1186 87),Z5316,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2084,(R (R (R Z6885 u16 16) u70 70) u80 80),Z2084,Z2084⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7629 u64 64),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z4768,(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨(R Z1381 u28 28),Z5475,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 Z2277 107),(R Z7027 u70 70),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3488,(R (R Z7764 u28 28) u58 58),Z3488,Z3488⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z4927,(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1604,(R Z5735 u124 124),Z1604,Z1604⟩,⟨(R u49 Z2526 49),(R (R Z7326 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3733⟩,⟨⟨Z1028,(R Z5051 u124 124),Z1028,Z1028⟩,⟨Z1879,(R (R (R Z6292 u16 16) u64 64) u80 80),Z1879,Z1879⟩,⟨(R Z2782 u126 126),(R Z7414 u94 94),(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4084,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1033,Z5199,Z1033,Z1033⟩,⟨Z1886,(R Z6716 u70 70),Z1886,Z1886⟩,⟨Z2787,Z7426,Z2787,Z2787⟩⟩,⟨⟨Z184,Z4514,Z184,Z184⟩,⟨(R u87 Z1191 87),Z5321,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2095,(R (R (R Z6917 u16 16) u70 70) u80 80),Z2095,Z2095⟩,⟨(R u43 Z3009 43),(R Z7644 u28 28),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),(R Z4776 u102 102),(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨Z1389,(R Z5483 u102 102),Z1389,Z1389⟩,⟨(R u45 Z2308 45),(R (R Z7053 u16 16) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3500,(R Z7772 u94 94),Z3500,Z3500⟩⟩,⟨⟨Z724,Z4932,Z724,Z724⟩,⟨(R u87 Z1615 87),(R Z5744 u124 124),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2550 113),(R (R Z7332 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4216,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1093,Z5247,Z1093,Z1093⟩,⟨Z1962,(R (R Z6771 u16 16) u80 80),Z1962,Z1962⟩,⟨Z2846,(R Z7458 u94 94),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z237 65),Z4564,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1221,Z5375,Z1221,Z1221⟩,⟨(R Z2178 u58 58),(R Z6934 u70 70),(R Z2178 u58 58),(R Z2178 u58 58)⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z7668,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z512,(R Z4805 u102 102),Z512,Z512⟩,⟨(R (R Z1462 u90 90) u124 124),Z5658,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u45 Z2330 45),(R Z7117 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3566,(R Z7791 u94 94),Z3566,Z3566⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4961,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1676 u80 80),(R Z5771 u124 124),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u113 Z2604 113),(R (R (R (R Z7353 u16 16) u28 28) u80 80) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4288,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1110,(R Z5269 u102 102),Z1110,Z1110⟩,⟨Z2047,(R Z6796 u28 28),Z2047,Z2047⟩,⟨Z2874,Z7508,Z2874,Z2874⟩⟩,⟨⟨(R u87 Z332 87),(R Z4628 u102 102),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1241,(R Z5405 u124 124),Z1241,Z1241⟩,⟨(R u107 Z2228 107),(R Z6975 u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R Z7687 u58 58) u64 64),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4859,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R Z1515 u94 94),(R Z5681 u102 102),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z7186 u16 16) u58 58) u80 80),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3619,(R Z7829 u64 64),Z3619,Z3619⟩⟩,⟨⟨(R Z962 u23 23),Z5007,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1781,Z5803,Z1781,Z1781⟩,⟨(R Z2675 u124 124),(R (R (R Z7375 u16 16) u58 58) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3874⟩⟩,⟨⟨⟨Z141,(R Z4358 u124 124),Z141,Z141⟩,⟨(R u87 Z1175 87),(R (R Z5289 u102 102) u124 124),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2063,(R Z6851 u94 94),Z2063,Z2063⟩,⟨Z2892,Z7574,Z2892,Z2892⟩⟩,⟨⟨Z363,Z4734,Z363,Z363⟩,⟨(R Z1305 u90 90),Z5459,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u43 Z2247 43),(R (R Z7006 u70 70) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3432,(R (R (R Z7740 u28 28) u64 64) u94 94),Z3432,Z3432⟩⟩,⟨⟨(R u45 Z634 45),(R Z4886 u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1578,(R Z5714 u124 124),Z1578,Z1578⟩,⟨(R u113 Z2512 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3688⟩,⟨⟨Z1001,(R Z5029 u102 102),Z1001,Z1001⟩,⟨Z1856,(R Z5854 u124 124),Z1856,Z1856⟩,⟨(R u113 Z2725 113),(R (R (R Z7393 u16 16) u58 58) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4104,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1038,Z5204,Z1038,Z1038⟩,⟨Z1890,(R Z6727 u70 70),Z1890,Z1890⟩,⟨(R Z2810 u23 23),Z7431,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z188,(R Z4524 u102 102),Z188,Z188⟩,⟨(R u87 Z1196 87),Z5352,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R Z2099 u102 102),(R (R (R Z6921 u16 16) u70 70) u80 80),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨(R u107 Z3041 107),(R (R Z7650 u28 28) u58 58),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4781 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1407,Z5490,Z1407,Z1407⟩,⟨(R u109 Z2315 109),(R (R Z7062 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3517,(R Z7777 u94 94),Z3517,Z3517⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z4941,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z5755,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2554 113),(R (R Z7336 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4232,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1098,Z5253,Z1098,Z1098⟩,⟨Z1996,(R (R Z6775 u16 16) u80 80),Z1996,Z1996⟩,⟨Z2853,(R Z7467 u64 64),Z2853,Z2853⟩⟩,⟨⟨Z263,Z4574,Z263,Z263⟩,⟨(R u87 Z1228 87),(R Z5382 u102 102),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2204,(R Z6940 u70 70),Z2204,Z2204⟩,⟨(R (R u62 (R Z3184 u58 58) 62) u64 64),Z7673,(R (R u62 (R Z3184 u58 58) 62) u64 64),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩⟩,⟨⟨(R u107 Z545 107),Z4838,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1466,(R Z5664 u102 102),Z1466,Z1466⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7139 u94 94),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3575,(R (R (R Z7796 u58 58) u64 64) u94 94),Z3575,Z3575⟩⟩,⟨⟨(R u26 Z894 26),Z4992,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5779,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2626,(R (R (R Z7358 u16 16) u28 28) u80 80),Z2626,Z2626⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4304 u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1114,Z5273,Z1114,Z1114⟩,⟨Z2051,(R Z6819 u28 28),Z2051,Z2051⟩,⟨Z2879,(R Z7525 u28 28),Z2879,Z2879⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z4640 u102 102) u124 124),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1246,Z5444,Z1246,Z1246⟩,⟨(R u107 Z2234 107),(R (R Z6980 u58 58) u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3328,(R (R Z7703 u58 58) u94 94),Z3328,Z3328⟩⟩,⟨⟨Z594,Z4863,Z594,Z594⟩,⟨(R u62 Z1523 62),(R Z5690 u124 124),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R Z2483 u80 80),(R (R Z7263 u58 58) u94 94),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3639,(R Z7836 u64 64),Z3639,Z3639⟩⟩,⟨⟨Z970,(R Z5013 u102 102),Z970,Z970⟩,⟨(R u107 Z1815 107),(R Z5811 u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2679 u124 124),(R (R (R Z7381 u16 16) u58 58) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3878⟩⟩,⟨⟨⟨Z160,Z4474,Z160,Z160⟩,⟨(R u87 Z1179 87),Z5298,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2067,(R Z6862 u64 64),Z2067,Z2067⟩,⟨(R u113 Z2924 113),(R (R Z7588 u28 28) u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z372,Z4741,Z372,Z372⟩,⟨(R u26 Z1324 26),(R Z5465 u102 102),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u43 Z2251 43),(R (R Z7014 u58 58) u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3439,(R Z7745 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4894,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u63 Z1585 63),Z5721,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u113 Z2517 113),(R (R (R Z7311 u16 16) u80 80) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3712⟩,⟨⟨Z1016,(R (R Z5033 u102 102) u124 124),Z1016,Z1016⟩,⟨Z1862,(R (R Z6245 u16 16) u80 80),Z1862,Z1862⟩,⟨(R u62 Z2749 62),(R (R (R (R Z7397 u16 16) u58 58) u64 64) u80 80),(R u62 Z2749 62),(R u62 Z2749 62)⟩,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4111 u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1063 u23 23),Z5212,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u109 Z1931 109),Z6736,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u87 Z2820 87),(R Z7445 u28 28),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z192,Z4536,Z192,Z192⟩,⟨Z1212,(R Z5360 u124 124),Z1212,Z1212⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R (R Z6926 u16 16) u70 70) u80 80),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R (R (R Z3074 u28 28) u58 58) u64 64),(R Z7655 u94 94),(R (R (R Z3074 u28 28) u58 58) u64 64),(R (R (R Z3074 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z479 26),(R Z4791 u102 102),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1411,(R Z5496 u124 124),Z1411,Z1411⟩,⟨(R u109 Z2321 109),Z7068,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3525,(R Z7783 u94 94),Z3525,Z3525⟩⟩,⟨⟨(R Z774 u80 80),Z4947,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1656,(R Z5761 u102 102),Z1656,Z1656⟩,⟨(R u113 Z2558 113),(R (R Z7340 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4236,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1102,Z5259,Z1102,Z1102⟩,⟨(R Z2020 u47 47),Z6779,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R Z2864 u64 64),Z7476,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z273 u14 14),(R Z4592 u102 102),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u87 Z1232 87),(R Z5387 u124 124),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u43 Z2214 43),(R (R Z6945 u64 64) u70 70),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R u63 (R Z3236 u47 47) 63) u64 64),(R Z7677 u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩,⟨⟨(R u107 Z554 107),Z4845,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1477,Z5668,Z1477,Z1477⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7151 u64 64),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3593,(R Z7811 u64 64),Z3593,Z3593⟩⟩,⟨⟨(R Z930 u90 90),Z4997,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1754,(R Z5791 u102 102),Z1754,Z1754⟩,⟨Z2646,(R (R (R Z7363 u16 16) u80 80) u94 94),Z2646,Z2646⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4330,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1125,Z5279,Z1125,Z1125⟩,⟨Z2055,Z6824,Z2055,Z2055⟩,⟨Z2883,(R Z7534 u94 94),Z2883,Z2883⟩⟩,⟨⟨(R u87 Z346 87),Z4673,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u26 Z1255 26),Z5448,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u107 Z2239 107),(R (R Z6993 u28 28) u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3353,(R Z7716 u58 58),Z3353,Z3353⟩⟩,⟨⟨(R Z613 u80 80),Z4870,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u26 Z1530 26),Z5698,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u49 Z2495 49),(R (R Z7295 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3656,Z7843,Z3656,Z3656⟩⟩,⟨⟨Z986,Z5017,Z986,Z986⟩,⟨(R u107 Z1828 107),(R (R Z5820 u102 102) u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2687 49),(R (R Z7385 u16 16) u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3882⟩⟩,⟨⟨⟨Z173,Z4488,Z173,Z173⟩,⟨(R u87 Z1183 87),(R Z5304 u124 124),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2081,Z6874,Z2081,Z2081⟩,⟨(R (R Z2993 u124 124) u126 126),Z7608,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z386,Z4746,Z386,Z386⟩,⟨(R (R (R u26 Z1333 26) u28 28) u58 58),Z5469,(R (R (R u26 Z1333 26) u28 28) u58 58),(R (R (R u26 Z1333 26) u28 28) u58 58)⟩,⟨(R u107 Z2272 107),(R (R Z7021 u64 64) u70 70),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3464,(R (R Z7761 u28 28) u58 58),Z3464,Z3464⟩⟩,⟨⟨(R u109 Z663 109),Z4922,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u87 Z1600 87),(R Z5727 u102 102),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u113 Z2521 113),(R (R Z7321 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3719⟩,⟨⟨Z1021,(R Z5044 u124 124),Z1021,Z1021⟩,⟨Z1874,(R (R Z6272 u16 16) u80 80),Z1874,Z1874⟩,⟨Z2764,Z7406,Z2764,Z2764⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4208,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1072 87),Z5216,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1955,(R (R Z6767 u16 16) u80 80),Z1955,Z1955⟩,⟨Z2840,(R (R Z7452 u28 28) u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u1 Z206 1),Z4556,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1217,Z5367,Z1217,Z1217⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R (R Z6930 u16 16) u58 58) u70 70) u80 80),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u109 Z3150 109),(R (R Z7659 u64 64) u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u78 Z498 78),Z4801,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1447,Z5653,Z1447,Z1447⟩,⟨(R u109 Z2326 109),Z7079,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3547,(R Z7787 u94 94),Z3547,Z3547⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4957,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1672 u80 80) u94 94),(R (R Z5765 u102 102) u124 124),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u49 Z2588 49),(R (R (R Z7344 u16 16) u80 80) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4268,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1106,Z5263,Z1106,Z1106⟩,⟨Z2035,Z6788,Z2035,Z2035⟩,⟨Z2868,(R Z7500 u64 64),Z2868,Z2868⟩⟩,⟨⟨Z328,Z4608,Z328,Z328⟩,⟨(R u87 Z1236 87),(R Z5393 u102 102),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u43 Z2222 43),(R Z6967 u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),Z7682,(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z565,Z4853,Z565,Z565⟩,⟨Z1506,Z5675,Z1506,Z1506⟩,⟨Z2435,(R (R Z7177 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3614,Z7819,Z3614,Z3614⟩⟩,⟨⟨(R Z934 u90 90),Z5003,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1773,Z5797,Z1773,Z1773⟩,⟨Z2651,(R (R (R (R Z7368 u16 16) u58 58) u80 80) u94 94),Z2651,Z2651⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4344,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1143 u94 94),(R Z5285 u102 102),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2059,(R Z6843 u28 28),Z2059,Z2059⟩,⟨Z2888,(R Z7545 u64 64),Z2888,Z2888⟩⟩,⟨⟨Z356,Z4696,Z356,Z356⟩,⟨Z1296,Z5455,Z1296,Z1296⟩,⟨(R u43 Z2243 43),(R (R Z7002 u70 70) u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3375,(R (R Z7734 u28 28) u94 94),Z3375,Z3375⟩⟩,⟨⟨(R Z617 u80 80),(R Z4877 u102 102),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1572,(R Z5709 u102 102),Z1572,Z1572⟩,⟨(R u113 Z2508 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3680,(R (R Z7848 u58 58) u64 64),Z3680,Z3680⟩⟩,⟨⟨Z993,Z5023,Z993,Z993⟩,⟨Z1847,(R Z5828 u102 102),Z1847,Z1847⟩,⟨(R u113 Z2712 113),(R (R Z7389 u16 16) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3886⟩⟩,⟨⟨⟨Z177,Z4498,Z177,Z177⟩,⟨(R u87 Z1187 87),Z5317,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2085,(R Z6886 u70 70),Z2085,Z2085⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7634 u94 94),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z4769,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨(R Z1383 u28 28),Z5477,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2298 45),(R Z7031 u70 70),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3489,(R (R Z7765 u28 28) u64 64),Z3489,Z3489⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z4928,(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨(R u87 Z1606 87),Z5738,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u49 Z2528 49),(R (R Z7327 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3735⟩,⟨⟨Z1029,Z5193,Z1029,Z1029⟩,⟨Z1882,(R (R Z6561 u28 28) u58 58),Z1882,Z1882⟩,⟨(R Z2783 u102 102),Z7419,(R Z2783 u102 102),(R Z2783 u102 102)⟩,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4090 u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1035,(R Z5200 u102 102),Z1035,Z1035⟩,⟨Z1887,(R Z6719 u70 70),Z1887,Z1887⟩,⟨(R u63 Z2795 63),Z7427,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z185,Z4516,Z185,Z185⟩,⟨(R u87 Z1193 87),Z5322,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R Z2096 u102 102),(R (R (R Z6918 u16 16) u70 70) u80 80),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R u43 Z3015 43),(R Z7646 u28 28),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u65 Z434 65),Z4778,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1391,(R Z5484 u102 102),Z1391,Z1391⟩,⟨(R u45 Z2310 45),(R (R Z7056 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3501,(R (R Z7774 u58 58) u94 94),Z3501,Z3501⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4933,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1625,(R Z5747 u124 124),Z1625,Z1625⟩,⟨(R u113 Z2551 113),(R (R (R Z7333 u16 16) u28 28) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4220,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1095,Z5248,Z1095,Z1095⟩,⟨Z1964,(R (R Z6772 u16 16) u80 80),Z1964,Z1964⟩,⟨Z2847,(R (R Z7459 u58 58) u94 94),Z2847,Z2847⟩⟩,⟨⟨(R u65 Z239 65),Z4568,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1222 u23 23),Z5376,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2201,(R (R Z6937 u70 70) u94 94),Z2201,Z2201⟩,⟨(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),Z7669,(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u43 Z519 43),Z4806,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1463 u90 90) u124 124),Z5659,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u45 Z2331 45),(R Z7126 u58 58),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3570,(R (R Z7792 u58 58) u94 94),Z3570,Z3570⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4962,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1677 u80 80) u94 94),Z5774,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u113 Z2614 113),(R (R (R Z7354 u16 16) u28 28) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3828⟩⟩,⟨⟨⟨Z88,Z4292,Z88,Z88⟩,⟨Z1111,Z5270,Z1111,Z1111⟩,⟨Z2048,Z6801,Z2048,Z2048⟩,⟨Z2876,(R Z7511 u64 64),Z2876,Z2876⟩⟩,⟨⟨(R u87 Z334 87),(R Z4630 u102 102),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1242,(R Z5409 u124 124),Z1242,Z1242⟩,⟨(R u107 Z2229 107),(R Z6977 u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3321,(R (R Z7695 u28 28) u58 58),Z3321,Z3321⟩⟩,⟨⟨(R Z589 u28 28),(R Z4860 u102 102),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R Z1516 u94 94),(R Z5682 u102 102),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z7200 u58 58),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3620,(R (R Z7832 u58 58) u64 64),Z3620,Z3620⟩⟩,⟨⟨(R u87 Z967 87),Z5008,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R Z1782 u102 102),(R Z5804 u124 124),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R Z2676 u124 124),(R (R (R Z7376 u16 16) u64 64) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3875⟩⟩,⟨⟨⟨Z150,(R Z4360 u124 124),Z150,Z150⟩,⟨(R u87 Z1176 87),Z5292,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2064,(R Z6852 u94 94),Z2064,Z2064⟩,⟨Z2893,(R Z7577 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z365,Z4735,Z365,Z365⟩,⟨(R u26 Z1312 26),Z5460,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u43 Z2248 43),(R (R (R Z7007 u58 58) u70 70) u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3433,(R Z7741 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4889,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u63 Z1579 63),(R Z5717 u102 102),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u113 Z2513 113),(R (R (R Z7305 u16 16) u58 58) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3707⟩,⟨⟨Z1002,(R Z5030 u102 102),Z1002,Z1002⟩,⟨Z1858,(R Z5857 u124 124),Z1858,Z1858⟩,⟨(R u113 Z2726 113),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4108,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1040,(R Z5205 u124 124),Z1040,Z1040⟩,⟨(R u45 Z1892 45),(R (R Z6729 u58 58) u70 70),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2816,(R Z7433 u64 64),Z2816,Z2816⟩⟩,⟨⟨Z189,Z4528,Z189,Z189⟩,⟨(R u87 Z1198 87),(R Z5355 u102 102),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2100,(R (R (R (R Z6922 u16 16) u28 28) u70 70) u80 80),Z2100,Z2100⟩,⟨(R u107 Z3045 107),(R Z7652 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z459,Z4784,Z459,Z459⟩,⟨Z1408,(R Z5491 u124 124),Z1408,Z1408⟩,⟨(R u109 Z2316 109),(R (R Z7065 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3519,(R Z7778 u94 94),Z3519,Z3519⟩⟩,⟨⟨(R Z750 u47 47),Z4942,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5756,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2555 113),(R (R Z7337 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4233,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1099,Z5254,Z1099,Z1099⟩,⟨Z2006,(R (R Z6776 u16 16) u80 80),Z2006,Z2006⟩,⟨Z2856,Z7471,Z2856,Z2856⟩⟩,⟨⟨(R Z268 u14 14),Z4576,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u87 Z1229 87),Z5383,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2206,(R Z6941 u70 70),Z2206,Z2206⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),Z7674,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u107 Z547 107),Z4839,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1467,Z5665,Z1467,Z1467⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7140 u94 94),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3578,(R Z7802 u64 64),Z3578,Z3578⟩⟩,⟨⟨Z906,Z4993,Z906,Z906⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5780 u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2628,(R (R (R (R Z7360 u16 16) u28 28) u58 58) u80 80),Z2628,Z2628⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4326,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1115,(R Z5274 u124 124),Z1115,Z1115⟩,⟨Z2052,(R Z6820 u94 94),Z2052,Z2052⟩,⟨Z2880,(R Z7526 u28 28),Z2880,Z2880⟩⟩,⟨⟨(R u87 Z342 87),Z4652,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1247,Z5445,Z1247,Z1247⟩,⟨(R u107 Z2235 107),(R (R Z6981 u64 64) u70 70),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3339,(R (R Z7704 u64 64) u94 94),Z3339,Z3339⟩⟩,⟨⟨Z605,Z4864,Z605,Z605⟩,⟨(R u26 Z1524 26),Z5693,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R Z2484 u80 80),(R (R Z7264 u64 64) u94 94),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3652,Z7837,Z3652,Z3652⟩⟩,⟨⟨Z971,Z5014,Z971,Z971⟩,⟨(R u107 Z1818 107),(R Z5817 u102 102),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2680 u124 124),(R (R (R Z7382 u16 16) u64 64) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3879⟩⟩,⟨⟨⟨Z161,Z4476,Z161,Z161⟩,⟨(R u87 Z1180 87),Z5299,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2068,Z6869,Z2068,Z2068⟩,⟨(R u113 Z2928 113),(R Z7599 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4743 u102 102),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R (R u26 Z1329 26) u28 28) u58 58),Z5466,(R (R (R u26 Z1329 26) u28 28) u58 58),(R (R (R u26 Z1329 26) u28 28) u58 58)⟩,⟨(R u43 Z2252 43),(R (R Z7015 u64 64) u70 70),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3460,(R (R Z7746 u28 28) u58 58),Z3460,Z3460⟩⟩,⟨⟨(R u109 Z657 109),(R Z4895 u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u63 Z1588 63),(R Z5722 u124 124),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u113 Z2518 113),(R (R Z7316 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3713⟩,⟨⟨Z1017,(R Z5039 u124 124),Z1017,Z1017⟩,⟨Z1863,(R (R (R Z6257 u16 16) u80 80) u94 94),Z1863,Z1863⟩,⟨(R u62 Z2751 62),Z7399,(R u62 Z2751 62),(R u62 Z2751 62)⟩,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4112 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1065 u23 23),Z5213,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1944,(R (R Z6764 u16 16) u80 80),Z1944,Z1944⟩,⟨(R u87 Z2823 87),(R Z7447 u28 28),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z193,Z4540,Z193,Z193⟩,⟨Z1213,Z5363,Z1213,Z1213⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R (R Z6927 u16 16) u70 70) u80 80),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R (R (R Z3075 u28 28) u58 58) u64 64),(R Z7656 u94 94),(R (R (R Z3075 u28 28) u58 58) u64 64),(R (R (R Z3075 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z486 78),Z4792,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1412,Z5499,Z1412,Z1412⟩,⟨(R u109 Z2323 109),(R Z7073 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3528,(R Z7784 u94 94),Z3528,Z3528⟩⟩,⟨⟨(R Z775 u80 80),Z4954,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1658,(R Z5762 u102 102),Z1658,Z1658⟩,⟨Z2574,(R (R (R Z7341 u16 16) u58 58) u80 80),Z2574,Z2574⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4240,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1103,(R Z5260 u102 102),Z1103,Z1103⟩,⟨(R Z2021 u47 47),Z6781,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R Z2865 u64 64),Z7479,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z300,Z4596,Z300,Z300⟩,⟨(R u87 Z1233 87),(R Z5390 u102 102),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u43 Z2216 43),(R (R Z6950 u70 70) u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),Z7678,(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4846 u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1489 u61 61),(R Z5669 u124 124),(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7157 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3595,(R Z7813 u58 58),Z3595,Z3595⟩⟩,⟨⟨(R Z931 u90 90),Z4998,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1755,(R Z5792 u102 102),Z1755,Z1755⟩,⟨Z2647,(R (R (R Z7364 u16 16) u80 80) u94 94),Z2647,Z2647⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4331,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1128,Z5280,Z1128,Z1128⟩,⟨Z2056,Z6825,Z2056,Z2056⟩,⟨Z2884,(R Z7535 u94 94),Z2884,Z2884⟩⟩,⟨⟨Z348,Z4675,Z348,Z348⟩,⟨(R u26 Z1258 26),Z5449,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R u107 Z2240 107),(R (R Z6997 u28 28) u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3357,(R Z7729 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R Z614 u80 80),Z4871,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u62 (R u26 Z1532 26) 62),(R Z5699 u124 124),(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u49 Z2505 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3672,(R Z7844 u58 58),Z3672,Z3672⟩⟩,⟨⟨Z989,(R Z5018 u124 124),Z989,Z989⟩,⟨Z1833,(R Z5823 u102 102),Z1833,Z1833⟩,⟨(R u49 Z2688 49),(R (R (R Z7386 u16 16) u58 58) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3883⟩⟩,⟨⟨⟨Z174,Z4492,Z174,Z174⟩,⟨(R u87 Z1184 87),(R Z5307 u124 124),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2082,(R Z6877 u64 64),Z2082,Z2082⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z7617 u64 64),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z389,Z4747,Z389,Z389⟩,⟨Z1360,(R Z5470 u124 124),Z1360,Z1360⟩,⟨(R u107 Z2273 107),(R Z7023 u70 70),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3465,(R (R Z7762 u28 28) u64 64),Z3465,Z3465⟩⟩,⟨⟨(R u109 Z664 109),Z4925,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1601,(R Z5728 u102 102),Z1601,Z1601⟩,⟨(R u49 Z2523 49),(R (R (R Z7323 u16 16) u80 80) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3721⟩,⟨⟨Z1026,Z5047,Z1026,Z1026⟩,⟨Z1875,(R (R (R Z6286 u16 16) u58 58) u80 80),Z1875,Z1875⟩,⟨Z2773,Z7407,Z2773,Z2773⟩,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4210,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1076,Z5217,Z1076,Z1076⟩,⟨Z1956,(R (R Z6768 u16 16) u80 80),Z1956,Z1956⟩,⟨Z2841,(R Z7453 u94 94),Z2841,Z2841⟩⟩,⟨⟨(R u1 Z207 1),(R Z4558 u102 102),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1218,(R Z5370 u124 124),Z1218,Z1218⟩,⟨Z2155,(R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80),Z2155,Z2155⟩,⟨(R u109 Z3151 109),Z7663,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z500,Z4802,Z500,Z500⟩,⟨Z1456,Z5654,Z1456,Z1456⟩,⟨(R u109 Z2327 109),(R Z7086 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3551,(R Z7788 u94 94),Z3551,Z3551⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4958 u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1673 u94 94),Z5768,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u49 Z2591 49),(R (R Z7345 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4270,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1107,Z5264,Z1107,Z1107⟩,⟨Z2043,Z6789,Z2043,Z2043⟩,⟨Z2869,(R Z7502 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u87 Z329 87),(R Z4610 u124 124),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1237 87),(R (R Z5394 u102 102) u124 124),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u43 Z2223 43),(R (R Z6970 u64 64) u70 70),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R Z7683 u58 58),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z567,Z4854,Z567,Z567⟩,⟨Z1507,Z5676,Z1507,Z1507⟩,⟨(R (R Z2456 u47 47) u64 64),(R (R (R Z7178 u16 16) u28 28) u80 80),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3615,(R Z7822 u64 64),Z3615,Z3615⟩⟩,⟨⟨(R Z958 u23 23),(R Z5004 u102 102),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R Z1778 u102 102),Z5798,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2661,(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),Z2661,Z2661⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4346,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1145 u70 70) u94 94),(R Z5286 u102 102),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z2060,(R Z6848 u94 94),Z2060,Z2060⟩,⟨Z2889,Z7552,Z2889,Z2889⟩⟩,⟨⟨Z357,(R Z4698 u124 124),Z357,Z357⟩,⟨Z1299,(R Z5456 u102 102),Z1299,Z1299⟩,⟨(R u43 Z2244 43),(R (R Z7003 u70 70) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3378,(R (R Z7736 u28 28) u94 94),Z3378,Z3378⟩⟩,⟨⟨Z618,(R Z4878 u102 102),Z618,Z618⟩,⟨Z1573,Z5711,Z1573,Z1573⟩,⟨(R u113 Z2509 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3682,(R Z7850 u64 64),Z3682,Z3682⟩⟩,⟨⟨Z995,Z5024,Z995,Z995⟩,⟨Z1849,(R (R Z5832 u102 102) u124 124),Z1849,Z1849⟩,⟨(R u113 Z2713 113),(R (R (R Z7390 u16 16) u58 58) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3984⟩⟩,⟨⟨⟨Z178,Z4500,Z178,Z178⟩,⟨(R u87 Z1188 87),Z5318,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2092,(R (R Z6892 u70 70) u94 94),Z2092,Z2092⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7636,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z402 u70 70),Z4772,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R Z1384 u28 28),(R Z5478 u124 124),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2299 45),(R (R Z7032 u58 58) u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3491,(R (R Z7767 u28 28) u64 64),Z3491,Z3491⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(R Z4929 u102 102),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94)⟩,⟨(R u87 Z1609 87),Z5739,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u49 Z2529 49),(R (R Z7328 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3739⟩,⟨⟨Z1030,Z5196,Z1030,Z1030⟩,⟨Z1883,(R (R Z6565 u28 28) u64 64),Z1883,Z1883⟩,⟨(R (R Z2784 u102 102) u126 126),(R Z7422 u64 64),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩,Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4092 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1036,Z5202,Z1036,Z1036⟩,⟨Z1888,(R (R Z6722 u70 70) u94 94),Z1888,Z1888⟩,⟨(R u63 Z2801 63),Z7429,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z186,Z4518,Z186,Z186⟩,⟨(R u87 Z1194 87),Z5323,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R Z2097 u102 102),(R (R (R Z6919 u16 16) u70 70) u80 80),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R u63 (R u43 Z3018 43) 63),(R Z7647 u28 28),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4779,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1394,(R (R Z5485 u102 102) u124 124),Z1394,Z1394⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R Z7059 u16 16) u80 80) u94 94),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3505,(R (R Z7775 u64 64) u94 94),Z3505,Z3505⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z4934 u124 124),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1627,(R Z5753 u102 102),Z1627,Z1627⟩,⟨(R u113 Z2552 113),(R (R (R Z7334 u16 16) u80 80) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3761⟩⟩,⟨⟨⟨Z35,(R Z4224 u102 102),Z35,Z35⟩,⟨Z1096,(R Z5250 u102 102),Z1096,Z1096⟩,⟨Z1965,(R (R Z6773 u16 16) u80 80),Z1965,Z1965⟩,⟨Z2850,(R (R Z7460 u64 64) u94 94),Z2850,Z2850⟩⟩,⟨⟨(R Z244 u70 70),Z4570,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R Z1223 u23 23),Z5378,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2202,(R Z6938 u70 70),Z2202,Z2202⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z7671 u58 58),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u43 Z522 43),Z4807,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1464 u124 124),(R Z5660 u124 124),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z7135 u28 28) u58 58),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3572,(R (R Z7793 u64 64) u94 94),Z3572,Z3572⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4963 u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5775,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2616 113),(R (R (R Z7356 u16 16) u28 28) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4296,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1112,Z5271,Z1112,Z1112⟩,⟨Z2049,(R Z6809 u94 94),Z2049,Z2049⟩,⟨Z2877,(R Z7520 u58 58),Z2877,Z2877⟩⟩,⟨⟨Z335,(R Z4632 u102 102),Z335,Z335⟩,⟨Z1243,(R Z5412 u124 124),Z1243,Z1243⟩,⟨(R u107 Z2230 107),(R Z6978 u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3322,(R Z7697 u94 94),Z3322,Z3322⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4861,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R Z1517 u94 94),(R Z5683 u102 102),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨Z2478,(R Z7246 u58 58),Z2478,Z2478⟩,⟨Z3633,Z7833,Z3633,Z3633⟩⟩,⟨⟨(R u87 Z968 87),(R Z5009 u124 124),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1784,Z5807,Z1784,Z1784⟩,⟨Z2677,(R (R Z7377 u16 16) u80 80),Z2677,Z2677⟩,Z3876⟩⟩,⟨⟨⟨Z158,Z4470,Z158,Z158⟩,⟨(R u87 Z1177 87),Z5294,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2065,(R (R Z6854 u58 58) u94 94),Z2065,Z2065⟩,⟨(R (R Z2916 u58 58) u61 61),(R Z7579 u94 94),(R (R Z2916 u58 58) u61 61),(R (R Z2916 u58 58) u61 61)⟩⟩,⟨⟨Z366,Z4739,Z366,Z366⟩,⟨(R u26 Z1313 26),(R Z5461 u124 124),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u43 Z2249 43),(R (R (R Z7008 u64 64) u70 70) u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3434,(R Z7742 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4890,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u63 Z1582 63),Z5718,(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u113 Z2515 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3708⟩,⟨⟨Z1005,(R Z5031 u102 102),Z1005,Z1005⟩,⟨Z1859,(R Z5863 u124 124),Z1859,Z1859⟩,⟨Z2734,(R (R (R Z7395 u16 16) u58 58) u80 80),Z2734,Z2734⟩,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4109 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1041,Z5210,Z1041,Z1041⟩,⟨(R u45 Z1898 45),(R (R Z6732 u16 16) u80 80),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u87 Z2817 87),(R Z7435 u94 94),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z190,Z4532,Z190,Z190⟩,⟨(R u87 Z1199 87),Z5357,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R Z2101 u102 102),(R (R (R (R Z6923 u16 16) u70 70) u80 80) u94 94),(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7653 u94 94),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u26 Z469 26),Z4787,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1409,Z5494,Z1409,Z1409⟩,⟨(R u109 Z2317 109),(R (R (R Z7066 u16 16) u58 58) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3521,(R (R Z7781 u64 64) u94 94),Z3521,Z3521⟩⟩,⟨⟨(R Z772 u80 80),(R Z4944 u102 102),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5757,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2556 113),(R (R Z7338 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4234,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1100,(R Z5255 u124 124),Z1100,Z1100⟩,⟨(R Z2017 u47 47),(R (R (R Z6777 u16 16) u58 58) u80 80),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2859,Z7474,Z2859,Z2859⟩⟩,⟨⟨(R Z269 u14 14),(R Z4578 u124 124),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u87 Z1230 87),Z5384,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u43 Z2212 43),(R Z6942 u70 70),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z7675,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u107 Z548 107),Z4843,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1468,Z5666,Z1468,Z1468⟩,⟨(R u109 Z2356 109),(R Z7141 u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3589,(R Z7807 u64 64),Z3589,Z3589⟩⟩,⟨⟨Z921,(R Z4994 u102 102),Z921,Z921⟩,⟨Z1731,(R Z5783 u124 124),Z1731,Z1731⟩,⟨Z2642,(R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80),Z2642,Z2642⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4328,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1121,(R Z5277 u102 102),Z1121,Z1121⟩,⟨Z2053,Z6822,Z2053,Z2053⟩,⟨Z2881,(R Z7531 u94 94),Z2881,Z2881⟩⟩,⟨⟨(R u87 Z343 87),Z4656,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1253,(R Z5446 u102 102),Z1253,Z1253⟩,⟨(R u107 Z2237 107),(R (R Z6990 u58 58) u70 70),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3351,Z7708,Z3351,Z3351⟩⟩,⟨⟨Z611,(R Z4865 u124 124),Z611,Z611⟩,⟨(R u62 (R u26 Z1526 26) 62),Z5694,(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R Z2485 u80 80),(R (R Z7293 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3653,(R Z7839 u64 64),Z3653,Z3653⟩⟩,⟨⟨(R u87 Z979 87),Z5015,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u107 Z1819 107),(R Z5818 u102 102),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2681,(R (R Z7383 u16 16) u80 80),Z2681,Z2681⟩,Z3880⟩⟩,⟨⟨⟨Z164,Z4480,Z164,Z164⟩,⟨(R u87 Z1181 87),(R Z5300 u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2069,(R Z6872 u58 58),Z2069,Z2069⟩,⟨(R u113 Z2937 113),(R Z7601 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z378 u16 16),Z4744,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R (R u26 Z1330 26) u28 28) u58 58),Z5467,(R (R (R u26 Z1330 26) u28 28) u58 58),(R (R (R u26 Z1330 26) u28 28) u58 58)⟩,⟨(R u107 Z2269 107),(R Z7018 u70 70),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3462,(R (R Z7752 u28 28) u58 58),Z3462,Z3462⟩⟩,⟨⟨(R u109 Z659 109),(R Z4898 u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u63 Z1591 63),(R Z5725 u102 102),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u113 Z2519 113),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3715⟩,⟨⟨Z1018,Z5042,Z1018,Z1018⟩,⟨Z1864,(R (R Z6265 u16 16) u80 80),Z1864,Z1864⟩,⟨(R u62 Z2754 62),(R Z7401 u28 28),(R u62 Z2754 62),(R u62 Z2754 62)⟩,(R Z4040 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4194,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z1070 87),(R Z5214 u102 102),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1949,(R (R Z6765 u16 16) u80 80),Z1949,Z1949⟩,⟨(R u87 Z2829 87),(R Z7448 u28 28),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4542 u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1215,Z5364,Z1215,Z1215⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z6928 u16 16) u70 70) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7657 u94 94),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u78 Z492 78),Z4793,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1444,(R Z5500 u124 124),Z1444,Z1444⟩,⟨(R u109 Z2324 109),Z7075,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3545,(R (R Z7785 u58 58) u94 94),Z3545,Z3545⟩⟩,⟨⟨Z776,Z4955,Z776,Z776⟩,⟨Z1660,(R Z5763 u102 102),Z1660,Z1660⟩,⟨(R u49 Z2576 49),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4242 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1104,Z5261,Z1104,Z1104⟩,⟨(R Z2022 u47 47),(R Z6784 u94 94),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R Z2866 u64 64),(R Z7485 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z309,Z4602,Z309,Z309⟩,⟨(R u87 Z1234 87),(R Z5391 u102 102),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u43 Z2217 43),(R Z6959 u70 70),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3310,Z7679,Z3310,Z3310⟩⟩,⟨⟨(R u107 Z557 107),Z4849,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1490 u61 61),(R Z5672 u102 102),(R Z1490 u61 61),(R Z1490 u61 61)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7167,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3596,(R Z7814 u64 64),Z3596,Z3596⟩⟩,⟨⟨Z932,(R Z4999 u124 124),Z932,Z932⟩,⟨Z1756,(R (R Z5793 u102 102) u124 124),Z1756,Z1756⟩,⟨Z2648,(R (R (R Z7365 u16 16) u80 80) u94 94),Z2648,Z2648⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4332,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1134,Z5281,Z1134,Z1134⟩,⟨Z2057,(R Z6828 u64 64),Z2057,Z2057⟩,⟨Z2885,(R (R Z7537 u58 58) u94 94),Z2885,Z2885⟩⟩,⟨⟨Z353,Z4676,Z353,Z353⟩,⟨Z1292,(R Z5451 u124 124),Z1292,Z1292⟩,⟨(R u107 Z2241 107),(R (R (R Z6999 u28 28) u58 58) u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3372,(R (R Z7732 u58 58) u64 64),Z3372,Z3372⟩⟩,⟨⟨Z615,Z4872,Z615,Z615⟩,⟨(R u62 Z1534 62),(R Z5702 u124 124),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u113 Z2506 113),(R (R (R Z7297 u16 16) u28 28) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3675,(R Z7845 u64 64),Z3675,Z3675⟩⟩,⟨⟨Z990,(R Z5021 u102 102),Z990,Z990⟩,⟨Z1837,(R Z5824 u102 102),Z1837,Z1837⟩,⟨(R u49 Z2694 49),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3884⟩⟩,⟨⟨⟨Z175,Z4494,Z175,Z175⟩,⟨(R u87 Z1185 87),Z5315,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2083,(R (R Z6883 u58 58) u64 64),Z2083,Z2083⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R Z7626 u64 64),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z398,(R Z4748 u124 124),Z398,Z398⟩,⟨Z1371,(R Z5473 u102 102),Z1371,Z1371⟩,⟨(R u107 Z2275 107),(R (R Z7025 u58 58) u70 70),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3467,(R Z7763 u28 28),Z3467,Z3467⟩⟩,⟨⟨(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),Z4926,(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94)⟩,⟨(R u87 Z1603 87),(R (R Z5729 u102 102) u124 124),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u49 Z2525 49),(R (R Z7324 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3722⟩,⟨⟨Z1027,(R Z5048 u124 124),Z1027,Z1027⟩,⟨Z1876,(R (R (R Z6289 u16 16) u64 64) u80 80),Z1876,Z1876⟩,⟨(R (R Z2781 u102 102) u126 126),Z7411,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4212,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1077,Z5218,Z1077,Z1077⟩,⟨Z1959,(R (R (R Z6769 u16 16) u28 28) u80 80),Z1959,Z1959⟩,⟨Z2843,(R Z7455 u94 94),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z231 65),(R Z4560 u102 102),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1219,Z5373,Z1219,Z1219⟩,⟨(R Z2176 u58 58),(R Z6932 u70 70),(R Z2176 u58 58),(R Z2176 u58 58)⟩,⟨(R (R Z3153 u126 126) u127 127),(R Z7665 u58 58),(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨(R u78 Z503 78),Z4803,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1460 u90 90),(R Z5655 u102 102),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u109 Z2328 109),(R Z7106 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3563,(R (R Z7789 u58 58) u94 94),Z3563,Z3563⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4959,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1674 u80 80) u94 94),Z5769,(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u113 Z2602 113),(R (R Z7347 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4280,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1108,(R Z5265 u124 124),Z1108,Z1108⟩,⟨Z2044,Z6790,Z2044,Z2044⟩,⟨Z2870,(R Z7503 u94 94),Z2870,Z2870⟩⟩,⟨⟨Z330,(R Z4612 u124 124),Z330,Z330⟩,⟨Z1238,(R Z5400 u124 124),Z1238,Z1238⟩,⟨(R u43 Z2224 43),(R (R Z6972 u28 28) u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R Z3314 u126 126) u127 127),(R Z7684 u64 64),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4855,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R Z1513 u94 94),(R Z5677 u124 124),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R (R Z7179 u16 16) u80 80) u94 94),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3616,Z7823,Z3616,Z3616⟩⟩,⟨⟨(R Z959 u23 23),Z5005,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R Z1779 u102 102),(R Z5799 u124 124),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2667,(R (R Z7371 u16 16) u80 80),Z2667,Z2667⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4348,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1146 u70 70) u94 94),(R Z5287 u102 102),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2061,(R Z6849 u94 94),Z2061,Z2061⟩,⟨Z2890,(R (R Z7566 u58 58) u64 64),Z2890,Z2890⟩⟩,⟨⟨Z359,(R Z4700 u124 124),Z359,Z359⟩,⟨(R Z1301 u90 90),Z5457,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u43 Z2245 43),(R (R Z7004 u70 70) u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3388,(R (R Z7737 u28 28) u94 94),Z3388,Z3388⟩⟩,⟨⟨(R u45 Z631 45),(R Z4879 u102 102),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1575,Z5712,Z1575,Z1575⟩,⟨(R u113 Z2510 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3683,(R (R Z7851 u58 58) u64 64),Z3683,Z3683⟩⟩,⟨⟨Z996,Z5025,Z996,Z996⟩,⟨Z1850,Z5839,Z1850,Z1850⟩,⟨(R u113 Z2714 113),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4004⟩⟩,⟨⟨⟨Z179,(R Z4502 u124 124),Z179,Z179⟩,⟨(R u87 Z1189 87),(R Z5319 u102 102),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2093,(R Z6897 u70 70),Z2093,Z2093⟩,⟨Z2999,(R Z7641 u58 58),Z2999,Z2999⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z4773,(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨Z1387,(R Z5481 u102 102),Z1387,Z1387⟩,⟨(R u45 Z2301 45),(R (R Z7033 u64 64) u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3496,(R (R (R Z7768 u28 28) u58 58) u64 64),Z3496,Z3496⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),Z4930,(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1610,(R Z5740 u124 124),Z1610,Z1610⟩,⟨(R u49 Z2532 49),(R (R Z7329 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3756⟩,⟨⟨Z1031,Z5197,Z1031,Z1031⟩,⟨Z1884,(R (R Z6566 u28 28) u64 64),Z1884,Z1884⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z7424 u28 28),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩,Z4080⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26206 ok26206)
