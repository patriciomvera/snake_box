import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s10717 : Store4 := (node (node (node (node (node (lf 1106053) (lf 1728707) (lf 864774697781821464) (lf 1106053)) (node (lf 810731505810817156) (lf 15906676933) (lf 9371765731446508404766) (lf 810731505810817156)) (node (lf 57728185999397) (lf 136905574121688) (lf 9371846814931498893376) (lf 57728185999397)) (node (lf 434221) (lf 10939531292) (lf 882798990016774186) (lf 434221))) (node (node (lf 11074183301) (lf 2023641) (lf 1144006672784883740) (lf 11074183301)) (node (lf 10330573028832560988168) (lf 136904835899561) (lf 864783493874843688) (lf 10330573028832560988168)) (node (lf 130303739125925) (lf 3457297) (lf 134151157121032) (lf 130303739125925)) (node (lf 140200686117047) (lf 136352529055802) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 11476770955) (lf 14564270233) (lf 100062001020956) (lf 11476770955)) (node (lf 106113677910169) (lf 1958123) (lf 954857685445673004) (lf 106113677910169)) (node (lf 1089970077883973778) (lf 3457359) (lf 8781415867995595816972) (lf 1089970077883973778)) (node (lf 46734412161093) (lf 9371720687753653223440) (lf 46734412161093) (lf 46734412161093))) (node (node (lf 10671480967) (lf 2089183) (lf 1144026463994478620) (lf 10671480967)) (node (lf 8412526037914533249156) (lf 136905641074869) (lf 900825483422728250) (lf 8412526037914533249156)) (node (lf 1107989974220062870) (lf 3383707) (lf 127554087092280) (lf 1107989974220062870)) (node (lf 8560262138234951729288) (lf 6346391613663047041048) (lf 8560262138234951729288) (lf 8560262138234951729288)))) (node (node (node (lf 1597573) (lf 12544182333624451366932) (lf 774706000279355420) (lf 1597573)) (node (lf 3691241495) (lf 15369543845) (lf 86867861520414) (lf 3691241495)) (node (lf 127554691563656) (lf 140204578824383) (lf 954868680561950784) (lf 127554691563656)) (node (lf 35738356244535) (lf 89620801339422) (lf 127550328602672) (lf 35738356244535))) (node (node (lf 13356032135) (lf 9076798002143725928598) (lf 864785690750451740) (lf 13356032135)) (node (lf 2080612379) (lf 16040960235) (lf 9372062974519473537064) (lf 2080612379)) (node (lf 129753983303820) (lf 3522841) (lf 666609713886167052) (lf 129753983303820)) (node (lf 12819292319) (lf 107215269396544) (lf 12819292319) (lf 12819292319))) (node (node (lf 42334217707533) (lf 1558297153620230170) (lf 6442926108) (lf 42334217707533)) (node (lf 105563922088088) (lf 1958095) (lf 1144008871808598060) (lf 105563922088088)) (node (lf 99517816152213) (lf 3424599) (lf 882782497342357516) (lf 99517816152213)) (node (lf 8412670172895966150788) (lf 79171280125968) (lf 8412670172895966150788) (lf 8412670172895966150788))) (node (node (lf 10805715085) (lf 1892581) (lf 1144030862041055260) (lf 10805715085)) (node (lf 15503515783) (lf 17114800375) (lf 1116998268757737530) (lf 15503515783)) (node (lf 66524279119897) (lf 774708756306296856) (lf 765702099828031524) (lf 66524279119897)) (node (lf 12322848423038629232654) (lf 774702702684110872) (lf 12322848423038629232654) (lf 12322848423038629232654)))) (node (node (node (lf 1597579) (lf 8117540287063797563540) (lf 774711497837576220) (lf 1597579)) (node (lf 12282159251) (lf 9076870068535266164902) (lf 9371810767442782191646) (lf 12282159251)) (node (lf 1417261) (lf 1148553160883421374) (lf 9372062987713613070400) (lf 1417261)) (node (lf 69823350956087) (lf 1144008874291871788) (lf 16376496184) (lf 69823350956087))) (node (node (lf 40134926016521) (lf 6510288969) (lf 1144008871808172060) (lf 40134926016521)) (node (lf 10671579275) (lf 9224444023324234301610) (lf 9371765739143089799212) (lf 10671579275)) (node (lf 16040583335) (lf 3473695) (lf 1062939681408450572) (lf 16040583335)) (node (lf 1581121) (lf 1117005970372755534) (lf 1581121) (lf 1581121))) (node (node (lf 918828891648401546) (lf 2056395) (lf 954868679756480540) (lf 918828891648401546)) (node (lf 1400995) (lf 1958121) (lf 1116991671687921716) (lf 1400995)) (node (lf 134152566751396) (lf 3440993) (lf 134149814222860) (lf 134152566751396)) (node (lf 8486430125394151096454) (lf 9371810759746200797200) (lf 8486430125394151096454) (lf 8486430125394151096454))) (node (node (lf 7748434236364146507923) (lf 1990891) (lf 756691602709479454) (lf 7748434236364146507923)) (node (lf 31338833174565) (lf 17114783975) (lf 113256140750906) (lf 31338833174565)) (node (lf 532539) (lf 107213658325020) (lf 129753378324516) (lf 532539)) (node (lf 1695949) (lf 9371720692151699734552) (lf 1695949) (lf 1695949)))) (node (node (node (lf 9463472261) (lf 729111) (lf 864783491727163420) (lf 9463472261)) (node (lf 6715326495144419672198) (lf 13282196222757233557544) (lf 92365419659304) (lf 6715326495144419672198)) (node (lf 3288703013) (lf 991329) (lf 1144050653250650208) (lf 3288703013)) (node (lf 69823216705567) (lf 107215269134394) (lf 69823216705567) (lf 69823216705567))) (node (node (lf 6198790635083801870468) (lf 14564368585) (lf 1116991671687872540) (lf 6198790635083801870468)) (node (lf 10551960982613777399822) (lf 15906480301) (lf 1144008871808286764) (lf 10551960982613777399822)) (node (lf 100617462112403) (lf 3408201) (lf 765688906225369100) (lf 100617462112403)) (node (lf 1581216) (lf 79171279880208) (lf 1581216) (lf 1581216))) (node (node (lf 9731956875) (lf 794719) (lf 109957605818396) (lf 9731956875)) (node (lf 99517413499013) (lf 9224480056519836713138) (lf 1144014369366425654) (lf 99517413499013)) (node (lf 855784546461073558) (lf 3285391) (lf 90170691354660) (lf 855784546461073558)) (node (lf 12101532535098123534344) (lf 774702701744455704) (lf 12101532535098123534344) (lf 12101532535098123534344))) (node (node (lf 46732801155093) (lf 16443580645) (lf 9371720695450234617886) (lf 46732801155093)) (node (lf 31338833174537) (lf 1121531563521933528) (lf 136347495694394) (lf 31338833174537)) (node (lf 483357) (lf 10939219996) (lf 1044926379994841126) (lf 483357)) (node (lf 1646737) (lf 864774695634288664) (lf 1646737) (lf 1646737))))) (node (node (node (node (lf 1138821) (lf 1990867) (lf 9371810764144247308312) (lf 1138821)) (node (lf 954846693886673028) (lf 15906676901) (lf 864777994169171998) (lf 954846693886673028)) (node (lf 31339370061833) (lf 17114816755) (lf 918839883542921280) (lf 31339370061833)) (node (lf 434205) (lf 13087014940) (lf 1044928579018031146) (lf 434205))) (node (node (lf 13221666949) (lf 1777815) (lf 810742494416699420) (lf 13221666949)) (node (lf 972865490711134356) (lf 16712016073) (lf 9371810772940340330536) (lf 972865490711134356)) (node (lf 130303739076749) (lf 3375385) (lf 765686706665242632) (lf 130303739076749)) (node (lf 12953575583) (lf 139651063988282) (lf 12953575583) (lf 12953575583))) (node (node (lf 1155085) (lf 16711884953) (lf 1144014369366392860) (lf 1155085)) (node (lf 106113677910161) (lf 17114718439) (lf 9150539918246993887276) (lf 106113677910161)) (node (lf 1089971177395601554) (lf 3375445) (lf 1098971776962347020) (lf 1089971177395601554)) (node (lf 117111747322053) (lf 9150395787665754980368) (lf 117111747322053) (lf 117111747322053))) (node (node (lf 13892837519) (lf 1826975) (lf 113256140750876) (lf 13892837519)) (node (lf 8412526040113556504708) (lf 1117027414004498612) (lf 918839882200645690) (lf 8412526040113556504708)) (node (lf 31339772813337) (lf 810737552788455440) (lf 747687701318516772) (lf 31339772813337)) (node (lf 5302231115) (lf 711652307900809240) (lf 5302231115) (lf 5302231115)))) (node (node (node (lf 1138823) (lf 1531272257522515988) (lf 864777994168942620) (lf 1138823)) (node (lf 10268893319) (lf 7449944167) (lf 1116979577060016158) (lf 10268893319)) (node (lf 11611234443) (lf 1148555360443678942) (lf 9371900858127027437632) (lf 11611234443)) (node (lf 35738356244511) (lf 107212987383838) (lf 16376496176) (lf 35738356244511))) (node (node (lf 1122313) (lf 6510288981) (lf 954857684640038940) (lf 1122313)) (node (lf 3959660571) (lf 16846266603) (lf 9371756731943835041836) (lf 3959660571)) (node (lf 129753983254668) (lf 3359007) (lf 134151157153804) (lf 129753983254668)) (node (lf 17114325175) (lf 1116998271643877440) (lf 17114325175) (lf 17114325175))) (node (node (lf 42334217805837) (lf 1810635) (lf 136347495383068) (lf 42334217805837)) (node (lf 105563922038928) (lf 17114718443) (lf 9372062976718496792620) (lf 105563922038928)) (node (lf 134702322573477) (lf 3391835) (lf 1044912086343614476) (lf 134702322573477)) (node (lf 1630279) (lf 1116971880478621712) (lf 1630279) (lf 1630279))) (node (node (lf 10805715081) (lf 1925349) (lf 136347495694364) (lf 10805715081)) (node (lf 8486322021408760414342) (lf 16712130791) (lf 1144019866924613690) (lf 8486322021408760414342)) (node (lf 94300641436780481642561560) (lf 878296495538143256) (lf 1062942981553995812) (lf 94300641436780481642561560)) (node (lf 12322920488879339945998) (lf 7822194189957278826520) (lf 12322920488879339945998) (lf 12322920488879339945998)))) (node (node (node (lf 1335443) (lf 9003002018649834406036) (lf 810740295393411100) (lf 1335443)) (node (lf 10671546503) (lf 1908841) (lf 774711498777133096) (lf 10671546503)) (node (lf 3288703019) (lf 1040505) (lf 1144024264971386952) (lf 3288703019)) (node (lf 69823350956063) (lf 1144021519279570988) (lf 69823350956063) (lf 69823350956063))) (node (node (lf 40134926082057) (lf 6510288921) (lf 98959939239964) (lf 40134926082057)) (node (lf 86871821664394) (lf 15906726093) (lf 864785690750566444) (lf 86871821664394)) (node (lf 130854635782310) (lf 3277113) (lf 747674507178983436) (lf 130854635782310)) (node (lf 1581246) (lf 1144027568137027662) (lf 1581246) (lf 1581246))) (node (node (lf 918828891648401540) (lf 2056347) (lf 105559559241756) (lf 918828891648401540)) (node (lf 1466531) (lf 1941737) (lf 1144013269854797876) (lf 1466531)) (node (lf 134152566751380) (lf 3473761) (lf 134156257427468) (lf 134152566751380)) (node (lf 1646665) (lf 918813495263854608) (lf 1646665) (lf 1646665))) (node (node (lf 1220629) (lf 8929278100447367282850) (lf 774706001218994206) (lf 1220629)) (node (lf 57727112241189) (lf 17114783927) (lf 116554675683386) (lf 57727112241189)) (node (lf 3959857181) (lf 94568939094044) (lf 1044925280483213348) (lf 3959857181)) (node (lf 1695945) (lf 810731502253277208) (lf 1695945) (lf 1695945)))) (node (node (node (lf 11074084997) (lf 581655) (lf 954855485616750620) (lf 11074084997)) (node (lf 1253401) (lf 16712016103) (lf 1116985074618155048) (lf 1253401)) (node (lf 3288702989) (lf 991297) (lf 6272523563778688778248) (lf 3288702989)) (node (lf 69823216672799) (lf 109964249595962) (lf 69823216672799) (lf 69823216672799))) (node (node (lf 7379454317793297612932) (lf 16711885013) (lf 1144013269854748700) (lf 7379454317793297612932)) (node (lf 10551960982613777367054) (lf 1067481769849749676) (lf 9371846803936382615596) (lf 10551960982613777367054)) (node (lf 133602945179827) (lf 3424585) (lf 7231889365801174908940) (lf 133602945179827)) (node (lf 1614019) (lf 1116971880478375952) (lf 1614019) (lf 1614019))) (node (node (lf 9731956871) (lf 778319) (lf 1144024264971190300) (lf 9731956871)) (node (lf 125906229502117) (lf 136905641320661) (lf 864791190456238134) (lf 125906229502117)) (node (lf 1107989974220161190) (lf 3482023) (lf 1044925284241702948) (lf 1107989974220161190)) (node (lf 12101532535098123517960) (lf 83566776254488) (lf 12101532535098123517960) (lf 12101532535098123517960))) (node (node (lf 46732801187861) (lf 15638241477) (lf 810734798238023710) (lf 46732801187861)) (node (lf 57728185999399) (lf 136905708437736) (lf 139646433230906) (lf 57728185999399)) (node (lf 532533) (lf 13086703644) (lf 134156257640486) (lf 532533)) (node (lf 113263389507728) (lf 83569326637080) (lf 113263389507728) (lf 113263389507728))))) (node (node (node (node (lf 1204357) (lf 1728659) (lf 1143997876692320280) (lf 1204357)) (node (lf 2080579607) (lf 16443547845) (lf 900806791725006878) (lf 2080579607)) (node (lf 57728186064937) (lf 17114816747) (lf 9371864829330008408128) (lf 57728186064937)) (node (lf 368669) (lf 136352529055772) (lf 129753780977706) (lf 368669))) (node (node (lf 13221798021) (lf 2023623) (lf 819749693805658140) (lf 13221798021)) (node (lf 972861642219094152) (lf 16712016041) (lf 1116985074618466344) (lf 972861642219094152)) (node (lf 95119165653132) (lf 3408153) (lf 134156257394696) (lf 95119165653132)) (node (lf 17114341567) (lf 927848738507571264) (lf 17114341567) (lf 17114341567))) (node (node (lf 24740957921293) (lf 680011) (lf 105557411708956) (lf 24740957921293)) (node (lf 106113677861009) (lf 1958119) (lf 9371900847131911159852) (lf 106113677861009)) (node (lf 1482805) (lf 3391829) (lf 801717702841729036) (lf 1482805)) (node (lf 8412634141899923931268) (lf 9371756716550672252944) (lf 8412634141899923931268) (lf 8412634141899923931268))) (node (node (lf 1187857) (lf 193520556818520) (lf 116554675683356) (lf 1187857)) (node (lf 15503532199) (lf 8523800631) (lf 954868679756480570) (lf 15503532199)) (node (lf 31339772715033) (lf 89619861815312) (lf 747687701855387684) (lf 31339772715033)) (node (lf 15772262603) (lf 6641602569237720039448) (lf 15772262603) (lf 15772262603)))) (node (node (node (lf 1597575) (lf 134704470204565) (lf 86867861291036) (lf 1597575)) (node (lf 12282175639) (lf 16577781927) (lf 1144001175226892318) (lf 12282175639)) (node (lf 15772000427) (lf 1148555360443547838) (lf 1116998268757999680) (lf 15772000427)) (node (lf 69823350956091) (lf 94568939520044) (lf 134152364425266) (lf 69823350956091))) (node (node (lf 22541666230281) (lf 5973385289) (lf 94564442800156) (lf 22541666230281)) (node (lf 3959676955) (lf 15906726059) (lf 7822239236948668891180) (lf 3959676955)) (node (lf 12819194023) (lf 3408159) (lf 6272631652368769122316) (lf 12819194023)) (node (lf 17114325151) (lf 1144019869408149568) (lf 17114325151) (lf 17114325151))) (node (node (lf 112711552868493) (lf 2056413) (lf 139646432919580) (lf 112711552868493)) (node (lf 1351843) (lf 16040911055) (lf 864790088797077556) (lf 1351843)) (node (lf 134702322458773) (lf 3375457) (lf 129751767711756) (lf 134702322458773)) (node (lf 5302198343) (lf 1143993478645497872) (lf 5302198343) (lf 5302198343))) (node (node (lf 720655664502898824) (lf 1990885) (lf 139646433230876) (lf 720655664502898824)) (node (lf 1384489) (lf 16712130743) (lf 109957605818426) (lf 1384489)) (node (lf 3959840811) (lf 107212584730648) (lf 90163711967268) (lf 3959840811)) (node (lf 12322920488879339913230) (lf 774702705234247704) (lf 12322920488879339913230) (lf 12322920488879339913230)))) (node (node (node (lf 1597587) (lf 9002984002601856041108) (lf 819747494782369820) (lf 1597587)) (node (lf 12282224791) (lf 13282196222757368004648) (lf 819747495050919976) (lf 12282224791)) (node (lf 3020251173) (lf 1040481) (lf 1144026463994642508) (lf 3020251173)) (node (lf 34638576148511) (lf 107214597996598) (lf 34638576148511) (lf 34638576148511))) (node (node (lf 92919001391241) (lf 5973286937) (lf 864790088797028380) (lf 92919001391241)) (node (lf 10551960965571011592206) (lf 15906726061) (lf 954857684640153644) (lf 10551960965571011592206)) (node (lf 130853293572238) (lf 3326265) (lf 765688905688498188) (lf 130853293572238)) (node (lf 12953567392) (lf 79168729743376) (lf 12953567392) (lf 12953567392))) (node (node (lf 1171471) (lf 9224371956932425629850) (lf 1116998268757737500) (lf 1171471)) (node (lf 99517413531813) (lf 15973843176) (lf 864791188308705334) (lf 99517413531813)) (node (lf 134152566636692) (lf 3260777) (lf 765693303735009300) (lf 134152566636692)) (node (lf 57729259970569) (lf 9150503874056812068880) (lf 57729259970569) (lf 57729259970569))) (node (node (lf 29139004497941) (lf 7047258181) (lf 7822194193255813709854) (lf 29139004497941)) (node (lf 31339370061863) (lf 2039929) (lf 1117009263874179130) (lf 31339370061863)) (node (lf 483381) (lf 107213926793244) (lf 91263223595046) (lf 483381)) (node (lf 1695889) (lf 9150395792063801491480) (lf 1695889) (lf 1695889)))) (node (node (node (lf 13221568645) (lf 103367511432038938879508502) (lf 92365419511836) (lf 13221568645)) (node (lf 31337759285257) (lf 136904835915945) (lf 1144006672785031208) (lf 31337759285257)) (node (lf 3020201997) (lf 794689) (lf 630578717843881992) (lf 3020201997)) (node (lf 12953575607) (lf 116561319460922) (lf 12953575607) (lf 12953575607))) (node (node (lf 7379454317793767399558) (lf 14564368537) (lf 100059450884124) (lf 7379454317793767399558)) (node (lf 8191210140627843104918) (lf 1957999) (lf 9371864818334892130348) (lf 8191210140627843104918)) (node (lf 1089971177462849698) (lf 3457353) (lf 8560054939110678544396) (lf 1089971177462849698)) (node (lf 1630403) (lf 1143993478645252112) (lf 1630403) (lf 1630403))) (node (node (lf 13892722831) (lf 778271) (lf 112156629106716) (lf 13892722831)) (node (lf 125906229436549) (lf 136905641320629) (lf 9371810780636921724982) (lf 125906229436549)) (node (lf 1107989974220161174) (lf 3449251) (lf 10737877040) (lf 1107989974220161174)) (node (lf 13490495625) (lf 83569326391320) (lf 13490495625) (lf 13490495625))) (node (node (lf 117110136316053) (lf 15638241445) (lf 819741997492781086) (lf 117110136316053)) (node (lf 31339370061861) (lf 136905708437720) (lf 1144050653250650170) (lf 31339370061861)) (node (lf 532525) (lf 105564055535644) (lf 801734195516145706) (lf 532525)) (node (lf 696403) (lf 1116976278525132824) (lf 696403) (lf 696403))))) (node (node (node (node (lf 1335429) (lf 1531272257522516036) (lf 756691601501437980) (lf 1335429)) (node (lf 3691192343) (lf 16443547813) (lf 918821190502924318) (lf 3691192343)) (node (lf 127554691580068) (lf 2089087) (lf 9371873836529263165504) (lf 127554691580068)) (node (lf 1564735) (lf 139651063988252) (lf 134151827488810) (lf 1564735))) (node (node (lf 11208302727) (lf 2023575) (lf 94561892663324) (lf 11208302727)) (node (lf 972865490711134344) (lf 136904835670185) (lf 1144006672785342504) (lf 972865490711134344)) (node (lf 129753983303844) (lf 3424537) (lf 6272559594774731063308) (lf 129753983303844)) (node (lf 140200686117023) (lf 105564055797824) (lf 140200686117023) (lf 140200686117023))) (node (node (lf 42333143965709) (lf 614427) (lf 109955995090972) (lf 42333143965709)) (node (lf 88521290481808) (lf 2089199) (lf 1116987273641721900) (lf 88521290481808)) (node (lf 3825639475) (lf 3539285) (lf 76969572433932) (lf 3825639475)) (node (lf 8412670170696942895236) (lf 864770297587777552) (lf 8412670170696942895236) (lf 8412670170696942895236))) (node (node (lf 1224988445433233416) (lf 843877) (lf 1117009263874179100) (lf 1224988445433233416)) (node (lf 12282290311) (lf 16712130803) (lf 105559559241786) (lf 12282290311)) (node (lf 66524279136281) (lf 107212047859728) (lf 8560036937906308562980) (lf 66524279136281)) (node (lf 8707854107422429315212) (lf 6715389545532692463640) (lf 8707854107422429315212) (lf 8707854107422429315212)))) (node (node (node (lf 1335435) (lf 9003002018649834406084) (lf 1144001175226662940) (lf 1335435)) (node (lf 10671546515) (lf 15503777959) (lf 864777996316704798) (lf 10671546515)) (node (lf 1053936882281627786) (lf 1148555359906676926) (lf 1144019866924875840) (lf 1053936882281627786)) (node (lf 35738356211743) (lf 107213927219244) (lf 134153169780792) (lf 35738356211743))) (node (node (lf 40133852274697) (lf 5973385241) (lf 1116987273641295900) (lf 40133852274697)) (node (lf 10671579283) (lf 16846282987) (lf 819749696624312364) (lf 10671579283)) (node (lf 12819161231) (lf 3440927) (lf 738667307924226060) (lf 12819161231)) (node (lf 1144019871287656606) (lf 113262784675918) (lf 1144019871287656606) (lf 1144019871287656606))) (node (node (lf 918813498284261508) (lf 1728715) (lf 900825483422728220) (lf 918813498284261508)) (node (lf 1368227) (lf 17114718415) (lf 98962489425972) (lf 1368227)) (node (lf 99517749035156) (lf 3408225) (lf 1071933684510490636) (lf 99517749035156)) (node (lf 15503777927) (lf 864770299735310352) (lf 15503777927) (lf 15503777927))) (node (node (lf 12013707411) (lf 1925351) (lf 1144050653250650140) (lf 12013707411)) (node (lf 26940786663461) (lf 17114783987) (lf 112156629106746) (lf 26940786663461)) (node (lf 4362559517) (lf 92369915805724) (lf 1044925280483147812) (lf 4362559517)) (node (lf 8781650092016033906830) (lf 9150359763266782461976) (lf 8781650092016033906830) (lf 8781650092016033906830)))) (node (node (node (lf 7158066364012550996100) (lf 729159) (lf 92362869375004) (lf 7158066364012550996100)) (node (lf 12282159239) (lf 13282196222757367775272) (lf 864783491727310888) (lf 12282159239)) (node (lf 3020251149) (lf 1040449) (lf 1144030862041153620) (lf 3020251149)) (node (lf 69823216705591) (lf 105564055535674) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 110512261243017) (lf 8120901657) (lf 98962489376796) (lf 110512261243017)) (node (lf 10551960982613777399830) (lf 15906676909) (lf 94564442914860) (lf 10551960982613777399830)) (node (lf 32439284441139) (lf 3350935) (lf 6567806579146423091212) (lf 32439284441139)) (node (lf 12953567392) (lf 864770297587531792) (lf 12953567392) (lf 12953567392))) (node (node (lf 43432789811215) (lf 14832804045) (lf 1144019866924613660) (lf 43432789811215)) (node (lf 125906229469349) (lf 16443662515) (lf 100062001053750) (lf 125906229469349)) (node (lf 31339772796967) (lf 3342697) (lf 90170691289124) (lf 31339772796967)) (node (lf 12101532535098123534404) (lf 756688302966538264) (lf 12101532535098123534404) (lf 12101532535098123534404))) (node (node (lf 46731190542357) (lf 15906709733) (lf 774706003769131038) (lf 46731190542357)) (node (lf 57727649128487) (lf 8121032761) (lf 1144030862041055290) (lf 57727649128487)) (node (lf 483373) (lf 98966985670684) (lf 1044926379994775590) (lf 483373)) (node (lf 1679505) (lf 9371756720948718764056) (lf 1679505) (lf 1679505)))) (node (node (node (lf 11074117765) (lf 1777863) (lf 1116985074618007580) (lf 11074117765)) (node (lf 10330573028832560988180) (lf 16712016101) (lf 7379562412976084877352) (lf 10330573028832560988180)) (node (lf 95119232770189) (lf 3547567) (lf 129753110609928) (lf 95119232770189)) (node (lf 106115691372703) (lf 13087014970) (lf 106115691372703) (lf 106115691372703))) (node (node (lf 7379454317793767399556) (lf 16711885001) (lf 864791188308672540) (lf 7379454317793767399556)) (node (lf 8191210140077751713934) (lf 17114718443) (lf 9371873825534146887724) (lf 8191210140077751713934)) (node (lf 8929043885775664726162) (lf 3359055) (lf 1062942979943383052) (lf 8929043885775664726162)) (node (lf 1663171) (lf 711647909854298128) (lf 1663171) (lf 1663171))) (node (node (lf 10671480971) (lf 1827023) (lf 1117004865827602460) (lf 10671480971)) (node (lf 8412490009117514285188) (lf 136905641205941) (lf 1144014369366736950) (lf 8412490009117514285188)) (node (lf 1107986125593821334) (lf 3416479) (lf 127554087092272) (lf 1107986125593821334)) (node (lf 128106595131529) (lf 1143997876691763224) (lf 128106595131529) (lf 128106595131529))) (node (node (lf 117110136283269) (lf 16443613413) (lf 7084369466302363254814) (lf 117110136283269)) (node (lf 57727649128485) (lf 136905708339416) (lf 900825485033406528) (lf 57727649128485)) (node (lf 532509) (lf 107215269134364) (lf 93462246850602) (lf 532509)) (node (lf 1745107) (lf 1143997876692008984) (lf 1745107) (lf 1745107))))))
set_option maxRecDepth 524288 in
private def p10717 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x8a20fec18b06d106360fe8248831306340c4844286d306240c6848080eb021c03a4345845a0d121a0c191068108261158208854f05341b4424585d2077a05bc245016d08fe11f82a686c3090c1b0429d853a1742256c06b021112a616282c104e5007e13e801f01bd129605685c08947006c06f44a182c603aa237c46b062a11ba248c3150a19123e18a84ea86570cac24843d183321352013c02701d50f3e1e88315079d11d62108315083911ce2488315091d0fc622b831508a50fbe0c98191031a11f21a0c19b032e120a197c4a3062a1282195c19509d50c3e254831509490bf617f82fd0536124a178c22b0b4d077e12182fe83bb07740124155842e086c2d3832b016d007600e827b03be0712037c15500de050a12ec22b0b55091611585d4843b0cc41a0832f04ba015c0e6821d048a07a211cc07304710a3e072829084730b1c188830f04420bc41268211041e0a142d4405b84720a3a02cc5af0621005e02c805b002d0b2e18682cb061d0fae16481ee81270c4c236408f8126023a1f4c1a706190f9e16382d487cb0c4c18c84fa87c30f8408c8115023a14d21f0c3e10a5e045c2b443e18226046c29643738aa2045c2c3436980420a1c071435d810a164c2e0409f86960d7404f84750982130c26085c70bb1027e1f584c106d2027c256436b858e0c4204fc4250bb101d603a809e86d3177425a435d86ba0da418a837486d30fac1ae834b06e60fb41f883ef06d60da40c183e5085e069c1f085d503420fa41f3442f85d20c342e78310884b06840d9437386960d741f58425018e0dcc215c1a7036510960618425084f05e42394425815201dc1058343041a10262e581b287b3059c263437582f212da1b9c1790971058e0ce81b2813f058c04f4255837e09521aec3eb06960f642168409084a0d7418c842e86bb0684179831106ea0dcc18683030b4210ac2cb82d705be0d742d34409885a0fac18c842f0812109618a8430881310941748427007e1022213c4270bbb175425944cb8996132418984c689970c6418a84ca87df0c641f744c38632130a2edc31507e1176618a84c485430a8416b43e989660fa2214c5a90615091e06b810683d7015c12381ea854f0a9c17f4423815a10a21f5c42307d608cc2604423845e08ac1f6435d869e108c14b835c8baf02a405b41d183a208a2030c243054a0bfa02fc05f00c2005a2eac32b0b4d174e174830a8ba30a8413945ab8b56082a104c2090b570a5c1a785a68967065405685be848f091c05a434583820d1410444298332170205ec22701790d7e15282d686bb01e4105433986820cc204bc1db0672081a048c0970121023e047801686b7091c0f4435985e60c321abc3570b45089611282fe86af008c0e2431f82ca0c7a1a5c4b30851024604880168693096c2d542658486170a058c2630161096612c82648173097405c41e984b607a2105c1fd0415081e0fe8206816b097405a40bb84ba02ea0f6c25b03d907ae12d81ea86430d6c190421d86ba0872124c35f04910cde19b835686670d6419942498696092210ec349043916fe04480b784ba02da16cc2330b4d070e11c82570385081612185be8283034c0a0413f829604fa071c0cd01c5038606680e0838f06ec0e3420384060b62038c20500e1037e06680de81d7033c075421183fe084210ac1ff042907160dd81c483a306f40e8410f81a2043a0f7c25f03dd0c2e130830a861f0984187414381a6050a09ec0d30279029e04680a6817b098c05e430d84c20c32188c261062102be13180ae8b9f0c1418182c30b2e124c16b45cd815a172e0c385c08b5702d412381e8863f021c01cc23304b202842d5831e8033006401c45c985b6165a2e3c2e9007d171617482fe80cf015403344b382f212ca2e1c2e905fa0bfc16e85968b83097404280b686770d7419d45bf85da0bfa104c1fd04110c9603b83248b7b090c17e45bb819a05421b0c2e905f90cfe1b0833e8b6f09842db41c383fe070a147c1ff051d16e60e681d88b6f0b1c18745b58446089c17e42f985d60a6c17c45b384c20ba418645ad845e16b2109c1ff0425056e0fe8077041505660ac822702b516c60fe81c1040d0b2e16585af85de0bc4139434186b60d022d6c077013d084e03e821284cb08c413245ab86a20c9e1ae83268b3b0bac17382728657167419545a9860a0c0c13945a784b209922d2c1ff04ae084a107c1ff0425070e0e1820e8b4707fc10745938b26027a01fc261035a0b1c188403d807a000401f4597853e165a249c2dd05be09ca208c41102f2124a2d0c2bf0b3f0b0c139459d86c20d32051c24301450c9611781fd0649166e1768599847e0a8c17f434583b60ce61a2835f06710c96105809f068a0d7c192459785d2098414d8273060a0afc18540a3811a028a2cac2e9067b0b84194c23b05f90c7e1198264851f095c0e18210851b0a3c146822880a70434139405180a2000c02943018486029217dc2b504e5072601181c885af0bec110830085130c7c1944029805208a209fc0cd050e0b5c0718005027d00960dd8025051207120a0c2d7028108361b0832a817f0d6c19e40b1815e02fc0588016839306ec10682850391090612080a485330d3c14bc35f0689099e14c8267052d164e19583610645029e12180a6815f023c05780be83c30894110803703c1) (ReplayFast.packedGroup 6 0x55e14082d504f609e42d1414d82f6041209bc3030b2d01662cf8058824b0c7418d846a823b090c2cb85c4821304941f08034820b05fc0b884328203037c001835881ff048401a40fd81b600d206cc0d9006903ee0ab849481df061401a406980d203ba07bc54d022e1612034c2f5062601a2079c22d0b6103be07784910a2103be18b8068818b08bc0ad40bd83ea0022051c1930335015e1688244807f04740958034801b00fc00680f701ea03ec2b7403f807e02f407e81010aed00fe2b28563020a159a006c0ef01e6028a004c009001a0c641cf40158b4605341084009801200341cf40098012005418a800d07460c7407f8398802b00341c5800d001204240fc839b0462169c1a6820d002a0db4204837a802b0a340ce8187072a0d4c1bd4009802a0034062813700120c541c583a305d2015c1a682d904b20db41cd82a303bd002600a8009001a0422004c00d06f600fc060836d04660b641a7829702b60e74004816e807f003401f816f862a0e8a09bc00d06cd042618e83988103061c2eb401587420036006801502f20e1200ac31903a100360ec810902dd00260048015001a165404040ff834e03fa084c0e1021100361748261037608ec108824d061a0fa40d0800c8213042409b41d9862a07460bc8382839307241c141cb8baa175a0e4c315070d05be0bc8386826f05e41bf4109863a05bc1c140c5875e031418e83a4813f0b8411e809e81e304dc2c640c5875e0c5418c83b301c20ec205ac2310b7101a603481fd0a3101a618d83190a1d0146034805081670adc17d40a7818606e201dc01b0075028e0788588813f01f410a408d80fa135202dc0cf019a041a014c02903a1015603d825c806b00d40f6403785d60a6c17f40358166027c265831507260e4411b805500c20d7c15282ed05d60b9c258803505aa09fc13982b3006e12ec11c8258806f089c0f080370392090201ac0b3062a08dc23c84cb013e015403082ed0962022417382a506be0e441c9805b04d60a14143810903c200d425d82c907820c7c25f405b81660c541c9839100aa132c04f806105ce12a202ac0b3062a08dc23c83d50696027c265841100b60814149859b097608c4176808d0486169c1a68351041a0cec05180c508620f040548031043216e40ec80b5097e072c02a825f0452093c1f540a384620bb404682430146029c039802b04ba16e40ec84c5097e072c0ff825f0451016e059831509620924218805b00e602cc18a84cb04ba131417081830955016e0598315046e11e404484cb047202a417885a7098a085c11884bb0b32016c24084bd03f212fc0f483c0847302cc11c8478849302cc18a84cb05ae0a8c25d8231096208dc23c85a704730d3410684b3097108de05983d50696027c0f1c0c1046d027e05981ed07aa132c11c83150bb612ac04f82ed067a131421881b780ee097204fc34b096206dc0b2841106be0b8404f81b8836f10c42588087036e10441af82e1064a13120dbc4310962021c1a58249013e13142d68237064606dc25c81e3084d092617082d7054602ec25d4239816608e418a81ec8473060c2184237834606da0f6c375085903fe06181b6813303140dc400d801a005404c8248817b15e407f8574816707b4059838d071e0b1c11b845f017908de17483ef03bd02ce0d580b303db0c7405ec4b5069502ce1f684af03da11dc05983d9017907b616381ad0622117c0d9834a817b12dc1f684af071e0e3405681950166131c22f823706960694280809f04720d72059c4b701c205c41a54075846601d201fc1a706b600fc12980bc8023004400a80b303d9117e18e831b098d0f5618e831709910eee1dd80450092117a1ddc3d500960eea058c2710575017e02f80b08a0306940db44d585c20802005c00b009d084e1708212881302a42044021850e00820acc0d3019e05621dec3150779130e176833c812f070404b44c185da057225ac1a503650fbe2cb83030ba50f4613b82d686230ba418841c784f6071a146c0c5036d086e14683ee80430534010411d823a0f4210cc21904360762109c23d042506d60cf81b4890307cc1748315097503de2b6857301ee15921f7c5570ab204142ad411d823204742a643d18ae2046c298428d851a03fc07e8560851b157c080855c83a30a340e8433f89520b5215ec2e900c1095618a84dc83d70c7418a850a81730c5418e850080af015c106833f0172061c18882bd03d507f618e82548317062c0fe435b834a16da105c22b0415081e1158206812f08b404b40e185d203821a4c2c1092507960f282b0844b087c11242cd859a07ba03cc07904b90c7e02b823104b207341a685d5067e0d2214ec2c70ba5095618a851082130a7408442018476169205dc033063d02e619f820d00ae02ec05c821b06b507b61008254829f034c0a741eb83d6086c0f6436980620762179c2f303420c4205fc0bf0b710d4e05485be8317064c0c540bf817e0d4a140c28104fe168a185c2c70615066e0cd83d083c708342e641ab85e606ac1b5418d83c60632070c1a506d5008601080e080df01bc0a84359855a043a19cc0cd01a204920ccc3390332065426f433989f6066c26b418f83420d62071c28301c5053e066814e8317063c0c584d883fb0fbc0fe848c83d3078c02b80b5067207a208ac571022a1612124c1bd0402)) (q (ReplayFast.packedGroup 6 0x2240d98187039500f6246848b07120e2c132402f805e0064032822e805f06d40bc802f007a01dc18c83ca80ef026418c808107f900f6070803c80eb05e4023c183008d00f60da8179005e00f404c831501020ffa017c019077e0c54246807708f603c403d818f041611f41a3828900ea0f8c01780d280ef006403b80d38632122a03bc019062a12341c5838904ca0ba41f1859900ee12140dd81f7090d015e178829901e500be02b822680330a340bc807901a605fc2758399072e0064132802e81a70c1c0bc807902fe123a065c01d00d1031606985ba80f3078c00c4047862a134a01ec315079900b618a83c480530f941354019807a006404a80470466006418a80b900f200a4016407986320c540b984fc805300a403c81b481730c540bc84d2812b03c41ad4029812a067c0ff826304760bb4260859b02c200a419440478306006412581a70356056a01ec019005f060c0fe402d827a05cc26c4019846e03bc05c827f003200b42ca829c805b06dc13e401980d205fc06581d9079e00bc0ae82d9008e0d3c14b80c503d60b841af852b03c2002c00c802d0a4100be0bf81d9079e032c15c81b703d60b841af81c3005e00f205cc0b9051b08dc13fc31904df05fc0bc84e8817309fc11b80b905d207dc137828d067a0a760bf817909c90a36174807703761664142c17f02f21382137c17f02f2138a05cc27f046e05fc13781eb05c2130c1af81e103f202e405d825484df01dc0fb815d037609ba140c315075909fe11b827d82fe05e41fc426b862a13f2114c2e70451079613581e483bf077c13cc06304f109ee1c1817f075106360fa81f7031900f601e851e84f3090c01b82d706920b52137c1f9017109b6224817f09cd09a616f82a083170ba41af82a506160b7c2e280590612062a12fc1f109e1097622481578632112a067c2c7034a033c163835b034a0dac02c824d02ad09060ba83ca847b02b4222418b848208f2051c18b0145096e1e3817f0769093e05484828147028c19584dc8147028c1a0847e844309a412741578442055a0e0c1c10171093e13782ba83d305fc0f4424b87ee0c541f9412182420e02124c50d02fe11aa0d1c1a3032904860bf83a68203048413b82a50201091e0d180c6847f09fc1e8420f861e0c6418984a683e70a1c16b41d184fa0b5a05cc0b9041d01f603e81d0817302e418b85128383091c0e0807c801308fc0f980090b3908a616d8328826f0af41144125824a04da123c20f038207420c8c3150a0d057e09d815e82bb05740c84245877a0ee2120c0e50b5108f610f8221052210a2107c0b909fd08061ee831507bd07be1f881e9863a07a20c8c505062a140a049c46f0632024a07bc12901ed06260f78189089a064421e41ef888a115c0cb843e816311840e0845a809709b4058402f805e00b424f4045808a012a0dfc2ef061506f60de81bf03dd05a6100816883cb0ac40f2824b06ae083a00ec2e10039050602d80830262091a00ec5b50039027e249835e80fb0c5c11e40298052050200ec2e1011a01f404f8301003a0b5a11ec1eb0a2d06a615c8034802f002400b40af8b3a0bf2031c2eb05ce02ca014c02900c602ba025c04b07a5057618b831d0a2904e618b831d09bd039e18e840480bf06a40ae81610272039c02f410f824e043a11cc2cf0012168210bc5a90ba5002e000800a8423039405941b5836a1194108831501c211a20dac211047a05e410b40c3818606d2108c23904220c640bc8466847b05e4279423989e605e4232405980b20b2a11bc1a3036508be06381b88453069c063422781e2174a0f7c1ef0011086615c82d4842f0c5407084f684230c6427a4209885e06aa00ac02500290816102837902fe0e5a102c17102f20df20fec10503db13340bc843483d30c5c23641e1865e0c5c18e84a683b3100c18a840083a307ac284414f843e088414841198a52147404e8546822b152408b8580821f00d40878571022615aa087c119022903de07b8034808301040874081810a03141a181b3041a0202041c2c9001212a2009c0070026020c0a7418d88921194231840d08da02b4211832d08ba096c0c641c586e6046c089854281ef03dc089811b0a7d06ee0e0820883570ba4078830c832b06542388179080d06560ca81ab09320c6424d41ab835605e420e41ab832a0c640bc841e832b065420a8179092906560c9819509320c54070849c832b05e420b841d032a06ac1eb8175094a0c54209820d084216541a682f1083506ae1b7837102ea0c5420982650841064e0c9841d063a10620c9c193033705e424c419382f20c7424b417b81e20a720b7c2450b920d820b4c1c50429033e06780d102650166181830500b1056e18c83f4823b0c641e140f181e205e40a6811d02b613a418c84e682b7053408e839906060e5c2cb82e9099a077c17f83f90476139403c84e6823b03c40c1811c827b01d419383510b4d047607084d10632133a078c0f1027a0f6c224837b06f20c0c18c811d089504f60ba8437027a056a09bc4550632114a078c14d02de03c40b4845305d204dc17f823b00f2114209bc14d02de03c41bf837d026d05be07080f082d303c409ec14d01c210d2078c16f086e05bc181846b089205a40bd81ab027a03c4220417b86060b8c13f827907cd05be0ad831902ea112a0adc3190871) (ReplayFast.packedGroup 6 0x1c028800d006a06e40138001016203b40d881b305a6019c002828b004a019400d81dd00d6023404a814504ea0a541aa833302d6026c1234025800e02c40d8802b011201bc0a381c5011601b40b58335066e099c0e981d5004a0252044c0070112071204ac115022614ea01ac0b30a810016057853c800302b4003802700f2000404b8095001a014405880050a6a146c081816301d6068c099400580a200340138007015a01e404a80970162001400080350942001c099819d028602dc032806f01f205b407d40b7822614ca059c1130a9d02b61418027801a0144084400d855a009c00682ad047e009a006c277050606cc0d2812d020e00341074051800e01440dc4067815a046c08b806705ee15fa056c0ad0163151c0898538815b02b417b80af8226152a056c2f70a79003e082800f03d9007611d81688027004c00e40a9805e0b5a047c08f01fd029e26d8019087d029612a84da81430c740bf83b8813f027c22981710891012e0c2804a813f05fc0bc84e6801300241ed409d830a07ba025c17d02ee1112020c111008100d6088804a800f001c01a40978222088204ac1110945024610c8034811f04441ac404f809e00d2028c11100a1023608880e2803f044400f408b82220a9a044c111027d021609180348103047c01a407f821a00d203dc10b006901e608880de80ef0ad401a407582220aea026c04d0069005e00b803480df01bc2a281130a6d01be08d81170af901b6036806580ca046c089851a80db01bc08d811700d901be08c81130a720274293406d8afe02742aa40678a96045c2c140658a3a045c29140538b16046c2a94017802e014a02fc01700bd018e00b818a80c3005c10b405d802e02ba02dc0170411016600b859c80ab005c02c404f802e02ca023c017011d010e00b833e807b005c0484039802e099201bc0170b8500be00b8492805b005c2cb4029802e09ca005c1850015009e00382ba803b00a4013801d050200b40bd83aa805b0c640134029863a009e090801d803a001c0c08034803b001c0778376802f005c0038035030a005c003803502ee0dea00bc01706fe05e41cc4017863a09ea00ac01700d900460038035062a0044077817708990046003803503420564008817702ae0dec104400b830205dc2194007803a003c00380150016030c0138099098606d40bc83fb01021222005c015003a003c003802703660264053800b032a00b4027808702ca003c0038325036a0b8411d8229018a0be42c880bd0165009e00a801d0051005600e800f000e005421280c300ca0264261818d07b9005600380a7003a1034032801d000e02641ee801508b208d42208089004e10740b2803301420c8c10684b30891009e0078007004e06e200ec007014e003c003801d062a00dc21284c30b3600bc0da81f708b6015c230403780220c540078007003a02640d984b508860804005801508ea059401b402781aa0a94256401583f2001a007c00f004e005421b4027801e05d40c18448801f009c008803d001d00de207845b010a00cc01c4027803a0054032401d8022019200bc05d002d002e1af82a501aa0b740a0805b020e0b5409780e5056a06f404f4009887a059c2254007846e08bc013801d001200440058179054a0184003839f04f1007600e8008805312d402a40278052002600584b5004e035403282a503660d7c134810705c20b740da8131054a041c00382d505720ad400480370706084201bc2f1069e0a5c10383150161009e25a8037004e10da01bc4b5001d002e0b1800b006e010c03c819a8087002c0ca403788ea10ac0ca400b8372002c11b80c68017058c005401d896a004402a400b8016004401681b900160304008801d02f2122200ec00b096a004402a80a9033202242df8037003a001c0da804702f213ec1cf82e503be0a4c15184ed0062025c11684ef043a097a01bc00b0053004400a4027801e05d4224400b82c606cc0dc824700ca12d412180370372030400381b3039200a4096802701d6022c052800b004216f402180630b22040c292400b8212049c15c800a808716f4031858a8053090c01b80070392091403780750892103422080290966077c16e849306620a8c05982c1021a0c8422c8053026a00c4021806680eb0c5422181b3030e0c54007844d081e00740568089016e06d2037c5bd00c616442c580f50af5019625a8092809f05e41fd400f862a01942264007801e001c06680d10672013c15c812680cb05d421d405582f213ec18984f8808f05e41e4402d82f2135a014c44902ea10da00ac18302f2133a008c179002a004401783190742033a00ac1790052004601780110b2a00f2008c179008e00bc00e802f05c20314016823b002200641af8229067a0b5c037829f05460054012824d042a01fc06f81b9018e020c05e80af00c604340f2402d80ea130c0174011805a004404a402d82f2011c008c011003200bc032802d062a0c640bc83a1019e13f2016c257042608ba008c1f700ee0154017825700320c64016826101e2004403d816f0482047203dc36302ea0d92016c31500ee07dc0168173079901de0178055011a026418c81790795015600c81f7045d014e095812901b6014a017c1b500aa00ba01ec1a5035500be0178095017200be01784b5062a05e400c8319007a058c0da822b09b2))) (q (q (ReplayFast.packedGroup 5 0xbc01280270176016a001c0cd00ba00140158003054a0a6c080801f003a0b740258016803b00ac001805d054a007c0808005003a014c06c401d8056000c02e82a5003e0114151804102020a6c14980cd000a01e403f801700b200340178033003a01cc0a4820306520934128807d0046079c1a28068803b01740158003054a0a8c066800500f201fc0068059003a00d4015800300ba0a9402280cd000a01e403f800d005e0a6c080801f002e016403d803d02a604ec013808b02ca163a01ec06b025a00f201ac07d005e01ec02e82a5008a0014023805f004e021c0b28325010100ae02e800501fa037406b82870069000e066805d000a00ac032800305aa0b140544003811e000c07f406584e20192015c00506be089416e802b00cb0ab4021400981420024036400b86320192000c0010015009e000802680230004008401b8002006a004c0010011025e0008190812b0004065409380020a02046c00104f9022e00080a2811300040e04081800207ba03ec00100f901d60008204805f0004017406f80020322036c001076d01ae00081ae807b00f40af404b8002012a034c00102b9019e14982a506d20142032c00100ca09bc22a4065863a0004124405780ae010202ec00100d1016e000809e80ab000404f8019035a00040038124808301040008285089d010618e8001008213fa01cc039000901460008192809f000404e4049839e03a4148404580020782020c17f08b100160008004807f0c0c0df401f803e020201ac1d100f1008e01181c6805f076418b80e68057020c02c828f0051009e09c80a4804b00bc09d8150802307a4239400b814606240bf8019014e143c0cb826c800f001c102805a800f00442d98303000e009402a802d03e6002a012c011019a002a008c5b306060c440088007040a0b0c02740118366012a005c5b306220abc0878041007d0006003818502ee097400881b303720d7c1528449000e0de418a800b089a09a416e8137047207dc00040118892004421e800706f2105c18a800b089a0ba401c859907b602ec223401b803602ac127401b847a102a007c0cd01a2043a006c24300b9000e0018078801305e412d4005829a003c0ba81830889000616a8001001a06e4028800702120a0c00280750556009404c80270012174c10082d300d60b5c045806c8013009c028800d000200140038109050601d415580250132001c049801b05e605dc0044027830a001a012c007004e0eec2e98025030a0c5423080490489009e0038319004b011422e80490771006e08d81170afd0016028800d02120a0c00280068003001c0568001000b0aa403a400182c6) (ReplayFast.packedGroup 3 0x182004c03f0059000e00080750071000602e800105ae013c000805b0012017400282df05ba020c048806900060164170807d0b32015a004c31d0125000e138807700850006001806900ba0a9402282a300820a4c002808103d2016c12c83510676003404b800103ea0022000c05b00ba0a8c02080810032004412c8351067607a400d8231054a0114149803100ce076c0aa808909860002006c0410462073405a81d70066022404a808c80070174152804505460104149804f035207c400180f7009a00240f4803100b6096404b8231017d000e02781a9001e017415280450546010414d829f000a01fc001800d0052)) (q (ReplayFast.packedGroup 1 0x88c028800905ae0b7416f800d0472053c2e9825104a604bc02180910092086c16680210296036401d808503f601c400a400d800a0b5c16f80a9057e) (ReplayFast.packedGroup 0 0x16c005800100060ba42cc80050b2a001c025801300aa01bc01b8063043e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10717 : (runProg 5 (evenMask 217) (s10717,get4 s10717 0) p10717).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  intro h16 h30 h62 h64 h78 h87 h88 h92 h93 h104 h112 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u64 (R u62 (R u30 Z3162 30) 62) 64)
  have u58 := (R u64 (R u62 (R u30 Z3171 30) 62) 64)
  have u54 := (R u64 (R u62 (R u30 Z3173 30) 62) 64)
  have u46 := (R u64 (R u62 (R u30 Z3174 30) 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s10717 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R u109 (R u107 Z2139 107) 109),(R Z5016 u112 112),(R u65 Z19 65)⟩,⟨(R Z506 u78 78),(R u113 Z2554 113),Z5257,(R Z506 u78 78)⟩,⟨Z1004,(R (R Z3104 u92 92) u128 128),Z5760,Z1004⟩,⟨(R u62 (R u30 Z1537 30) 62),(R (R Z4170 u78 78) u112 112),(R Z7571 u88 88),(R u62 (R u30 Z1537 30) 62)⟩⟩,⟨⟨(R u65 Z69 65),(R u107 Z2229 107),(R Z5087 u78 78),(R u65 Z69 65)⟩,⟨(R Z590 u16 16),Z2669,(R Z5377 u112 112),(R Z590 u16 16)⟩,⟨Z1128,Z3395,(R (R Z6777 u16 16) u58 58),Z1128⟩,⟨Z1605,(R Z4544 u93 93),Z1605,Z1605⟩⟩,⟨⟨(R u65 Z226 65),(R u107 Z2277 107),(R (R Z5133 u78 78) u112 112),(R u65 Z226 65)⟩,⟨Z809,(R u120 (R u87 Z2817 87) 120),(R Z5494 u112 112),Z809⟩,⟨(R Z1305 u93 93),Z3684,Z6968,(R Z1305 u93 93)⟩,⟨Z1742,Z4812,Z1742,Z1742⟩⟩,⟨⟨(R u87 Z343 87),(R u109 (R u107 Z2420 107) 109),(R Z5171 u78 78),(R u87 Z343 87)⟩,⟨Z933,Z2988,(R Z5708 u93 93),Z933⟩,⟨(R Z1411 u92 92),Z3881,(R (R Z7357 u16 16) u92 92),(R Z1411 u92 92)⟩,⟨Z1887,Z4922,Z1887,Z1887⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z2177 u46 46),(R Z5058 u78 78),(R u65 Z23 65)⟩,⟨(R u43 Z531 43),(R u113 Z2558 113),(R (R Z5263 u93 93) u112 112),(R u43 Z531 43)⟩,⟨(R (R Z1041 u88 88) u92 92),Z3252,(R Z5774 u112 112),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1573,(R Z4210 u93 93),(R (R Z7647 u88 88) u92 92),Z1573⟩⟩,⟨⟨(R u65 Z130 65),(R u107 Z2241 107),(R Z5092 u78 78),(R u65 Z130 65)⟩,⟨(R u45 Z622 45),(R u113 Z2708 113),Z5416,(R u45 Z622 45)⟩,⟨(R (R Z1145 u88 88) u94 94),Z3439,(R Z6905 u88 88),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u87 Z1615 87),(R Z4572 u112 112),(R u87 Z1615 87),(R u87 Z1615 87)⟩⟩,⟨⟨Z263,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R Z5143 u78 78) u93 93) u112 112),Z263⟩,⟨(R (R Z826 u78 78) u112 112),(R u120 (R u87 Z2823 87) 120),(R Z5502 u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨Z1341,Z3719,(R Z6975 u88 88),Z1341⟩,⟨Z1782,(R (R Z4854 u93 93) u112 112),Z1782,Z1782⟩⟩,⟨⟨(R u104 Z394 104),(R u113 Z2506 113),(R Z5182 u78 78),(R u104 Z394 104)⟩,⟨(R u87 Z981 87),(R u107 Z3031 107),(R Z5714 u93 93),(R u87 Z981 87)⟩,⟨Z1429,Z4062,(R Z7411 u88 88),Z1429⟩,⟨(R Z2018 u40 40),(R Z4955 u93 93),(R Z2018 u40 40),(R Z2018 u40 40)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2203,(R Z5073 u78 78),(R u65 Z30 65)⟩,⟨(R u107 Z554 107),Z2626,Z5276,(R u107 Z554 107)⟩,⟨Z1095,(R Z3262 u128 128),Z5787,Z1095⟩,⟨Z1579,Z4366,(R (R (R Z7764 u54 54) u58 58) u92 92),Z1579⟩⟩,⟨⟨Z160,(R u43 Z2247 43),(R Z5101 u78 78),Z160⟩,⟨(R u109 Z659 109),Z2731,Z5453,(R u109 Z659 109)⟩,⟨(R u87 Z1192 87),Z3464,(R Z6942 u54 54),(R u87 Z1192 87)⟩,⟨Z1625,Z4664,Z1625,Z1625⟩⟩,⟨⟨(R Z297 u78 78),(R u109 Z2325 109),(R Z5151 u78 78),(R Z297 u78 78)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u120 (R u104 Z2872 104) 120),(R Z5605 u93 93),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1355 u92 92) u94 94),Z3760,(R (R Z6980 u58 58) u88 88),(R (R Z1355 u92 92) u94 94)⟩,⟨Z1833,Z4867,Z1833,Z1833⟩⟩,⟨⟨Z455,(R u113 Z2515 113),(R Z5197 u93 93),Z455⟩,⟨Z991,(R u107 Z3042 107),(R (R Z5733 u93 93) u112 112),Z991⟩,⟨(R u62 (R u30 Z1523 30) 62),(R Z4128 u78 78),(R (R Z7430 u54 54) u88 88),(R u62 (R u30 Z1523 30) 62)⟩,⟨(R u120 (R u104 Z2078 104) 120),Z4965,(R u120 (R u104 Z2078 104) 120),(R u120 (R u104 Z2078 104) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u43 Z2214 43),(R Z5078 u78 78),(R u65 Z62 65)⟩,⟨Z559,(R Z2654 u56 56),(R (R Z5368 u93 93) u112 112),Z559⟩,⟨(R u30 Z1106 30),(R u64 (R u62 Z3276 62) 64),(R Z5867 u112 112),(R u30 Z1106 30)⟩,⟨Z1588,(R Z4516 u93 93),Z1588,Z1588⟩⟩,⟨⟨Z188,(R u107 Z2270 107),(R Z5124 u78 78),Z188⟩,⟨(R Z748 u16 16),(R u120 Z2776 120),(R Z5463 u93 93),(R Z748 u16 16)⟩,⟨Z1283,Z3653,(R Z6961 u92 92),Z1283⟩,⟨(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128),(R (R Z4763 u78 78) u112 112),(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128)⟩⟩,⟨⟨(R u87 Z329 87),(R u45 (R u43 Z2383 43) 45),(R (R Z5160 u78 78) u112 112),(R u87 Z329 87)⟩,⟨Z926,Z2942,(R Z5662 u93 93),Z926⟩,⟨(R Z1407 u92 92),Z3823,(R (R Z7297 u16 16) u92 92),(R Z1407 u92 92)⟩,⟨(R Z1862 u40 40),(R Z4906 u78 78),(R Z1862 u40 40),(R Z1862 u40 40)⟩⟩,⟨⟨Z475,(R u113 Z2550 113),Z5221,Z475⟩,⟨Z997,(R Z3099 u128 128),(R (R Z5744 u93 93) u112 112),Z997⟩,⟨(R u62 (R u30 Z1529 30) 62),(R (R Z4146 u78 78) u93 93),(R Z7526 u92 92),(R u62 (R u30 Z1529 30) 62)⟩,⟨(R u120 (R u104 Z2094 104) 120),(R Z5002 u93 93),(R u120 (R u104 Z2094 104) 120),(R u120 (R u104 Z2094 104) 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 (R u107 Z2140 107) 109),Z5020,(R u65 Z20 65)⟩,⟨(R Z507 u78 78),(R u113 Z2555 113),(R Z5258 u93 93),(R Z507 u78 78)⟩,⟨Z1006,(R u109 Z3143 109),(R Z5763 u112 112),Z1006⟩,⟨(R u62 (R u30 Z1538 30) 62),(R (R Z4172 u78 78) u112 112),(R Z7573 u88 88),(R u62 (R u30 Z1538 30) 62)⟩⟩,⟨⟨(R u65 Z70 65),(R u107 Z2230 107),(R Z5089 u78 78),(R u65 Z70 65)⟩,⟨(R Z614 u92 92),(R u120 Z2671 120),Z5381,(R Z614 u92 92)⟩,⟨Z1140,Z3432,(R Z6806 u88 88),Z1140⟩,⟨(R u87 Z1606 87),(R Z4552 u93 93),(R u87 Z1606 87),(R u87 Z1606 87)⟩⟩,⟨⟨Z247,(R u107 Z2278 107),(R Z5137 u78 78),Z247⟩,⟨Z811,(R u120 Z2818 120),Z5496,Z811⟩,⟨(R Z1306 u93 93),Z3707,(R Z6969 u58 58),(R Z1306 u93 93)⟩,⟨Z1768,Z4835,Z1768,Z1768⟩⟩,⟨⟨(R u87 Z346 87),(R u109 (R u107 Z2421 107) 109),(R (R Z5173 u78 78) u112 112),(R u87 Z346 87)⟩,⟨Z934,(R Z2994 u126 126),(R Z5709 u93 93),Z934⟩,⟨Z1416,Z3998,(R Z7399 u88 88),Z1416⟩,⟨(R u45 Z1892 45),(R Z4926 u93 93),(R u45 Z1892 45),(R u45 Z1892 45)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z2178 u46 46) u58 58),(R Z5063 u78 78),(R u65 Z24 65)⟩,⟨(R u107 Z547 107),(R u49 Z2576 49),(R Z5265 u93 93),(R u107 Z547 107)⟩,⟨(R u87 Z1071 87),(R Z3258 u128 128),Z5778,(R u87 Z1071 87)⟩,⟨Z1575,(R Z4212 u93 93),(R (R (R Z7683 u54 54) u58 58) u88 88),Z1575⟩⟩,⟨⟨Z141,(R u43 Z2243 43),(R Z5096 u78 78),Z141⟩,⟨(R u45 Z628 45),(R u113 Z2712 113),Z5442,(R u45 Z628 45)⟩,⟨(R (R Z1147 u88 88) u94 94),Z3460,(R (R Z6930 u16 16) u58 58),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u87 Z1616 87),Z4578,(R u87 Z1616 87),(R u87 Z1616 87)⟩⟩,⟨⟨Z267,(R u109 Z2315 109),(R (R Z5145 u78 78) u93 93),Z267⟩,⟨(R (R Z829 u78 78) u112 112),(R u87 Z2828 87),Z5507,(R (R Z829 u78 78) u112 112)⟩,⟨Z1342,Z3735,(R Z6977 u88 88),Z1342⟩,⟨Z1784,(R Z4856 u93 93),Z1784,Z1784⟩⟩,⟨⟨(R u104 Z397 104),(R u113 Z2507 113),(R (R Z5184 u78 78) u112 112),(R u104 Z397 104)⟩,⟨Z986,(R u107 Z3033 107),(R Z5716 u93 93),Z986⟩,⟨Z1439,Z4064,(R Z7419 u54 54),Z1439⟩,⟨(R Z2020 u40 40),Z4960,(R Z2020 u40 40),(R Z2020 u40 40)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2204,(R Z5075 u78 78),(R u65 Z31 65)⟩,⟨(R u107 Z556 107),Z2628,(R Z5316 u93 93),(R u107 Z556 107)⟩,⟨(R u30 Z1097 30),(R u64 (R u62 Z3265 62) 64),(R Z5810 u112 112),(R u30 Z1097 30)⟩,⟨Z1582,Z4368,Z1582,Z1582⟩⟩,⟨⟨Z161,(R u43 Z2249 43),(R (R Z5116 u78 78) u93 93),Z161⟩,⟨(R (R Z665 u78 78) u93 93),(R u120 Z2763 120),(R Z5454 u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R (R u87 Z1196 87) u88 88),Z3585,(R Z6947 u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128),Z4672,(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128)⟩⟩,⟨⟨(R Z299 u78 78),(R u109 Z2327 109),(R (R Z5152 u78 78) u112 112),(R Z299 u78 78)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u120 (R u104 Z2878 104) 120),(R Z5607 u93 93),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1356 u92 92) u94 94),Z3761,(R (R Z7032 u54 54) u58 58),(R (R Z1356 u92 92) u94 94)⟩,⟨Z1837,(R Z4878 u112 112),Z1837,Z1837⟩⟩,⟨⟨Z459,(R u113 Z2521 113),(R Z5211 u93 93),Z459⟩,⟨Z993,(R u107 Z3044 107),(R (R Z5738 u93 93) u112 112),Z993⟩,⟨(R u30 Z1525 30),(R Z4130 u78 78),(R Z7448 u92 92),(R u30 Z1525 30)⟩,⟨(R u120 (R u104 Z2081 104) 120),(R Z4986 u112 112),(R u120 (R u104 Z2081 104) 120),(R u120 (R u104 Z2081 104) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u43 Z2223 43),(R Z5082 u78 78),(R u65 Z64 65)⟩,⟨Z565,(R u120 Z2659 120),(R Z5370 u93 93),Z565⟩,⟨(R u30 Z1109 30),(R u64 (R u62 Z3277 62) 64),Z6718,(R u30 Z1109 30)⟩,⟨Z1591,(R Z4520 u93 93),Z1591,Z1591⟩⟩,⟨⟨Z191,(R u107 Z2271 107),(R Z5126 u78 78),Z191⟩,⟨(R Z749 u16 16),(R Z2785 u126 126),Z5480,(R Z749 u16 16)⟩,⟨Z1284,Z3654,Z6964,Z1284⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z4765 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩⟩,⟨⟨(R u87 Z332 87),(R u45 (R u43 Z2393 43) 45),(R Z5164 u78 78),(R u87 Z332 87)⟩,⟨Z927,Z2975,(R Z5667 u112 112),Z927⟩,⟨(R Z1408 u92 92),Z3830,(R Z7302 u16 16),(R Z1408 u92 92)⟩,⟨(R Z1863 u40 40),(R (R Z4910 u78 78) u93 93),(R Z1863 u40 40),(R Z1863 u40 40)⟩⟩,⟨⟨Z478,(R u113 Z2551 113),(R Z5236 u93 93),Z478⟩,⟨Z998,(R (R Z3100 u92 92) u128 128),(R (R Z5746 u93 93) u112 112),Z998⟩,⟨(R u62 (R u30 Z1532 30) 62),(R (R Z4148 u78 78) u93 93),(R (R Z7562 u54 54) u58 58),(R u62 (R u30 Z1532 30) 62)⟩,⟨(R (R u104 Z2097 104) u112 112),(R (R Z5007 u93 93) u112 112),(R (R u104 Z2097 104) u112 112),(R (R u104 Z2097 104) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u109 (R u107 Z2141 107) 109),(R Z5050 u112 112),(R u65 Z21 65)⟩,⟨(R u43 Z519 43),(R u113 Z2556 113),(R Z5259 u93 93),(R u43 Z519 43)⟩,⟨Z1007,(R u109 Z3145 109),Z5767,Z1007⟩,⟨(R u62 (R u30 Z1539 30) 62),(R Z4180 u78 78),(R (R Z7574 u54 54) u88 88),(R u62 (R u30 Z1539 30) 62)⟩⟩,⟨⟨(R u65 Z71 65),(R u107 Z2238 107),(R Z5090 u78 78),(R u65 Z71 65)⟩,⟨(R Z615 u92 92),(R u120 Z2672 120),(R Z5409 u112 112),(R Z615 u92 92)⟩,⟨(R (R Z1142 u88 88) u94 94),Z3433,(R (R Z6879 u54 54) u58 58),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u87 Z1607 87),Z4564,(R u87 Z1607 87),(R u87 Z1607 87)⟩⟩,⟨⟨Z261,(R u45 Z2306 45),(R (R Z5138 u78 78) u93 93),Z261⟩,⟨Z820,(R u120 (R u87 Z2820 87) 120),Z5498,Z820⟩,⟨Z1307,Z3708,(R Z6971 u88 88),Z1307⟩,⟨Z1780,Z4837,Z1780,Z1780⟩⟩,⟨⟨Z353,(R (R (R Z2457 u16 16) u40 40) u46 46),(R (R Z5178 u78 78) u112 112),Z353⟩,⟨(R u87 Z969 87),(R u43 Z3018 43),(R Z5711 u93 93),(R u87 Z969 87)⟩,⟨Z1421,(R Z4006 u93 93),(R Z7401 u92 92),Z1421⟩,⟨(R u109 Z1924 109),Z4953,(R u109 Z1924 109),(R u109 Z1924 109)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2201,(R (R Z5068 u78 78) u112 112),(R u65 Z27 65)⟩,⟨(R u107 Z548 107),(R u113 Z2616 113),(R Z5267 u93 93),(R u107 Z548 107)⟩,⟨(R u87 Z1072 87),(R Z3260 u128 128),(R Z5780 u112 112),(R u87 Z1072 87)⟩,⟨Z1576,(R Z4350 u112 112),(R (R Z7695 u58 58) u92 92),Z1576⟩⟩,⟨⟨Z158,(R u43 Z2244 43),(R (R Z5097 u78 78) u112 112),Z158⟩,⟨(R u45 Z634 45),(R u113 Z2714 113),Z5448,(R u45 Z634 45)⟩,⟨(R u87 Z1185 87),Z3462,Z6933,(R u87 Z1185 87)⟩,⟨(R u87 Z1618 87),Z4586,(R u87 Z1618 87),(R u87 Z1618 87)⟩⟩,⟨⟨Z289,(R u109 Z2316 109),(R (R Z5147 u78 78) u93 93),Z289⟩,⟨(R u113 (R u65 Z866 65) 113),(R u87 Z2832 87),(R Z5598 u93 93),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1353,Z3758,(R (R Z6978 u54 54) u88 88),Z1353⟩,⟨(R u43 Z1789 43),(R Z4858 u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩⟩,⟨⟨(R Z400 u88 88),(R u113 Z2508 113),(R (R Z5186 u78 78) u112 112),(R Z400 u88 88)⟩,⟨Z989,(R u107 Z3035 107),(R (R Z5720 u93 93) u112 112),Z989⟩,⟨(R u30 Z1471 30),(R Z4080 u93 93),(R (R Z7424 u88 88) u92 92),(R u30 Z1471 30)⟩,⟨(R Z2021 u40 40),(R Z4961 u112 112),(R Z2021 u40 40),(R Z2021 u40 40)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2205,(R Z5076 u78 78),(R u65 Z32 65)⟩,⟨(R u107 Z557 107),(R Z2650 u56 56),(R Z5352 u93 93),(R u107 Z557 107)⟩,⟨(R u30 Z1100 30),(R u64 (R u62 Z3267 62) 64),(R Z5831 u112 112),(R u30 Z1100 30)⟩,⟨Z1584,(R Z4472 u93 93),Z1584,Z1584⟩⟩,⟨⟨Z184,(R u43 Z2251 43),(R Z5117 u78 78),Z184⟩,⟨(R Z746 u16 16),(R u120 Z2764 120),(R Z5458 u93 93),(R Z746 u16 16)⟩,⟨(R (R u87 Z1197 87) u88 88),Z3587,(R Z6959 u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R Z4757 u78 78) u93 93),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩⟩,⟨⟨Z300,(R u109 Z2328 109),(R Z5154 u78 78),Z300⟩,⟨Z920,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R Z5653 u93 93),Z920⟩,⟨(R (R Z1359 u92 92) u94 94),Z3797,(R Z7215 u88 88),(R (R Z1359 u92 92) u94 94)⟩,⟨Z1853,Z4880,Z1853,Z1853⟩⟩,⟨⟨Z471,(R u49 Z2525 49),Z5216,Z471⟩,⟨Z994,Z3052,(R Z5740 u93 93),Z994⟩,⟨(R u62 (R u30 Z1526 30) 62),(R Z4132 u78 78),(R (R Z7502 u88 88) u92 92),(R u62 (R u30 Z1526 30) 62)⟩,⟨(R u120 (R u104 Z2085 104) 120),Z4988,(R u120 (R u104 Z2085 104) 120),(R u120 (R u104 Z2085 104) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u43 Z2225 43),(R (R Z5083 u78 78) u112 112),(R u65 Z65 65)⟩,⟨Z579,Z2663,(R Z5372 u93 93),Z579⟩,⟨(R u30 Z1112 30),(R u64 (R u62 Z3280 62) 64),(R Z6719 u88 88),(R u30 Z1112 30)⟩,⟨(R u87 Z1603 87),(R Z4532 u93 93),(R u87 Z1603 87),(R u87 Z1603 87)⟩⟩,⟨⟨Z192,(R u107 Z2272 107),(R (R Z5127 u78 78) u93 93),Z192⟩,⟨Z773,Z2787,Z5487,Z773⟩,⟨(R Z1302 u93 93),Z3656,Z6966,(R Z1302 u93 93)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z4767 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩⟩,⟨⟨(R u87 Z336 87),(R u45 (R u43 Z2395 43) 45),(R (R Z5167 u78 78) u112 112),(R u87 Z336 87)⟩,⟨Z929,Z2976,Z5671,Z929⟩,⟨(R Z1409 u92 92),Z3861,(R (R (R Z7333 u16 16) u88 88) u92 92),(R Z1409 u92 92)⟩,⟨(R u104 Z1876 104),(R (R Z4916 u78 78) u112 112),(R u104 Z1876 104),(R u104 Z1876 104)⟩⟩,⟨⟨Z501,(R u113 Z2552 113),(R Z5247 u93 93),Z501⟩,⟨Z1000,(R (R Z3101 u92 92) u128 128),(R Z5751 u93 93),Z1000⟩,⟨(R u62 (R u30 Z1534 30) 62),(R Z4150 u78 78),(R Z7567 u88 88),(R u62 (R u30 Z1534 30) 62)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5009 u93 93),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z2176 u46 46) u58 58),(R Z5057 u78 78),(R u65 Z22 65)⟩,⟨(R u43 Z522 43),(R u113 Z2557 113),(R Z5260 u93 93),(R u43 Z522 43)⟩,⟨(R (R Z1037 u88 88) u92 92),Z3211,Z5773,(R (R Z1037 u88 88) u92 92)⟩,⟨Z1572,(R Z4188 u78 78),(R (R Z7576 u58 58) u88 88),Z1572⟩⟩,⟨⟨(R u65 Z117 65),(R u107 Z2240 107),(R (R Z5091 u78 78) u93 93),(R u65 Z117 65)⟩,⟨(R Z616 u92 92),Z2674,(R Z5411 u112 112),(R Z616 u92 92)⟩,⟨(R (R Z1143 u88 88) u94 94),Z3434,Z6904,(R (R Z1143 u88 88) u94 94)⟩,⟨Z1608,(R Z4570 u112 112),Z1608,Z1608⟩⟩,⟨⟨Z262,(R u45 Z2310 45),(R (R Z5139 u78 78) u93 93),Z262⟩,⟨(R (R Z825 u78 78) u112 112),(R u120 (R u87 Z2822 87) 120),(R Z5500 u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨(R u30 Z1308 30),Z3715,(R (R Z6972 u88 88) u92 92),(R u30 Z1308 30)⟩,⟨Z1781,(R Z4849 u93 93),Z1781,Z1781⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R u49 Z2490 49),(R Z5180 u78 78),(R (R Z375 u16 16) u40 40)⟩,⟨(R u87 Z979 87),(R u107 Z3028 107),(R (R Z5712 u93 93) u112 112),(R u87 Z979 87)⟩,⟨Z1423,(R Z4008 u93 93),Z7406,Z1423⟩,⟨Z1994,Z4954,Z1994,Z1994⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2202,(R Z5072 u78 78),(R u65 Z29 65)⟩,⟨(R u107 Z551 107),(R u113 Z2617 113),(R Z5272 u112 112),(R u107 Z551 107)⟩,⟨(R Z1093 u93 93),(R Z3261 u128 128),(R Z5782 u112 112),(R Z1093 u93 93)⟩,⟨Z1578,(R Z4352 u112 112),(R (R Z7746 u58 58) u92 92),Z1578⟩⟩,⟨⟨Z159,(R u43 Z2246 43),(R Z5099 u78 78),Z159⟩,⟨(R u109 Z657 109),(R u113 Z2718 113),(R Z5449 u112 112),(R u109 Z657 109)⟩,⟨(R u87 Z1191 87),Z3463,(R Z6934 u88 88),(R u87 Z1191 87)⟩,⟨(R Z1621 u93 93),(R Z4656 u112 112),(R Z1621 u93 93),(R Z1621 u93 93)⟩⟩,⟨⟨(R Z295 u78 78),(R u109 Z2322 109),(R Z5148 u78 78),(R Z295 u78 78)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u87 Z2833 87),(R (R Z5603 u93 93) u112 112),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1354 u92 92) u94 94),Z3759,(R Z6979 u88 88),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u107 Z1830 107),(R Z4863 u112 112),(R u107 Z1830 107),(R u107 Z1830 107)⟩⟩,⟨⟨(R u65 Z440 65),(R u113 Z2511 113),(R Z5191 u78 78),(R u65 Z440 65)⟩,⟨Z990,(R u107 Z3037 107),(R (R Z5727 u93 93) u112 112),Z990⟩,⟨(R u30 Z1522 30),(R Z4126 u78 78),(R Z7429 u88 88),(R u30 Z1522 30)⟩,⟨Z2048,Z4963,Z2048,Z2048⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u43 Z2212 43),(R (R Z5077 u78 78) u93 93),(R u65 Z34 65)⟩,⟨(R u107 Z558 107),(R Z2653 u56 56),(R Z5363 u93 93),(R u107 Z558 107)⟩,⟨(R u30 Z1103 30),(R u64 (R u62 Z3268 62) 64),(R Z5856 u112 112),(R u30 Z1103 30)⟩,⟨Z1585,(R Z4514 u93 93),Z1585,Z1585⟩⟩,⟨⟨Z187,(R u43 Z2252 43),(R (R Z5122 u78 78) u112 112),Z187⟩,⟨(R Z747 u16 16),(R u120 Z2773 120),(R (R Z5459 u93 93) u112 112),(R Z747 u16 16)⟩,⟨Z1255,Z3613,Z6960,Z1255⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(R Z4758 u78 78),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩⟩,⟨⟨Z309,(R u109 Z2360 109),(R Z5156 u78 78),Z309⟩,⟨Z924,(R u113 Z2928 113),(R (R Z5658 u93 93) u112 112),Z924⟩,⟨Z1362,Z3800,(R (R Z7295 u16 16) u88 88),Z1362⟩,⟨(R Z1858 u40 40),(R Z4905 u78 78),(R Z1858 u40 40),(R Z1858 u40 40)⟩⟩,⟨⟨Z472,(R u113 Z2549 113),(R Z5217 u112 112),Z472⟩,⟨Z996,(R u64 Z3070 64),(R Z5742 u93 93),Z996⟩,⟨(R u62 (R u30 Z1528 30) 62),(R Z4138 u78 78),(R Z7507 u88 88),(R u62 (R u30 Z1528 30) 62)⟩,⟨(R u120 (R u104 Z2091 104) 120),Z4990,(R u120 (R u104 Z2091 104) 120),(R u120 (R u104 Z2091 104) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u107 Z2228 107),(R Z5085 u78 78),(R u65 Z67 65)⟩,⟨(R Z588 u16 16),(R u120 Z2665 120),Z5373,(R Z588 u16 16)⟩,⟨Z1127,Z3339,(R (R Z6775 u16 16) u54 54),Z1127⟩,⟨Z1604,(R (R Z4536 u93 93) u112 112),Z1604,Z1604⟩⟩,⟨⟨Z193,(R u107 Z2276 107),(R Z5128 u78 78),Z193⟩,⟨Z776,(R u120 Z2815 120),Z5493,Z776⟩,⟨Z1304,Z3680,(R Z6967 u54 54),Z1304⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z4773 u93 93),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩⟩,⟨⟨(R u87 Z340 87),(R u109 (R u107 Z2419 107) 109),(R Z5169 u78 78),(R u87 Z340 87)⟩,⟨Z932,Z2987,(R Z5701 u112 112),Z932⟩,⟨(R Z1410 u92 92),Z3875,(R (R Z7338 u16 16) u88 88),(R Z1410 u92 92)⟩,⟨Z1879,(R Z4920 u78 78),Z1879,Z1879⟩⟩,⟨⟨Z505,(R u113 Z2553 113),Z5248,Z505⟩,⟨Z1002,(R (R Z3103 u92 92) u128 128),(R Z5756 u112 112),Z1002⟩,⟨(R u62 (R u30 Z1535 30) 62),(R Z4152 u78 78),(R (R Z7568 u88 88) u92 92),(R u62 (R u30 Z1535 30) 62)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5011 u93 93),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10717 ok10717)
