import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s39318 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227973) (lf 8560226092389193351210) (lf 57349)) (node (lf 15906349229) (lf 6862945487022662680606) (lf 15906349229) (lf 15906349229)) (node (lf 1663051) (lf 1062965523287736382) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 7674692289463813898254) (lf 16040911047) (lf 16040911047))) (node (node (lf 2885787659) (lf 3473789) (lf 1153029269363392572) (lf 2885787659)) (node (lf 34638441930791) (lf 7600878308063751618604) (lf 34638441930791) (lf 34638441930791)) (node (lf 62128917192783) (lf 8781388844198808289288) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194347) (lf 1153051256911921172) (lf 16175194347) (lf 16175194347))) (node (node (lf 12550627467) (lf 878307492667850806) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311931) (lf 954868682440998976) (lf 68723839311931) (lf 68723839311931)) (node (lf 2023635) (lf 765690004797243404) (lf 2023635) (lf 2023635)) (node (lf 17114783927) (lf 1071964474192019524) (lf 17114783927) (lf 17114783927))) (node (node (lf 12282290311) (lf 105564659515436) (lf 12282290311) (lf 12282290311)) (node (lf 614467) (lf 950367283447365652) (lf 614467) (lf 614467)) (node (lf 12986944728738600517712) (lf 936849882931986444) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17248952513) (lf 1153049058962374692) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1597579) (lf 3424597) (lf 7231970451485188653106) (lf 1597579)) (node (lf 16040583311) (lf 7084387480700872769566) (lf 16040583311) (lf 16040583311)) (node (lf 51132458639373) (lf 87970057125896) (lf 51132458639373) (lf 51132458639373)) (node (lf 15638257833) (lf 1153055654555844622) (lf 15638257833) (lf 15638257833))) (node (node (lf 10671480971) (lf 12215148598) (lf 8560172060188781084734) (lf 10671480971)) (node (lf 100617327796375) (lf 9371783759039157452854) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709085573321) (lf 8560054936911655288840) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856913489) (lf 765703206855852070) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10551960982613777399830) (lf 1008913531800387648) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738356211743) (lf 927853681746493516) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101272265) (lf 91270202834956) (lf 15101272265) (lf 15101272265)) (node (lf 17248755897) (lf 6936723459416915230756) (lf 17248755897) (lf 17248755897))) (node (node (lf 11342766245) (lf 131953610063926) (lf 11342766245) (lf 11342766245)) (node (lf 117111747289221) (lf 950357388916310052) (lf 117111747289221) (lf 117111747289221)) (node (lf 876647) (lf 1062953972912341004) (lf 876647) (lf 876647)) (node (lf 3326221) (lf 1153022670817132582) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11074084997) (lf 3195235) (lf 7674692312553558081592) (lf 11074084997)) (node (lf 133602945163411) (lf 8855355976573503766558) (lf 133602945163411) (lf 133602945163411)) (node (lf 1062963875027697860) (lf 7010402333927667777544) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16846282987) (lf 9002749779680795328532) (lf 16846282987) (lf 16846282987))) (node (node (lf 3422724115) (lf 16107724912) (lf 1153052359644790852) (lf 3422724115)) (node (lf 105565532897448) (lf 9371810782835944980538) (lf 105565532897448) (lf 105565532897448)) (node (lf 1728659) (lf 9002839845076273135624) (lf 1728659) (lf 1728659)) (node (lf 141303419347153) (lf 140748898172970) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 15100813471) (lf 1144037463741677664) (lf 15100813471) (lf 15100813471)) (node (lf 12819325111) (lf 950360685572194312) (lf 12819325111) (lf 12819325111)) (node (lf 1827019) (lf 846766893925957644) (lf 1827019) (lf 1827019)) (node (lf 17114816699) (lf 6789203550022498926628) (lf 17114816699) (lf 17114816699))) (node (node (lf 10994736881380184383522) (lf 123158187999296) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 1646665) (lf 1044951123436044330) (lf 1646665) (lf 1646665)) (node (lf 1990819) (lf 140753863868428) (lf 1990819) (lf 1990819)) (node (lf 3227941) (lf 1153049059096592422) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208417415) (lf 3244399) (lf 8781713129760258621496) (lf 11208417415)) (node (lf 7852154901) (lf 864783495753891880) (lf 7852154901) (lf 7852154901)) (node (lf 113813078204559) (lf 855771899257929736) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057823949) (lf 8707691946493453205524) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12282159251) (lf 954852741804097566) (lf 12282159251) (lf 12282159251)) (node (lf 138001394393267) (lf 7600959383852160712768) (lf 138001394393267) (lf 138001394393267)) (node (lf 729159) (lf 7674728314962298044424) (lf 729159) (lf 729159)) (node (lf 8389566579) (lf 855787294031331388) (lf 8389566579) (lf 8389566579))) (node (node (lf 125905692598437) (lf 10604216350) (lf 125905692598437) (lf 125905692598437)) (node (lf 175926223028284) (lf 122608163454988) (lf 175926223028284) (lf 175926223028284)) (node (lf 15101305045) (lf 855777391849848844) (lf 15101305045) (lf 15101305045)) (node (lf 115457101795695841518534718) (lf 8707709969688055742500) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 59927477723179) (lf 139651667968076) (lf 59927477723179) (lf 59927477723179)) (node (lf 119311039013061) (lf 950373882933149752) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638241477) (lf 7010510423617259749390) (lf 15638241477) (lf 15638241477)) (node (lf 3522869) (lf 1153022671085568042) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424585) (lf 1153049059365027882) (lf 77978150488493595035746308)) (node (lf 1564843) (lf 8264898036627138740254) (lf 1564843) (lf 1564843)) (node (lf 15772262603) (lf 1062965523690389572) (lf 15772262603) (lf 15772262603)) (node (lf 1908841) (lf 1153024868229808142) (lf 1908841) (lf 1908841))) (node (node (lf 11476885643) (lf 3383707) (lf 9002947960054632546364) (lf 11476885643)) (node (lf 93696104730989123407855638) (lf 7527136367765052981292) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 62127843418185) (lf 6567788562548890320904) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735759) (lf 765702107344224292) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12684894357) (lf 918841538850160698) (lf 12684894357) (lf 12684894357)) (node (lf 4362575917) (lf 9371954901322555981888) (lf 4362575917) (lf 4362575917)) (node (lf 1826967) (lf 936826793187459084) (lf 1826967) (lf 1826967)) (node (lf 16577896633) (lf 1071971071261786192) (lf 16577896633) (lf 16577896633))) (node (node (lf 8486322021408760414342) (lf 116559775957036) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1613893) (lf 140751649538068) (lf 1613893) (lf 1613893)) (node (lf 1585320401457315920) (lf 1098979471933243404) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3187075) (lf 1153052357497307172) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 3359067) (lf 9002857882564526833714) (lf 1089541)) (node (lf 1974445) (lf 8855274911780210950174) (lf 1974445) (lf 1974445)) (node (lf 100344827885064449117683724) (lf 828737101985054728) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16175145161) (lf 828750302298963988) (lf 16175145161) (lf 16175145161))) (node (node (lf 113810124955783) (lf 13087752250) (lf 8781587032269226901566) (lf 113810124955783)) (node (lf 9076653869361651925142) (lf 8265060179407863906358) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 132505178579145) (lf 7674647250169005228040) (lf 132505178579145) (lf 132505178579145)) (node (lf 1657386792527921232) (lf 1044926383753330726) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 88521357615247) (lf 1144021520621748288) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823216705591) (lf 9372026965513663807564) (lf 69823216705591) (lf 69823216705591)) (node (lf 1007709) (lf 103364830920716) (lf 1007709) (lf 1007709)) (node (lf 1153056760913395896) (lf 8781397866791225835556) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 12416524453) (lf 109963645616186) (lf 12416524453) (lf 12416524453)) (node (lf 8412670170696942895236) (lf 950373881590972452) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925349) (lf 140750642249740) (lf 1925349) (lf 1925349)) (node (lf 3440913) (lf 8707709970787567370278) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13221798021) (lf 3178857) (lf 9002857885863061717048) (lf 13221798021)) (node (lf 1089971177395601554) (lf 9371873817837565493278) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1695823) (lf 720657313366704136) (lf 1695823) (lf 1695823)) (node (lf 9224444023324234301610) (lf 6789167512429386874900) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013723795) (lf 17046986878) (lf 1153049061915164752) (lf 12013723795)) (node (lf 33539064487979) (lf 8265060181606887161914) (lf 33539064487979) (lf 33539064487979)) (node (lf 102762089264516544363790356) (lf 7674692286165279014920) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175145169) (lf 936846589766008882) (lf 16175145169) (lf 16175145169))) (node (node (lf 319523) (lf 139651063988348) (lf 319523) (lf 319523)) (node (lf 17114325179) (lf 950373879711924232) (lf 17114325179) (lf 17114325179)) (node (lf 2056403) (lf 1044925280483049484) (lf 2056403) (lf 2056403)) (node (lf 68727329366077) (lf 9002812838871671652388) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550774955) (lf 112163608428616) (lf 12550774955) (lf 12550774955)) (node (lf 57729259970569) (lf 140752455024682) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315726437) (lf 828750301896310798) (lf 7315726437) (lf 7315726437)) (node (lf 3211559) (lf 6789203553321033809962) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4899020805) (lf 3457393) (lf 1153055657374416952) (lf 4899020805)) (node (lf 3825508373) (lf 7600977385056530694184) (lf 3825508373) (lf 3825508373)) (node (lf 8191291231262545068174) (lf 1062937482117349384) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1080994218402152620) (lf 7231970434992514236436) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 819742003734659206) (lf 107212987924510) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 138001528610987) (lf 900825486912454720) (lf 138001528610987) (lf 138001528610987)) (node (lf 679959) (lf 8781587002582412951560) (lf 679959) (lf 679959)) (node (lf 16443662549) (lf 1062952876890751036) (lf 16443662549) (lf 16443662549))) (node (node (lf 1026913085091496068) (lf 102265856147496) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12953575609) (lf 129756532932620) (lf 12953575609) (lf 12953575609)) (node (lf 1810645) (lf 1071950177184858124) (lf 1810645) (lf 1810645)) (node (lf 141304358953151) (lf 7674701308757696561188) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 59926403915789) (lf 13825441870) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502109321) (lf 140752455139384) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676901) (lf 7674611224670521081870) (lf 15906676901) (lf 15906676901)) (node (lf 3359035) (lf 8560136020396645777450) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335429) (lf 3457357) (lf 1153052357899960362) (lf 1335429)) (node (lf 1368207) (lf 6715389548831227346974) (lf 1368207) (lf 1368207)) (node (lf 15772246155) (lf 1098994321514725456) (lf 15772246155) (lf 15772246155)) (node (lf 13282160193960349040712) (lf 1153029266276384782) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 5167489035) (lf 3506559) (lf 9003056046445689634876) (lf 5167489035)) (node (lf 135802102669491) (lf 7600977387255553949740) (lf 135802102669491) (lf 135802102669491)) (node (lf 7583965261) (lf 8560036922513145774088) (lf 7583965261) (lf 7583965261)) (node (lf 17114718443) (lf 855774099891798052) (lf 17114718443) (lf 17114718443))) (node (node (lf 103364831690900) (lf 1080971125435793466) (lf 103364831690900) (lf 103364831690900)) (node (lf 12953559227) (lf 7600977402648716738632) (lf 12953559227) (lf 12953559227)) (node (lf 9076798002143725928598) (lf 87970862497804) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17248985321) (lf 140753058922600) (lf 17248985321) (lf 17248985321))) (node (node (lf 57727112241189) (lf 139649520484396) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681115943859833552900) (lf 116010423418930) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 141302345441441) (lf 936852081955274764) (lf 141302345441441) (lf 141302345441441)) (node (lf 3350935) (lf 8560054953404329705510) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3375457) (lf 1153025970157371442) (lf 4630585349)) (node (lf 16174653609) (lf 7600923336363444011038) (lf 16174653609) (lf 16174653609)) (node (lf 130306155323595) (lf 936823494652559368) (lf 130306155323595) (lf 130306155323595)) (node (lf 1925227) (lf 1098966279941685268) (lf 1925227) (lf 1925227))) (node (node (lf 1006739465) (lf 13691543628) (lf 1153051259730493502) (lf 1006739465)) (node (lf 1515577) (lf 9371954895824997842998) (lf 1515577) (lf 1515577)) (node (lf 1080978823360118984) (lf 1153019370268934152) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507192074449) (lf 828755800662409258) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 87421577519247) (lf 112161125793868) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953575611) (lf 9371954909019137376334) (lf 12953575611) (lf 12953575611)) (node (lf 614427) (lf 127554087092236) (lf 614427) (lf 614427)) (node (lf 2056315) (lf 6936741473815424745508) (lf 2056315) (lf 2056315))) (node (node (lf 128105521160357) (lf 123157785346106) (lf 128105521160357) (lf 128105521160357)) (node (lf 6912860231) (lf 950352991003951142) (lf 6912860231) (lf 6912860231)) (node (lf 1925351) (lf 1098992666072973324) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 1153025969352065062) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617319431) (lf 3342697) (lf 7674728341350577111096) (lf 2617319431)) (node (lf 3825623077) (lf 1144001175227432990) (lf 3825623077) (lf 3825623077)) (node (lf 100949364644900102929465358) (lf 7674512142180183867400) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930605) (lf 6789203541226405904404) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5704425491) (lf 878296495940796446) (lf 1153055658985029712) (lf 5704425491)) (node (lf 94902964506261946789871642) (lf 8855364999165921312826) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 134704738771093) (lf 9002857859474782650376) (lf 134704738771093) (lf 134704738771093)) (node (lf 7852679219) (lf 846777895753318456) (lf 7852679219) (lf 7852679219))) (node (node (lf 1368227) (lf 102265185058846) (lf 1368227) (lf 1368227)) (node (lf 140200551833759) (lf 140752454746120) (lf 140200551833759) (lf 140200551833759)) (node (lf 2056347) (lf 140748494503948) (lf 2056347) (lf 2056347)) (node (lf 14020088513050138345532) (lf 8560118002699601379364) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12550758539) (lf 131954818023496) (lf 12550758539) (lf 12550758539)) (node (lf 99135754491495030974873608) (lf 950373882530496562) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7852630117) (lf 140748226936846) (lf 7852630117) (lf 7852630117)) (node (lf 3162411) (lf 1153019372550635562) (lf 3162411) (lf 3162411)))) (node (node (node (lf 110512261111941) (lf 3252619) (lf 8707718990081450033212) (lf 110512261111941)) (node (lf 7852236837) (lf 9371864816135868874792) (lf 7852236837) (lf 7852236837)) (node (lf 1712209) (lf 6125057697579801018376) (lf 1712209) (lf 1712209)) (node (lf 1080994217999302828) (lf 9002857866071852417044) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1302683) (lf 918841537910636588) (lf 1302683) (lf 1302683)) (node (lf 9224227824150620029098) (lf 918839885421969472) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 974871) (lf 8781695088973470040072) (lf 974871) (lf 974871)) (node (lf 8523800631) (lf 936853186835775550) (lf 8523800631) (lf 8523800631))) (node (node (lf 10847144912192706764834) (lf 113260972589096) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 141300197728441) (lf 950352989393338382) (lf 141300197728441) (lf 141300197728441)) (node (lf 1040479) (lf 846774590507466764) (lf 1040479) (lf 1040479)) (node (lf 9445881521099197104318) (lf 1153029267752779812) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 11611234469) (lf 14228095060) (lf 11611234469) (lf 11611234469)) (node (lf 128107132035209) (lf 1062972120223285308) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449944167) (lf 6789203537927871021070) (lf 7449944167) (lf 7449944167)) (node (lf 3375425) (lf 1153024870108856362) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335431) (lf 3457359) (lf 8707691962986127622194) (lf 1335431)) (node (lf 1958031) (lf 7084369466302363254814) (lf 1958031) (lf 1958031)) (node (lf 42336231399437) (lf 1099008065611399276) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282160193960348811304) (lf 1153035863346249742) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1171471) (lf 11275624488) (lf 1153051259596275772) (lf 1171471)) (node (lf 101717107859607) (lf 7084387493895012302902) (lf 101717107859607) (lf 101717107859607)) (node (lf 7584096337) (lf 6789167505832317108232) (lf 7584096337) (lf 7584096337)) (node (lf 9372026984762366017742) (lf 1062939682751217700) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 120958896783508) (lf 1144021520219095098) (lf 120958896783508) (lf 120958896783508)) (node (lf 1564735) (lf 8855446071655795523656) (lf 1564735) (lf 1564735)) (node (lf 6510288969) (lf 846758097832804364) (lf 6510288969) (lf 6510288969)) (node (lf 16443580601) (lf 140753461575790) (lf 16443580601) (lf 16443580601))) (node (node (lf 31338833158153) (lf 112162400469046) (lf 31338833158153) (lf 31338833158153)) (node (lf 125908377215173) (lf 17181179987) (lf 125908377215173) (lf 125908377215173)) (node (lf 9445746397716005191840) (lf 1098981670956531724) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3326217) (lf 6936804525309719674918) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483200005) (lf 3490145) (lf 1153051258925187122) (lf 2483200005)) (node (lf 3959873587) (lf 9371810767442782191646) (lf 3959873587) (lf 3959873587)) (node (lf 130306960662733) (lf 6124958618387998687240) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040960235) (lf 6789140490831622602772) (lf 16040960235) (lf 16040960235))) (node (node (lf 149538950201356) (lf 14228676692) (lf 9002947964452679057476) (lf 149538950201356)) (node (lf 4362543145) (lf 7600923351756606799930) (lf 4362543145) (lf 4362543145)) (node (lf 696403) (lf 7674674271766769500168) (lf 696403) (lf 696403)) (node (lf 16175194321) (lf 936842191719497770) (lf 16175194321) (lf 16175194321))) (node (node (lf 8191210140627843104910) (lf 1080977171206242382) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 140200686117047) (lf 122604673400840) (lf 140200686117047) (lf 140200686117047)) (node (lf 1810643) (lf 17181179916) (lf 1810643) (lf 1810643)) (node (lf 8389615675) (lf 8707628904894762926116) (lf 8389615675) (lf 8389615675))) (node (node (lf 15637749897) (lf 109964048269376) (lf 15637749897) (lf 15637749897)) (node (lf 15503843527) (lf 950357389318963242) (lf 15503843527) (lf 15503843527)) (node (lf 1990891) (lf 1071986461069115404) (lf 1990891) (lf 1990891)) (node (lf 3490079) (lf 8781587019075087368230) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208302727) (lf 3309933) (lf 9002947957855609290808) (lf 11208302727)) (node (lf 4094058517) (lf 7527136365566029725736) (lf 4094058517) (lf 4094058517)) (node (lf 114912858300559) (lf 765699906710355976) (lf 114912858300559) (lf 114912858300559)) (node (lf 110016382146554406048989228) (lf 9002812830075578630164) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 116558232961156) (lf 878304192522305566) (lf 1153052362329145452) (lf 116558232961156)) (node (lf 105016045559979) (lf 1008908579434659898) (lf 105016045559979) (lf 105016045559979)) (node (lf 8117540287063797563540) (lf 8560145008904202862600) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16846315699) (lf 1044936279357980728) (lf 16846315699) (lf 16846315699))) (node (node (lf 3020234789) (lf 113260301500446) (lf 3020234789) (lf 3020234789)) (node (lf 35738356260921) (lf 116009885581324) (lf 35738356260921) (lf 35738356260921)) (node (lf 8389402717) (lf 140748628738060) (lf 8389402717) (lf 8389402717)) (node (lf 14093884496544902529118) (lf 7010609514903689986084) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 33538124898341) (lf 116561923440716) (lf 33538124898341) (lf 33538124898341)) (node (lf 128106595147973) (lf 140751649783858) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852564517) (lf 7674584203072756809742) (lf 7852564517) (lf 7852564517)) (node (lf 3326251) (lf 8560118005998136262698) (lf 3326251) (lf 3326251)))) (node (node (node (lf 109962438189190) (lf 3375485) (lf 8560172059089269456956) (lf 109962438189190)) (node (lf 11363716799950966112276) (lf 954855488301465640) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 5436465229) (lf 7231862342004387381256) (lf 5436465229) (lf 5436465229)) (node (lf 13503521126143666995278) (lf 9002947938064399990804) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10671579283) (lf 107213927448620) (lf 10671579283) (lf 10671579283)) (node (lf 9224227823600260169882) (lf 8855365002464456196160) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1777863) (lf 1153055654153191432) (lf 1777863) (lf 1777863)) (node (lf 2023607) (lf 1098982773421408318) (lf 2023607) (lf 2023607))) (node (node (lf 12282306727) (lf 11275305000) (lf 12282306727) (lf 12282306727)) (node (lf 17248559289) (lf 950350790772703252) (lf 17248559289) (lf 17248559289)) (node (lf 2089183) (lf 140749434142732) (lf 2089183) (lf 2089183)) (node (lf 17249067233) (lf 9002947946860493013028) (lf 17249067233) (lf 17249067233))) (node (node (lf 130303739125925) (lf 139653010145376) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560226109437932765320) (lf 140752455172156) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577798375) (lf 7674674275065304383502) (lf 16577798375) (lf 16577798375)) (node (lf 3522881) (lf 1153025969620500522) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 90117) (lf 3293509) (lf 8707800044979138199594) (lf 90117)) (node (lf 130304812884133) (lf 7084306415907579953182) (lf 130304812884133) (lf 130304812884133)) (node (lf 5302231115) (lf 1071972722542493758) (lf 5302231115) (lf 5302231115)) (node (lf 16577781927) (lf 8560136005003482988558) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885804043) (lf 3506557) (lf 8560226102284798001212) (lf 2885804043)) (node (lf 34638307680295) (lf 7822239236948668891180) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510223439) (lf 9002749773083725561864) (lf 6510223439) (lf 6510223439)) (node (lf 140203907735783) (lf 1153052356423565332) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10805797013) (lf 100066497888310) (lf 10805797013) (lf 10805797013)) (node (lf 4094124077) (lf 9371900858127027437632) (lf 4094124077) (lf 4094124077)) (node (lf 1728663) (lf 828740400519954444) (lf 1728663) (lf 1728663)) (node (lf 16577781943) (lf 140750643003460) (lf 16577781943) (lf 16577781943))) (node (node (lf 15503646887) (lf 109962706092076) (lf 15503646887) (lf 15503646887)) (node (lf 1614019) (lf 950373880517230612) (lf 1614019) (lf 1614019)) (node (lf 12986944728738600517712) (lf 1044936275599491084) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17248821441) (lf 8781713118765142343716) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1335443) (lf 3473749) (lf 7674692309255023198258) (lf 1335443)) (node (lf 1071961176328683662) (lf 7379535385880762466334) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 59928551661581) (lf 738665108095467528) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175145189) (lf 738678309751390228) (lf 16175145189) (lf 16175145189))) (node (node (lf 113810124955787) (lf 13087719478) (lf 1153029269497610302) (lf 113810124955787)) (node (lf 135801968418983) (lf 864791192335286326) (lf 135801968418983) (lf 135801968418983)) (node (lf 132505178595529) (lf 1153014972222357512) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129722695761) (lf 801732003874881574) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10551960982613777399822) (lf 1080969474624847936) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 69823350956087) (lf 8855446073854818779212) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843417) (lf 93469226123276) (lf 1843417) (lf 1843417)) (node (lf 15638143161) (lf 7674593222366639472676) (lf 15638143161) (lf 15638143161))) (node (node (lf 12416524455) (lf 12214829110) (lf 12416524455) (lf 12416524455)) (node (lf 8412670172896167502018) (lf 950360687451242532) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 876611) (lf 1071961172301299724) (lf 876611) (lf 876611)) (node (lf 3293455) (lf 7231970444888118886438) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221568645) (lf 3228003) (lf 8560136028093227171896) (lf 13221568645)) (node (lf 133603213598867) (lf 918821193724297246) (lf 133603213598867) (lf 133603213598867)) (node (lf 1062970472298815690) (lf 7674485120582419595272) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16040943819) (lf 1153011674492731412) (lf 16040943819) (lf 16040943819))) (node (node (lf 10134659219) (lf 1335420) (lf 1153055658179723332) (lf 10134659219)) (node (lf 1531963) (lf 7527172404258653405242) (lf 1531963) (lf 1531963)) (node (lf 1744981) (lf 1153022668803866632) (lf 1744981) (lf 1744981)) (node (lf 17248952557) (lf 828760198708920370) (lf 17248952557) (lf 17248952557))) (node (node (lf 15101075617) (lf 131954482577520) (lf 15101075617) (lf 15101075617)) (node (lf 105015911309471) (lf 1004403881100640264) (lf 105015911309471) (lf 105015911309471)) (node (lf 2056415) (lf 855774093314916364) (lf 2056415) (lf 2056415)) (node (lf 16846315707) (lf 6936777502612443775012) (lf 16846315707) (lf 16846315707))) (node (node (lf 10994736873683535806474) (lf 131954281152576) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 57729796874309) (lf 1071972721200316458) (lf 57729796874309) (lf 57729796874309)) (node (lf 1597603) (lf 6789068429939049660430) (lf 1597603) (lf 1597603)) (node (lf 3309861) (lf 1153051258119880742) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13356032135) (lf 3342703) (lf 9003074058645175894072) (lf 13356032135)) (node (lf 4094107685) (lf 9371810772940340330536) (lf 4094107685) (lf 4094107685)) (node (lf 131405532717199) (lf 882793497022201864) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057627309) (lf 9002839851673342902292) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10671546503) (lf 1080953531370700830) (lf 10671546503) (lf 10671546503)) (node (lf 103916399583387) (lf 7822320312737077985344) (lf 103916399583387) (lf 103916399583387)) (node (lf 974937) (lf 1153029265873731592) (lf 974937) (lf 974937)) (node (lf 7852679253) (lf 882808891795603516) (lf 7852679253) (lf 7852679253))) (node (node (lf 774711505958748292) (lf 139648580960286) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 175926223028280) (lf 116011630624780) (lf 175926223028280) (lf 175926223028280)) (node (lf 15101305037) (lf 936842186350477324) (lf 15101305037) (lf 15101305037)) (node (lf 141304358985975) (lf 8781496945983028166692) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 59926403964941) (lf 116562057658446) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107132035269) (lf 1044951124375568440) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241445) (lf 7674593210272011567118) (lf 15638241445) (lf 15638241445)) (node (lf 3359031) (lf 7010609518202224869418) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1106053) (lf 3457353) (lf 8781713122063677227050) (lf 1106053)) (node (lf 1400975) (lf 8855193846986918133790) (lf 1400975) (lf 1400975)) (node (lf 13758980235) (lf 140751649931332) (lf 13758980235) (lf 13758980235)) (node (lf 62129454243913) (lf 7674701296663068655630) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 13624500363) (lf 3408255) (lf 1153035866433257532) (lf 13624500363)) (node (lf 105015777091763) (lf 7527172396562072010796) (lf 105015777091763) (lf 105015777091763)) (node (lf 5436448841) (lf 6789149491433807593480) (lf 5436448841) (lf 5436448841)) (node (lf 17114734831) (lf 801730904363253796) (lf 17114734831) (lf 17114734831))) (node (node (lf 14832378005) (lf 954865386523361338) (lf 14832378005) (lf 14832378005)) (node (lf 8389140541) (lf 1080969472007602240) (lf 8389140541) (lf 8389140541)) (node (lf 2023623) (lf 1062927584632881164) (lf 2023623) (lf 2023623)) (node (lf 17249001705) (lf 1098992669026058320) (lf 17249001705) (lf 17249001705))) (node (node (lf 1384489) (lf 123156845821996) (lf 1384489) (lf 1384489)) (node (lf 46734412161093) (lf 140752454844436) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345474257) (lf 140749836845068) (lf 141302345474257) (lf 141302345474257)) (node (lf 3195139) (lf 1153055656032239652) (lf 3195139) (lf 3195139)))) (node (node (node (lf 872488965) (lf 3391835) (lf 1153024870645727282) (lf 872488965)) (node (lf 1581225) (lf 837756400431480862) (lf 1581225) (lf 1581225)) (node (lf 100344827939109294114947084) (lf 846751500762972168) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175145129) (lf 846764700808478740) (lf 16175145129) (lf 16175145129))) (node (node (lf 13892706439) (lf 12886237248) (lf 9002947961154144174142) (lf 13892706439)) (node (lf 9076626847213796245654) (lf 918834387863830582) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 132506252353741) (lf 8560090965708674318344) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192107241) (lf 1062940782262845478) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 88521357582479) (lf 1008918477656555596) (lf 88521357582479) (lf 88521357582479)) (node (lf 69823216705567) (lf 1144026463994871884) (lf 69823216705567) (lf 69823216705567)) (node (lf 761883) (lf 104464342564876) (lf 761883) (lf 761883)) (node (lf 1108019664322756792) (lf 1153012775078117412) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 11342749833) (lf 112162668904506) (lf 11342749833) (lf 11342749833)) (node (lf 8412670172895966150788) (lf 1098994318561935396) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990885) (lf 1044949469739221004) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 8781496947082539794470) (lf 3457297) (lf 3457297)))) (node (node (node (lf 882795696851320965) (lf 3211625) (lf 1153024871048380472) (lf 882795696851320965)) (node (lf 1089973376418857106) (lf 8855446048566051340318) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 61028331806735) (lf 6124985639985762959368) (lf 61028331806735) (lf 61028331806735)) (node (lf 1941613) (lf 6936741465019331723284) (lf 1941613) (lf 1941613))) (node (node (lf 12013756563) (lf 17046683715) (lf 9003074071839315427408) (lf 12013756563)) (node (lf 67624059232299) (lf 8855355991966666555450) (lf 67624059232299) (lf 67624059232299)) (node (lf 102762974726248130400632852) (lf 8560136001704948105224) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17248952529) (lf 1062947379332612146) (lf 17248952529) (lf 17248952529))) (node (node (lf 352291) (lf 92369580261406) (lf 352291) (lf 352291)) (node (lf 140200551866527) (lf 1004417075240370184) (lf 140200551866527) (lf 140200551866527)) (node (lf 1728667) (lf 1062939679260966924) (lf 1728667) (lf 1728667)) (node (lf 14020088513050675347548) (lf 1153019372147982372) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 11611234443) (lf 113263120072776) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874249) (lf 950360688390766642) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852597349) (lf 846764700405825550) (lf 7852597349) (lf 7852597349)) (node (lf 3227943) (lf 6936777505910978658346) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4899282953) (lf 3482023) (lf 7231979464182001549372) (lf 4899282953)) (node (lf 7852204069) (lf 8265060171711282511912) (lf 7852204069) (lf 7852204069)) (node (lf 8781650092566125297806) (lf 1071944681372106760) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8855504637150434525356) (lf 7674692292762348781588) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1269787) (lf 1144021518340046878) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 7600977398250670227520) (lf 102816351084699) (lf 102816351084699)) (node (lf 778263) (lf 9002947931467330224136) (lf 778263) (lf 778263)) (node (lf 16443547861) (lf 1071960076145508412) (lf 16443547861) (lf 16443547861))) (node (node (lf 1026915284114751620) (lf 105564391079976) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575585) (lf 134154579509260) (lf 12953575585) (lf 12953575585)) (node (lf 1810637) (lf 1098971775351734284) (lf 1810637) (lf 1810637)) (node (lf 141304358887615) (lf 8707718976887310499876) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 59927477723149) (lf 139651802185806) (lf 59927477723149) (lf 59927477723149)) (node (lf 128106595131529) (lf 950367286131720252) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547845) (lf 8560054940210190172174) (lf 16443547845) (lf 16443547845)) (node (lf 3391803) (lf 8707709972986590625834) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597573) (lf 3490125) (lf 1153055656434892842) (lf 1597573)) (node (lf 1958055) (lf 7379472335485979164702) (lf 1958055) (lf 1958055)) (node (lf 8634004080183119200394) (lf 140752455336016) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13282160193960349040680) (lf 8560226076996030562318) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 5167489029) (lf 3539327) (lf 1153049060572987452) (lf 5167489029)) (node (lf 105015777091751) (lf 8265060173910305767468) (lf 105015777091751) (lf 105015777091751)) (node (lf 62128917192777) (lf 8707610875103090622472) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773452495) (lf 882795697656070180) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 120957017735316) (lf 102265521143866) (lf 120957017735316) (lf 120957017735316)) (node (lf 12685107373) (lf 8265060189303468556360) (lf 12685107373) (lf 12685107373)) (node (lf 1777753) (lf 738671705165299724) (lf 1777753) (lf 1777753)) (node (lf 17248985305) (lf 1071986464424575084) (lf 17248985305) (lf 17248985305))) (node (node (lf 31338833174537) (lf 102266795671606) (lf 31338833174537) (lf 31338833174537)) (node (lf 117111747322053) (lf 116010826072120) (lf 117111747322053) (lf 117111747322053)) (node (lf 141302345375905) (lf 1044938474622779404) (lf 141302345375905) (lf 141302345375905)) (node (lf 3178761) (lf 1153014974235623462) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409392645) (lf 3408225) (lf 1153035865762168882) (lf 1409392645)) (node (lf 16174817449) (lf 7822284265248361283614) (lf 16174817449) (lf 16174817449)) (node (lf 130305886871749) (lf 1062924286097981448) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449976939) (lf 140748226986004) (lf 7449976939) (lf 7449976939))) (node (node (lf 5435940877) (lf 13691805772) (lf 1153052359242137662) (lf 5435940877)) (node (lf 4362543159) (lf 1144014369366966326) (lf 4362543159) (lf 4362543159)) (node (lf 1080987069898670284) (lf 6936804508817045258248) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16175194345) (lf 846770199171924010) (lf 16175194345) (lf 16175194345))) (node (node (lf 105014031999119) (lf 112163273277516) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115691405471) (lf 1080987064193646688) (lf 106115691405471) (lf 106115691405471)) (node (lf 1007643) (lf 129753110380556) (lf 1007643) (lf 1007643)) (node (lf 8523849851) (lf 7010528450110397169700) (lf 8523849851) (lf 8523849851))) (node (node (lf 128104447385737) (lf 131953878499386) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893181639) (lf 950373881725190182) (lf 13893181639) (lf 13893181639)) (node (lf 1990887) (lf 140751447654412) (lf 1990887) (lf 1990887)) (node (lf 3408159) (lf 1153029267886997542) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617368583) (lf 3178861) (lf 8707746009480191049784) (lf 2617368583)) (node (lf 3825623061) (lf 7084369471799921393704) (lf 3825623061) (lf 3825623061)) (node (lf 100949364644900102929432590) (lf 1153002877594271752) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722466349) (lf 6936777493816350752788) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5704425477) (lf 819744752982736926) (lf 1153051262549065832) (lf 5704425477)) (node (lf 94905178124558541550665770) (lf 927843786141843514) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 134705007206549) (lf 1153024867827154952) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846332147) (lf 855785095008075832) (lf 16846332147) (lf 16846332147))) (node (node (lf 1400995) (lf 105563719991326) (lf 1400995) (lf 1400995)) (node (lf 17114325151) (lf 116008409006092) (lf 17114325151) (lf 17114325151)) (node (lf 9224371956932425629850) (lf 828753594659684364) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 114852565098911132447113276) (lf 8707691955289546227748) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15772115115) (lf 13422788680) (lf 15772115115) (lf 15772115115)) (node (lf 99135754527527676485877768) (lf 1044951123972915250) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7315693637) (lf 6272631653468280750094) (lf 7315693637) (lf 7315693637)) (node (lf 3195179) (lf 6936804527508742930474) (lf 3195179) (lf 3195179)))) (node (node (node (lf 92368171745412) (lf 3449251) (lf 9002866895261339729980) (lf 92368171745412)) (node (lf 7852236821) (lf 7822347321140702724136) (lf 7852236821) (lf 7852236821)) (node (lf 44535523156041) (lf 6567779555349635563528) (lf 44535523156041) (lf 44535523156041)) (node (lf 1957999) (lf 1153024868632461332) (lf 1957999) (lf 1957999))) (node (node (lf 1269907) (lf 927848737165393964) (lf 1269907) (lf 1269907)) (node (lf 9224227824150620029082) (lf 9371864829330008408128) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 103367511432038938879508502) (lf 1153049057083326472) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2023667) (lf 1044939577892864062) (lf 2023667) (lf 2023667))) (node (node (lf 10847144904496058220550) (lf 116559507521576) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12953559201) (lf 140751649488910) (lf 12953559201) (lf 12953559201)) (node (lf 778271) (lf 936846584397053964) (lf 778271) (lf 778271)) (node (lf 9445881518900173848766) (lf 8560226089090658467876) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 12684992683) (lf 139652204838996) (lf 12684992683) (lf 12684992683)) (node (lf 128107668906121) (lf 1098994320172548156) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047274535) (lf 7674647253467540111374) (lf 7047274535) (lf 7047274535)) (node (lf 3408193) (lf 7674701312056231444522) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597575) (lf 3539279) (lf 9002839868166017318962) (lf 1597575)) (node (lf 12819193999) (lf 7527091324072197799966) (lf 12819193999) (lf 12819193999)) (node (lf 59928820162629) (lf 140753327775852) (lf 59928820162629) (lf 59928820162629)) (node (lf 13282160193960214593576) (lf 8707908115977032499214) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 2080497671) (lf 13087604776) (lf 1153052359107919932) (lf 2080497671)) (node (lf 135802102669479) (lf 7527109351664846848054) (lf 135802102669479) (lf 135802102669479)) (node (lf 114912858317001) (lf 6936741458422261956616) (lf 114912858317001) (lf 114912858317001)) (node (lf 1974385) (lf 1071946882005975076) (lf 1974385) (lf 1974385))) (node (node (lf 120958896832660) (lf 918839888039215168) (lf 120958896832660) (lf 120958896832660)) (node (lf 35738356244535) (lf 9371954905720602493000) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101272277) (lf 1062930883167813644) (lf 15101272277) (lf 15101272277)) (node (lf 16443449529) (lf 140753864228980) (lf 16443449529) (lf 16443449529))) (node (node (lf 57728185999397) (lf 113261912113206) (lf 57728185999397) (lf 57728185999397)) (node (lf 117111478853765) (lf 17181597856) (lf 117111478853765) (lf 117111478853765)) (node (lf 9445746397716005126304) (lf 140750105313292) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3178765) (lf 7674674288259443916838) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 1153055656971763762) (lf 4630683653)) (node (lf 92487031319406406267060242) (lf 7822320294045380313118) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 130306960629957) (lf 6272532570977943535624) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846266603) (lf 6936714443421567451156) (lf 16846266603) (lf 16846266603))) (node (node (lf 149538950201352) (lf 15033720928) (lf 1153035866970128452) (lf 149538950201352)) (node (lf 12953526455) (lf 7822284280641524072506) (lf 12953526455) (lf 12953526455)) (node (lf 1745107) (lf 8560117987306438590472) (lf 1745107) (lf 1745107)) (node (lf 141303419347177) (lf 1044928582776586282) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 8191210140627843072142) (lf 1144030864524427348) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953575583) (lf 950340894362599432) (lf 12953575583) (lf 12953575583)) (node (lf 1810635) (lf 765702099425329164) (lf 1810635) (lf 1810635)) (node (lf 8523833403) (lf 8781415881189735350308) (lf 8523833403) (lf 8523833403))) (node (node (lf 8560118005452542083208) (lf 112163071557696) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 13893165191) (lf 950360687853895722) (lf 13893165191) (lf 13893165191)) (node (lf 1925315) (lf 1099008059235991564) (lf 1925315) (lf 1925315)) (node (lf 3522847) (lf 1153035864956862502) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355786375) (lf 3342701) (lf 1153035866164822072) (lf 13355786375)) (node (lf 7852236851) (lf 7600923341861002149928) (lf 7852236851) (lf 7852236851)) (node (lf 131405666967751) (lf 801728703729385480) (lf 131405666967751) (lf 131405666967751)) (node (lf 110016824868412175078228012) (lf 1153019371074240532) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1237015) (lf 878307491057238046) (lf 1153055660864077932) (lf 1237015)) (node (lf 138001528627387) (lf 9371954898024021098554) (lf 138001528627387) (lf 138001528627387)) (node (lf 9003002018649834406036) (lf 8707718961494147710984) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9224480056519836713138) (lf 1062950677867495480) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6778363941) (lf 116558836432926) (lf 6778363941) (lf 6778363941)) (node (lf 1441187619047702584) (lf 116010422517772) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6241820749) (lf 801734195516096524) (lf 6241820749) (lf 6241820749)) (node (lf 14093884496544902398014) (lf 7231970443788607258660) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 24741897609229) (lf 123158993305676) (lf 24741897609229) (lf 24741897609229)) (node (lf 110514274869385) (lf 140752455090226) (lf 110514274869385) (lf 110514274869385)) (node (lf 6778560549) (lf 8707601871202370748430) (lf 6778560549) (lf 6778560549)) (node (lf 3391789) (lf 8707691958588081111082) (lf 3391789) (lf 3391789)))) (node (node (node (lf 109962438189188) (lf 3391869) (lf 8707746011679214305340) (lf 109962438189188)) (node (lf 1499191) (lf 9372026945722454507560) (lf 1499191) (lf 1499191)) (node (lf 53331750412361) (lf 7674584199774221926408) (lf 53331750412361) (lf 53331750412361)) (node (lf 13503584176538450182222) (lf 1153035863748902932) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10671579275) (lf 1144021519279570988) (lf 10671579275) (lf 10671579275)) (node (lf 1548349) (lf 927847084676726848) (lf 1548349) (lf 1548349)) (node (lf 2023641) (lf 87970459795468) (lf 2023641) (lf 2023641)) (node (lf 17114783987) (lf 140750240350270) (lf 17114783987) (lf 17114783987))) (node (node (lf 11342766215) (lf 139649252048936) (lf 11342766215) (lf 11342766215)) (node (lf 141300197695649) (lf 950352989795991572) (lf 141300197695649) (lf 141300197695649)) (node (lf 1826975) (lf 846777889042399244) (lf 1826975) (lf 1826975)) (node (lf 17249067201) (lf 1153035864822644772) (lf 17249067201) (lf 17249067201))) (node (node (lf 130304812884139) (lf 16107143280) (lf 130304812884139) (lf 130304812884139)) (node (lf 8560262138234951729288) (lf 936853181668393022) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257863) (lf 8707691943194918322190) (lf 15638257863) (lf 15638257863)) (node (lf 3547567) (lf 7674728333653995716650) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90119) (lf 3342661) (lf 1153035865225297962) (lf 90119)) (node (lf 1062952877763674276) (lf 7527028273677414498334) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7181279307) (lf 140751649882174) (lf 7181279307) (lf 7181279307)) (node (lf 15503777959) (lf 8707709957593427836942) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476787339) (lf 3539325) (lf 8707800054874742849596) (lf 11476787339)) (node (lf 93694038668630720082395158) (lf 7379535393577343860780) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7583965263) (lf 1153011673687425032) (lf 7583965263) (lf 7583965263)) (node (lf 132507192058063) (lf 1153055654958497812) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12684894363) (lf 1144014371850010678) (lf 12684894363) (lf 12684894363)) (node (lf 8389107771) (lf 8855446067257749012544) (lf 8389107771) (lf 8389107771)) (node (lf 1827015) (lf 846754799297871884) (lf 1827015) (lf 1827015)) (node (lf 17249001717) (lf 1044949473497514064) (lf 17249001717) (lf 17249001717))) (node (node (lf 15503515783) (lf 112161729380396) (lf 15503515783) (lf 15503515783)) (node (lf 1630403) (lf 1044951121959649300) (lf 1630403) (lf 1630403)) (node (lf 1585320401457348696) (lf 1062950674377408524) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1157564758318907584) (lf 9003074047650059616292) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 1597587) (lf 3490133) (lf 8560136024794692288562) (lf 1597587)) (node (lf 1417385) (lf 7527109338470707314718) (lf 1417385) (lf 1417385)) (node (lf 100344827939109294114947140) (lf 747672307484426248) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638241481) (lf 765699907515662356) (lf 15638241481) (lf 15638241481))) (node (node (lf 13892706443) (lf 12482723875) (lf 8560226103384309628990) (lf 13892706443)) (node (lf 7010591510958326464662) (lf 9371810780636921724982) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 132506252353743) (lf 6789203534629336137736) (lf 132506252353743) (lf 132506252353743)) (node (lf 1657386792662171728) (lf 828753601639153702) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10551960982613777367054) (lf 1080971125838446656) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823350956063) (lf 1008918475039309900) (lf 69823350956063) (lf 69823350956063)) (node (lf 1777865) (lf 97867272699916) (lf 1777865) (lf 1777865)) (node (lf 1153056760913527000) (lf 8560036937906308562980) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 11342766217) (lf 139650191573046) (lf 11342766217) (lf 11342766217)) (node (lf 7822338331541218279556) (lf 1004403882979688484) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 106994141370981130044981282) (lf 140750239547404) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375377) (lf 7674692302657953431590) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11074183301) (lf 3309923) (lf 8707709980683172020280) (lf 11074183301)) (node (lf 837769598262853778) (lf 9371864810638310735902) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1062970472097464516) (lf 8707502788712033533960) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16846250155) (lf 8560036929110215540756) (lf 16846250155) (lf 16846250155))) (node (node (lf 10403094675) (lf 1597564) (lf 8707908152260916215888) (lf 10403094675)) (node (lf 34638710399027) (lf 900822188377571386) (lf 34638710399027) (lf 34638710399027)) (node (lf 64327135043605) (lf 7010609499510527197192) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175177937) (lf 846774597218435122) (lf 16175177937) (lf 16175177937))) (node (node (lf 123158188531870) (lf 1144046257687216240) (lf 123158188531870) (lf 123158188531870)) (node (lf 140200551866551) (lf 950362884595482632) (lf 140200551866551) (lf 140200551866551)) (node (lf 1826971) (lf 882795691481792524) (lf 1826971) (lf 1826971)) (node (lf 16846250171) (lf 7674647265562168016932) (lf 16846250171) (lf 16846250171))) (node (node (lf 90068884532266470469812234) (lf 12885917760) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 44535120437257) (lf 1098994318964588586) (lf 44535120437257) (lf 44535120437257)) (node (lf 8929278100447367282850) (lf 1153002877996924942) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326245) (lf 1153052357631524902) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7305658333200028598407) (lf 3375473) (lf 1153051259327840312) (lf 7305658333200028598407)) (node (lf 4094107669) (lf 7600959370658021179432) (lf 4094107669) (lf 4094107669)) (node (lf 131405532684431) (lf 936836692550746120) (lf 131405532684431) (lf 131405532684431)) (node (lf 130307497500845) (lf 1153022669609173012) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12282224791) (lf 1080971123556745246) (lf 12282224791) (lf 12282224791)) (node (lf 138001394393259) (lf 8265042170506912530496) (lf 138001394393259) (lf 138001394393259)) (node (lf 729111) (lf 8560226073697495678984) (lf 729111) (lf 729111)) (node (lf 8389566565) (lf 936852087324147772) (lf 8389566565) (lf 8389566565))) (node (node (lf 1026915284316102818) (lf 94569274638376) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 175926223011896) (lf 116012436029452) (lf 175926223011896) (lf 175926223011896)) (node (lf 1843421) (lf 1044928579017981964) (lf 1843421) (lf 1843421)) (node (lf 141304358985967) (lf 9002857874867945439268) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 33538124849165) (lf 123159127523406) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912455598217) (lf 1062965522885083192) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443613413) (lf 6789167509130851991566) (lf 16443613413) (lf 16443613413)) (node (lf 3408183) (lf 7231970447087142141994) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138821) (lf 3375437) (lf 9003074050948594499626) (lf 1138821)) (node (lf 1958059) (lf 756691607138664478) (lf 1958059) (lf 1958059)) (node (lf 15772278987) (lf 1044951125986181200) (lf 15772278987) (lf 15772278987)) (node (lf 62129454227529) (lf 8560145012202737745934) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 909820593553129611) (lf 3441023) (lf 8707908141265799938108) (lf 909820593553129611)) (node (lf 101717107957927) (lf 7600959372857044434988) (lf 101717107957927) (lf 101717107957927)) (node (lf 62128917192781) (lf 6936723444023752441864) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194319) (lf 828752502127525924) (lf 16175194319) (lf 16175194319))) (node (node (lf 14832607393) (lf 1008913531397734458) (lf 14832607393) (lf 14832607393)) (node (lf 68723839311917) (lf 9372026958916594040896) (lf 68723839311917) (lf 68723839311917)) (node (lf 1630359) (lf 1071934784021839884) (lf 1630359) (lf 1630359)) (node (lf 17249001657) (lf 140751448309840) (lf 17249001657) (lf 17249001657))) (node (node (lf 31338833174565) (lf 131952938975276) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681079912863791333380) (lf 116009483894820) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345441489) (lf 855787287454646284) (lf 141302345441489) (lf 141302345441489)) (node (lf 3219847) (lf 6789167522324991524902) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409359877) (lf 3490139) (lf 7674701316454277955634) (lf 1409359877)) (node (lf 1974441) (lf 9371783745845017919518) (lf 1974441) (lf 1974441)) (node (lf 100344827939109294114897932) (lf 855758700151930888) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638012073) (lf 936836693356052500) (lf 15638012073) (lf 15638012073))) (node (node (lf 13892837519) (lf 13087801408) (lf 1153035866567475262) (lf 13892837519)) (node (lf 9076653869361651826838) (lf 8265069186607118663734) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 132506252353737) (lf 8781451894593591590920) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107217) (lf 140748629737510) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 105014166282391) (lf 1008918479804039244) (lf 105014166282391) (lf 105014166282391)) (node (lf 69823216672799) (lf 8855446074954330406990) (lf 69823216672799) (lf 69823216672799)) (node (lf 679963) (lf 107762877497356) (lf 679963) (lf 679963)) (node (lf 1153056760108089528) (lf 6567806592340562624548) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 15637749925) (lf 113262180548666) (lf 15637749925) (lf 15637749925)) (node (lf 1630279) (lf 140751649669156) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 1062963868517138444) (lf 1876163) (lf 1876163)) (node (lf 3490065) (lf 1153024869840420902) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1105927) (lf 3228009) (lf 7674701319752812838968) (lf 1105927)) (node (lf 8929061901273685835922) (lf 1008893186271871006) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 100949364644900102929465414) (lf 6789068426640514777096) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727060930661) (lf 8707628896098669903892) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7748434236364146507923) (lf 17047249022) (lf 1153051260938453072) (lf 7748434236364146507923)) (node (lf 34638576115755) (lf 918836586887086138) (lf 34638576115755) (lf 34638576115755)) (node (lf 134704738771141) (lf 8707709954294892953608) (lf 134704738771141) (lf 134704738771141)) (node (lf 9445818464107210014928) (lf 1098976176351641650) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 417827) (lf 94568603549726) (lf 417827) (lf 417827)) (node (lf 12819292319) (lf 1062965519663857672) (lf 12819292319) (lf 12819292319)) (node (lf 2056395) (lf 1071946878649925644) (lf 2056395) (lf 2056395)) (node (lf 14020088513050675347516) (lf 6936804524210208047140) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 15772000427) (lf 116561655005256) (lf 15772000427) (lf 15772000427)) (node (lf 99135754527527676485877828) (lf 950362887414054962) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047258181) (lf 855771899660582926) (lf 7047258181) (lf 7047258181)) (node (lf 3309863) (lf 8560090984400371990570) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9740205152082650513412) (lf 3506545) (lf 7674701321951836094524) (lf 9740205152082650513412)) (node (lf 7852204053) (lf 8855355982071061905448) (lf 7852204053) (lf 7852204053)) (node (lf 8781650092566125265038) (lf 1098966279136378888) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1080994218401956012) (lf 8560136008302017871892) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 3959676955) (lf 878301994438541356) (lf 3959676955) (lf 3959676955)) (node (lf 138001260109995) (lf 8265060184905422045248) (lf 138001260109995) (lf 138001260109995)) (node (lf 974919) (lf 1153035862943596552) (lf 974919) (lf 974919)) (node (lf 134706416615636) (lf 1098981673909780540) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1368103) (lf 109962437656616) (lf 1368103) (lf 1368103)) (node (lf 17248559295) (lf 17181597708) (lf 17248559295) (lf 17248559295)) (node (lf 794719) (lf 140748897206284) (lf 794719) (lf 794719)) (node (lf 9445881521099734106334) (lf 1153025969217847332) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 11068532865973856059428) (lf 123159530176596) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128107668971721) (lf 950373883201585212) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443547813) (lf 8707628892800135020558) (lf 16443547813) (lf 16443547813)) (node (lf 3506491) (lf 8781496949281563050026) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138823) (lf 3359055) (lf 6936804531906789441586) (lf 1138823)) (node (lf 1564815) (lf 7527046288075924013086) (lf 1564815) (lf 1564815)) (node (lf 1679437) (lf 1062977069569114216) (lf 1679437) (lf 1679437)) (node (lf 108807456308923179341512744) (lf 8707800029585975410702) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5167751181) (lf 10940039198) (lf 8781713131959281877052) (lf 5167751181)) (node (lf 105015777091735) (lf 8855355984270085161004) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510223433) (lf 8781397851398063046664) (lf 6510223433) (lf 6510223433)) (node (lf 17114718439) (lf 936838893184614436) (lf 17114718439) (lf 17114718439))) (node (node (lf 990895282853200020) (lf 107214866972730) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 12953559213) (lf 8855355999663247949896) (lf 12953559213) (lf 12953559213)) (node (lf 6510288981) (lf 765693303332175884) (lf 6510288981) (lf 6510288981)) (node (lf 17248985273) (lf 1099008062188847212) (lf 17248985273) (lf 17248985273))) (node (node (lf 57728185999399) (lf 105565330604086) (lf 57728185999399) (lf 57728185999399)) (node (lf 125907840344261) (lf 129756533358700) (lf 125907840344261) (lf 125907840344261)) (node (lf 9445746397716005191888) (lf 1062952873400696844) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3211529) (lf 8560090982201348735014) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483134469) (lf 3440993) (lf 1153049059901898802) (lf 2483134469)) (node (lf 131954281644200) (lf 8855301933377975222302) (lf 131954281644200) (lf 131954281644200)) (node (lf 121510062301381) (lf 140746615259144) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315742763) (lf 6272631656766815633428) (lf 7315742763) (lf 7315742763))) (node (node (lf 5435940873) (lf 13825761358) (lf 1153055657777070142) (lf 5435940873)) (node (lf 3825655849) (lf 7379562422871689527354) (lf 3825655849) (lf 3825655849)) (node (lf 1080987069898670280) (lf 7010591485112017682440) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 141303419363537) (lf 855777398426681386) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 8191075032088930599054) (lf 1144026468625399884) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 140200686117051) (lf 1144037459111149664) (lf 140200686117051) (lf 140200686117051)) (node (lf 104576584825608356753915930) (lf 130852622024716) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8389615731) (lf 7674611236765148987428) (lf 8389615731) (lf 8389615731))) (node (node (lf 12416524425) (lf 12483264570) (lf 12416524425) (lf 12416524425)) (node (lf 15503794375) (lf 1062965521677123622) (lf 15503794375) (lf 15503794375)) (node (lf 1892547) (lf 1062977062656868364) (lf 1892547) (lf 1892547)) (node (lf 3440927) (lf 8560226090190170095654) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9597689991) (lf 3195245) (lf 8560226100085774745656) (lf 9597689991)) (node (lf 7852204083) (lf 7084387486198430908456) (lf 7852204083) (lf 7852204083)) (node (lf 100949364644899552838074382) (lf 738678308946083848) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68726792233005) (lf 7674647256766074994708) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14295408787) (lf 878301993499017246) (lf 1153052362060709992) (lf 14295408787)) (node (lf 94905178124558541550665754) (lf 9371873833230728282170) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 134704470204565) (lf 7231979435594699227144) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662515) (lf 882806692772347960) (lf 16443662515) (lf 16443662515))) (node (node (lf 1466531) (lf 109961766567966) (lf 1466531) (lf 1466531)) (node (lf 9371810785588751548574) (lf 116009482878988) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 6510321749) (lf 846767993437601804) (lf 6510321749) (lf 6510321749)) (node (lf 14020088509751603462204) (lf 9002839860469435924516) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 8633913990596238000266) (lf 139651399532616) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99135754527527676485861384) (lf 1062965522482430002) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315693605) (lf 6789140487533087719438) (lf 7315693605) (lf 7315693605)) (node (lf 3244331) (lf 7231952432688632627242) (lf 3244331) (lf 3244331)))) (node (node (node (lf 109960357789828) (lf 3187075) (lf 1153025970828460092) (lf 109960357789828)) (node (lf 7852040213) (lf 8265069178910537269288) (lf 7852040213) (lf 7852040213)) (node (lf 53331750412365) (lf 6789140484234552836104) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826572574799) (lf 7674701299961603538964) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1269899) (lf 1008913530458210348) (lf 1269899) (lf 1269899)) (node (lf 9224227824150619963546) (lf 7822347334334842257472) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1777875) (lf 1153051256106614792) (lf 1777875) (lf 1777875)) (node (lf 2089207) (lf 1062953976402378814) (lf 2089207) (lf 2089207))) (node (node (lf 88859811120682653817520134) (lf 123156577386536) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 17248559293) (lf 116009215361044) (lf 17248559293) (lf 17248559293)) (node (lf 1843423) (lf 1062947375842476044) (lf 1843423) (lf 1843423)) (node (lf 9408965512754617893054) (lf 8707800041680603316260) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15906218155) (lf 131956428636256) (lf 15906218155) (lf 15906218155)) (node (lf 8560262142083443769540) (lf 140750105501756) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449927719) (lf 1153019370671587342) (lf 7449927719) (lf 7449927719)) (node (lf 3473729) (lf 8560145027595900534826) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204363) (lf 3375445) (lf 1153022671622438962) (lf 1204363)) (node (lf 16040583339) (lf 819742001921966110) (lf 16040583339) (lf 16040583339)) (node (lf 44535388872717) (lf 140753864646772) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145191) (lf 1153049057485979662) (lf 16175145191) (lf 16175145191))) (node (node (lf 5301854223) (lf 11544059948) (lf 1153055657642852412) (lf 5301854223)) (node (lf 105015642841239) (lf 8264979114614571089974) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709085573325) (lf 7231889363602151653384) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856946281) (lf 1098968479770247204) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1302559) (lf 918841539252813888) (lf 1302559) (lf 1302559)) (node (lf 35738356244511) (lf 8265069198701746569292) (lf 35738356244511) (lf 35738356244511)) (node (lf 14564368585) (lf 140747420631052) (lf 14564368585) (lf 14564368585)) (node (lf 17248887001) (lf 6272640672762163413028) (lf 17248887001) (lf 17248887001))) (node (node (lf 57727112224777) (lf 116560447045686) (lf 57727112224777) (lf 57727112224777)) (node (lf 125907571875973) (lf 17181696160) (lf 125907571875973) (lf 125907571875973)) (node (lf 843877) (lf 936853181466918924) (lf 843877) (lf 843877)) (node (lf 3244301) (lf 8560118003799113007142) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630814725) (lf 3539297) (lf 7010609525898806263864) (lf 4630814725)) (node (lf 102816619585683) (lf 900806795214782494) (lf 102816619585683) (lf 102816619585683)) (node (lf 8707854109071898132676) (lf 6789041405042750504968) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726091) (lf 7674584206371291693076) (lf 15906726091) (lf 15906726091))) (node (node (lf 149538950184968) (lf 15033983072) (lf 9003074065242245660740) (lf 149538950184968)) (node (lf 12416639145) (lf 8855301948771138011194) (lf 12416639145) (lf 12416639145)) (node (lf 1728707) (lf 8707691939896383438856) (lf 1728707) (lf 1728707)) (node (lf 132507057856721) (lf 1062942981286101034) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 8191210140077751713934) (lf 1080987068958376032) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114341567) (lf 950352988990685192) (lf 17114341567) (lf 17114341567)) (node (lf 2056413) (lf 801730896981164044) (lf 2056413) (lf 2056413)) (node (lf 17114816755) (lf 9002776810074652622884) (lf 17114816755) (lf 17114816755))) (node (node (lf 1400875) (lf 113262583201856) (lf 1400875) (lf 1400875)) (node (lf 15503777927) (lf 950362886877184042) (lf 15503777927) (lf 15503777927)) (node (lf 1925283) (lf 140753326931980) (lf 1925283) (lf 1925283)) (node (lf 3178789) (lf 8707908129171172032550) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10134610055) (lf 3162479) (lf 8707908139066776682552) (lf 10134610055)) (node (lf 3422855189) (lf 7822284270745919422504) (lf 3422855189) (lf 3422855189)) (node (lf 114912858267791) (lf 828750301493657608) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057873101) (lf 6936804515414115024916) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3691241495) (lf 918823944785068062) (lf 1153055660998295662) (lf 3691241495)) (node (lf 103916399648939) (lf 9372026955618059157562) (lf 103916399648939) (lf 103916399648939)) (node (lf 9002984002601856041108) (lf 8781505937789120135176) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007157) (lf 1098979474886524984) (lf 2007157) (lf 2007157))) (node (node (lf 88255274378863047984037892) (lf 123155906297886) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187619047702584) (lf 116010825220108) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8389369941) (lf 828755793682972684) (lf 8389369941) (lf 8389369941)) (node (lf 14093884496544365527102) (lf 7674692301558441803812) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 59926403964965) (lf 131955086458956) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035271) (lf 950362887816708152) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906709733) (lf 1153011674090078222) (lf 15906709733) (lf 15906709733)) (node (lf 3227955) (lf 8781478934883053535274) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1138699) (lf 3416479) (lf 8781532987974186729532) (lf 1138699)) (node (lf 34638441930803) (lf 1144006672785571880) (lf 34638441930803) (lf 34638441930803)) (node (lf 62127843434569) (lf 8560027915313891016712) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203907735787) (lf 1153049057888632852) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12550660251) (lf 837769597188259894) (lf 12550660251) (lf 12550660251)) (node (lf 4362575931) (lf 9371873836529263165504) (lf 4362575931) (lf 4362575931)) (node (lf 1777815) (lf 738668406630367244) (lf 1777815) (lf 1777815)) (node (lf 16577880247) (lf 936856485370658884) (lf 16577880247) (lf 16577880247))) (node (node (lf 15503532199) (lf 100067101294636) (lf 15503532199) (lf 15503532199)) (node (lf 17248559265) (lf 950357387842568212) (lf 17248559265) (lf 17248559265)) (node (lf 1843297) (lf 855785088431357964) (lf 1843297) (lf 1843297)) (node (lf 141304358904033) (lf 8707908128071660404772) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 12684992677) (lf 139654083887216) (lf 12684992677) (lf 12684992677)) (node (lf 8560262142083443769480) (lf 950373883335802942) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257831) (lf 1153022669206519822) (lf 15638257831) (lf 15638257831)) (node (lf 3178821) (lf 8560172049193664806954) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 548883) (lf 3375433) (lf 8707908131370195288106) (lf 548883)) (node (lf 1400999) (lf 7822176178857304195102) (lf 1400999) (lf 1400999)) (node (lf 13893214411) (lf 950373883738456132) (lf 13893214411) (lf 13893214411)) (node (lf 9076870068535266164902) (lf 8781496933888400261134) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624270987) (lf 3359103) (lf 8781587031169715273788) (lf 13624270987)) (node (lf 93696104730989123407855654) (lf 7527109346167288709164) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53331750395977) (lf 6272640657369000624136) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194343) (lf 747687708834709540) (lf 16175194343) (lf 16175194343))) (node (node (lf 12684845205) (lf 878307492936286266) (lf 12684845205) (lf 12684845205)) (node (lf 68723570860077) (lf 1008911877969543232) (lf 68723570860077) (lf 68723570860077)) (node (lf 2023647) (lf 855761998686830604) (lf 2023647) (lf 2023647)) (node (lf 16577896681) (lf 1062963872007028816) (lf 16577896681) (lf 16577896681))) (node (node (lf 127005875298439) (lf 113261241024556) (lf 127005875298439) (lf 127005875298439)) (node (lf 1663171) (lf 1062965520469164052) (lf 1663171) (lf 1663171)) (node (lf 1585320401457348688) (lf 1071957873766367244) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162371) (lf 1153051257985663012) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 8707709977384637136946) (lf 7158066364012550996100)) (node (lf 1581229) (lf 7600896314765679738910) (lf 1581229) (lf 1581229)) (node (lf 100344237589254090412032012) (lf 765686706262343688) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638241449) (lf 801728704534691860) (lf 15638241449) (lf 15638241449))) (node (node (lf 10671480967) (lf 12483584058) (lf 8707800055974254477374) (lf 10671480967)) (node (lf 9076653869361651925158) (lf 7527172402059630149686) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709085556937) (lf 6936777487219280986120) (lf 123709085556937) (lf 123709085556937)) (node (lf 1657386792662138960) (lf 936839992696242214) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 86441664369572064459407374) (lf 107215269625920) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638576148511) (lf 9371954907919625748556) (lf 34638576148511) (lf 34638576148511)) (node (lf 761931) (lf 101165807632396) (lf 761931) (lf 761931)) (node (lf 1153056760913526968) (lf 8707610890496253411364) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 15637749927) (lf 105565599039546) (lf 15637749927) (lf 15637749927)) (node (lf 8412634141899923931268) (lf 950362886474530852) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892581) (lf 936856480001851404) (lf 1892581) (lf 1892581)) (node (lf 3408145) (lf 8560136018197622521894) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13221666949) (lf 3342691) (lf 8781496956978144444472) (lf 13221666949)) (node (lf 1089973376620322978) (lf 8265069173412979130398) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1062970472298815684) (lf 1152999579059339272) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 15772246187) (lf 1153012774004375572) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013707411) (lf 17046683683) (lf 8781695128555888640080) (lf 12013707411)) (node (lf 34638710399019) (lf 7600977394952135344186) (lf 34638710399019) (lf 34638710399019)) (node (lf 102762974726248130400632900) (lf 7231970428395444469768) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17248952553) (lf 855781796473192498) (lf 17248952553) (lf 17248952553))) (node (node (lf 303139) (lf 1144046259834699888) (lf 303139) (lf 303139)) (node (lf 12819325087) (lf 1004406080123928584) (lf 12819325087) (lf 12819325087)) (node (lf 1728715) (lf 936838887815544844) (lf 1728715) (lf 1728715)) (node (lf 1144052310303654074) (lf 8707664933691781955620) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 10994736881380117200906) (lf 139650862661696) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 48933166948361) (lf 140751649718314) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876069) (lf 738678309348737038) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 1153055656166457382) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122313) (lf 3408241) (lf 1153052358839484472) (lf 1122313)) (node (lf 7852236857) (lf 7822320299542938452008) (lf 7852236857) (lf 7852236857)) (node (lf 8781650092566125297862) (lf 1044923083607834632) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1080994218402152652) (lf 7010609506107596963860) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 12282159239) (lf 89620801880094) (lf 12282159239) (lf 12282159239)) (node (lf 105015911276715) (lf 8855337980866691924032) (lf 105015911276715) (lf 105015911276715)) (node (lf 680007) (lf 8707800026287440527368) (lf 680007) (lf 680007)) (node (lf 8389566549) (lf 1044938478381236284) (lf 8389566549) (lf 8389566549))) (node (node (lf 8412490009117514285188) (lf 100066832859176) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575613) (lf 127557509644300) (lf 12953575613) (lf 12953575613)) (node (lf 14832804045) (lf 1062942977795899404) (lf 14832804045) (lf 14832804045)) (node (lf 141304358985919) (lf 1153024869706203172) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 59927477723173) (lf 131955220676686) (lf 59927477723173) (lf 59927477723173)) (node (lf 128107668906181) (lf 1098994319904112696) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676933) (lf 6936741461720796839950) (lf 15906676933) (lf 15906676933)) (node (lf 3424567) (lf 7674692304856976687146) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3391821) (lf 1153051258388316202) (lf 1204357)) (node (lf 1564839) (lf 9371702681051725103134) (lf 1564839) (lf 1564839)) (node (lf 13893197963) (lf 1062965524495695952) (lf 13893197963) (lf 13893197963)) (node (lf 62129453998121) (lf 1153025967741452302) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 3020005387) (lf 3473791) (lf 8781695117560772362300) (lf 3020005387)) (node (lf 101717107957911) (lf 8855337969871575646252) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510223437) (lf 7674593206973476683784) (lf 6510223437) (lf 6510223437)) (node (lf 140203773485263) (lf 846766900637040676) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14832607381) (lf 1080966176089964602) (lf 14832607381) (lf 14832607381)) (node (lf 8389107757) (lf 1144019866925105216) (lf 8389107757) (lf 8389107757)) (node (lf 2023575) (lf 140747017928716) (lf 2023575) (lf 2023575)) (node (lf 16577798329) (lf 1062977066146562152) (lf 16577798329) (lf 16577798329))) (node (node (lf 22542605918217) (lf 11543740460) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115941660810297348) (lf 116009886548010) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709622460577) (lf 882808885621522444) (lf 123709622460577) (lf 123709622460577)) (node (lf 3252619) (lf 6936741474914936373286) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483101701) (lf 3318163) (lf 8707718984583891894322) (lf 2483101701)) (node (lf 1974465) (lf 7527136360068471586846) (lf 1974465) (lf 1974465)) (node (lf 114912724082885) (lf 882780298318807048) (lf 114912724082885) (lf 114912724082885)) (node (lf 8855486620552901755048) (lf 1062937482922655764) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 927828394254614662) (lf 13423370312) (lf 1153049060707205182) (lf 927828394254614662)) (node (lf 9076653868811560468630) (lf 1008906380411404342) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008921229322191048) (lf 9002812823478508863496) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16175194349) (lf 801734202898137130) (lf 16175194349) (lf 16175194349))) (node (node (lf 105014166282383) (lf 1080976073842098252) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115691405495) (lf 1008919574550937678) (lf 106115691405495) (lf 106115691405495)) (node (lf 1007691) (lf 114359947362316) (lf 1007691) (lf 1007691)) (node (lf 1153055660596461752) (lf 6789167521225479897124) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 101716168319113) (lf 116560715481146) (lf 101716168319113) (lf 101716168319113)) (node (lf 5302198343) (lf 140752454975524) (lf 5302198343) (lf 5302198343)) (node (lf 1876131) (lf 1071971067906097164) (lf 1876131) (lf 1876131)) (node (lf 3522833) (lf 7674701309857208188966) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1006706695) (lf 3309929) (lf 1153025970560024632) (lf 1006706695)) (node (lf 4094107699) (lf 9372026940224896368670) (lf 4094107699) (lf 4094107699)) (node (lf 100948774286038799349235726) (lf 6936642379230459625480) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727060930637) (lf 1153014973027663892) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1220629) (lf 774708756708950046) (lf 1153052360450097232) (lf 1220629)) (node (lf 34638576050203) (lf 9371864826031473524794) (lf 34638576050203) (lf 34638576050203)) (node (lf 119311307415701) (lf 8781496930589865377800) (lf 119311307415701) (lf 119311307415701)) (node (lf 1990771) (lf 140749435043890) (lf 1990771) (lf 1990771))) (node (node (lf 1351843) (lf 100066161770526) (lf 1351843) (lf 1351843)) (node (lf 17114325175) (lf 140751649439752) (lf 17114325175) (lf 17114325175)) (node (lf 1663131) (lf 1098968476816801804) (lf 1663131) (lf 1663131)) (node (lf 14020088513050675216444) (lf 7674674287159932289060) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 102815948431499) (lf 123158724870216) (lf 102815948431499) (lf 102815948431499)) (node (lf 99135164195684672269221896) (lf 950367285460631602) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047258149) (lf 1062937482520002574) (lf 7047258149) (lf 7047258149)) (node (lf 3326247) (lf 8707664936990316838954) (lf 3326247) (lf 3326247)))) (node (node (node (lf 110512261111943) (lf 3539313) (lf 8560145037491505184828) (lf 110512261111943)) (node (lf 4093943829) (lf 918826691282436136) (lf 4093943829) (lf 4093943829)) (node (lf 8781650092016033906830) (lf 140748226887688) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1067481769849749676) (lf 8707709960891962720276) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 3959644171) (lf 900827139401121836) (lf 3959644171) (lf 3959644171)) (node (lf 7010609527555859234970) (lf 8855355995265201438784) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 581655) (lf 8707908112678497615880) (lf 581655) (lf 581655)) (node (lf 8523800679) (lf 140750106132540) (lf 8523800679) (lf 8523800679))) (node (node (lf 10846928731713944436742) (lf 112161460944936) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 12953559225) (lf 17181696012) (lf 12953559225) (lf 12953559225)) (node (lf 778319) (lf 828760191729549324) (lf 778319) (lf 778319)) (node (lf 9445881521099733975230) (lf 7674728330355460833316) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 11068532865973856010252) (lf 131955623329876) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 119311039013001) (lf 1062965523153518652) (lf 119311039013001) (lf 119311039013001)) (node (lf 15369543845) (lf 1153014972625010702) (lf 15369543845) (lf 15369543845)) (node (lf 3350935) (lf 9002857878166480322602) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3408207) (lf 7674674294856513683506) (lf 1204359)) (node (lf 1958079) (lf 6863008537417445982238) (lf 1958079) (lf 1958079)) (node (lf 44535388921925) (lf 140753059340392) (lf 44535388921925) (lf 44535388921925)) (node (lf 13282128667113555558440) (lf 8781587005880947834894) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 9887797121270128132100) (lf 13087522846) (lf 9003074060844199149628) (lf 9887797121270128132100)) (node (lf 135802505339063) (lf 8855446056262632734764) (lf 135802505339063) (lf 135802505339063)) (node (lf 7583965257) (lf 1153012773199069192) (lf 7583965257) (lf 7583965257)) (node (lf 17114718415) (lf 1044925284241702948) (lf 17114718415) (lf 17114718415))) (node (node (lf 120958896832666) (lf 1144016570873266234) (lf 120958896832666) (lf 120958896832666)) (node (lf 105565801365676) (lf 8855365006862502707272) (lf 105565801365676) (lf 105565801365676)) (node (lf 5973385289) (lf 828743699054886924) (lf 5973385289) (lf 5973385289)) (node (lf 16443580633) (lf 140753327358060) (lf 16443580633) (lf 16443580633))) (node (node (lf 57727112241161) (lf 109963377180726) (lf 57727112241161) (lf 57727112241161)) (node (lf 112713432342661) (lf 129757338665068) (lf 112713432342661) (lf 112713432342661)) (node (lf 8302034753247350751392) (lf 1071960072789655564) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3293449) (lf 1153019372282200102) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630618117) (lf 3473761) (lf 9003074055346641010738) (lf 4630618117)) (node (lf 1466419) (lf 864777998195752990) (lf 1466419) (lf 1466419)) (node (lf 130306155323589) (lf 6051171642093026263048) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449960491) (lf 6567779561946705330196) (lf 7449960491) (lf 7449960491))) (node (node (lf 5435924489) (lf 13826023502) (lf 8707800059272789360708) (lf 5435924489)) (node (lf 35737953558569) (lf 7527136375461634375738) (lf 35737953558569) (lf 35737953558569)) (node (lf 1080987069898653896) (lf 7231952413996934955016) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 17248952559) (lf 882798996190953514) (lf 17248952559) (lf 17248952559))) (node (node (lf 8191210140627843104918) (lf 1008919577168183374) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691372703) (lf 116007603634184) (lf 106115691372703) (lf 106115691372703)) (node (lf 1827037) (lf 134151156957196) (lf 1827037) (lf 1827037)) (node (lf 8389615723) (lf 8560054952304818077732) (lf 8389615723) (lf 8389615723))) (node (node (lf 15637881001) (lf 139650460008506) (lf 15637881001) (lf 15637881001)) (node (lf 13490512007) (lf 140752454991910) (lf 13490512007) (lf 13490512007)) (node (lf 1892515) (lf 140753058463756) (lf 1892515) (lf 1892515)) (node (lf 3473695) (lf 8707800042780114944038) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10134560903) (lf 3244397) (lf 8707800052675719594040) (lf 10134560903)) (node (lf 4094058533) (lf 9371783751342576058408) (lf 4094058533) (lf 4094058533)) (node (lf 131405666967755) (lf 747685508200841224) (lf 131405666967755) (lf 131405666967755)) (node (lf 110016824881924623630630988) (lf 8707664924895688933396) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 14295408773) (lf 837759151492251678) (lf 1153055660595642472) (lf 14295408773)) (node (lf 105016045559987) (lf 954865383906115642) (lf 105016045559987) (lf 105016045559987)) (node (lf 9003002018649834406084) (lf 7674701293364533772296) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577880243) (lf 936849888300892216) (lf 16577880243) (lf 16577880243))) (node (node (lf 1351717) (lf 112160789856286) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 116009617113100) (lf 1581121) (lf 1581121)) (node (lf 6510321741) (lf 936839987327189004) (lf 6510321741) (lf 6510321741)) (node (lf 2089087) (lf 1153022670682914852) (lf 2089087) (lf 2089087))) (node (node (lf 1417261) (lf 113263388508236) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 1098994319501459506) (lf 114912455614661) (lf 114912455614661)) (node (lf 7852564549) (lf 6936714440123032567822) (lf 7852564549) (lf 7852564549)) (node (lf 3309867) (lf 7674674290458467172394) (lf 3309867) (lf 3309867)))) (node (node (node (lf 900812293645844612) (lf 3219847) (lf 7674728343549600366652) (lf 900812293645844612)) (node (lf 11363716799950966112292) (lf 927833890537193512) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 62127843434573) (lf 6936714436824497684488) (lf 62127843434573) (lf 62127843434573)) (node (lf 13503584177088541573222) (lf 1153025968144105492) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1532059) (lf 1080971124496269356) (lf 1532059) (lf 1532059)) (node (lf 9224218816401005428890) (lf 8265069192104676802624) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1827033) (lf 1153052355618258952) (lf 1827033) (lf 1827033)) (node (lf 2023655) (lf 1071961175657136190) (lf 2023655) (lf 2023655))) (node (node (lf 10847144912192639614982) (lf 131952670539816) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12953526433) (lf 950349691261059092) (lf 12953526433) (lf 12953526433)) (node (lf 1827023) (lf 1098976173398310924) (lf 1827023) (lf 1827023)) (node (lf 17249067249) (lf 8781587017975575740452) (lf 17249067249) (lf 17249067249))) (node (node (lf 103915460059301) (lf 15033401440) (lf 103915460059301) (lf 103915460059301)) (node (lf 7969930299079227113608) (lf 140751649865788) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040927463) (lf 6936804512115580141582) (lf 16040927463) (lf 16040927463)) (node (lf 3506497) (lf 8707718980185845383210) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335435) (lf 3391829) (lf 7010609522600271380530) (lf 1335435)) (node (lf 16040419471) (lf 9371765731446508404766) (lf 16040419471) (lf 16040419471)) (node (lf 59928820162573) (lf 140753864745076) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257865) (lf 1153051256509267982) (lf 15638257865) (lf 15638257865))) (node (node (lf 9961593097067773902854) (lf 13087637548) (lf 7674728344649111994430) (lf 9961593097067773902854)) (node (lf 135802505322675) (lf 837769594571014198) (lf 135802505322675) (lf 135802505322675)) (node (lf 132505178595533) (lf 7674611221371986198536) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856946257) (lf 140748495519780) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10551960965571011592206) (lf 927847087293972544) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 69823350956091) (lf 8855365009061525962828) (lf 69823350956091) (lf 69823350956091)) (node (lf 1777877) (lf 90170691190796) (lf 1777877) (lf 1777877)) (node (lf 17248886969) (lf 6789149506826970382372) (lf 17248886969) (lf 17248886969))) (node (node (lf 57728185999369) (lf 123157516910646) (lf 57728185999369) (lf 57728185999369)) (node (lf 125908377247941) (lf 950352990869733412) (lf 125908377247941) (lf 125908377247941)) (node (lf 876645) (lf 1044939574134423564) (lf 876645) (lf 876645)) (node (lf 3293453) (lf 8707691956389057855526) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10000343173) (lf 3162467) (lf 7231970454783723536440) (lf 10000343173)) (node (lf 133603213631667) (lf 8265060166213724373022) (lf 133603213631667) (lf 133603213631667)) (node (lf 990906280989769924) (lf 6936615357632695353352) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 15906726059) (lf 8707601874500905631764) (lf 15906726059) (lf 15906726059))) (node (node (lf 1204243) (lf 16107462768) (lf 1153051260133146692) (lf 1204243)) (node (lf 12953526441) (lf 864793391358541882) (lf 12953526441) (lf 12953526441)) (node (lf 1990867) (lf 8781478916191355863048) (lf 1990867) (lf 1990867)) (node (lf 16175177961) (lf 1098971778305130538) (lf 16175177961) (lf 16175177961))) (node (node (lf 12953329823) (lf 123158389555296) (lf 12953329823) (lf 12953329823)) (node (lf 140200686117023) (lf 950357387037261832) (lf 140200686117023) (lf 140200686117023)) (node (lf 1810587) (lf 828752495148040204) (lf 1810587) (lf 1810587)) (node (lf 17114816747) (lf 1153014974101405732) (lf 17114816747) (lf 17114816747))) (node (node (lf 10994520700901422022666) (lf 116561118134336) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8486430125394151096454) (lf 950367284923760682) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990851) (lf 140753461166092) (lf 1990851) (lf 1990851)) (node (lf 3195173) (lf 8781695105466144456742) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355835527) (lf 3211631) (lf 1153049060304551992) (lf 13355835527)) (node (lf 7852154917) (lf 8265006128515753967656) (lf 7852154917) (lf 7852154917)) (node (lf 131405666967695) (lf 846764700003172360) (lf 131405666967695) (lf 131405666967695)) (node (lf 130307900154029) (lf 7674674278363839266836) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10671546515) (lf 918841536971112478) (lf 10671546515) (lf 10671546515)) (node (lf 103916399648923) (lf 7527172407557188288576) (lf 103916399648923) (lf 103916399648923)) (node (lf 9003002017000365523092) (lf 1153025967338799112) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329415253) (lf 140749837697080) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 95119098552453) (lf 131951999451166) (lf 95119098552453) (lf 95119098552453)) (node (lf 1441187619047702584) (lf 116011093688332) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8389369933) (lf 846770192460890124) (lf 8389369933) (lf 8389369933)) (node (lf 14093884494345342271550) (lf 8560136017098110894116) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 33538124898317) (lf 13691224140) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912455614601) (lf 950367285863284792) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443580645) (lf 6936723447322287325198) (lf 16443580645) (lf 16443580645)) (node (lf 3391797) (lf 9002839863767970807850) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1006739467) (lf 3441021) (lf 9002893916859104002108) (lf 1006739467)) (node (lf 31339772796967) (lf 6863008545114027376684) (lf 31339772796967) (lf 31339772796967)) (node (lf 5436465225) (lf 8707601867903835865096) (lf 5436465225) (lf 5436465225)) (node (lf 132507192090831) (lf 9003074038853966594068) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12550627475) (lf 878304194132918326) (lf 12550627475) (lf 12550627475)) (node (lf 35738222026797) (lf 8265096213702441074752) (lf 35738222026797) (lf 35738222026797)) (node (lf 1728711) (lf 747675606019325964) (lf 1728711) (lf 1728711)) (node (lf 17114783975) (lf 1062957274937262148) (lf 17114783975) (lf 17114783975))) (node (node (lf 100616656707719) (lf 102266124582956) (lf 100616656707719) (lf 100616656707719)) (node (lf 565315) (lf 950362885400789012) (lf 565315) (lf 565315)) (node (lf 53332555800657) (lf 882806686598234124) (lf 53332555800657) (lf 53332555800657)) (node (lf 17248952545) (lf 8781695104366632828964) (lf 17248952545) (lf 17248952545))) (node (node (lf 15906218149) (lf 17046683772) (lf 15906218149) (lf 15906218149)) (node (lf 8560262142083443753096) (lf 1044951124778221630) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577847527) (lf 7231970431693979353102) (lf 16577847527) (lf 16577847527)) (node (lf 3195205) (lf 1153029268155433002) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p39318 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32a48d58c79031646a467091b719ce46e4675826b04ea32e4628828d0312351403080630dae1c8c28851b999c2062c36a86bf237146ee38c8cb8a37317741bf862f07820e3c26186eca36f0dfc0b18c7b0f7a00d463c818b10a61ff431a87890846174434d838d19d60f048dac5df0c5d46a60a8816318f646a410291b519d61c6465c826918a2031c1899150a36b17842fe815102c631ec5a48b4b04d609d465c8c51051a06246a2822900c21b5c8d9c3e70c5d46a60b18c7b235233ac8d8c271235f080466451ad8d5618ba8d4c5e102c646a463d51ab82c631ec2e385d90bb633ac67091a98daa1bb438c84d5197209a462851a7a33a33940b18c7b04a2097c65c91a58e3233aa8cec8530f7a058c63d80350b9e31e40c5819b19721cbc100836f19ce467434e821319d1467631a86590f121054670919d1952468e14682c0a343018c0c4519f851a054436a87090492005c06481890c0a14428cec16318f6097412f8c5119d6444e02391128e5f05440b18c7b199244c412b8271195233ac14686d51a891c9e39384fb0e5d2136438884ca33718e433440ff820203fc01351998faa1e3c89c47878c6e33a2004c78700111e2e3c58008a32f1b5467551958bd219a28c9c37f0bae13141c850e1829e43828c8c43b0866154a8c7c54d088505a60a785e302d146362f4918b829e05a28c4c05f0a210eae1c183aa8f1318d40a58788a30f1f4443a87fca30b17b40b2c14f02c91e2604084230f1145060a7914090b7031c8a847898cb2214c3c487d103851e463c8885aa30721d43e351818e32339289dc081084644ec0e2517f829e01242f781688ba317441bf803708460e44373865aa27b105404b47cba27a1f1a3c7c78f0f95211e3ec85a50f22211a232c38500be119430083bea28b451464f517d8c6a07028bcc66722ab18ec31e8552a29f043c2a941878b8a009c0c385c5004e1c0c89fc0e7055905ae0a785ed0daa05ac0078248a27b1e24424861282c7053c89e914f197245546288253227e09b40b18ca9193e33ac0c581a1035a1b540a585ed191e33940b585f3001e45441248c31058609ec0b8917922f71f2441fc8770fa5058e89e914b19c2053c0b2883f02c545e604081c70c6218dc31a8ce919ce1abc33451778d8619a28bac0f705e545ce0a7816aa2e31b0c676516fa2c61e6a8b6c383009217bc1d3516b870601242f783a8a2d305240b851678f121f1c0b85165829e178c0b2516390ea1f428aac045227a453c65c814f02d6058c2d585e30bda068467582671992095465480c71a8a092c37c82d70e56111e27e82ac8883111c29d8440a27b053c0ff81fd03e2339c6648c31193e455489e8ce10bde08940b45161a21a04628afc65b22bb025c42c879f905e1e7a8adc51d22b315a426d51578f3a20064388800a27b30c401b81ff19ce108c2e9837f03fa33240f88c9f22aa020431a814b03ae053c11281690b5617b467587490cb6214c42b87890f1e1f4440081c507220b0c16484c5195244f46285155810218d40a581d7029e003c0148049008a3384628837f0ba6108c04b879b0f3a1e243c787d1100207141c882c3059213146548ceb22a31b54125514f8352053c8a58ce1229e059441fc04518a230c4014800f06fe053c2d585c70bc617a42f68ce519ce33ac21184c507221ff440087890f1e1f1c41f879d22a2327c8a9c08103c6025a8a8c20d0416081c6748c43191e18cc2f88053029216940bb86d104f60924654514f835245360a78162a297053c02485ef02cd452642b914790e21f028a1c6470116075289fd13f18a2450c65c81a902ca058c2d485ed001a33ac0ea826104e632a48a2c2dd1991450e132825304da33246548ceb05ba45062f686d50496003c0b5513f808a058c0b581a90b5617b465c8ceb04ce09546648ca905ba44f6063824a90871e3c42185a4a27719643e8887510a519c62b0851b0b2d19b633685a90ce144e60a5805302e544de3d2913591121ec2898cc7b199209bc6284b11a2622c4458a8479162d2c462488485162144ce0aa80f301ee092a898c497091611fc58f50dda1ba435a897c0510be605ca86ed0db0d3a4372896c0f52257022c2a95129810e154a893c5750b22163c3b6854d08cd202e435880aa24b15d425d851b0a21448e2ba85230efe1662890c575093a101c234511f81e204d288ec57722013c760a4814702963c721f3c3e707b2144288dc6430d31446617b91178e8a1d0c2e25115a1e204f41ffc0fb004d0fe61ff84f907f1444e1c184d50bd60eaa888c14f0bde05aa321c6430c82154a887c40d0aa61904237510d81e603d4013481f9066186e43e881e8c33186c2ce8618a21703ec046510990fa20ca213c403084d441e207846ea20b15e428887630aa513ae27884eb0eb5440e2bb83b3080e126c2345101876611b287fc7410ee143f62ba84a70ac6165287dc5790e021d043ba821f05e943e63a086d9049543de3ad87b91076224287ac6470aa50bc6171808903a90bbe178855105dd43ce2f886370cf143c606f80f9027943be07e8136a1db0acc18d8239051109e611c82fd04f143ae19090e2a1d31a8434f908ca1cf15b428a85550b0943960788136a1c7037409050e1808a05aa86fc14b058e07026a2c0c7049131e60a3815c985f31e401a802f185d31e66a2802b18f1) (q (ReplayFast.packedGroup 6 0x20c444487b1110e473a8f8c57123e1482e873835f241320e4903c83b0fed481618591a0a4071494314872ca3c315d429191e0a403222444351ff8ae21bc4191875aa3fb15c4378832d0eb547ee0e985c4a3f30d0c07290eea3c3050c8f051f78eb647d644388890fe20d7a8f9c3250ae647c62ac91a123b221ec271887d106616128f7c0ed0e7215cc06e8239064e0b543f5887d0f6604828f6c5750aca16628f5c0cf022547a61d983fca3cf44243a751e590fa21ea8f1c573063a03b409051e18aca1e0c2cc51df904a20ec441874ea3bb1d3c88490e6904321cc41051db89721454265881f21cd47662b8873323421d6c8e9c87b10fa222a8e7c12109e21d6a8e6c3490edd0cd63a086f50af21dec19a876ea213442443d51cb8dea15e430e85c50e7e19f43b651c9813a02ea8e1c4bb0dd6190c2e251bf85660d7a8d8c6dd0e9d1ee641d87b8a3570d7c8d3c7b1234b22243f851a18e661d3a208c4110aa519c62ba8670a33f147c394415d807a05728cec51d0ad213628cbc567072613628c0c6050c0614428b3c741228b1c043b7513182a218148d051278b7216f4065824a99d717743354c7b98f633a66748cc898f71674654816304ae31ea674c59d1952058c63d825d239d05c614085f502e1339e044855296971494288459d8b3a32e40b18c7b04c63324632816318f609a45a54c8f82aa1b5c15191b1031131462dc866898870dd418b4b4b8212314242dc15510b52a2631b87c68fa7017428847d189f213ec89347c78106070a3e0c6f90f0f1494316872a82e3051c0c681708e5f036432dc569022d16768d3914502c644c48a28cc90f0e0a34647828b19ae09ec0b18c7b028e196c39781d703ea327c61887c110ea1672397c65b228a33248b3816318f62d245a5872f19c21f4464f81d916962d248b391450cb61cbc67087d1193e1e1c1468c8f0516335c664827b02c631ec0a387c110ea1ef48ce87c68fa3179c17582ed0c7e464433747c7a28a46aa397d14519921e1c1468c8f0516335c13d816318f6051c01e872f193e07648d587bd10ea1f063e387d1237d1cbe3c3828d191e45148b3827b19d6058c63d803d1992051c106820b19d2310c2fa805302ee1f1c43a87bd0e5d196e8a28cc90f0e0a34647828b19ae459c11e8291051e09ec0aa816318f6051c67385d503ce1f4c3de87c110ea21c43e387d110ae46fc6188c9f232e4604670844108462a24106830b19d218cc32d518184f60e0c8cf81d12301467e664816318f613548e6519782c631ec0a3878704f645146648ce703ce1f4c3de88750fa20a34647828b19ae1f1c8df8c9f0392459a8c0c16318f6051c0238027009a47240bb85e10be633923e9c16318f61f4c8a28cc902c631ec0f3872f8e5e09c48d28ce4a2e30dfc2118390a28b1e1c1468c8f0516459c161918105ba327c8a2917119ce30c40b18c7b028e323c8be87d510e21f043e8887506de00d4040859d02ba064467291cb238545c61b7816318f6051c1008c31006a45c40df87d510e21f040ae819119ca1afc8e15145a2ce33ae8e98c308f0f459c0b18c7b0f0e339c67581e703ba4512675c78719ce058c63d919f23ae33ac2ec91670586051c6188035232e332416e836f193e18d404081c50faa21c43e0815d03160b028cbd19f232d47568b187bc8f0f459c8ea80f70f0d475e0aa86d5049147568cf91d182aa1b641244787a33e459c0b18c7b16922d2c3c3841523223384618803d22e2474c8e84803905e200a8e9c16318f6076c0f29144a3a30b0c0b18c7b028e025c3cd88750fa2465c66482dd037e327a8b8c08100fe327c1058c428f0f459c161917103ae08040fa82f5193e30c48e88786a32f05540b18c7b04e2465c12451d182c631ec01a87d510e21f048d5c72f235547168c187bc8f0f058c63d8147042e1e1c0e0472f82c631ec2e781470e5d470e0b18c7b028e08d40c581b719ca06fc2e787d5228e05728e0c1550b560922397c15d0e5e470a8b8d19f02aa09242d585b922e219aa8cfd16702c631ec8cf91c119920b748e2519f82c6031c898816318f6031c628803922ce090c06582c3028e2d245a5918105ba0b8464f827519d646bc673917d0faa21c43e0815d03161c6438d8ce5233e470e0c88c8ea35f08042f286ed0e3615a426c8553232218f433751a786f233b28b3d1c302c631ec0a391af04f60a34647919d234e33942e785f3032205748b387bca39f31440848c64a39b09c467551cb8d8e33b28e4c16318f6051c5a48b4b07520f9c67285f3032205c28e3c5f30c2d471664f81db1861470e0eb91c119920dbc18b51c182c631ec0f28c30a37f0b1c0e081bf0b4200140bb51bd8c6a196a8ddc3b7004d46e60408096a36f0dfc262838ea363005c12650df8c6e437a8d7c15502c631ec12382450daa031c675827518a146060b18c7b0bb233ac0b18c7b0b9e46028cec16318f61f4e01a8c308f1b1a6c333459d8102058c63d8cd7028e16740e181bf0c6a0b1c8d78ce68b3b467464787d30f1a1f243de816318f600d466b859d19ce175463c818d032232e48d5cce5234f1c7c676459d82c631ec0a391a719d646ac63c859d0b9e05c46728281237546ae0b18c7b031a06448c08cb8a353147428851a782c646c463d519d8ffa1ef40de816318f600d45a48b4b02a2467467285fd234e) (ReplayFast.packedGroup 6 0x15b43d848758af64452311c7770c4521ce2aa91da8f13078c3c4486b8aee443a431c34121f509e6159827890bb09cc957485589463252428c56d244505762ed815c80f715ec03d47c782921f1a422c5d322e120ee1008c428ff7065c8974589829645f2091c573024505be0a4816e847715b42c4414d829a08ea0b9c14902e505de0a481768387052c0e141bf829606fa0e2c14b038907060a581c0838f052c0e3438d86fe0e321c7c37f071d0e461bf8390889f15bc22744cb8972132a263c4b9098d161e2b685868eb715c43ad41278ae6049a08fc573023d04962b981248ebb15c43ae47598ae21d623b0c5710ec111562b7845488a715bc229444d8ade1132228c56f08a11f863fd87e08a6b20ec29a47ad90761eb2415c87710551e2e43b878a8fff21dc3ff47bf90ee1efa420c87710a9204643588108f5721ac3d544f390e613ca413c87d104d203e43e880e8fbf21f43ef47db90fa1f6a414c88910511fa644487e88fdf1fbc431482f8fde2142402c7ef10091e8e41787a28f2f20bc3cb400990ea0022416c87510b9169642285a4905721042d24535905a14d2414c8290a69209e415853489e7209c279527f8e7603b493f52c98be605d60a481748b0315b42c052c781ba04862b981208b0715b42c1523d8daa0324147824889af14742b384d68ebf15c43af50eb8ae643aa90bc4a3242d48b609f923ca33b05549164c8f89764672301c603191d464e01d91929513052c54447c1857a1f0288fc57b223d45460aa9150a1ff15e487f51078aee441a87cc15521f10e8e1c183a287530e0c1d446db897e1b6a178c15305e1033626080cc82cf053c0b3418982a206222cdc5750b3516662ba85988b2f15d42cb45958aea165226fc4bb09bd136625d84d889bb12ec26e4413870e104a1d2c38307490e9e1c183a688d315dc23443bf870a0efa0eac15303a911ae2bb846a88cf15dc233446d8aee11b2237c57708dd1dd62bc87748edb15e43b647718af21dc2654c59d1951092e0aa824a849b0554126424982aa0922122c1550489091e0aa82469a8b05546a2413b8af604ea872c57b21c904d62bd8134826f15ec09b41398af604e23b7c5790edd1dce2bc8772a5571484955527d868649f219bc13f066d48e637d9238a287054c8a150fd8a4243f2878c57b21e14b163d280baa587010c21f52c181ca0d3409ec57b02794afe1da8510a57b15ac08952bb891a193c86652b9823e14c422752b78806109295ac01701b14ace2038442a56315dc1d98510a55f09b413a8f4ca39b15e437a91cca55b0d0c07282a8a55715d42b184a70b2d204e41d8812a553209444144ab8aea12aa953c5e30c5d4a9637a8777254715e48e6c741239916162b68584901321cc40452a18582412a90bc68d2201221e4448571110e1d6a438c579242d1f7643887dca53f1cec2b883290de21d6a8e7d1cf09ca138c87b51458af60d448a251018af602b488044c98972132293ac57324e94a7643286a6a5370ebc1e95299856e0d8a94bc72d0bf6144294ac6f50e51438e2b9832d21c5459e2bc9166a47f067c6424c95876648fa412c83b10491ebe3fd87ae990333c46408191192920564448814a52700fc039529180d6260a947d20110c9135e25d84d6a32f12ec8cb528d907a4a2e3fc836490d321ac434528989fa143c39452878dee187439252858a221c9431483bea48f15cc92351a786be469c8f15283a3ca1fca940c34501fa43ec93e527f865643de2b890f6a3ef15c48fb527d8af6039407e813ca4f7143428582a8a4f3101c2a942a787be1442152c2a50a1e0a9a87bd0f7024147e62bd91f8a4ef0c041af5167868a459a93ac12124e7469c1b151a5a34a0d823f2c0ed0fc9456e25d915a8fcb0a2416a87e50fd721f43f5527189720e2c26347e391121f8a937c69124db1bec37f85c4a4d704fc2bc923d067e143c3b7515989764562934c53323f9499e2ba84ad0a421652903c2571d191fe63fd87f8907320e41809206a4cb223c40cc86b103143be2bd834b21dd496e2ba814124b547ee88b91faa4c715ac08b433781e20cda2c0c51909261602930c4bf0aa547ee1a082f305ea08fc8fd525f8bfa18ba92ec6c70f09496e072834d21c949660508026a4af1be439452558e6647f2255c56309561652911c519092a160a3d8c7f10fee222441d87b11072488c09047bb8ff61eea929ced11dda09ac747525184e23d2a3f3c8730fcd493e37b86f30b894936291924b8aca48d2924c7f106c5491e8d58120a40f481c1af487b90fa21ec3a852458fe21fdc444883b0f6220e4090852b0b09490e19191f523fd46968d28886a48315ec1a390eea47f1a24233523d8af20cfc872523b8e7e1cf42e25239897e1cf436d52378af21d041a5877489b712ec2b384daa46b12ec26d44d78726135a919c5dd0cd148c625d84d6a45f20ec41c522d818e0912915c57906a61a2c3b9407b81c60edc288407980f2002c03d52298e820c5a913c301063a478c912c7b11112472e3f883608c47188c8e551ad8bee17748d6522389ca1612910c60905621cb290fc2392055487637486eb24371a4434a85c4a43303dc08c52178d161db290ac73906021d3a909c74f242321ec43e87f306c1483e33e86830b89477618591dca39f15c48e743378af60cdc0728136a41b0c143a751cf8b0a))) (q (ReplayFast.packedGroup 6 0x5116297844c827704ec2a7850d08dd4966a1a944521ca03c409c80d701c64962a2ac53d0a7e0bd2a29c3b308be0ff2a28c4b5232e12caa27d0f1289e04f443a854f077611a2a27c50d01c611a4a26c40f004d512e236846b0a1a153c09e51978a3a465a08dc56901ae046aa24c0f1022d4ce617a933905dd196e886865a87ff50d409d813901c60ffaa23d26d0ee551162b480f102250446088853f023549be3b7926f0ee14af607892bca8871854a20c82f0f8950fe07e8138a87b13f428683faa877173c63c91c502e550e624c89b2a3df0c148f754378dce21ca976c55525d90a2612d828881f34e541c640cd81f20332a1ac0df21c950ce0788114a8631e5c427542f88be12caa16c4752857100c228542983920bbaa13c54d0ee1509633a875ea5c7038c97151c38912100c1d791c2a847193c39c8750a84303f4a0fc0ad027150762098552a7a74f4c093541b867a1dcaa0cc0f30229505e07b8311022914d629a8882a3bf477c265541583aa087c39f8774a827451c3ce5411904221fc906540f8caa1d42a06c0c301d14ad600592b4a8170114a04c5ed22e5501e006801d01b1501602383aaa80714a42c2540187da0f7428853ff8bf617e428853fd88d2088423353eb901e10aa928d3eb27fa494481553fd84b6097c7b353eb9f164fac84e53fb8de2221e4438582a7f3031c06c44c987161322954d2a923414fde36b8d44a7eb1b546a253f3904221fc3a953f1810606fa9f7c4a50b354fb6295852921ed4fae12b903aa7d3072417a53e7813a38229f2c5210b314f8e1d984a307f94f8624c8586a7bf03dc9d14c8f8736035c64753dd85761be49df4887910e20c29edc5250c520fd29ecc23f0dd94f5e0068074a4af0aec92b52eb8a2e4baa9eac0ad08dd465631f9194a7a74c5422953d18a7616529e7d26910612a2e247849515154f366a28118a797010c1d553c9870e154a9e3c68b0ee54e5e4c09397278b08bc4c653c380d602ea9e0c83d0f5e02ea9dfc78124054ef62b580cf02312a36547868915194eee2aa8582a72f26040a19396a7731b9c90653b7867a1a5c3b953b58bee48ea9d9c50f027944fe0bc913f054a08f401353a985761dbc3b993a927631cb439f873d0bee177c2e250e3911a438a9d7c97f275b03b4195873b239d4e5e9cb8988a7531dec94a5397931e26042ae86e71316439c41991e5241a25fc9cb80f70622186c26580cf27522644399874b0c9e26149d5c56b02314ea62ae86e721ce20cc8f2920d066a25fa906c739241916962d2880307194e9e20393a58432119a9d1c74105e54d1e04e934708a14e86316872ca73f193c85f539d83a60bd29cdc09d023d4e662b58552a72f262428a898aa72b20143e253938c561c9a347c6930d1e17129c7c5e7074d04d63b6876f0ce60c649c7845281f703ec0518134a5d3027497e44278ab6109c97484c6a7231ce4414538f90361eec091538d871211129a8d351023d4e2e1dd80ab22414e266c0826b1a8d4e1e2f583a2a70b1de494a5383881611129c0d22f0b094dfe3d78884a6fb1d043ba537b82f206ea9bcc3b308cd4dde297842aa6eb48bc2c353738c1e01ac1ea53718de61b6a9b7c54f08854db604e8122a6d7155428a848707164b92976d2ed09954da61d485e708854d9e09e93658142029c01352ef893e101c9774889875e22229b1c7770dea1cb29b0c6f50ed94d7e11f86daa6bb1bc4970535b8c4e17129acc40708dd4d5e2f783aaa6ab3c1475381911d294d4e40c8836a6a313bc227534f88ea4ae29a6c32701da4b1a9a5c6752693114c22884ef268f14c408f5345876612ca9a1d201102a1ccc33a875909da114a9a0c6390cd54cfe424882d0ced4cf6285846ea6770d4409b53398db2351299bc4c725521d2a99ac56522454cce22692650eb14cc62b28116a65f12b42b285210b2d4cb6078932b81ca0d3409b5329808e044a993c54d08894c9637c872ca647010c03a43998a3a1bac1cc9230a6431c041a88774a63f026409e531d80aa01d2444c09d11114c6e1a993198e821dba973c0f70e824b9a98bc76f0eda0c64339812508a24c5640c87b6a6271ccc3ac531180861102965c34d25954c3e2978758a61b14cc3ad530b83a20bd2934d1352402438e93490e2a21f146c887467f8b8a103433f8466a6130bb42a9530781fa04f2982c03f00e94bce19692f323f94c0e32586a4a6030e2422044638c86118c20952ff881610fa97ec3af089d4bee1a9813ca5f3179439552f78bca19a297ac4090aa543ee07390faa5e722443dc8124a5e3148c3bf8594a5df1a34235481f903e131a976c61b10661612975c38b09921094974c81110454b9e3b684570aa54b96264861b1066160a971c0df004d4b86399875aa5bf193c35252dd89fa447a96dc5250c5a4abe95783faa5b3182439552d78bd60e9a96ac40708cd4b4e29185650b2d4b46298844ea59f173c63c40cd81be0332966c5e1074d4b2e0bc82aca27f05fc89f51118092444295cc40308994abe285872aa48b14bc3a85223808e0e9a8eec1790549476e2188552a38719d4226517d8df21caa8b8c05b00e544ee01f804309b144be02d8510a22b0e7c918510f8ac2165226ec04509b943ee0708026992b147c38883eb2461310e37491c2911315bc95c487d8ba644ea43bc55923b915b62b692448f63) (q (ReplayFast.packedGroup 6 0x164c82b555586921d04aa9c0f706264fa26f6ce051bb607646f6502f81ea045a7e7cfcf1fee40bc16490709f9f554c7f582c51f9d554e16682c7204d55460ea85a922e5553e1c284bd0a21553632986a4aa97084c1078774aa93370412f8d78aa8f53540c455458a7a1544089554381ea103c0464a1f863a287aaa0c5e1075554fe44587eb05a912e625c855b104d4e460769390aa7b0294883553b868e50faa9cc68d223954de33a9332a847148425085968993156c2644a1f86360c7c50f514983d24522a0ac55f284502160429414a5e7037497948778dce21daa82c63f2a0953560a894d494430c8c510428784da0a1a169c5eb05a554d639991fea9cb0ddca72547d8ac651f2a8cc0572819028e20780a2a8df0104a3752ff8ad64bfa9c2c52327094cee072933a90ab15e442a415d828e0572422c03710894b9628a855525c953f628d94fca88b19d4a22875ca39f1ccc19291ce8fdb0b543f687eb0f72222ca8c5533a44a048aa26c46d08d60eeca2655318b02124c41b952f90d21aa237fc6ff0df648ec9078770a35312ec8d4552d88f60ebc2264829a26a15cc39c91e301da13a441444638aa6021c23150178806405aa95c6f50a213e7639d8f9caa530c04a114933aa5224cc13382711ea524ce822909704d63d8247cd52511f224cc3298942aa53418c7c28263212d477e37391dea823155428a86e72822132aa93c51f28b15496a92864f0caa23daa92c92f0ca223c2a91c56b08893ca68f291a099e3146c2b0923091e723cc47d867511ed32066788c81032e067479455218ac61662a8fc7470aa554761c1838708893efea368e6304a239027bfc1ab02cd33c66788fbf031e3dfaa43d489290d546e3848510aa3303b4a8bc32b2a2b1d6ca89c4f1024154460ab8f3903ce359a9b6c32b26d9543e4088836a7b70e0c1c293daaa1b147ca85c56909b1542628f84d8aa0f0394156550583ea19aaa81ce2704be388aa80c77726c153fea4b86670c761db296fc49125bd53f62b084d8a76305e41a082ac85a713541d442d185a614cc168535b8c424d6a320c5f70c8217123aac5230ef21bd49c2877327621dba3a6c74d0a521d52a7dc6510d4953e65318a03065a294aa7bcaed0d0f122c57246818d0e1a042e254f5840e181aa79c15502a60bda3fdc6490b8905260a487faa9e3016403954ef82a607542dd8026a9db05145ce54eb8aae4eb2a74d28d21cd2f265e481db16dd539e35d872a838318dc0e054e58aea15ec0a254e3a38a05baa70c62b0f09289618f8a248a0f141c2bc857509ee537e3c286c70e5553762bc85750d861e12a6dc6bf046953662a2854327d1535e20187331f3953562da8185004d534ea5f8a38a9a30cac54c54cf8faa17d402994cd8f1e05da3c4c5d30f11532e31a81c2a99318cc32c50f3889643ca571c51915c5285e1928323063e285aa63c5790aea1e12a62c32b14c5530e18f8a0e94430cb41948a20a9830144a5854bf864e2b02a4dc635293552f61409168a977020c0e154b980a205d2a5bc7bd230645a2a5ac637038552ce02994b094af0c9452b54b18bea05caa57c69b292d52b632f85c4a957014c2f98172a953161c11d852709c2113a9ddc5152775529e0b98615294b20bc3e751d5a3aa070a143c26504d23d92142c28709e20a12a51c52500ed52860178c78a2931754a4f91490cb1510e2f885cf2886527e01a8c78a93b0f948b6549b8102070a728d49b1ca209bc7a0549b84b2095c71c5017875e11ec2274f45815a49f272ace551cbe3d3c12e90169cab526c72a82691e89526e12882531c793d1ea4d826904a63d1aa4dcf5304ba4062a4cc0c9053a0922a4bc6390ccd525602b8d5a8d0b1a141dc8466887b159c203849f0cc20e7c21e40a38146442aa49c3eb0bc2010c1d452af8a4a4abaa48c5dd0bca1c92a47c51908f6160aa46c51904753e7624086751f2a1d6427184ed0b064d4c2264f95911e224440c922f089a13842c14f258ad2044a313c6270e55324602185e107d60e9a63ecc911ea23c940c98c7c99233e540c6819919213e5665d818f1f393cb643488369957319c754818f1d2d3226655819d03223222655cf95031e32aa6adc03f00ed34f669e8f2d1f9607946ad4f2d83b2076c6b84d3d9e5a3d0c0ef8d3ca917522c79f8d6d03ca3fc2a45d48b03be07646a8548ba8f63d9aa44d4891eba076c6c8548983be07646a354879fce358c0f28f34a8ef031c1264f399e7251dc6af81dd1a8151de0f194769e7336547b081db1fd5359e6b381df03ca3ce26b3cd6703b2352aa42c1e32109520ea4194851fee077c6d0548583c207ac6b05483a0e23f8c0f18d8ca903006400d926ca0df0b247fc4ff59fea0b341628fe89feb41bc1648ff4a8ff1ebc41e547d893a1652a3dcd9b03b63fc2a3ccd2303b2347aa3bc1e91e6151d612f8e84a8e7094474f54719da60944748546f835645326bad46f28e207740ed8d74a8e33d1c0f18d3ca8df3f3c79681e91ab551b6a36946f1e9209b471b546f84d609a472c546da036394413a8f40a8d717a40b254698ac2146c2cc5467891e12644ee5465827e5122a31c4510a4e160aa30c7710ee61bfc91d545f8aae160aa2ec557091a160a054c0a90146009aa2dc04500921362a2cc56924614f3e9e78584a7d74fac41953e38a3a4f8aa2bc0f7022d) (ReplayFast.packedGroup 6 0x1d42b4ac555098d5896203962508dd590639c86512c811a161868364887b12ec2bb8407093e1a1421e56938e625a4c4f592798aee49e2b49c483013a4d4640a91350a6614bc9a8569189520fe2b1fc407093658fa9a5c09d26955a3e0e48204ad1b422c3a490ccab0f0294ac3538d8ad6153c22252e58ad6033c9c692e4ad0b142c0325347ad0a4d1ab45c615071a5a263ff884aa68f120c9a35687813a4d22981c407093657cc221867326055a162778452a5874b0c08c55f3880e126c9bc443d887a57ca930c5c5222e4982b41c52b0b055a0638083390ee558fe2b5963ea8c71edc89a88191062518ab3fc40710a95766aec843e99cb33947b9818f1f6959f61dc8510a61703fc9858026acf7179c1d5567981ee53caa5fd4d1297e2a92b3bc1dd1d6559d60ac896a89bf45348bf80d709bd59ce293844c85a7011c1695671877a0192b37c7b106c159b6249823aacd71fbc3e74a57863a295ab34c4d925ae48d29a7c3af291a20c440a934eaccf4e043fb5665808a4532420c84110bd570eae189aaacc731bc74f818f1d59598606e83210249597e0aa8151055d597610c95e4943f0c9450f4f2d9e5a1a9ab2dc4d7135559660aa815305dd595e0229576acab14f43b75653875e11cc1e756518bce1794918411f90361eec08f564f8bce19a2b26c6511db5592e40e84c6ac9316c433456478c7e0bc2961c56b0a9e4b0c88656458a9e045ab21c5bd0cd158be187962eac830c1c3a8563f872610fa3e9c05f0fa558f6361866cac7745ec0e3563981ba268a56bcac515ae2b329b4d369087d49d619080dd24e944de89b8122ac6f16b401356158e825852af5d5eb106558d63fc8360a6db03b49b65633861a0d82b18c09d063a54ca912c3a1244958be328874cabc31094af0874aac5b0e6c912d13b28b6012a090d22502411f463e88689094a14ec29e84670a161db2b15d21b2bc958a64d9962789ce279ab12c4ff0aa5588e3c794b0ac430e4c8cb95d1a5fe57429efc34927bd484e18087392425587e04e9532ac3b12742cb561b88021132ae8cc8f2ba25572324c5c50cba10240e98648ac33198c22156178ab21612b0ac68b2bc9584e2428497139558464e8847f13cd583e34b95e4a6ef195404a9377281d58362af87510a5e1092b05c0dd2c130ebcabe54d1865a5342af7c4032bdd04561898114ac0f100c215512ba256154aafcc703257d55f604e84032bf1049e89a80dd01da0c9c9c88127080255f2b02c3130231580e380834526f958061a09552abff46ec1fd540f8abe0c34a074e77a06239dc12e8f6cabfb13c4092527381da0c749398122abf714842508594abf3049498a95eeaac70bec06e9562abef1c041a793eeabeb4854941835ea2571d0489582f50c8f191c20955f3a22e154a274c9b706262642273c09d0806157c2b980ed063a1ce409184e70f6613a441355f18ce64df2af7c479089d4ba6245840325d12e4e5c98552abdb0a3c28851bb870a46eaaf5d1e50e9957a6325874cabcf02546de4ad787162b5aaf2c701069e1dd2af1c701069e4f1aab4c7ab01754fbe3be93c68857124404a8653085544de89b80b88fa31df434484a527de1f442ca44e78ae6139a907d20f0efa1db2273c403013a11e4ab4811f09ce209c3d955e187121b7467855df8e020d3c3b955dd8e661ce456044b9880612e2ac0c55f2b01574e29e95d2abb70d7c923887b8fe614cc43d55d98a9e0462aebc0f50aa557563ba873d01c1574e2a88118aba343ecad855cfa09209bc7aa4e519ca23d3480a825d1cb957362a3846eab47169cad1551f8b7e16ec1c3951eab9711bc35a8468ab9307d43364bdb975e2e2c12e8bdaab8f01ac4b9535780924d5aae2c3a5008e0442ae1c38b135d57060358ce2ab7f01148c555bd8bca5412addc6530d5156e604a80b8ab1f0114ac755b78b5216ac3a355b5818e092aad9cf571fc20764825524b8a36492c96b94fcab630edc8d455afa286154aad6c63f03a910b612b8f54862b0c5433644298852149c216552faa5e2202ad5d5a50bce154c3a28666a59b0f8c96655a98bde4382ad3c0f70e820bd2ad2c5e70c7a199aad1c5b10ccd568602280d8ab3f1ce48ef559d8e92434a369c6d30e8d566e04e844eab330154039559783fe19b2070c2a5055a03841254f4783020ab214fcf471cc238fc1288e56853b0a7c14e8510ab2b1c043b944f789ee154aac9c5e50bce137aac8c5ab0b72199a9c8c5732721517e23a945eab1f17a48b9558d8caa0c3c3a655778bda462a8adc56921c7456cabb47b58f6a438aac5c3bb08dd56262b48552ab0f02ac013558584de3deaa9cd1092419128e25195388dff1bfc9e355818e725602223c4fb088d560e19e93c6ab030c1ca07557f8caa0254215534587f64d141fc557d813211ba40fc5e72809121e243838b103e160aabdc6970eea1534abcc46b08de0ecc25b512b8af21d0489582f4aaef45b426f557589f613f49d8557381ee0c4c08b4aa190d21fd250fc321063a2a8250bca17143e28b2ab8c35d2adf4a0c3a6556d9dc2164c836556b9da6164c82655698806027408f9315089d559e9418364aacb0c241b25563864a491c29991f6aac303b418e9274aaaf555c76d5559aab23ba29bbc52926ed557e12582aeaabb035406b8026aab7193c3a65559a132164c8425557a0ca)))) (q (q (ReplayFast.packedGroup 6 0x944824442d849e10b258bc483162d5c7e2bd80f127915c76b658bd8855320c441e87e90ff20b541af823705515c6e37c82bd27615c6640a920108a94ea619c87010ef6147c9d457178a4615942ca57158c7e18ec17a5705aa121bb2aa8c1f705ba5c14125801d2aa15c4e02081689c7338e41308f54ae2303c409c570f8aae123c2c3570d90ca21b440a922f0b0e08ec29384e108995bee742906904d23e2ab41c4bb097e1bb23b0c7010ee91156229845109da4c3a08fc4832d0e20c4b7d811e8247049409184ef09e214c4299845524ca1d82a31c4832de6518c4189682ae17050487257098e821db2b83c37f0f921ffc3c5809107195c16007800d05ba07dc0ea85b90495398e01585c908462c161e4838c95cf2b9c57284971609397672e8e6304e238e2b81c3232e034694a9a5277863649dab7fc5230ef21662946d28d27c1477e8ef84e323b15bbe076831d024513ae19284eaad9f02acb6056bf8ef61bd49db562ba47658aab52c6250c3e48ea275d201226a13aa56acad506560c7457e4ad595720c9456a5695958219d455e5683824a048c2729682ad0f205489a9686a8c71edca31881909c2114a08fc5870476149c08f564f8ab2161a9a4c09d226a205496883190ee619cc9a45641890658fe96888312ddd44569ad872c943f1bac28f9114942f287c50b55a58a2a5a529afc6fd26bd4a1e21995a48993145c2645285a50e4a129e6d133279944fe1a0913ea5cf15dc97351cf8ab2473a32dc11b0cb5222623f888890fb052c43e55298abe54a2ac1c76f0e7a084c0704b178932125458b5539ac9e10fa99ec6f50ef6560a981d33d0ee52b4656893032c7e27fcb678ad1260658fc4fe84992a7227ccb2090e6aa73135c36e89ff0ab254e42c356418aaa20cc8f293b8ac7f4eb419595170ab2155441896ef2d4a27c2981c11d0afa0514b678ad1260627f44ea948d106647944ff85592c825afa981d3ad2a2e1564418948d13a52b46b67832f2dfe26dc197856b15a226bc4d990e7093220c441b9135102a21a49a5930313594d0e36a86ec95a30cbcb1f8ad1136626b44da809d0ab24d0cb6e4ad18932120c56856ff865e5b3c4db832f2dfe20cc8f2811d0afa05144d989b50ab21cccb5d822712fd5bfea4689a8aa2f03b490091350e76545ab7ed0a9214e1a7485250f781ba43dab77c09d09065bbc11d852b0a4e138409193152b35047e272811eadf714ac2c3411f813a047c22856f9907a1fe48df56f78d2e5ba29a3c09d09065bbc2c3831910621dd489a88150ce64d1a976c51504ca099c9765635ac6a20f2b7ad2692db913ae09181250a6613aaa46c49529195bce24192d0ade30ae41b256ef8906161c9688830addb03dc18993aaadd7147c28856e986924df2b69c48129f55af63459500ad6f18ac396432f865e15f408e833502890cbe2be811d065e5a4e1ab81448ebf44d4900875d0ebe14cca8955378daa54c62f686ec8adb0c943f887f70ada4804917940309d54b96399830b24870acc9215257857a5af2197c32f023a15f40a2432f845e5b4c197925713f627fc97290e713e14b96972855513e14b9641b88691062205489a8499269615ac4f889e9080e4c0c11592e513a625e432593ed8c1e54c292bd6b7044e4e5a197d25713fe27ec24c93ed2a6e20c4113832eaa6f08ec2c3948d09c2138c294852713a658fca9b89e8865f1be415d832f13f6230c462851f01aa035c25d80f70ad644d440a934b13d215dc203963f0aa61d143a196b92a4e1cac115839f0c8218bc0c383b92a794fb64d196390de20cb4934883127da161a92bc4bb01ee15ac2ac925713fa4f8441888332d264794b5d96bf844e2642b5dc30f2d7d495e113855909760c4407b856b2d76495c4c684990b0e20c441a9135102a20249a589870aee101cb1f822b0aa6260c4b287450a3201ac30796b907aa53ce1c49526a4af0c4407b856b0afa0c3c1be82bb0a3e495ca79904aad771564b74898d2d7625f2b74c30f2dd226841be832d066241d2b74c7330ab219443a888832dcf48bc9f056e38dee1cb2b5bc5592d6e20cc8f296e313e627f4b72c6e72c5d5b8e399830f23421d44373865113dd5ade87396b70b0d5b86035860f19e55b7e2ac851523bd5b7641885869e533ca441956db818e5682a79d4f30a9a1d14b5c54f3a9e60ac428f84bb09aa1bac374940b2db64f242a9840925ee1714b5086f70c3e1cb2b5cc4d52d715b6e5fc8263175d5b662f286ecadaf1d2c1338750adab08ac4b256d3862203dc9d556d18e661d42b67c11d0afa08bc0a256cd8dba4682b65c4c1097e0922ac2d585211551163af84ed28894a563bb86f5252a1c9431582c0ad931b7443956c78e661d72b62d103043257cab61c2f50aa6082c10684ff08dd5b06203958aa1ef1bc487b56bf8ca21d42b5ec6f90c5655d439544db8a3e136ab5dd25509324dd69ba8890ad734bdc22256b7893227ba968c815226a0274092812309de4b42b5ac4992d615ace24a8adead63482411d56af8a1a0ab2b56c0b119bd0aa615882a8ad57554c4c056a9881602329e4c4bd27915a9e24c823aad4b58fc4f4447b93d611ec4ea56a38616422a570c48315c12b9e24a849915cd5a862228441080e12d2b4fcf3f1f0e078c6a8569d86062afab4dc55923415a66203846aac0b03dcb025697a212) (q (ReplayFast.packedGroup 6 0x563c08890e3ad12438c9ab81d72f1e5fcc2f4974b2fee58f4bcb8726afef17a433785b90dd95fce0f193570056075c77f97f32f2e461478797ed031606842e68eab0be60144a18c617286201b2bf9c1e31c5e4d5c77f97f91e295e3e0eb978ead13438c9ab81d72d125e3e87085c70bd25fcab44d0e326ae3adc01581d71c4a5e3cb4497f91d7d5e3e9ab8eb71d7a5fdc2e99797230a062c0d0978eaffb075cac78110a94b529430b57fba3060522bfcc4c5012a2762bfbcebd1c4a3afc75b84232feb13144ec57f383ae5e5c0158045229a062c0d0978f03c63c3c77f97ed1d5617cc30b884b0ffe02541c6578f9d7a3aec75b8ea11cc60f242f9978eafe309b475850e3a1c617b40eb851f22e615a4a2d57ef83521c9abf6cf0f07923bfa871c1d70ad2438c87085ef2a4d5faebf58ebd03be3ba2bf5c1eb03c63acab44c5e9230a19b4337818b0d3616e4376862b09863aec2e683c9071e5a2430c44cda1c250243769705099a516abf4c3c100e95f9e36c824aaadb55b483a57e5a6ca21d222ac7bb11261edc40c809d0cea1152bf1c5250df20af49d057e18bb60e3c9cad39502b94c169828112afbf4b8c28857dd864a545c18091ca8853025432a842888a70ebc23f8452aaff100cabf530da61a4eeabedc6f50eee5dbc39257d98df20aaa987d30f2a595f5e07e8552a6130bac98454278e4a1ca49ad82c0a607509c98157d58ac6127421f57c38c5a5f0abe9c6f50ef24c6abe8c2b906c55f3eaaa8784aebb5d743f947ad8f5a1fda906d20d10f2220c89a922f23c61394b0b4221abe6088488157cd8a4a1cb2be5c5e10e495f262d385f70dda1c92be3c52525615f1604a8d32af8714941fe55738ad655cabe0c56b2c8a1112bdfd45528ad595637a96552dfd5ef60aa815105492c162e68b04a15303f43a0834b05e91f1e2fa8637215116868c19163227216843e357bb836e18ba672d7bb1e46065c67257bb82ae067467247cb8f9605cabdcccf721aa0f248604c9f9ff60f2464f4c2f806230babdbc5dd0ccd5ed6bb786ccac4b15dc2b59624af670d4c05687750a9a1544237850d027953868cf94e10e555ec6b658d450db2154a673d1430c7e339c0ea57af86324fbabd6c6352f0a02048ea57a38af21d04bd185529def3bd434e8ef6af5718d48cc57a9806a5e9e31a8081012e5e968b781c2af470d243a085012d964df410682f8af4305540a982f8af3f12fc125579d842a11ba212c0f126750f36212869d07995e6e02c8d5a822b03dc08a56498abe55fa8abd157012d573e2d396488bf317e49ff83e721d3147c1d44b4b8c5e1be45a55087a10e43a4841869d2109421e843908f0d46425290fc305243d5676ace90d69cbb06640c98f2090bb397442e95ce9e8309c47a0579984b610b280ad01504aa09ac7a150159e9a097c80a5797835a45929e9c3af08fe02749e95795890a5a1abc9c6b12edd5e4601685cb079213141c7978fad12185abc6c02f2972471463c574b83525d2abc5c1fd28dd5e2601f81b52b315e1e16e824aaf0b17540f4949eaf0719d4242873325be2194bc0c81524024ae42768758ac3b158cb0e47ed8e7603b419587ecaeff1cec194953f847254fc94f577d815a104ab33d66706c14e062719380855320c489a80ed063a478c06d82a8aef7129497852a38dea1de495152f5a5ea1712bbcc49d2d315dde0a091f8aeeb1dfcbb857738a465dc62b281410b315dbe311873d2a0149de1599276aedb0d3c3aa576b85fa469a986d719106115b63f8856d0f624804271930caed30394b85573b869a5ceabb3c51909261aa4436922f2cd95d9684c8f672ec707747f85761818603629d9d3b30ee95d7e2a384428ebf0c943af91caa3570acc8d592c6aebb4794b68575ba42254a2330c6610b895d662ee87268b4b0dfc2d25199a3321f1ababc6f50ee51fee25e84bf0a8e15243fd55c7ab8e38ac776826d1da1571eae38e2904ce38c2ae3c26504e63b724e6d5c7139952ee31a94baaeab075c335575384ba098474e57519d6a3b8416282cd1d655d3eb9b8e9eae9b16c4317574b83fa059275ac2c505923ad2ba4c081038b18d40e254dba26206240308510a05311bc2584f498402536a79ccae508fe2bda72ccf491e7240a413882571cb13d26ba48f491eca09847a14f4984b209cc7a457499c6e38ec12d8e40a0533ce4729825f1ce13ce613a826f04ba40a26b3c015001a01ca69dcf391ace07ac0f08d3aae8f1a7ca6450a982e600140e14ef7a1523bdc2c990b2ae8b03943b097438aa204f2ba0c0dd02495cfe2908594a83f0ceca0f559f8aba567ab9ece29233a3b0ab9dc0e5015a5716078813c98c71054261838b2b8a318ab9cd73904d2097480e57399cca094472d57379c6609747675735a68a12dab99d7332e6a390c12c8f4aae6b09bc12b8e5aae673d9c739825d20555cc666983c921015cbe2928523096d5cb601e87bf0ffe0574329838cae571034237514988464522505c6752e3128165068a0b0c9e28129f5c40308ea193c9f58586a8ff123c04a970f28fe02e28d8d1b124995ca60df917b22d15c9e441922f277558de0a796372315586636a8246893f15ac203849f2c315c962e681492e470e343ff87c8ae4306d4039562d8906593a824c51d2c59406e32281d4885b10b47a4902904c6406a216c42d1eca) (ReplayFast.packedGroup 6 0x12f48a7c107229d4c7e3768726a4574dd494f51e38ef65d5a8e7c2691d8545be10b876ea1d70aa48f088ac855323141548897116e0c04443c0ed2c611f868b794ca85530aa416188bd0a4615ec25e856501e25dc43bc951e889f1ec43f0835f09ca585c41888330fd2113a3f5d6f92c591f862ac83010e720c74076924723c61ecc3f5844fa3ca0b5412a92148553113c45b889701da231439c83010ab2473c46686f509b220c4154913521d6228a26cd48f0fc2161a154c34f0551113e45b844f118a15ec39c83010ab2136445180e5308a22e4443883323ca1d443259849263e230226cc55906021ce437a84d91172221c41991e50ea2192c98f922b11814c7e1c183872a52548c4594887a91e4eec3f0c8af08e212049ed88c089b30e0c28f95270ad21b7426c80cf242a09e43f08884889f0b0c45b85bb0b7e231439c85590e8e233418f80f12e3e15a42b588b91166145423a840328be4fec4438831114613b41a68815089d12ae291877f0955113e22780e5263d4b2e15e92ca8ebb1cec33a875cb09b02c4669584b896a31eac24c6f524571ddc91558478a461de4bb853c98aea159407b93c8b08b147c37c954eae2703dc1aa4fbf8e6621da7aad46d1f7e094c12e8f54ad1306ccb895677acee5a22c21c6f90af60394aa758418a92150c288583f82f208d2c1ecd3f1aba07746c24add863a2b72c1dc1fd230960e62b185948fdf1fbc3ec5837a2aa48cac1ac5cb079200eac19c5230ef21c92c18c1f11efd60be0d795768cf718dc33d57278ab25c9c9dc582daaee1c92c15d22f2c9d60a6b0b84e325c14c36240867526192a8655086a4ae5317ccb945827815a4bba985d67926155ade37c82bd2d6d609637c862b057a1cb2c11c56901ee0464aae81d1014a550a3e8c3390e020aec3bd980f0edd1df63be87d0b0431bd49be55e38eee578ab5bc5230efe5ada8e5d5172395606e242981aa38b4714a605445a402205433a8485288947b629191ecb03f147c8ac5471a8e23b1ac0ed1e11301606e1928454b03311dc32787332da219d4bc088788a6b14d4a0a44558cea115404e8122a7cb4f944c15817815a54ea9f2d817255626142b293e52846261c4c797830ef226428d2d1a50eb947168e294a0b02f4cbc4c652cb81ca1be496556538162594aa2dc6dd2c954f2ea2d9408a71317ac9e5467f8a161bcc33f4db1a71236c287ad0f505f1132e2ae84ca9d533aa40cd8e868c3b1bdc30e872cb02b033c08852079d86481c76846fb8df6091a582c0311609604e00d802501d2553ac08c51f0e59603e37a85252d4a1cb2265c5170995603672e8c8ca76b1bd4bab93b50edd38be2a58116867b0d3c19e82c09c4b00fc06c443d8ace10f269ac13f06764962696c97d01ba253226fd18509bd1f9611c87e48d57177435586688fbb0b5c123414d8c721abc97b40078296071c3ea87dd1086001c0a6466b8c721abc33540099c5e002469a47cb8be606543e54009801238940f1978f1a59600e016806caff717c430a97fb109100267178d35001238940f18d312ff3075cbcb4d359c4a078c68f482d905a19e2688c2c304990026c018e2503c638bc00483c91a3e5e2c610461184da3a72004ce2530065fe4c0685d303c6192c0eb8009229a5e2c69b80451842344401d87fd1006460c42781491a42084c69a869d0be21842c06ce2503c638bc68f51b7900646dac05c01704951e560cb8794aff338940f18e2f2ff200c468f81e303563082bfcd7f90be638940f1980f1c5e5fe42f985f130195fe6c058e2503c65fe4c07c1a11a415fe671797f93016371c1088e86aff3062cbfc8e2503c638bc89c8d210342347ac06ce8704263a6abfcc5d30f925fe43e7580b83161e5471281e31c5e30840d58d1eb013213c30b47958be60f2401885d30f29600e32597eaafe3075c8a651b7909e184201dc03b236d5e3e0eb91109c4b38bc74481d71c4a444475b4e258c9638bc74498031c4a06a462c838900123afcbf8978f1a4538967178e8903ae3894bcb8eba9c4b38bc74481d72cca600c62c8e2f1d12075c8a58eb71c4a348c73187fd23064534007918502ca3afc2d597f104c23abc124827b051a3a84c03c0510be6065c0ba57f1afe23892c02c1d700824532c01ce2f1d1252e60eb946ea94f015c039525f832217cc02994a69dff17cc3e5c0530f9538be0ee81e91a451e660d3925e81830b8418b400983ae4614a059409031600a40248041300a600cbcb81a10f323af47178eff2fda3c3c755814b01020dfc2f9805100da1e4c8c180092972030413d816b1d951e660f18eb71d763a841e48e6300a220143cc806cb00b062c0eb8d331a5a3084bcb81a10ba634c469083c90be61e56028806d0f2a1e64bfcc7ff105e0e343298614afd75fac6948d2303c234cab44ce891d3207847475677ad12079cb3b56899d7a07647744ceb8d7e33aab1ec5f30f95438e0eb90e32ff2076cb4450e3a1c6075cb1e946f300731a40f18c58ac7b438c0eb85e91efe58f46374f7f80823dfabfcce8903ae078cbfc5801ab6a44cc08957ff80864e3abf9c5b90bca0c5c376856901ee4552871c1d721c65fcc0f181db2ff33a64b1e8e9eafef142c39257f3a1c6075c744968983d23af4b1e8ec09e930dbc0db8f489d675a2474481e51d655a260ef81db1d1d438e0eb90e32fd6))) (q (ReplayFast.packedGroup 6 0xab248cc74326bd24462b5856907552436040915681f3176c07c815c85bf434c7c3819d19e9000e002800329c631e2065c2df01964542484cf51032e3c7a483c25d04c23e2a480c567244923fe2589521096923ee661818f1ead23de2bd85530a0604da47ad4751c8523ce2dc85a90dd923c6a3389f50922276a477c165229a16a400681d491db3a0412e903891d71754a5048e988f255fa472c443096a0e5c22248df84ba473a45bc3c1077d224678c8f0d0d3e3c5a3dcd0ef0a1e48da3b1c6972f6516d61a98697015a4c0cbd9876327651366240970d2da512f62b396b885534324866869d219d03ae07585b5112d03ae15480eb11590aa68f084d881d70aa445480eb097a2332075c2a911521ee419284d901d616d445b8021003602bc04e83411c1e1dfc46047b9b03622da075c0eb114511562428454897b4a8c26c40eb89b216d415488df11ca245448c83210aea12f4a9a88910f721594a8f80eb258d239629185750dea604a46fc4d92546231497288cc89b3136445e45b589b216d445e48db812a36b22dac14111b616d4466877906a659522dac7570a46610c45b85bb0b6a237c34d8699118a004c00d978311664aac03a8675090a0e0c7808c6b114622bc19183c9288a4a7246fc75706ae1594891894691b7236c8f088df0a46610c15488b70b7616d42d68907120224942428141124e4f24398874112521a64a888675111e21a4a7d89812ae62474333864f1e25237e291977491b71364490813f09b20aa44868335128222dc46d867511bd236e19980fd0272026419a8941044e23d446d88df845e24f246dc4852e322194a7d893e91b30264b8c96dc89b34e6415488b70042006c26c80af11ca236c476867311be047c46c48df8ce622dc24188eb0dea1ddc98c831928c6237c474942b26a658b2475c673116e120c08f88df11d223ac39988f291db120c47688e9122a23c44a4822f124e0c94b1f48ed91da23bc46c88eb11e31bd43bb970891df23c42ac84832c82593c419880f11dd23c648492a5126923beabf822f11de0c8447888ff2bc62462478d2a5045223ea477c9071302555449448ed8ab2236c241873311e258fcb2792f3064a20c44198815101e23dc11492e92afe23bc47693dd130123de241963f064a08bc48e48f18b7616b446f822911a219bc32a80951a15236e241809d11be236447492a50aae23ac39988f104522344abf8655012a20446de88810f02503c46d48f38aae100c7ca97810eb220c4271858291e316ec2d682290cdd239647b857d0966006c01080af116e120c15485bb0b5a199c47988f10dea1d044888e15128623944978557268d250e24189432c7e047c18c95f09287237c32788e89223120c04e88df11ca23a4b7486732e1a4b7a478c5ad0b76199c2be84b30036008405788b70906405c47887852576386404e88e491ef15f4259801b004202bc45b8483055223cc19a88f7013a237c47288eb29ae23a247bc5ad0b76199c2418e15044e23e2479c5ad0b76199c484891511b2244404e864f1c2913669cc84d891e325243c293db1285136646295090b5a16ec26c86670afa12cc45b848311e247e47839525044e23cc3c28f0c91e703f4a2f48f1827e23c426c8559116e247449294d727d624a404a874106a65aaa478c5bb09b215f425988b7090616d41ab962d106620dc40791e510d223c49bb88f70d321e1486788f306265a8a47bc6f5246e555433992df11ed23c649790170dea48dcaaa867329f623c280bc92f0f0a4f6c49a44d9845e22dc2ac84830b0e20cc40784d9123a55fc114898089b322dc15488a90ab2120c98d85871062205480b84d8ac6314941fd5017916e610c93e8525013222cc80b88aea9af155ca6b551d90ca53ea987c30f2dbd1696378930e87630ec42d25399916e120ca849399119a547445c93bb106647944629399119a22e4009802501b21b9cb76969b061e227aa8ec56b0706147c91888c50dba15643998587106647943a5864b2a39251e4d0894712864b9449255118cea1bc43ac5509855222a2987c675261d4a6e307929aa8db159ca84545f83920d243a085bf004a517a26cc8c509b2228c4668831240254d298dc6f50eee4c6a9ccc7410af20e1c25e80f72731517e12482f8a7f70c7c9d0c67523494d3e271875a879b12049dd8835101220cc40785550a320ebc201838b079a4d3a29ac7390ade100c29a533d9f0e36f40ed900ea1d701ac63d4f5581ca571244dd4fd281633c215fc3512e890aa615488ad1eaa1bd42bc82bf2a9e147c45b946d0906544215fcf5527421bd43bd82bf09fa1cb411585b50b5a4cf431742bf8026006c9d08075116e51b42418f5521d60afc457889b00d64fea9d0cf550ef61bd42bc85252a9e4e84a2f5511918a5c9c45c545f804a006cb408773067e03a29d0cf550dea15e4292954f0ef6517c1c283830036004c9d0807307f6182445b946d090619cc460970d0d4d4e8629293a0a8db43ac45e53a1857e4e82a2fc5250706004c1c293bf0c520afca5383faa7f74cf4c2544878a2a121a9edc8b70b7616d434d86750d3212cc8674eb59dc23ad47634f55916e43ac46682c30b7616fc4628747117a120c2ac93ad112e5c9cb8f8569117138e67aa946d04aa097c71c4d3baa2234ea7a0c42d27b63d0480a53db885a099c80a5375870e) (q (ReplayFast.packedGroup 6 0x9d47ab5073848e09142dc801d03a93bb607b82f49da31bd4be64ea99da23aa47524ed19da23b640c68e969da306440ca8e8c98af31540c88c569d8b12643544e2b9c563b14929885b2a413b168398e2b9da238ac76291d104c6099c74596571d9938ae1288255049e094c7768e8f2cae38aa768ced11d86481c12c825b1c52595c76e51d19d863b141328e2694f70bbc8e882f494e329c453d864f14f9000e0019728aa4354847688e8f04d238aaa90d5211d1a09bc714552184c609947115253a4a6548413882671d19548676e82631d3929b624c848f14d941ce80f95c722a2003cabb501f808a56d42d5918a9d6b3ad4ba89521058e3aba733d03d1eb2407c135826920e6216c733501fa07a3d64128901e8edf1bd43b7459b8aca166aa23c5a70b62511ab73c5670a3e48c2b6fc5230b2d5b762ac96baada71d0417c56b986c21fc43fb96b5a40248bcc1456ab9af23d2c0ed8fd0ad475cf4746825f1db956be12882551f150bc617895ae9fef3fdcb518f3303c6350ab51c1e903ba35827fbcda11ed6076c7fb5697b07a078c0f48f2eacdf0424872566d88c604f23d8c0ed063a1ec41af566b8daa1f72b2ac0e5069a4d9a93ac34b24e9532634e94c8ac8f174c01b838cac7f173c0ce8c78ac47076c0ef8ba6ac2302040c781db253957c62f083e721d21442addc0091a663af40ed8e98ab530a5428855898bc606b4317557f8a4a0fda870d0031b5a076c7ba42038bd2080c870554d998a326c1668ca6aa731cf439f921b288d54be7b682512061549614395b508595486ba88ec4aa2741d481582cd1fe154267ab82531e952f06b2b8bc097732ee46465497aca2199a9c0c51f27021bac3925431892a5c9a9d1d1090e953fd627e8ff525114e062f085df24614cfe2e48633267e184a812c6f50a464e147fac5df0e592ee65dc8fa6980f17140c180e0978b487438a959497873fd48124a9f863a0c8454f4bc1a2fe17b4b824bbf808a05a25ded5390cd92eee3f487f0977306747904bb189825e7a5cfc2b32ae12e3e8fa935c96f7193ca97952896e3544c9704b59868e4d9a59ec73b063e0d7c8fb93810fed1fee3fd8c07181d27365c38c19098a30223fdc41d27451e4e35694968b47168c0e14175808206bc039416b836205a2016cb8f173e12fc260802d03fa2ef40b581a9177605d4125824f177105d6a848b3d171e2e7c0168b5903fa152c2a48b7105e905ae5c78b9f005a07f42a58549097e13040b581750496092414582f482eb2e3c5cf802d03fa2ef45dc8b8f173e096412d8b7b2cae2f120b5cb8f173e00b40fe8bbd177605ac1338bc482d72e3c5cf802d03fa152c29c9657023100b65c78b9f0ff64614a848b3d171e2e7c3fd940b16f600b40c581a1035206b45d88bbb178201442f989cd177e0f240368793230605d413d827f02d62ee24e6cb8f22222e7a3fdd509171e2e7c5e287fb139a062c0d081ad17622f042e595a9178217cc59e8051177e00c41e49430939b2e3cb328b9e8ff72e3c5cf854b0a721fec5dd89cd1782178cba58118939b2dec5c78b9f0ff62eec0d4914b177e131427f84f52a1218241fd8b3d097627323fdd509167a2dec0168b8f173e12ec3fd818b034206b45d88bc100a217cc2e59791177e45ac1e094308ff7542459e8b8f173e053c2a48547097613fc280914b177e13144b98193033e2ec45e085e3042217f4109954b0ff62f0c23789f313de19d44f1551f8bda1caaa84cb8f173e51bc5c78b9f2a12152c29c81fd0231542602084bb09820362a68c0432cf551d62e781910be61852a31c3c100f11fee35f86b30ff52f1e2f88616971f2f1c13a8b7b04e22e3c5de545f897613047125195879246525e3cbc7178950be2a5853902312f1ea178bbb0e2a2f1aa17c26304d250bc5de5445897e130416b824aa6d3151c25d853926d150be5bd8b8f82122e3a5b8c0b1042a2dc29b4d369074913de27a84f6a85715ac22153eb8bea52cc9eed66b0cf14f6e68080b51ac547c618591f0a7931b2c25b4c078846301a9dcc5e52d054e8e20f8c08a733301c1e48c0c962b125424c8b14a71f12ecac453879f8e435c0cb8cf8a6bf0a1c16b8e38a4e3145c9384e71892212645894e419c8236a485d841f217d11862bb84ff08c2154a720ce41219a10746de4e418836108c6d94ce18916338242ec48b2c910a1e42e8e41050e38ec1358e709e832ba41c58b00885b3d0480a842c9e835e647a0534bad4212da720c85d050e098c1338e40a63317d4bc652ebac461f52963c3c1271d45ee0b7917b0b114a7631b94c122f6070a942c23b0ab25a5a93ac0fd274549961d193872f9548961e4838ea39f1ae4a17456d864a15b28cac0312e4945362ed972c81f300f407c41f783ee23ba474c55f11d1448e01e97e0890f155c243487d83c621f249fc5db127d07e60fc9194a02f1bd4c1946ab8c721aaa3eec28b0fb930be0338c2e8077175c01d4f95808260ba0fdc1fb2c8d191e0458646943f159c50f4f5181d64a120c3d7bd030d3c7e242934a9e331244aa64f01892256ea635d6132c2125262ad92ea90fb18d443e49478aba4ee24a1c5192cd9250619294d0927f00f41c8493d8eb2499422949358b4e16cc37b8621125f6044376492982420d8427296b4924b03b42ac83012cdd248693a83630a565b9c3fb491d8306) (ReplayFast.packedGroup 6 0x289c5248a2d059e14d2513d7fb063e289a512ca25148928be5178a392f0628c223bca3515aa100c55e847715992af6192989888ef157caee875110f24e4423b8ac09487290c51490750412533c527cff103c6366a514ca29157a2b745864a439486293a566d8bd161d290ec5386530ca2290c5954a4fa99e41d452789570c9e2582527ca350c9e62fa51ad8bb15e60c745674a29946a293c18f8a28957b0c941958abc94872b348e58a42945728ac51b831f14a162fe4ff98bd86560c9455f54cf86aa082410b8215041e09ec7f8909b1c123eb4a678a88a99b014ca6687d4af5717cc0c897aab1770c941958ab6b173610cc59c1431ddd610e9569843044e19b2c21d2ad2132089c54957819496193c51f4a9395262cccc218b24a55b05147774a978b9258f2549d8b3152e193c5494b298ca219545944c5199e210dc3384ab98b5631423aec6450e8d12e639d84b911161d7223bcabd15724ab423b9780b16f35ec7a681db1fa561ce77498731d1d62d66bd8f4d03d24112c59c6510caa2c8ac58d65130e962be84e91d720552476381891cb15b3c5cc55d8ab13f619544ee58ab8ca2194c4ef58a99a3e34dcadd825f05ba3492813cf6104a2409ac53d8a70ca2194c57858a796161954577480d937620344de4fed9ec6365c0ed8fecad2b19546de50f7865a43da8dac5fd23694ab6b4a8ab886f70dec83a480d88ee203237ec6fd047e4ab209dc33b283e02b409d58a5ad12334ac51c64f137559b62bd966c96b303f45ac58a198ba3a940c78e8cb13f108c84c589d932e0e2c4cc589b813254eac2ec06b12f560660358968924b0c7449257fb8abe6062bd6c30b131d497e3bb925eaf1b063cbc6544dae725132bbac0ad2ee953262e494c8a44b0774bd650f38b9a4892717c6a121e5086e29c8e2e810b086c042456f870a15bab23c74130b958fe017963ea04b108cb234ff58a1e3fd2344c779204919f6341867d0d1203ac2e2575f8a725d7ab83c02b2e0d5b0e2bb96c2a35f4ee48d747e5864e1f922fcc5a70bf1318e1e08c62af6b065cbfd467f8dee19fa92fd7392f6913362f684cc99cb173c92f468180ce3392324d1170d021922c4cc9b7063a258ac4bc44b27d50406080840b24c1226e888889ab12b0d4c9375893a32233c2bd0d2e32f4162466728c7ab11f2464c42588d8e021d8ab6bc45d0a2111ce20184728adf16b42df856eaa730e141c396d6a4df54e4937417f81ce05fc15552fd857a477287ad11721ea1712763cef91d22097c763492186422482239c47325f9622e97289a0b1130d5450b9074b10f0d3caf297bd24352ace1908ab2acb7161c4a1848d2cb626a2c42d21b2dd1620e37a8762af4303f41a397a0b103484c36e8724b0ff449c32155018d125402bd0d7a126cd50b625d8a1f0ace4bd688b92f4a6a711d49a9942cacfb49e43a29117249e59f2a70c6f90a3e0af4a70587d897659448bc5353a6a6161ac3dc46901d5137688884dcb09f193cc27587983ba4262c3bc4d70c5d61d68aa8668a7ab0ae41ae51cb864a472a54ec323063e2a722b7c56f070e4f54075587383d234a2c38c54b027961be36e95e8b0db13f42878724b0d7180488d5869893a4b529f4c0fd068e4fa2c33c20b1fe146d639491b50e59619689a920116e11e662ee8798a84b50944f45569aad21fd2a56c6652959618e2b19861893a4acac2fd0f10491541e38083512a0d5d0e3b987710a1e5d0ac2ec34b01fa0be2c2dc2b313456166159899eb0af615c4cf51e7a3ce585ac2bc2b712e9486e34b80eb2435615691d9360ad93033cb64533b85662eea8d5c321235545168a285512675614e292872482fb05f491d58518fe60d6ac27c48d0d49612e1588364a48b206497e44518d4a2194433881523ca491422852d98dba4b62c22d22f2e1d4c56974931526d9610e329898eb07b1bd4c19d49129fd55e6abc84b2b05f15342a782f2b0571c9c37986ecb05302741d7847f02695a9e1be836b20e924f633a893c97770c6c17e823917760d7293fd51710625a9c27284e324fd2eee5dd82d4ac6b58d49f046618a7a153421f437b86f63b8232ec65d0cc1547e2f1951eadaf11bc07555e1b056220a372c6e5108d54fe37a8774a58b11bc2869306a3fb0cac076873b060a54fa6dac09d25a24b12446c88d1b6a3d7c0f58d489b6b079c0f48d92911b36d47be81e521191f9e0c88c8a85131ccc37880dd065a47f4445888d23ca1f9c3a587512dae0a22406c6750e66157c32784032f02203443c95e08ebb0cac3ae581385ca0b8cc08c6470aa55fde2b19278a72b4e5449f57d78af6092412296cb0db25f5abf0c155029e3962be6c1911f315f2e68c8e6f03c6392abd9ccd31ece0674849579f9b3642640f18ff0af33078c65e5775868e5dd2bc8c96b0566259abbac68d28955a5eb4b8fdb307a076c7a957518a7e0bdaad7d5af203a3d2c135903a9c673c6c13a8e32ab5f56bc7ab825f20d15d1606480e8ae7b14ec29f808cae730e141c3846701d55cb627c97f6a4e3156c93855c3ab8626a22b7c68d01d61a0225cc56f09715ca62e086fd004e090436d555f8b661c0caaf5725af7a2412b8cc0091db55c369b283feae0b002475e53cba79648c2b7dc6f925120ab2a84d7392a12390ab7cc6f90559481e12a8ba0a3a35bec732ce6504d609b47214e659cca))))) (q (q (q (ReplayFast.packedGroup 6 0x45240c58078959f11c456686cd016608647044acd837201e255ec82d1b36000c2be84b721162aa458a482d9b362af4416909919a61b14558482d8d36334c001857d016e422c36486b9213620b422484ae905b18cc84985f119a62b34840916d1ece5ecc0f488eb105a1ef2566c5f10b920f248db8e629593075c3364a35810201fc51a4ac1816e334a55eccd31b36000c2be84b7156302dc8454aa9883e107484c97ff210128d6c338e08944f107c211908b144b0f94840487d84223eb2430c211213658447d645898322424a121c21f1c11050e14092c88007000c0a182430b122184362971690c308a42b2926700f2334c34d80f7058642645128a271f5a084410982071c12426c7f880830c66071c3ec879110c2452c43e48618d363d9cbd985d503ba1b2443086592116106c8404a27831e3d9cb328118944b2594527869b040e082c1068fad1c12426c2fa863329664fac3e7844b105e422c36490930b92184a2c4c589316608d22c4c1c91fe2075c2b280f705862fdc5fc82270b1207fc8aa8d9b02323d9c04081bf0faa451c5128cd300f24a4c29080590b2a3eb41f883e5212642040c8815c944b0b0c0e48ff103ae366c04081bf0faa451c0ff8f672c7e5edc84945899fe2075c84c85890faa1f5c8a388010f3e28941e082051b3640948bf9080944b075c03c8cd3144a3d9c47597b3031e06647d6904b0e320b041469250944b075c8b68d9b210202040158423012d090e116824290fb420443e8d9a8487000c0a1822b048608944c0866d314e4262121c18b0aca0b0c5128243144e5f8c5fc8bf701ee28d45139075044a19b484c818b0c5a424c554909b041a446c17785b327992aa634e85f113420c8c99f4a358e8244aa121d659044a19b484c88f901ee090c0bc8a352e365bec49a8ff523f528d613d81a9156228c67b3868b83d2366a121c2250cda42640c585650a465c5c12181a3036e06a40da8fad21263d9c66985c902920144b1e87c90d3a1efc84d963f041a5d8a121d65920ea0894336909911f203dc82582431c12116410882192d863eb484d87430e8a0a049ad89a10d3a424a121d04b2cb203dc04c82432d861d0c3a2935b0e5a142c237820d279a0bba121c4492cb2062c2a6840d08ae60bc17a909b040e18cc7d693eb0d3a424c0d6935b1ece090c3454a25842a085c10782091c12426c7d68ff10c6e52cc041963a90c3178491181188007218451a814301ee28941a180e524fa59642b7822d146208a4b2c827b05862fdc5fc821104163eb47f886f90c52149439290932bf246148fd8f670b8e17940c8987900052896430822f138208bc1168aa890c328d40a18a251e8a2182558c1b5035206dc0d18cd31ece424c7d685cf153f17ccbc64a25828628d4512886101ee0d1c05681c921e229ea51aca3530852a760209598946b08bc956468b84d60944c57467786a61a2cba14143828628d40a18677153a2ac41a69075045e2a7c4d8831f13f12a7e1148a9e956319dc114822d045e2a7c554d85725412a7e5768981012a366a54ec143309219da518c07912ea28c46694a9b83ae08d2525d73121252916840989f1b3519de0a18677146b05047774a2d83965cf233bc8610286620c33b973b145a2702517ca9d145e2b6a516c9b1133e0c6cc2c8a2c945f0c6c5584a2d9362267c4fc91f5253d2186259908b10c22c8c23c8b2c90c312cc8458491145919de09f8eee8287050c51a92ad0aca499c33b8861145e2914b8b96b7094a01e46698a4b30ba01acc0c8971262a25ba525c9d5239626a2522c56524ce5adc03c8cd3148726e4035896a945f159493396b700f2334c496c95500d6252a430c6772bee4ab233bc677311228bc4964677a55a1594933869b0eae1a2c84d975710c219dc430868b2eae0c643be89b913762654b0589bc90c31a2cbab83190a461df44a9895101d61a2c4ab889512c2157cbb797db26c6217e36e82b12be919de18c82150412083c1b08e091fe23eb43f88053010618dc2fa91350cee218442f878f107e05dc9a681c6946b08bc0a14a3180d6273a517c355297e41d2496ca3906aa28645109074922b084c7d64417a24e154a167c6e72139050e7778417122a0b3c0a18a4d149628fcbc0892c882f245416784171ddd28963368a932131105e0a1841716662c94248908b0dea4edc259441793ea105c564864f125b124484c908b0dea5cbcc19441797ea24b42af864f282a426443c93910dea53fca4885e72e5e420420b908a925b24b45124a2d89662c74242908a925b24b449587d115520c9cb534a25896e2c4c24b908a9447255c4ad838b12a9245616792ad144a24544af8957255a288c4b04915922a27ec515831d136528ae4d9907523de28b248aca2b144628bc18c831d153e244c48a87012b2a5db4248869705622b4c1b293490fe128be83a89b501da04841a79638945b0d3c4d04a2b94560c6418e83211536565434b821927ce2b1a515d075135603b48d5834f1331289695689bb144a270a513cb110962422a512c9c51447193c84c86f50a4660ca167d8b9059e610a29ac55f2da10b3e52190990cda075ca6782cf145241d2167d0992b923fc433681d70aca2fd411294cf20ea0b3c03c8cd308ef11dc4a98535063e626229ad819144511de55e89c70656269a167d5fb08ee28ac5178a250abe) (q (ReplayFast.packedGroup 6 0x289c66980031b362ac4001841510a61f8440281ff144e334cbcb90930426215c7d6480590a61f8400184151ece28940c5891519a6084c7d68191212646b41e083eb210228d401e85db071a3fc440287a11b36293e0ed8ad2922b3d9c0c78914944b3d9c3f08853000610545128cd3146a3fc46cd803503b62b4c3ce914718f205742e79081212606e41f591ac944b289484580b71b3528967b387e10006105421b90811b36176c51a8ff103b62b4ca0994a08fc3000c20a90990fc2424c2e48d9b149e2b6c0c58acf19a6289484584410d4617bc8a598312b7e075c5608ff0944b214c5678cd315b6062c00190991b36105410c820d1c123fc403f81e329961f5c3cf9153006e289403c4adb90a642643f090931b36084c7d685f304263eb410c8e09041a3fc456ac63503c64662567cd9b15b608644294857a32a42023f0d09910a6000c35985f71b36293cac4885710a608347f881e30102000c20a802b0fc1293e0018d9b213210547b381e9146a5ea47f84a35841a214a42bccd303660fac2204853800610544298857144e334c51a9093149e3eb46cd919521022ac621b8ab0949f214c42b8a2719a62b3c6cd4a3590a6215c0ff979690af3d9c42b8a351c12082ca3d4a359ece293c8498ad51f5a06440a388532136000c20a805329661f243ff8d9b146a00d4c2680b3211610dc840837f127e1e2c26180bf01a238947394ad59ece215c103947a949f215c7b38a4f28f528c62ed803d031e01441e297232961215e7b38a3110ae3fc255ecad32826527a42bd09b0c6e000c20a885694633d9c51890930b9e426c1058e09040e3eb40c894b30f921efca4f8d9a94633d9c84d8003082a293c51848579b3628d442b4a4f90a61afc7b38a4f0c7e48ca527c8532136000c20a81d703ea28c66cd8ff1146a216631b8857af4a2b4a429c85310b2075ca37885690b3214c84c8859149d21861e597b490b3334c56e8d9a90af28c484c4853a1364264001841510c2424ca64885310ae458c4008abd10b2334c0d5804115aa3fc454495991c112b560d5983103e217b42f7909d2102464cb328e7290b3426c0018415299221643cf885323062b540a48fac95ab000c20a82071fe2366c040802b012d2af684d8003082a5324429916323063d9c55e8ff1151238241088fad03221f1a569c03523712af600184152992215c8a38f67040e3eb40c897851b35218684c8861314a366c001841500562af40d681f122c9218684c8003082a3d9c6cd803510c22af6bd38ff08fc31f8404b4861a13221846698d9b0372082c70480b3211621f61f8807890c33d9c2ea909b1b362b4c0c791c4905b00040b946b183ae1aaa0d9c3f10d6206ca356c6ad26810a6e14d85108dc71b241f884b68cd7123c58a4243a29a1f22001c24321021b8c2f3886110fa090c84088611922424c41683e521161b8c2f383c11b363d9c00181d703b619ac7f8909b04161a84704820719ca3eb2001c243210221846489093105a0f9484580430006173c6cd8035146a2af43ce914718f2066c0c8904b1f5a0164b904abd891e025a430c2432102218437181ff222121863718f671b36334c55e80b710c2422a55ecf67161a334a371c243210220b41e086e307ca324455e81ab22fd2b0604086351ce61964019915c957b424c84c908b0d46366c7b38ac11f5a02cc55e4ac1832251d4a2097848dc7426412190811b3620b43718cd30782000c2be8ac121160f8c84985c915aa38248e7909b0d3a5ed47d681a122fd2b560588d9a95832b046cd46e39ece07a466983c1000615f4560908b07c6424cbd980b11c12473c84d869d2885090e3718ad504864264513c5e910fb07fc7bf42438dc62b5441683c11b36289c121908b07e2424ca5c9025100621642e980030afa2caca64807f2136473c70442438486078c7f8820b108702cc7044243a04a200c42c85d316565d1c040807f2136090c7f846e39b3620b456a8b1321323d9c37181db1fe2082c70480b321161b14ae446e39b3620b456a8b13213228d47b385db0782000c2be8b2b083a422c36283df07e212cc84995c91fe22fd484d85f10dc6210c0c8887c908718dc8ea815c8dc7426c31b85db028e366c01b837f1c1211bc544853b0a9e1f5408c88011086033c1c786e310e52fd68e782131c123eb40c88b338b421ef40ae4b2b806e455c1c64b139ece00dc1e08a27204a07a440287a1146a025a56ac82d15aa2c4c59586c52b2d2cae0ff8b2a96272b546698d9b006e20b41e090990ba6108c8128803100a213c3d08b1303ae078c7f882071f5a5e5c84981970be602c430a8e090d3a087c84d4b2b87125e5c1fc4b138162025c704808130cd2b566698d9b105a0f047b38ad5213202dc8458861161b076c7f88add84162b6e0588e0890c328d4001857d10c2424cb1f87bd22c602c470491cf0416426ca5a8ff090c31b14001857d0bba54147f880b10966382422f886095ab3d9c669842303d203e40c78ad39f5a2b3e0588abd842238220d9c5f703652aa6373898e836706cc953482d905a2b3cbff9081105a366c55e8acf0d8a422c55486bf212628d401b83c30b9a02cc1c68e09100a082c56a87a11fe23d9c0ed8096959f2af434d882d1b364264567908b0d72426c3198ad51ece2b4c840804325ae01e40da939295ab06ac03c4ad39b36) (ReplayFast.packedGroup 6 0x15d417d940f1106221440987f92aca5bc4158894b23ba5c6c17085032fee154c4ab840109225922a07d6e52c5e503c4ad86dd12ae4934084961c824b1ccc1b091a50fe21fcc33a91352402479409289590e662dc429596bb130d04961b087f323ca1ccc8d28673024a25342ba96e52c5e503c36e8919112a256c44b8957285a0ee4c34412586c21fc490092e109e21fcc8f291350e664694339812516e2026429597792d765b443278984af030c4c780877f05f65e64bc0895f301b1d7c1b086730fe21fcc89a920123ca4b845b884f10a560494b6880992ef262ac4c65799ace65e06192895eace7257c8d887f12c6626328d8d13524024b842788125013a279a541c4ed2ce523569fd82fb0efe3c04c45852325ca5dbc46a961d2f32286e97283612f02266246ad2e5062603dc2b2857505f6164c0848a83064a23544698a112e6219b446d8a1a95074b94399857506c246943f887f30ce648048f2973925c213c4541852b0abe048450d88d32e612a0eb5d91b10e9e1b9c541576fa5ca5dbcbccc325129d5dbe9728733234a19d44cd57018a565aea9fdcf012f325dbc29182fb27f6496c0a0961d05f6603418f9701063e5d6c4cc580dafb60c640569710a7f7496c9fd57fb8b6216cc3a353fbaff60c7cb80873327f6266abfdd70313255e66bcc976eafbf2564bfd8956af6b26b4bfd89aaaf333c043bf852305f65ed4bcc961d2fbe5f7418f97ffaeb6255abefc951064a0becbedd78513555e6617d9798af935f7418f87332f2d5ed6780877f0aca0bec08497992f4a0c7cbee97b386c21fcc8f29415128e255c4ad986130de4932bd2c9510e660c941b087f10fe644d490091e516e214ac3a791b10dce26babccc7332e260c7cbee9797a7422562bc2c3612f03193c3f991e50a695dbe780877f2ede5d0e9729742aedf3c043bf89b32fba257abb1c48525a15d661a496d2943b0c8c1928a1c941712145054b21adbe11c44c792ab2846626c3fa87ab0fe2282cadc8b20ae8f075c18b5743a4b62682b98c407256610fc55c95cf177a179c97a8639284b13fc96a4f018efe0bec4fd877913fe224c07b831303de05048fc89a30de20acc191835d0fe254ec90080ad284907be4c782fb2e5e277cc558961064a27ec4c78357012a0d843f887f30fea08d493487db10d2268c0f78f01057a055c304937aae5f25844fd85650aea0becc0d875f13d219cc24e840730d2618c27f91551779224e4ff89b505f65cbc0a0973111261fe418f835d05720accb9ec9792596268ab98d29f265a268ab97d1cb12c156a614b95a891b7124432988daae47349c75892251d19221e4da8961110e27a2b89c9511366606c4d656eba3ca503ab61c55f13b15a9e614979919315a162b281412e1613f42cb52dd8aca050496e8596ac7731a462a81e91841588e0048c68a9ff07a46c053db9bb202c46a35079a7b607740ed8db89a1b41e468680b71c2d402e8058d6903d23cea9edcf8303c6353283cc0b5016236ba430c5c910c133269ed80b1016e37a214dd07919910a6614c829a9baf379c0ed8dd6a1e753fc6154031806243cab05c479091e2bdaafac2692081448e77191231d1d576637a9852ab9303241224cc9a10633241e49076ab7f01e4acc852500860fd2a7fcc9b03b631daa67cfe903b63d7aa5fc041231552562b595d8a90b147c3748724a8f703c4b895475870a0e1cc3d53d7802a4f5a9b4c3eb008618bc9b494950bf14b0e2b592c2a76f01049db53dda7ba0442a23c05b08dd510e008802301b15106016962316bd504e2f297589fc73d7c6c981db1fd136367ac8fe303b636329f3ceb31a5128d601f8a34a7bb04640788144a79b1fbc33c5187a30e40926e5cdcb18bd4edea51982ca7271fbc717533f83ba4cfa9c8c50f2d094dbe7f394851b214d3620a84b6a6830f0425b533f8b421ef44754dcb9a5202c46e5512f80ae44ba993c051152d4c960598df6a62b01ac57452d798be34a405b8ee4a31f14f48c7516f8dea45bc9b052c98a7a4c9a956c53f26dd4a9e25a96c1096d4a862928078a447326c66681e3185547d67e9904503ba3d328dcc26b211139c624b8e709cbb3974c068f989cbb46e40c78e5d1e9946e663b818d196546b62f78049231608c48b9511fa23e46b4821818d1ebd41e68dc90790796331a8e2c081165546e61e183c51995455e8ab908c9c77394c7a182531c75394e12882691ca546b68d6911e9cc7398c84251b7a36e3d7c63b819f1e9946de8db81990336332a8dbd043033a32ca8d6c19503223d328a4d66506ee0442309c5f30b9e184ca20949e977345245dc51999c0a34140f48dd6a31307a46c6515dabbe083ca238188a2af3d7c0ee8fe8a29345240c8819718ed45366eb81dd1bcd45267af8ccb031e3e9a895c4bb2dd5447e7d38f2103363e627bfd0851eba07a46c84e639fce07747ae4bf583ba3e3a38bc7170a212c56374919e962716cc2ff97c8961b15ecbef4adda5c6447a56dd2e302792b4e1308d70849b0bb436c824c959f0af49924ac1a1f60aaa558c6f905812456057891523111db628085490ed91f9606e87e4946b4ad40394a2781e60362497c72726c21bd439e892e944b18ccc4b491580ba02ba42bc12f02891f1e8b187c690a70f0425848058be217d47d343a787820e9a3f0c5f527ba5302001c7e1100a))) (q (ReplayFast.packedGroup 6 0x11441898b93057a075c0f981fd08ee09e44a08c611842315462c8c670526085c912869d190125064b5806b127a4aac4dc42799dea31a4699821504f111de4a08bbb18a2193c66d8477255624f266dcc2118aa5ea462c4c519d322f86634819d1e1d2eee50194c514a92e4e1aa86e5177608945c94bbb83fa3bcc630819d1d212e4e5018a6114a629548fe8a6288a303bc8f082db0efe1c542b284510b2604145c9866d0dc2271c9fd883b14412e4e16d91e10efe1c5407784510b26260446d8317138e08d415e883b14425cc44dd48cb99b6368405b90a688a31594b6f88cb0c9619b4628849d08a2271a465c9811fee08d40d488cb2c7609e46994a37938a254c4ca89bb0abe0a22465c20b2b7520ee4a9832d13290b6e465883b05b524f6c5189c49077050410a8c5d1a4e02c46e442db85b6164c8f0877f10760c4c07b8be085b703bc8f0883b062626043bf85652dbe232c16d80f70aea24f43368431172524f610497189077478407789c723c203bc465893d0b260c5c08482fb177620ec5788abf146e12443f6823703fa395241dc8cb23c224f407785931776628c41d8f00977747842b280ef10760c64c308a2192a611544de493da3c203bc4e291e101de232c2b296df2bba20ec8f080ef08e2555c32789bb06324aac24e892792a626e44de8927013a13c449e4927934e254c0768953137226f433a93d2919747842b280ef0efe15d451080f12d0a5c2c2c685030a1e35f41898bbb2d0a11c40a097112e16232c4938313130205042b280a1041637e2465c313119626026fcc0f102265a5c0a7804525c535f651091e101de271cbb481411da60ca64d383291329288651081050b2647843bf8d7d06262f8611a831323c21594077877f0aea44fc336973117c212144de4be197c232e46c0983730ea02c42f48df9042206ea89fc0ef23c20c4c4c08ff71e0135f68f080ef138e0cacab58cb5016e35f2372c6e529a62a924a0c941161d3c0682b8cbd016e3612510ca210a463c042ba877f0aca03dc1898a1901de47844c08edb1fef19444e24f019da647842b28a212dbe03bc4e3831323c203bc3bf8f010c9619b4b988451938a254c23882fb137e26f42ae8675013a1142780c313046a26047808b9f23ba0b74b8c4f01ac9a26025ddd83725f261d25cfca37065a2a8a510d1e101de271c8f080ef06563b4a50cc4bb31612506c5e8a368dcb2504372432b934e0cac4a948d5843e50fa465c6512aad231ea1a970c8dcb288450c41218ca258cc372812090f757f497046e58a5621ea370c575080e61845de8639284a4552265d25b13350b46bda97dd2fbd0a164f089572fba26aa13cc0b11b9d03be2b2913f02823c043bc96df08e2148c07888d505f6132c0eb8313173e58742538113019e496c46388cb134a27544f589b705660ebc39c823906362eec1ae852b0a6203bc3f887f30fc61fa440a87df23ca0a14168844d04f21d442fa94b50c6a1b843724b9f89960c4c3bc913f2d76235478082fb1fee27844f989b70c9e496c4d286e706362e7a7fbc4cb0626159489f81411e021de4b6f84712d76235417d925b1fee1b744d289e1136e0acc327831b2ae13fdea938389134a27844db82b30c9e503c18d98509e4f089416044cb8efe159489f81411e021de4b6f96bb11aa566c2538f2713e626444ea86e701e258bc441882523d6132a793d13f0282148c3bf8f0111aa5aec3bc959b2c3a03ac1ab831705f63c9c4c88651028247e44d282b32ae20c6446492589e4f12ec07885650aea287cc3a889b0282148cb0e80eb06ae0c5c8fc96df0dba549c926842f2f624e3c17282db287e26443288d751fee097c92c82111e4e0a0c482559b8cda05044f089910c9e5f12a07c80f23ca58329cdc2e530214a0eab292832c5d4deebca8864a27f5aec46a85651e021dfc17d87792b36164c08281092f32258c89f89b7313203b41b0961f2a661fd44f5809910d26184bbc91030c9619cc4ea84970d4944fe3bc88cd1192148c2b28f010efe15d417d83132e6226444f593512aca5bc4b1982b1056625ec18c89a52e36477437c8503047e0b842a9840b081244fc9ad89010e5654dc9bd5351813a12143f887f3281e44d49a891e509de5c049cd579985f62784bcc975b86265d6abccc9e10cda236c4c8559b8a461de4b5d88d50aca3c042ba82fb2dbe5e64955961d01d6258c4ea89eb2b365fb64db989901da587aacdc3af119211c417d80f706262644328940f2aca5bc4b1982b1056625ec18c89a52e364774281823f05c2154c2048431085e4d6cbf68c68a81f02743f887f3102a4d448f2940f2b355e663bc8f012d76235417d979913c25d6e4db98992eb553ce36e94f2af331de4b5d88d51e021dfc189978193220c4c33686512f8a2782b98c0f70aca15d424e8407256610fc5de83830b7a5cc2b5dc8d50efe50863bc89fca7f70af411a48d5a7f60c4c780877f05f62a0c46a540f8a4e5aea541c14125ca2a0c8fc897c9507050454192e523f2503c4cd96492a76219404c8a0aa81f47e4291961d14360c64a104a83a3f2622a46ad3fb1e022354bc08125862603dc17d8125064a503c4a6873312b219d4242964910ca219c40a920123ca1d6454196baac9319d424294faa81f0bec07b8313024a0c9418c8733281e253229ac64f0a69503e07b85230aca) (q (ReplayFast.packedGroup 6 0x1e949e189770f0626cc076831d30520d7c39e873f056244523d6d5f71335149e3d680ef05f65dccb8b8523095611c424e89fb13fa257c4f38733064a027497992d113421fc443c86f906be58cc158898d0e520c4c36e89b3242a4db429392450f6d1fb64fd89fd184226323d6c0ef21fa12ac4e847a7869e49ba3c1c0ef23991b9617d81252edd1a9e0778575221e51a428d810502124e3c217950a89db0c649374401942e1b921aec6f90e5a0a948ee91b485b70d843f887f5102a21a422686a70a4e1824c4040ef8ef21e9c1ae85650f0603bc17d89bb138e1dfc29182db138a14d443c888311024804409886909da20342af913b0f5a1e0c3d3835d137615940778981154610ac2008f1889db0bec1ae8783138e1e9c4dd89c505b614d443c92010efe13b43d6c3131442496c3f644ed8f060d743d389bb137e0bec29a8883104a1b9c93889b9092215944c08aa3284613b23d3c779188a2c842b2852301de44ec3d6811d06ba1e0c16d87a700ea4c74493805b224131163d6835d0f060bec4e289c7137e157437391a110f21e9ca8b89a68f4f1e0c1ae82db0f5a04743bf83130f4e1d623d6c35d0f0603bc3d6895295470d743c189810cda2a8a200d423080219cc03a931d288d2ca62ae96c29643465c08492aa9547164c46d47ad8aca05049558aa286bb1de41ae44518a3644ec22847a786265cc2228caf500e90d763bf835d0aca0bec59084510f4e27f43d696df136e258cc4c80ed06c2587c3f989eb23ca1274a0a89e08f5b0bec1ae84510f4e1dfc59089fd0aca03bc2c99799136e258cc4c80ed2c3e54cc4f58099080e4e2c88187ac8f4f0d743bf831316522c844fe87a72f012ca6228877f16420d742c98b292f321e9e594831308a21dfc590852306ba03bc03382fb2e6226444b189eb0ca2121404e882126a2132c3d387af2aca0c848f2886f05622694b1786a90df24b62594c77f06ba27f2228cb2908a205042b280ef15464aac590835d136e2784a94925b110a26943fc927696531dfc1ae942088a315941ae877f164205040778aa325560f0418993e50cda2ca40a083c106264f942b29423255603c4077857528de1142590c35d13fd2a0e0e59542899755a41b0435d8efe148c265835d15062c84bee831f0e66159417d895f2ffe5e5cb0e81092f652c8617d97131366254419297db2c3a0424bd244cb95061ccc077856502822a8c997942325560d7417d97432f6a0c7c97293a109952a0e3ab889306bb0c4c1ae877f15063114541877f06260bec6108a830efe0d745904c45a5ca25f4092898c96434b945904c21864a1cccb1987f124021d6c2788121301a46c25c9d6eb0fe52c864a7812512bd2a0e189898f0efe0d7407b80ef00ce0bec4fd89612e5e0c9405e89de86bb0c4c2b280ef05f60504551932f15060504077856515464cbcbbb831305f627ecc2d8b9316420d725c9c32313452bd602b805b22492a8e0788aa300364c12551c0f1260a4f5c005801900aa2b7243fc73105f11eb6991843e817b124404a83610f5a02f2410c48523911b861ed91a8897300fc9fc445781da12e213cc55f09922524410852f10fe1d42077c0ef23c21dfc4e1877908ae05048f080ef05f609e4370894186261fb64d389c715462712370c27923c21dfc22b859301de19b44c088db137509e6370831323c2115c0a0827901de0bec2b289a7138e27144a987ed2a2e250412a88792bd26182370d1e10efe115c08281410b26159407786e10eb1115e3bc91e101de1dfc4e180ef23c22bd422b8b9305f60c4c4d389c7138a26eca0a887924024cb45104b9381de47844c08af50efe2e4c57780951302629c3368d32972703bc8f08457188a271c4e298171725115e8f080ef0efe270c3bc845715ea478407789c501de47844e380ef23c20c4c17d89a7154730844a94a37856a2a8a22bc0ef23c21dfc4e1877908ad11668718d3288af47843bf80ef04f2159457a96df0eb20ac418b80f71302629c2ba89c7146e08d4c1f83412e360a9428182dd05c2154c22b845904452bd68f080ef0efe1de457a89c30626148cb0e85652dbe11c495582fb18a2496c4e289c72bba269c4dc89bd132a0ebc33a86f12efe14c49994c518626249a57ad1e101de1dfc4e191e101de1de4291961d15ea271c4e28b9393020c5c8fc8733137a2654b24928f2a212bd607791e10ef2148cb0e875998a22602276c7330ca22e4ca7d886510ce205490091e50eb25b4427685270aba113457a4c51938e27144a989bd2c9219d49bd4927938e0cac4e389a70e76249a622d1e1062d3086a8b89bb10f214d2510c9a7253e265213cc77901de478413c82db8efe270a13cd1e104f205042b296df08e20b6c0778a2106265ddc4c082c1035254ec1058219015a0264610864b138e2e4c3528865141626f2610d53b015a30845c989c6984341e48054b938cea26f2510d1e105b609e418b925b1e4d25061958a2091975d4c76682751d1511de77b8ef288a356ec5ca939a84f3114418982db23c21c7c38a80ef04f2164c0848201249a271c1958f27057a25ac0fe88cb08ee0a4c10b8c810d3e624223bc4771726250463d4b93816e27144df86e72155232e4658293042a2e4c63d8c33016631125c9c681016e02d468549418d46336223bcd9f0d46367213cc451040203bc8f082db0e3e) (ReplayFast.packedGroup 6 0xf8c396857507ae44ac06d86dd270203ac274855f09de193c273891f02f913be17d80ef024602f4291971708e21594b7f84272bf60b6c4e286f506b604d4084950b07ae0f8c396924d270203ac491817c89d302f437a82fb01de048cb8b84710aca5bfc21395fb05b6148c4e2835b026a0424a8583d707c61cb4926938101d6246c0be41358dea2ca44dd89c3137a26fc49e809d26921b9c43c84e70ea613bc29987310269139e04e9349080621e498b87310ea50d6e07785232ee2254c16dc56501de57ec05e96ff02125c5c291835b05b6542c1f183d7017a1bd407785230e5a0ac42b296ff0212493436e9381084e048c17d86a709ce03ac458817c89cf13a437a85230e5a03ac951817d121e139c49c46a7817a1bd407785230e5a0ac42b296ff0212493436e938101d6109cbb882fb0d4e13a4471817c8d4f159405e96ff0212493437a80ef0a461cb4091938101d65dc446e817c89db37146fa825d1bb90b6e276835b0aca03bcafd80eb0246148c05e8427307a5c5c23882fb25460c5c2ad96290c9e0b6c273831d22de089445a90b1067a603a2adc9d911621a9c4d544ed86b6159407795fb01d6148c05e977105f64a8c4ad8951112a1a9a274d5672ab505f637a921d24de4d84c2a833d02fa181a1adc56501de57ec05e971708e21bd417d84e913d24d243f891cd136a0c741ad91bf0572268cbf1897889d303bc291977112c1109e2b280bd2dfe0424077971708e2148cbb886f502461df493380eb084e13a43be89c51376254c59486f5137226f44df93490dce0e2c28b964a884f02f43be80eb01de159493396ff0212148c37a8123084e13a69c0924d24961ba40088623241e1bfc396922904620cf2213c0ef0aca499c05e877d2e2e11c42919771024613a421384ed0ab61b944f192e909ce027440d89af0f76459cb30899c8dcb156c373838b24e220744118811017a1df4077971708e21bd49a48429130e0c4c4d691ef0f59156e077856524ce02f43be971708e21bd44e584e7013a4d244d487a5062656e44c144ed824603bc29197712e2e11c405e877d0aca499c21380eb0dea0bec4eb88b126925e4c3f8872d05625ebc1ad442792aa255c511895912b6145c3739271084e207441188151016594c23944e98efa03ac23886f513e2274c4b088c313be27a42ad838b0a2e5e4c9a4945b202d0cae0a0914485ab1e0c05e42d195420d92142c64f131902f68f080bc83df49f4c2f41259816306c2118b6c817b0a1416a80ef0a465dc409182fb03de02f44ff89fd2eb627fc33684cb132102f616a81ef024a02f20f7c0ef0a465dc409182fb138625043f4412581de148c2b2859902125c5c238977102460bec0f795fb05a20c94092832b2fba5f6a195c55f13a226cc1ae951713de21e4b66924c824b0c9407785232ee2048c17d83130fda049450d42d192be14d43279703110222144a788690ff21be4354922106c907be07785232ee2048c17d81ef064a1b94b8982d12c4d07bebef895e817b03bc29185650b320414bb882fb13f625844e28893064a0c4c4c781ef00ce02f216ac0ef2e2e1294291977105aa271c4ff89eb12c613b427384e885ab03bcb8b84a50aca499c29184712ee2201c3db89b912a626f497482d5102e0cac407831311d226023dbc0ef2e2e12942b2926705f613b4406832510260c4c3db832509ce0b544d4481393060b544c3480d81de5c5c29184ed2ee208a44a6480792c227144e989e9064a027496883af0f4a55f49e196392d6e25e21aec55f06b91fa64c0866d314e579a372c31301de148cbb886e52ce51e9e12e8cb08eb308a418b452799c630d42118cf489db1b14265c0952d29114e0c88c96850b03bc091845313b2443c23885610a460bec2769771137627844ab92e5064a26641429267094a5adc4e489d712de027403584ca850b048c07789bb13c24b944cc85232ee20a1409289dc89db048c4ef44538986148c09180ef05f6277c5949771137627844ab86e7064a0f3e9089204850b5dc414289ba86bb0e2c28b86e72552131a16ac3af25d255f440c84f1111e4b820bccb930d09048e8f08179138a05e40779717093a26f423890fd137212ac29197710ac6048c4a986f52692201c1d788ab115a47344d380ed305247bc4ca87a72eda4e04a4882bd137e4b244b58517071201ac1e7412392a626f404e89c3138e19d4229881b0f76048c19583130eb105e629381790dea03bc2b185232e2e1274075977108e20bec1ae888705aa0b6c076831d2356587c4cd88b50f4e4e0435389e285b71bd407589ad114e4d243f8836506c20ac418c875485ab1bd407785630a4616640849717093a03acbb8847121fa0bec4aa889512b225441d787390d4e256c50f924d0dba13b41b082db24261fc4339852b0fd25d5c16a834f0472253a276c89509d91a9e2ae86e7128e484c44283190ff2612c3aa435d8a4e1e0c0bcc0ef0a465dc4b8b849d05f605e4449835d0d4e27ac3dbd1cb13591a9ec0d97ec86bb258cbe4895082f303bc29197712e2e127434d90fd05f60c4c3db86e513d6258c4c8935106ca58ccb7882b105660c644bd89a506ba05e4b8d823f05c25bec7fa86a70dd91ede07785630b320414bb8972f13fd149e29380ef21fa0becb8b852309561bd4238849d2ee2230445f89d113ce257c04e93490fe2)))) (q (q (ReplayFast.packedGroup 6 0x1694279941f130d0f4e18884a5044215542c088310a5a205441e87af0456259407b8835101244d424985150ae2284478f88e326e619cc1c583d28ae31294110852d066203dcb88941f01324c34540452d931e08ac4b282210a2a155425285810a5a0c4407b883d0f5e20d440493ed11c6193c339867507a7183c110849300d64f0c1e98099075a498c58c846f152114b619b852d129913ce11085550b0220dc43488351012124c34d83c10a2a15f430793731d8a0e241c5864b09e62852296c2210aaa4eba279c56b2d4112961e0898d0f0208cc4b28079252231ba195caa910e508864c58221303908d62b280bd28ad08864c5832b154208d44c797dd12fe12944c6981b130e148c19287330aca442411084f30c96618a279c0bd01ee1df4203898d09e6125cb62898289e715945de90a68443101c07b889d113e04742b8834104424ff4696897d130614341d684ff21ee1ed437888190a5a13cc50f8517131144264c6898f0cda2614248864f10530c2c414423593160cac55084a5064a0d5c4c791090b262634c0d97dd130e127433689850c9e42c411a8215041e082410b818b1c3e3f0c80790d901364bac9f8510993160cac550898f2fba159405e945712fd41be10b944c9b6b0c2c82544a58a460c942b2877f09564bc4252926708e241bcc128965130e4a446da506f864a04746968985130e58244c14aa193162a844a6906f13150cae1958990954305044a6432b93161de44c58565131e02f488a897f221225341958141154225f2884c98b222a25fc8848981131e0c2c05e831d20ea47bc1a7897ca22b44244c0898b131e0c2c05e91672fa625f44a68321069241d2884d1e11315440e18e80dd05665daa880c73b05fa490a43dc30b06c21fc489a920110f543f609f87b89c4338843a48e1e8f63156418087b0a1c70744bd050a9913e227469a469f8d3e202a83cc14120df159405e9448a0931fc43fb8815245e52a2805d2e5131d3fde74f87151d193ef6197970f13b13d561ed83e90a213cb6bb28f2d1f0e078479f4f2d83b2079c8074f278bea2b5214bc29705220bba031c06305313c66679818f1f813c062ea87b699df1a8434f8f7d1f7a063c6774ef98d3a1a7c8644ef78b264f225e4cbc9175d3bce2b6832506be3a441358ef89ba707846e94d0b9a1633f40f58dda9a17079c0f28d0a9da73b4c0f381e51a653b4e68f81eb1d31247e48f8e289d6710242214e7184be3a32729d5212d92494a71bc26b1e35048e2bc8a192ca2154409186689bf344449e54df59d6651e49f34dc9841a082ca9c4dc59d3e3c5c0f48d389afb5784b4d45338e6614ca671ca1f30ed336eb7289a0963314ecb224a2d945a40ba40ece51103a09941278e368cd7329412b8c74891719ac7388b1909162c8a603d7bd180d31a69d6895e98cf193c4994c599f42325c0cc8f2a98a33e6c82a8197197131167bd905b031a3eea610c64f274651725e2c42d233a0a1a5c9c6212dc52c86c15872c962b2c5428683bb10e92c56883846f0a9e2b6a45ac52511692be603c959925264122571c18d19092b867c0905f033233ca56fc49727852a8e2ab855513b12a8690f8a23a33a506412247e58e761bc43f24a1ba0de40c2167c305059d285e7dd81972191258e1da83b90961253e6de87491b8125061979572927b092421649399d16094c74649278c721a62491c36d2095247e1358e22923701ac94d490f892a2b82486d0ad058e4012474c48315f101ee2bd954f0f065f9409e854b00f5238e2c084930c1e3cb2463d4731d9d0cee19d88c691bb3b7c767827f1d59235661a8d8b033e36da45ac6f7257d224e878824a911f147c40d861d2859221eb74820d21511ee63dc88d52151184e0c88612905302f4aac4825a8ea513a411c18f267d20761318e528de71bcca42481b8de62c522b7c5c30add20662bb967c8203007c0804817869e2f12409c6f7252d20460f1890c901b4ee4bf9480b817a55b2403cbb130fd1fb618493d48fd3155c9a947bb8b7e5ca23dbc18f263106960d294f08f5b4d6c3954783815a03ac9b2477d8e8a4e722b6c3250ad91d4e2418aea8dff5b44372c8792d6a220a353cd6d03d23cfa2b6c7f10ada44d4900852b0a525452347c9ad220226a22adc51515c514ce2ac91e689df56ec10696e889d3147c3924429ad0e20c2213d70f22125c3c2478833101e4dda1adc495091e2b7a16dc3511ea90b56a8788e882fb0dd4760413580123c5a091c6390ec103be10695ba817b478409182fb084e04d405e817d1376270c4dc89c5137e24f416a8b290dce269c938873927e502f607781232e2e109c09a84b10a4602f42b296ff02121bd49c0950b249a492c1c186e900221a3c9b0975730aa15341dc979c82fb048c16d8b2902fa02f437a80ef026a148c9329717084e12c4c1e856508e20d6c214864f1b7a306c85f92e70832570ca94882910f110a60918b2901de02f44e889ef0a2e0e2c37384c710462044214898d062626cc8f789a109cf1a5caef435b85b603bc09180bd05f622cc8e6855a85b705f407781232e2e109c09a84b1017a0bec9518697136a577c07691ab134505f605e86f501de04d4291812324ca109cc1e977112c2288c4af939f12ad04d62b280bd2dfe042417d80ef02465c5c23884272bf60b6c29189c506b604d492686f52a16) (q (ReplayFast.packedGroup 6 0x554177814f059a0dec73344eb844e02141818153029e05547e58f3104a23f4c1bc9512870f554c04243858aca02f40a094328707079479b412786260212075c227010a0dd41b98dc48037050441c4013918a15bc44b801b115a03ac0098383117a049c46683250ada58cc042849f11665c3c41884eb0d1a0264a9c412781d6004c00d8383117a15642b78897028a0e1c2df85c3070a16b43bb88552a0219f45cc88af0e82577ca4688a91146049c418456f8ade004a1c1c5652ef5004e009801b118203ac46283830b76620c46645bb915a22f424c964f1062480407595352e76228a1c1c0eb0b7616fc2b281412e3e5bfcc0b87468027006c45688c1002616ec2d68897118a0e0c45986670922193c41488c5118222b444b83831166193c2d685bb0cce22f40a289251e2e5f3c45443838f6a22f44928941115100961e18cd88027004c05e88bd11820214012849911724eec41991e52dca2312009c5bb0b5a19a42d68013110d0c5eb9d8144804b006c1c180130b7616b4334950d2a4e45cc40c85bb0b5a19a404280eb0aee0e1c05e831726ea1d0425e82e50f0a23e499e402186e656ea00dc01b06e6227200dc01b004a089c0108013113e53bc04285bb0b5a21cc3e086c90cd208ac0b395ba90e7006c01282270042004c44f94ef01d615dc1c185bb0b7e16b44398747119e4dd41b783752a1a4c7a467c227010a004c2dd85ad0456059cb3b822f0cd1227e188889d844e0e0c00983870b7616b41158167103219bc334856b0d8a10fa443d173103121ceb5f80ea907302f49984835aaaa021240ccdc904091f06a3a82192e711ed60758383070e5f523d6c30d2e050ce6551858684733a9475182511d0d088655d8ab507162ada102c2051a76021209dc6f53109021619c813b010a26044c7899112fe1dec110897d23de08e44a6813f245a57247674221913a227c09d899104424ea43e889892862260a042c339010a0d5c18b45a581320d94296c48320910ce609d89910a5a253437a87410442263c2ac9347067114b62d28221010a263c2ac831113020bec98d898d251a0ae41598965259625f219fc2bd0a590aee2ac920c810b04ec4c882bb0442263c2ac833f0dba02144c087ad1066479490a828512fd1eb611085592e1e5234b1693e1130a260c4c3967f13190cfe110833f1312439c41b88690a2a263c0428981057603c437a87ad12fa1ed4180897f06964c6c9be898d0ce61264352984f0e9226149de88728f6b08844c78559010a260415d96670636221c4bf47ad84420cfc4c490e7106647944c782bb2502251c4bf433f913a227c110898f0ab202144c082bb01e215a428f9527246a011c18580d52caa2604110897d252a0acc946898c810b04ec4c882bb027e0cdc916833f0a1e037cb8887b9010a25fc1228eb48f030acc4904339adee261a15dc33905761694110894d12fa34b419082b32ed624844bf92a513190ce62d282bb13020cd44a6897f12fa47bc4c742bb8b4a0aec19c97ad13010ce619a898f060a25fa15dc5a50dea1e044c083350672478c15d877b2b051e061ab85a5044215f43c089890ad2147c6fc898f0f5a062c15e81451dde494ca908e8f0f6a1ddc26a91231dc60f049a693948f6b08842be8357028a169437a85790f821ed44c184951dc91f061ab82210afa1f0454581451dc91f0615e82210b4a15a44c785590a3e0e643e0862d0dba1ba49b18819106647943a78731310d2066110970f27c22a523d6c2210ab21bd42bc896505720d9494687f7245e5c3ca46962d2c9e11c43d6892510321ed45439615152920665428a8d2c051ed68cb8393113e2274ae847ad919e234450a962114251e0611083570afa05144c79815286d169609d8990892720e4b0b432b8ad2310c8ac42858dea221a09dc49306560a1409d89890ad208844c78559275a25fc1889456892726041958325044215b409d89890eae15f424985a50dba263ca7092e512f916964c0832b064a08848f8898e8b0315b4192835e86570cac4a64285865625344c782210eae16044c085a50dba2b4411085590e662614b87883323ca08bc142874a8b4b08843ab858115a204ec4c485690a3e48d40848df9130215644c2848f2dea25f415d822f0cda319c4c6458184420cac2be9692894b060cb38432b865616044c0900b12f90cae2c0898104420394b9d834d130e57142418099209212944bf971b0655129611080e5069a571404c85812e76261c241904913020c7c2524581827642a44c44571827e03c4a0f80eb1a6914b648c95750f5913ce1a0891d23f504ee09d898104423efc4c743d38a2a15542c2883d0ff20f4cb1a44a5a596124ebe8896487a74bb41b1432b92ca0ae4bd683648277130c1ab939702760f4c1958493044215549d68a85062208ac15d822f1ca62a3c4c7966509490cae09d86f905764efc4c6832b019e263c252c4930442155439986e7094a26142b59417275d129628a855518410cae1958220892704ec19b894c827725f411085150aaa4f3c4a6898f092620c4900897d0de24c4c339813b130e19d49e24493a1ce08821e9d6d507a614b41108555094a160441a8809092614542798a7f11c6246c93f8673150204ec50844f3844215542c0883124024a7c4bf43d38442155425285811062480440a80f7131e08ac4b283d324aa) (ReplayFast.packedGroup 6 0xc24530485583f615a4b288855298e0804406866890ab542437491330ad222f442a88b930f922f6443808491771e14a84413b804604ea45ccbe9175e09a45c548b3a1e249f48eb48ad80261444586812b2215184645688b304d21842459cedd04ea3a32457c8af11be24e2457ce271c52094471148ad923e38c2455c5e52685229e4538be8915322a45d18be704be2f2a454c8a9240e2eaa454c25104d62f5a453cbaf04d6307a451c785114335447bd80b71909227e76f8e371d3d2276a1a91f90492591a44bc8971b12097c6b7489784a209ac6bb4895a026393c2628ffe83f7089c0fd822b28d507ee1138ab903f65b641ba95af23a20c44ada41fb844e03ac2b381fb2b2651b433491110c7e05f20fdc0eb0ace0dd41138ab9010a080c0fd888709a20c44ada95ae910f594450c86690c7e2f220fdc20303f605f61ba8373044e021469c8e9f03b605f243fcfc91e5e097472444179762105a439c6c31ead0dc61b882c090bf316447d819315c5215610093aa903b3cec0f28d688d171a2c7b38d5103d63e1a345c81d0d16426240ec1e7103920a60449262903b07946de48199eea07946d647e39da661ca18acee503d634ba075c0eb062a0c44249c22709250c561b98227010a00241b9831506ea3c5a3dac5b92a1a1bb22e1c5c30f6a406413090628f6b170c1368253206d170e73f8e5704aa398226ec51f09b917064d086530ca22aaa2b7c51f2a1a1b84b3440eb862a03aa010c22700420212272c4e51c69138e2718f3c89cb38fc0f18d1289c73e140f18d4e892708ac47742d186f60b4423c848316450dee242849109322c72168cb2d091e2c7a15dd32908810a560048f06830f004ca138023804616fa074c2b1233d008e46180e900460aec0c38895064a1ed20c3c023057603a414a81091186061c0a9814f0b5e22542e18313010a0b44add881905621afc0a686c3125e2322168c0e9052a042446182fb030e054c042881900120d9436e956e8577230c07482fb02a6055415d964705a20acc4648323171d0b4615d829501d204248fc88a085770a540748109020e0aec99588a0857703a446182fb0046229c159827b0636124a14ac8c305760a54168831911924b94450856f11290b4601188c301d20bec0a7815505a2138c1bd873323e220a48fb437b852a2322168c55905f6599a14ac2bb0046230c2ac80e905f6061c1bd85c10e7221dc40e829509260ac415982d089270d7c24987f109ca138c3f190ed114120760a7815511c2147c3bb915910be54222e0c2bb0b82235c2dbc0f70b6d17060a981552c8e229a1bdc31910e60decc2488d686f70c6cc2495e311a50aee46180e905f6061c01185c1029e16bc0aa82bb103a1bb471c82b110aa0dec18c832110e6578c47e487382a6055407b96d286f7482c1af890b0fee1ddc9178fbd06f521560a7815510e62154464487382a6055418c83251276245c43b80f710fd207640e8319064a23240c387770dea4f1a40ec155029e008c46182bb01d20bec42a88c9103a229a42ac56d23e60d7c414c6dd056238e240ec7410af215a407b938f01ee1d040c380230b7a007c089832f2a02104a40cc153029e56ec361837a8b5b3b0474f81db1a7103a64618023030e03a42e18895114e05542d6881911921ddc14a921f1141170e0a781550576229a074c0230b8603a4b3c87312cb20c6440c88e7105202141849243103920a64a089310aae123cb7a881d8682240a40cc30b2d7103a607488c88f830d3415747b585f65ae222dc55902421394b33418788b6229c461802301ee16dc0c389450f620ac41599725068224123d8c30b0edf15649464187830e008c2be80f70b6e1e14461876f0616156494688be8edf230c1858023029e055415882b32b5e1b748f982d1112916de0a981552eb1116e461845b004616b418085592c6a22fa2d6c31b063e232414a88a088b7008c0a78155112a230c15dc7b105620c0415d86dd04aa09ac80a8e3902123a2a1bdc14f02aa0db674f8ecf04be3c6a168c15102aa228407297d88047008c45d42958e0205440aa835101ca0aba011c5ad0ef2008a074c7412cf1008e05e814f02aa5ccc2d680230aa202f41bd910f08e2146cbb885650b7e15e40a9814f0b6e0064102864b0d8a61f4253849d077e1bd4895940d01d25ef4aca82b10ce6230c45f830b05a103a61a785ac804702f41bd851b2ee2443ca3485650af2054c0a7802302064e3c10284310d8a61f2011c0bd06f6443c011801929fa1bd43b7936108b644941b6829501d10db60a7815506d9116e2db801908b60f5c1df467d82825bfa2d6c1870b5a22aa1b6c36d1ca10dee2e085af06f5170e1a396588b7f061c45545ad917641e444a88bb119216b445385bb85fa472a2d6c0bd2cb2230c97283411141089611280848adf039437c965e89d7241c47a437b8dda510cbf0436d829e05541b4c81d1c75061e1b4837500260da411380850b8216f40a780230022007c2d7815506ce0dbc0c3836d120608bc33489a10ca240e483282511f0d0db61b4836f06e605440aa88dc86d3089c042815302aa0da4177836d0b7a053c2d7856f09d60deca898f4303ba45dc7e7436d861e0c0c4894369844e02141b68369061e230a1b4c14f02aa3d9c815825106d2248a2b7c15302aa0bbc453437b89d6089c042830302a6))) (q (ReplayFast.packedGroup 6 0x277411382d5118226ca16acabb0ab2519c43d8abb28ce244c4ee80f7044e22fc2b8941f13de279c16a93ba92272aec2ac813f10f75bd44af435f86be27d455d89fb138602f4185907912be0c9443d8dc920e921ee1af89f513de22fc37c8913249a1c546fc887b0016005c0738181151a45444c1487b86be27d455d89ef138627ec83c895f017a21ea6fcc8bf0aca02f400a800d11a5244e1af89f51576270c4fd89ef20f2257c05e8df9002a21ee19288bf2fba21ec4d9809d1226279a6fcc35f13ea2aec4f780d7138622fc37c907912be0c944fd88f511ce44941dd89e7013a21ea6e4c341239626ca1afcdc913dd03a68f9856d064a1b74074835e9b9327ec2ac85691aee089c19b830f12be4eb44d983110a3e353c0018dc9045625da6e4c22702b20df47474d7793f615643ab857d13861e1418585a512be05149d683251df60d044d945a593860394965834d2e7625dcae289e7057216926b4c30915412a0e1118c6703e9075e0eb919a9033075c40c44dd83ae1372443c1d7110d0216541808489bf075c26f4a2d945a0212091c1d70245353e0eb8df89a7750a40424227844e021269ac1d72b9d28660eb8a189a5b075c8a44a9383ae2a4a55cc1d715711ab60eb86ac9137075c44d493992720212689c1d730e933ae9f4808499cf075c83942f183ae0bc2633c1d719cd31660eb9232977b075c5de4c4383ae56b2477c1d711dd30960eb98369843075cb324c1f83ae4592266c1d7099903060eb80c0980f075c675480d83ae20320a6c1d702992fa60eb9184822b04540424be783ae48a25e5d57301092eae0eb901a893f127c04244bd83ae12f25ccc1d728112e3e0eb92f696b35bb40424b2dac0a0212591c1d72b1d2c7ea6c8084962b075ca354b0d83ae502a571c1d722952b860eb914295bb075c8a0465f8cbe02120ffc1ff0109057e0af808495b7075c8b94201840202120fec1fd010907c60f8808483eb07d404241cd839a02120f9c1f30109072e0e5808482cb075c0b2416783ae059a118c231010908a611480848cc7198c042466f83ae19ba0eac1d703a91996332808482c30584042466983ae19a20e7c1cf01092b0607295f8957747844fa4ab7844e0214187800295570c0c0014aa991ea4562551c78312fd2a86b008084952b0acc934924895230c248df4a8f863a469a546c3411e8d2a2e2ae86e7064a1ccc8ef4a87925e1caa542c96900d626a2540cc351b5235648ca8db694ff18448a888ae942b002474c47c7a3061f1a195c6f911ce0ab2009c01306550cfe009833e89e7004c2794a138026438a508c0132f4126460098c06931f004cac3498d80262c52054c01301510cee009833a9317004cb15488f8026223a4c4c01322b9261e00992c2930b004ca30498380262b024c0c013161925fe0098adc92fb004c56d4965802661524a6c01325e9251600998949283004c87a46498026192249dc0132fc924e600994ac9263004ca16465d80261972497c013249d248e00996549243004c9b3491f80262d6248dc01324dd205e0098816922f004cc0747d180261f42489c013304519fe009867e9217004c9da490780264872482c01325c5240e009979291fb004c98548fb80265a9247cc01324c110f6009843c91eb004caae48e7802643ea320c0130c81238e009935a8eab004c3aa40ff802603fa32dc0130cb50ffe00983fe91c3004c92c48df8026310a311c0130c452376009926c91af004c91d48d380264582468c0132219233e009911690eb004c43a48c5802644622e2c0130b89009e009802691870dbc0fd46a7a67a5a7c0ee86a691834a7c8e99580903316bcb2146db98460634612466d8cda3df40ec90068cdb079c0f08f368c5718ac0cd97cc8c573c840ca8f4c8a133dfc40c81e703d6351a189cae10626066c0ce8cc2862748fc7ab408b8c56022c18995c91c72033c08496a28627022c28785090a0613f418980f70cda15acc1b872a8c57022c28784fd0c561ca4355c0bd0f0918ae045850f0a12140c27e862b0e561774355831301ee4df4c3a810f26bd1aae00984fd0a1e022c39585090a06008cae48e392472043c083915526b60ad2315c08b2512004c31c850f09fa008c3b2872b0bba17dc35585c50626572436d408b885a0a1c5e28d450e860b9c944808b0c564fa455c462b8a1e13f4a73408b850e022c005940c85cf2f1421682870116081417585090c565ec4173800b281a0814105810b027118ae5e282050c5607260e480848c572f1429d8287011610b4005820505ce143c466937d0a1e13f4a06946520f2537c345408b850e2f142168d450e86031c06c850901ee4e3c27e94590a1e022c21792cd0e55022e5e28287085a35143a18509018e036407b938f118213f42dc80230ad2017404588c3119a045c2878267289a104c26b872b0a1e18ac1be919e8c570ad43158c6a9187230446188c5126523361068204918b021446288c983ce07ac69f48c59e9a07a46bd48c391825a3c5e2426784ce46e47ae426784c6099c7bc42b5af220ad415c899491832f14143842d018e35143a180d90a1203dc27e94590b7216ac2819191118219bcac8856903ea1b0c36282f5022e443c0968144918316e42d582270cdd0406009856b020122f61e0862e8117022c102405d80261424281805d01fe44a401348b9861e) (q (ReplayFast.packedGroup 6 0x8b44bd442b85f65bc21d8c357017a04fc3c2962f2506220c15882b9245e1cb44bd89430c5a275209dc0e90dd61ba409d40e98a3e15a40938d4f01ee03741ab82fb22b2042407483b1089a10ac2bc86f506be2864277442b89ae03dc2ac8357004602f44d289d50856538421e897b27da04fa226c559064a1bfa215c55906ae02f417d89a513d62754a70948f12f620f415c928a876303a426b851f22b204242b481271a9e03dc01182fb0c9619440048dc531520a1416c86cb0eee07a421e8ef308f63a52074c51f22b2035406b81092a4e15a40938d4f09760d5c17d80e9050a0d7c1d8865513c20c94b5c43b181ee049c1d8842b0d862e5a215c0f7024e008c1d795bb27361b2c35b820b28990ec65ce8f17075f45542f3866e86bf15a407b81270eee585425140e98212049c1ab80bd05f61a6c22d8ac906be0c64add8785041a6082069c2fb0856188c06980e9050a26d44d5864f091a593c41991e5281e53ccaad40e981a6188c21589b305f626d44d589af0c9e0f3a069c6230856037417d841513260a1445289b50ab203a44d78fbf0a2a439c43b83cf286e1b9c4db8831106614bc39887370e6a193406988150c36579426386730d2e26b4a1c952d07621132074c623136a156421580dd13260ebc06e899306ae188c4da86f9085602f417d878501d226da1d7c51f09760a142b580230af20d3c29895e50ce6241c34b965b246a135c58b89ad1062453c4d483af102a586a311c0bd136114c639f873d0e02008c50f921b1316246c4c88183102e1c7c30384db0a1a0354aaf442b86ae1d6206ec35705f609ec19082b30856049c298867d2206037490589af0eee008c37a88710e7a188c28f936304620b0206ed1030856049c4d9867d01ba0acc17d8321248e14acb1a467d8cfa02f48f789f68cfb02f421581271361160611282c08a6310ac09382b3017a0bec29887e50b024b9456c45318856049c15980dd06425dac4db44a38a3e008c2bc8be726c24a5434188de885710ac1908a910fe244d4b3080990fee48bc17d91ab0a5615b4298867d2de621444f584a313a919f6215832105f646ac2959635065914c6215832105f646ac29596350cfa0cb2215c3570a6210acba380dd064202f417d8121254a27d2298c42b01ba0c8405e82fb02424b944fa8a9123561fc43f98531226a203cb308099013a2cc497784a3164e217458d467d86ae1a12215c0bd0dca27d41ab867d166a2f9cba380f706420bec54891ab0fe21fcc2958531226a5d8c407842b2cc22cbc59280990d2e5892372c3570cfa02f459a868597ce5af233ec6f10566558a30ad795090a54722dac55d23411696c1d97f90e4d15c606b89008a3317242f981970c2911ce2f486688853174c8de4427888210fc2f484090cd10d76497912a8677181c2e243358b9a0f0c2f8968a860f02f417d8aed15fe2c1c584835d15c90b566bc8d1d04c23702142c9fb050a15942b4856b13ea27bc09f89b311e25c9a09fc13f08510a1616a828513e90ba628f987c85ab0cb44af82d50cfa27f2142c13f044e0cb44af830705d204fc16a89fd08e604fc11389c313f60cb44af80f1060e0b544fe831b0b6a1fac4f3413f865a257c16a89fd117e03c414280bd066a270c09f922d01d613f4287856b0ef649ac4a2833b0b6a1534a4888e4866b0b544fe8285017a27d4196895f01e227ec2da89e72c5a20f43fc868505720acc4bb92cb13410a16196895f05aa27f41a98335065a257c4fd82d513fa15c421382851365109e183832d12be05044fa89c3084e0c6c1744427884e27742ac83072426599c36e85150a3227bc26b89d08ae30cd44e18307065a257c16a89fd084a1ee419989a113662b24c55831b20e10cd6183832d12be0b544fe813f066a0cce0789262860f0cb44af82d513fa0bec2b889fb060e0c344d989c3066643f22b8c2d513fa089c4e182fd08e720d44d9442985aa20d44fe43cfa1ce1b9caf5435f959262b219acac931561dec84c432d866a0cb455d433593860b544fe832d13ea0cd418e92a313650cd64fd830b017a0b544fe8779254628aa196c2d513fa0cd44e186f513f61564492832c866b0b544fe89fb0ab222fc19a877b136647bc4d096810fa2139c33989d118d6279c2148850865b26cc3a093472dee279a16ac9fb05aa270cc4589fb06be157416a89c3065a257c192830b0dce0f3a19bc0cf06162a2a196c337065a26cc078834708e6037c0728571024e072453d457185aa270c23980e513421eb44fd4473865a26cc1a39307013202b44f38483209211cc2b882d51aed15c619689b3068e03c44d08571024e2d640e493388ae30b544e18323152111ce16a89c313ba5c3c418920108e62684191935d13f511ce19689b3068e4c1c05689e70132277416a89c32e1e20c440a95ef075a11cc4e885250df261046b485a4865b0cb419bd07913e90cb616a89c305fa4404174c5a513410b564fd8abb044e1ccc16a856b066e15c44af832f05d2505c19680cf13424c3c1af4571862215aca3242e985aa0cdc18880f70ad62aec2ac8733044e0cbcb2086e513ce086c18792791dc21d441748008866f2aec2ac822713660c1c19b89a1253e222c8f291a1117e1b9c8fe89ef0ae2257a19bc9b31576156419b8c6885ab2aec16a89a106be145411398ab0e66519c187928485ab) (ReplayFast.packedGroup 6 0x23425c7cdd7171d059e0b38110983b179492941678bd201140b34b75919262d21c1cfe30706077c5ba4b979e5e35740f28fd2972336e484a81e51f052c462588b110a112e3e6808cfd03b234125bac1d91a9119b6336915696af02f43f14b399a0630a405a8d80919323246c281e51ea52cde0f08d84966b07846de4b319aba076469f4b279bea319c3f143838706359258dcd0b23312c5ebf88165001e470223ac475256d2c2619183630fe21fdc900922f280647fa577c32524d21fc494c49038eee1bd42b2852325e2240c3964ae584164c1a2b0c77926c111462b08450866b1a8419a459f83b6167a55ec1db15790caebde832a950f008c54342bb8ad60aea3dac5a90f6922761a5889c9427054c50949898426262252ac1a914a92a360738a8c828706540a1402180420812406c80d04011d7636c875c810b02940424ac1971e080255dc29127ed2a461a09659119e0bcc3be823f0b892a2e0aa86d50b8904861868120931305444c44a559a5a089a523c5e90bc61b3251fc2290d8a1a2a208c8cf08221712515c53d2ea128263618204940f019401349fd817a59da4fdcc3d185202cc65c49f995c62c5422049efa3ea27bc79781e71fb527be0ec81e11ea51d76176875c93cf334c67c874919e927765748af11e82298498a8ce093a311b423584f927a1270e31b8083038d26ce5ea8253170d26be17d80bd13660acc4e289c7137e26bc4e049b3817a0bec4ce89a5133e268c4d7c5551e524eea4d0c5c91dfd262e3ca8b5692ef2cdc59c855292bf06bcc0249458bc24da24a1c199244924a61588913885a38e40848929122624a42168e3902123a72494c42d1c72042413582511d99244e12a8e8a920308bc0fd48e9a09a08247eb48899dca34bc0f28e94904320843d29135102a222246fd52f209d231e4638ede9197400c6b184231ff523062f68b20917f0394ae448a585821c9a441ca5514c2504452e4077878201da43dc0e506860aba43bc8d70ee921c62bd8ac090bb3abc12f8ebe90ab0f241e18cb8907b02f44e048179f0239f413a90d68fdb3cfc727827520251f7691e86d501961f7409b47eb9196540c71847d18fa25c723f2cbb117b21f465d6825f18391ee605e87ad937e27144d397271381184605e81450c211dee5d888a88eb33b747388ec28ea302f458b98588d0f1a1ca8446d78dae56d22cfc0350102293c3ce879b228e458c63c859f03851d3e7858ed704d63a523a6c43923b51cfe30389388e6f3954b0c86fe8e6b09d471646ff8dfe38f47bc826d1e9d1bfe37f8e7904d6397a37fc26904ea4162378d1d10212227a372c4a30dca034c5308a5d2e4e2952372ca0d140e5c9c50046438e020aba275c4eb1e96190c81d46ab817a0512343d1d10bca4d0c28f88548d0738cc74f467d9d2a3b2412f8f0a8cdf3dec73d825d206519367bd90d104ea39ea321c2751cb5188e2a496cb05f11856011851d0ae20e4c8cb92ff02120354551456d891e1a1a277c4c715ce13bc29895f309322bba298c49f11d113be4fa8aed2be6127a26bc8dd2dd1131e247849113e9128e05e8a0901a6297a24fc499090a2bda23dc499090a02f452380d315ed116e05e8a3f01a62bb2227cbb1171a2dd412e8b90876302f43c2974e86bf0b74673435784160824b88432f9fa20974727432d9fb241740f18d8282473f4412f901281bb370c6ea825d1be1034e06e832f1346034c16183572e8e0cbc09180ed063a0becb208929065a27a4af1849f13fe53ac4ef432f8246034c076831d05f61ce42ac844e824702f419781230df2034c076831d05860bec4fb91cb2c3e54cc1b089f913ca02643f9834f0d2e4794abd95e5128e14c44f6432f81a6048c05e89f72fba578c4fc413f8d761aaa09dc2fb2b3d03a687392090855034e06980e9065e049c09d80dd05f626744f8813f13e60c942b691f308b61fb436e828524ae25ca09fc6f92c06459c3bb8673027e1364b7b89e2865f049c09d80dd21ce20cc8f2832f06be26944d192a519b50d7e09d812721ce20f43fc842b065e20cc8f2835f2dca0a14b0a844c86bf27fcb0187012dee19cc08f89e8865f155428a82fb064a599a09dc0bd13da049c05e82fb13ee1b9c2ae813b064a46848ec88850ff21fb44ba84f1017a0bec090822d13e904ee05e812713ee048c077835f2c061c04b7b89f50ce618544f240ef817a27e2074c0d3017a03a4077813b065e0c941afd61513f10cbe06980bd01d203bc09d89f72c2a27e4197852b06be61943f8435f85f60d82197c0bd01d227dc077813b2c2a27e439982fb065e1b743a788850ff210ac1a2c22d12e90cbe05e89f713f21ccc28f835705f60cbca70875112ea22143fc842a865f192c093856922b2353c08498a92b7607a416c8e90827703a4091c0dd017a267a077c0e901ba02f44cf80bd023a0d5c0a281270ad2147c6a780f7017a03bc3c288871b8903be09385691a9e580c1a2812301dd03a60748569027627fc06e89a306ae008c1af813f065e1fdc917894313a60e643809603120e623a197c4bb0af203dc2b480dd1346580c3218701004610ac4bc8907067d04ee17d83250ada0d82074c51f01ba0bec09385691a9e03a436e91f30276269437c83b108f656343a689e1065e002416c82dd25fa25ec0ac82b91fed11ee17d86dd23e622143fc842b089b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5a9c82983c90b9a16d4831983b161a06847308f9f00a205243e497070ffe034401845b583be411471490530b9a1b742da8c2102ca5fc473085c30b56003cc1a824b162e1ff4161827b2306458cc038f9f0422084c6fd89c320c116d61e4818b03423e7c2b0c5f30c2e212c3ff8095160913d62e685cb0b9242f2273cbf51f5111f670d8e0303c237aa228c20d283508768f0802308fa1de437a8523017a1594b8b845128fa240cafd84e70e5a1d5410a892d0d260874ac4820489cf148c37a877908a2139c160898b120602f434b89c90ee511462da80230ef21bd4291845109ea2c4c4e694910bda13d405e88cc89eb11443bc85b5017a158439e86ed2a625b6434486f50ee608244d9833c897b0c3cb4e44518aca1de429197710b6a008c23e86f5017a15e425d93810dd2241c3b997090ac2259425e89170e5a2e4c40984510bfa2f0406d94992bbe0ad427a896b148619ac72e44f589ea1e82483c5b50046241a25ec77908fa16d453381a30e3216c405e97170dea15844b1854d0aa24eac25e822494cf0b0434a95de940f25e44a5922712d1273646b916e939308244d9cf2d04490da61b48e50931706a45cb44c5898a262c5be826f1741262e12c825716ed258e4b18606925b15842a6802308fa1de437a85230d121cb448b89650bf640a2481c7790a4611f4a3e983c8ff70c2c3fd48fb90422ba41828ab490430c2c17e8ac48ff70bf44da45b58ef2148c23e901722de14f42ca85b50a9a1fec2f085e30dea524405e844509621a5c3b9820904091fee9c29017036e008c3bc833d121513d6ab0892d09ea25823d0c285135225444d68a85104116d680b80230ef223ec8b744f58602334a262cbcd174e09745bf447d8046240c37a93ef045a0cf2214c6e70b69093e2a5912f11a108861058a06824b152c29c8125017a374a092cd61097645ac12782210a8e14e422289d904fe12dc25d85470a7211144ec827f0d96049213fc7fb16c62da420d8b6483ef07fc0fb850109ea5fe439642218442093e0ff850109ea07dcbfc93b90e55088625d84c12b4250bc127822103ee12ec6b0916b097e1304280850303fa5e1ca228249005a0ab40f181a116c62d4c5f484c516d5093e11084bb1ac245ac6c09537139908860fb824f17ca2f5411081fd136609545868c188443093c5ea85390a962fbc110802d023207dc5f281f1161a0954713422197de2f540fb8be516d212ec6b0916b1812151c29c84450a96152427f81bd1bf20b2417b822704420d6460d8c01172a3bdc10a87fb08d2303c5618ac7078611f460a86c71595093e2a38539097635848b5844503ee152c2a4827f0342081c01689c905ee37e45339657131610a45f58bcf049e2f7a214c1a12cae081c01681f7006e108c2148bdd0f422f324c5c4bb1ac245ac4c54a67840e00b40d0942f139307f4610983b03c6370a13fc4bb0982568413f498b96c62d7c5ad8df105922b5a4bbc2252cad1e8612a8bf2885302048a9879b0f42458c3c881c508520b243a48bd684ff14e42a58d370a8e14e425d8d6122d6111413f81fd285d09fe0fb85010a060aac25d8d6122d65fe413f8bdf16ba2d044c58be284ff25dc13f89c916b509fe129827f16f1272625d8d6122d62f3c59f8bd31317108c1e489c892ef12ec6b0916b12ee262c129989d179d262e25d8d6122d62e045c28b3b08460f245534977897635848b5989d16c507de0d484bb1ac245ac7188dd703fa60ecbc58c21183e299c0fb854b0a92151c25f84c10a722d8c6e1897716ce0924146898a94cf12ec6b0916b097e13046048b87169a273460a8249051a0f245da819714cd07de6eb81a91c6207f4c1d81f706de12fc280850303c600b4aa882d9040e0abc16041f7984212fc260824b03ee2e1c6e181e3005938c658a81fe9bf337e45f781e316bd389e5b581eb183135866b08e271c535e3c0fe4e279ac2012425d93570a96130406c93aa9c4708948bf4df983c2077c5b44df196be1d245b54ded811a009a6ebc5390a96374e6c081189b93152c2a484bf09820bd417b83430491370e5a98b6b04c22d6a5c3cb87183209845ea4d81898212ecad04d6189761304ad0854b09fe14e427a8d6107f65fe40fe81189ac3152c29c8d37af1604625cbc1ad0e592cc659881df172d2d560ec8b549a4b34dc79981e51a493536113822f159134de6c681df1a4b36346b081d91a852e965d68baf0aa52e8e5d28ba30aa50a1e14380c70859244e69b8d1f04be34923acc9130eb120767f6881d03be07646a64d0b8e065abc3034c1d8e46144414795c891ef439428680f10ad6101c96a876511ed0ffea1a80a907fd2cc65988d7a97233dac6d081e520e129b635186a1172129ae82281e31af521561e5885520a1031626080c523210df623882d1223a122a1bcca6d13ea12445354375877602ac234416784560df41ba82271a16059c685837d06f20dd460e8d0b045e089c6c08db98c7e19a26c0c37d06ea37d41134d659d2e34c40f28ee69a1735946854d77a25e01ca6b4d045032a3ea26b2c22b06fa0dd41138d4f984204426a4c045022134b66108be92b8d342e1be83750fc6089a680cbab0aa5281e28184ff0982281a670cded229a079c6704ce79cc6339c0f081e71e69339e80181d91ee933866e98dec99b736b40ef900298f304449318c69807e) (q (ReplayFast.packedGroup 6 0x2f411686cb0d8608ec0538a5f02b23d3c7ba82c12582082c19640a7845a08bc074811f0d9608ec17886c303da08a4078802306b6019c1fc84170e2a0b0496083cf0a4a029c050975f072a0e5cba38871231e1eec32443cfa5820264108947f0d0229621adc0f118f60d6c20b82c126564b041e7810d014e2be220bcf4f29fe415a1e7d2c101324f0419c435b9ace008c30a9311146a2414acc813d25820d1c160873685e301e45218c7a8477047c11780e9017a08ec1788399304e0d6a178c22f01d208ec241811f242e26f211dc22f01d220f20f6c22f01d202f4114822d2ff22b8cc0281ed0d9627e41fc8a4302c60d6ca7b41ed823e08bc11480f12ff208b45f48b1503da05940748a4708e20bc404c820b00620b045f497f90df21c942898525148602ec41e87ab106e08ea178cb1517d25fe407882f1041261b409e42f181e24b04160803083db08bc11682190d6e4b04452411f845e03a405e8229045a07b433986af041a084c10c86b70d721a34359811f02b20bc41e780b32c1610a4571980515010f3e7bd8a17300a058a178ce1f1bde078c687411f817a297c501811f14b507b620b82f103da08bc074844d017a08a411684af02b20f3c57f8a33160210a4361823f15a2276404a848f0caa36b21e7c0e9017a08bc4e08229045e08b4074844d03da0bc42578159079e10a605e84de879f08a411780e9089a105c36189c50a2a15542c2883323ca186c17d86e7079e10a432a95a526022bca257c0bd05f6297c5318a5d0a2a29843738532882f08a4178841702b21b2c0f680bd045e137a21ecf811e56065c642441781d208bc1168a5d082e1b9c5304417889a08bc074822d017a297c23882fb082d0bc60f6844d01d202f417d8229045e08b417884710d921b2c26e86dd087a08b4117822901d207b417886c90d96137437586f30d8a5d1c05e81590a5a12bc0a28a14895f03dc2b484bb004602f410382e503a2074c2e2860707720ef428283b5095e23d42a9842f28d914b601187092d2e074c49744dd8a3e104e3928ab10e4d0bc605e82f1082510f652f841794c635f45304413828a59d474a42f1ae8e03dc28f84130c52323c17883f922e20fd2209c023017a15b41cc843d06b6116a1ccc90f1e710bc62b48023017a323c1c9839905e2582c3a9845a85e318a425d857727c619fca538f54846f105c17841ed846e07b41168229045e104c58a8c212e8e03dc089856b08b3002422c4413845e1aaa1a2c2d503c6436c81c82611d010c1e7e88e4f04c2404a0f6c229045a05942d5844d01d208bc0de8209040e55445588b1517d23084bf8980515c65fe40ab80bd05f613741a288a50d9611041fc89dd16520c1c2ad81ed1066160c2b696b283db1f6c8f281ed0caa2bcc21489d8868b0abc0a2943d148631b462d8261189108de114822d02ca16ac58a8be91842601457197f9017a08bc01882072aa2170c0a28ed91daa3a943ca8c5c81d303a411b83450452056405e822f0826137e0a28e9e8857082c353441384520d14074822f046e056405e86cb0d8609de0a2823fab76347c74a820b01df02cc6e340e9868a0ae4114823702b203a407796971a7e082c6ea80b31e9e1b2c7ab40ef846e0d1415c822902b221ca074c345045e08a4078857b046e03bc11682c126560394960834d0df25cec084809904160844157974705c208fc13b981f01d2278c296842a84ef1c548d786a6846f08b4114980515c65fe4077834501a605e411b842b0fee48bca4690e72e1e28ecb4889d8846f08a4117974701ee08b411b81650b525fc4006800b024a2fa407783450af60b04b9d932b01ca4b0437c810d042221ec1708553082627e423886cb1ea2144cb58842a846f08a41168b152ff20d1415c80310416081cbfc98050b4a1b2c62889fb016e2ce20bcc56909bd03be06980bd12ba03bc117822901e20d1415c8159017a0bec116817905824cac07292c1069a1be40848211055e08dc4fb842b0fe61f7c8f2827708521b74c0f89ec82f308a4117974701de08a407883450572008c05e82fb068e27dc399970302f2267c4ed80e525821bf448e820b0cba1924b4b85e3006103be22680ee8aff03c49608211069a172a226c22f0d0a08a21a2c0bd068a08b4117844d042208542bf8689015a0264114947f2aca48242c3468985620ad42e5c0e52df1161ea4690e70b0e593c4bc458788e2120c5348a650c2a29ca2bfc0d3045a252a226c0d3045208bc116844d129603c409c92c1056a0424ab287f7245e5c3c873948d12e625b48cb896e889b08b4226857f01a608a4117822d0d0a283a2bfc35312f5113610b8319045a08bc06982fb0eae1134238849509065ae4506834d068e0ad42c3857f167a1a3a2c3cb09069a259a226c31905f611341b087f10fee48049178587047614a49a745b5832a067c638432d9e6a078c6a341ef827a07bc45f4031ad2e0cb401885b52d4e5e2c2e58d5d03c235ea2e5c1e303d63f4a2dac0310b6a5a5c2e5868903c63e3410880b11bc91a266a98d5d03422fa461081652fe2362468b85ab001e0984c1a82111ade1ff41098d030496458c6c382c31385172e01887950b6b5a5c2da81e303d63f547148fd28b6b5a5c6bf8d5d1c52078453545198f9e20bc3e487ff07922c14329851880635a5c7ed8d850296077c822978b1c52) (ReplayFast.packedGroup 6 0x82c1038357047e1afc3628295028a3bbc4448d6507320f040778cfb1a42339468f40ef83ca03ba20dcdd1016634e21afc0b5016630cc0f38c2286af0a940748229045e1b0c1ab42a581d203c415286b70d961b0c504815304164b0492f8158854b08a407480f1054a0d7a20bd84902b10d7e33b92c102b10d6e11480e9047e1b0c15286c50612366c421908a854b082ca45429588d6051458c423f81d20814117822904160d5c07892c102b21ddc33b423b9b6e35440c88d5882b73dec0f28db282b308a4117822d047e056c0ac86c305820ad4464415982b208bc116823b0582504a11dc29502b608fc11d80e9045208bc11682c1056a0c244f784bd04122b9214ac23f054a143c27e949102b1056e11f80e9045208bc11682c1056a412c365815b06bd08fe0ac823b047e08bc114822d01d2082c1088215058217a434484ae847f05642f6822d045e08ec2f1823f04120a54ae2423f845a056411d85e30bda04942bd85a7047e571427e850f0e4a536c35b8222847f08b411780e902b208ec1a384170bda0b0415a823f06b5105e114822f0a250a5627e850f05821caa143c145058234b211dc159050e17a41168229047616a4074822f162e5fc4610800d052a574c8ba4357828a1f8a143c15901d20d5c10382050bca0a1a1abc15901d208a4117822d050e1794102820d04160d5c5ba87150d150a1e0ac822f045a03a42d582c1050d0f3e5cf8b0e850f0a1c49e435ba0824c946bd4335a12e41fc6cc87891fdd0a560ea829484770c64104856d047608bc1aa82c3042e08540ac85c701d208a4116869b0afe1b2c363841715c617b419a841b06b6410c8238fd320820f3c6fb441b9fb6418482e8dfb079e415a1adc1e11fb23f7c4748de51fba3f543a485f10c66112c20d8532866b08b4117822901d205641048215042e15b411d857f082e2b8c36386cb06aa0b0c10785c70d360d6c27383351f1e3fa46f38053032a2a5a19ac4e70c6a0cd4841847d211e20144e1844b27990cd631a85831bbe38047038dff032a106cb1e80010669160e3e580831f4a3eac9c981c689cf3ea470287cb2119105e117822d045203a4104856d047627bc1ad8319041215b411d822901d2056410a82170afe1b2c67386c70cda338410785c70d36105c31584e68aff15fc36487270bda3cb22bfca471e5908ee0ac80e904521b0c2f4823b2b6515b6116822f0581139e77f84e68ab703a411485559412522a14ac3550529135e1a480f70efa135a299c6791082195a296cf8704e2436a28ac15129aa23e2289c3090979137e61481df1931137683281eb1b1512be25784dd1fb607ac6ae44dd83be2cda257ca6b1fa5125624a8f91031e328224ac19d0322321a247c19d0322324a226c2090416571220ec41d016e331a20ec0b7083a3344bfa8c4e8857065c7434429841608120acc22f045a0b040ac441781d208a41178f671eb21adc36186c7041208541aa8f631ebe3cc467082c3079f38bc3f789c282b308a41168165047603a411783cf02b60c2418788b902b23d5c3bf86c3160e27bc247848304162bc49778afa82b703a41148f4d02b2056c20b89ef0d86412a20bc0e90d3608341058207208e37dc7cc8053312e58f431990430d7e41121e7c22d045e08a4074816506be1b145ba435fa0823d3c0ac88b886af0d6c158835716350d6e184830f146e22e21abc69b0d161b2c3638509223e02cc178cd551b2e28946ca42a581d21a2c11442958802520a13bcb9104ee07ac0f38d4284ef46247ac423f8d921b2c393423b845e08b415a4239966262da0f6c3230642283a08fc34728a903a611480e92f16029c0f681591d3e029c074978b04521b2c361823e814f029c117822d017a08ec15a40e9814e02f4114822f045a047c0f682b501d208e411dc14501e24b041a682110d1108e60ac823881d303a411780bd014e270408f82b1045208b45718be90b4a4abc36582f1092a26e211ccc55033e3a5a0f6c22f01d208b44b5411f814e08bc0748229045a1b1c35f86c9183e047c2158277047607b4104823905ba5d1a11cc2b1054a08e4a38828114a508ee05e823b028909de10386a683db0a540049623016a373a08fc1ed0422029c1148159045a307c36486bf045e047c11dc0f125820ad20f6c22d0452307c05382b10d8e217a08fc0bd04ed029e08f822f01d202f411680a70d9207b4160973b0c520e6417841ed814e1b2435986bf03da047c11780e904525a5c0788023017a08241058357027a512c08683cf082e11042218399072e102c48240a783da047c11480a708520d6c11d844d09ba0424257835f2a11137608f80a708520d6c11d822f04525d1c01183472482238427e8ff5164112be08f80a708520d6c11d844d03da08bc11480f10af603a401180bd021a5a5cba383472eea188ca09839922aa24bc901444d8afe047a11dc22f01d202f411682c104765cec1cc4429814e047c0f6822f045203c411686c508520b0421592c08853029c21480e9045e08b403c8a43198510a6362811f03da08bc114921709520f3c1ab9718879f03c42bd810d2d2e0824105813d0a06604cba3435b814e047c11780e9045a0bc482d823b845e08a4078857b045a0b0499580e525820d3437c85250212084410c82af0e4a1b3436a80c1818246ba053c11f03da08bc11480f101d2))) (q (ReplayFast.packedGroup 6 0x2f42e584610f72127e298849f13e9172e05e87850eca13bc3dc45a58b4a12d21dcc0bd0f0a161cba3820101e21bd42bd8023020e12ec2b4851f22560d4cb3791592a1a004c38a86eb0eea153446b83b90c0a22d4a288d0b08860b448b687368027147c300801287a702f43c283d313ee161c05e82fb13da26c44a388850ff25bc44ba8365259661621e9c0bd0f0a161c17d83d30ab20bec1428499251a119415985cb2e4e25cc965899c8b97264c965896887a70a144f889b507a653a418d82b92e79098605e966d05a22e0c5e882611821169625983d72a45161e09380cd21dd1396ba38200826f04dc2c38d7504c213922c3c1571aea097c09b44e3836a12f2266d4c314010efe1df86a30d423e0a1dfcf750d3a3dda11bc2dd15c208da09fc85b118d02a6054897e820f04fc08381fd0e221c7c12ace3902121d6209fd7f902ce041c0118255027e177435d8ab91a6a15e438f974715921c4445480f70ad6253212ac3bf020e35d4388813704aa1c7cb4b43bf82ce02f436397470f0a1d0416c82e4820f059c083435189ca0afe08495ba826f138c2d281db03d24032083c6150af21c4438e870b0eee18740938201176207f415f85f70ed61d9409b8351018e4674ada8107021e16ac2dc82250c5e172c2c382a10212041c2fb87770e3e1a5c1df8ce301b20aec23886e508ca62821dfc0bd09660b443a743518c2a15e438e870b0c3a049c10082bf0ed61d9409b871f0e2207f430842bf8e3e18541a883bf2a0e084415f43bf86a2185430e8127048e1b641a984cc86a3187409381fd0e3e1c441a8919d0c210d4630e86150e220efc1a8458788ba18bca939401280e161a1a8c1fd06a111762f091b2877f031c87c95e480bf017ca00845d077d119605e82b90f5904de5d880f1117e144409b95c5021a1194231940107ce110230ec6152e8e0b5c16e87772e8e608435897f9019a56ea30ac0bd24b9172e64a84b886a31c7c308433986a20ce22e1c8dd0ee9161e220957f0a0a0ecca0e44cd8eea1d8437d4473806e174c211915e889b49f4449433981ca190a196c4652b890c1e1a4878485f301140b584e901b10b96106953e85c30c241878b0a83ef0a148438309061e27120eec023004e475c37c8a8c82f3203456040cd86e61aac06683730212043425e81dd2e8e15ec55c8ac91a6a03dc01191cd12624b2cb6c817903ee1f4427582e10e9907de23981f722a905e656481792f1e109a0bccab92e8e03dc0118ac91a6a24c4b6c8415017a1a1c3e884eb036e06d40d18d1305ba179c45187ed03b62a02066c5c305f20c1c1b9810d2e8e03dc0848023017a15ec1a384bd30421e1430a82dd05ca081c226820b02f203342758a1309fa140c286850f056206dc0da86dd0096154c30385eb12821ba41968471085e0ce4c5383459b7a387c0588cf4867302f417d83650fee48bc19c89f515264a0c6de809516490cb6337846d07fa31aa17cc30706e65d1c05e85c3068e12f4c10878505f2113427e850f13150be605e8373060e5d1c2e1834730421e1425e81a92ff2043417c832d0daa1332196c0bd0f0a1c9a17cd74701ee0be4393874309990c1e1b9810d2e8e03dc0848217041a08642c3832d099a172c2e181ef068a0c1a2e5c373017a172a30ac7850d4d172e0ee81448b0f0dccba38217041a03dc3a182f90daa16ac10c832d2e96170c98381dd25110cb610685c30d4e077605e83730f0a1bd45f3810d2e8e03dc0849237069612f410682190d2e4b2cbac81ef21e24c1c45997a3157213f40ee872b0f0e5fe425a96970dfe1d4457341dd817a06a40da81dd05a212cc870858703d20cb20eec0f700465aa4508804b072e10bc2e5861503d2077230acc6b0659172e2e58d4b18fe02c46ed45cb83ba076c80682751c99170e1b986aa8ac30f242b041dd8b4a09d468d81dd1a2916966b581dd1b75161e6a38dad03ba358a2c2c57529d9160e1028b0d12ed15fe47386428adb0dbc2aac1090aaa1c540ac8b0d0e36043c0838dc50bca2ae444386ec8aab042438c87150e3608040f981fd044a0b045cd8f171a723c447608e9f173a48940c8819d1d5a31bc03192928a675cd422296a1081657fa273c8e7055d12f60ac8a9a895f18ec3a3435d80461ba4375835d077a171223ecfef03b63662225d47b080210766928d8c84b7107463b8c8304b631ca20ec41d195e09c4653441d84ae097c668441797fe300c34e8c008733368c6cf869d1b410d6e7708ef503ce3a4219ac61d0b8908b64c7958b004d01763a0834b21de0174b8842298faa1f5c400879f071a454c6bf4179817a22ea0acc22d045203bc58a822d045203bc074817902b23084143c565243105660ac80ef045a23bc114417982b203bc0748229045e08b41438179028a353a143c0ef01d208a4117822d082e0a1a0bcc0e5089905660ac8179045203a4bcf4295b0ba27520acc229045e0c3c181830902b22afa0bcc295045a08a407780e902b21b2c9b78ae308821a6c0b28be9300a5fc461081790b560cd400797cb083a092c569415981de03a4114822d054a056461083412ba63bb21abc0f112450a961a495a6852b1b1c365822d045203bc571822f17d227e4c02830f0612549c1fc89dc847f37245d840ef81de1594074877f147e4bc2077c0e904521554152835b01d208a4117869b041a) (q (ReplayFast.packedGroup 6 0x16843e38dcf04323c4a02ec0050ad6043408780e1001207f405e805d00f24f2411881b509163b5c74a82691c590176004822500ba02f400285690ad604340878009024e038429c853703fa041c129871506e21c3439087eb051e1444be383df0482056416840e1800a098408780e084c300240938005001207f402e8107021a15ac2b487150376094e754826081c300240fe805d0c220384129837102b200240fe805d017a041c0a280050ad615a41308cab0a7a1e14142960f0d4612ccc484261817a1b940ac837881c3002409340079956320434e848f1d3100160ac80bd00ba0514070800903fa07cc10081070f0a0a7c1308415000e031c87c8127233a09ec146965d000a3a2474c8d1f1d2e3a1c6e38081299617cca664005857600146918d3119f65eac6904005806a5e9c75d8ea1032217cc00292ce85773c3c75e8d331d5606442cf4007800e098420a829f01c202f438a805d028a00240fe81f30402244c15d803510ba5e9c765825f1e290aee00481fd017a1c5402e8145122607cc1008e891d320204a658009040202f402e814503fa3a640838e970b9207cc74486351d3a2e3448984150f0a15e43ea87d910021e4432c94c90ba211ec74d8e930cfa1d94217914e800f098420a829f01c202f438a878500ba051400481fd03e6080401181072566101c15f8471093611144898047024e089419e8697010a5b3c1b880791d8e23d413d86e50752171c15d8e891d323a5c74d8e8b1d3a020431a85f1059a1b4400342bb806a2174bd38be084c30a7c07080bd0e2a1e1402e8145001207f40f9810705760afc13084b7091619f2130c00901c202f43c28715053e041c0f981fd00ba051415d82bf017a1c84386878500ba05140048023020e089419e957b0d2e02941b8978904221d842bf826126890afe06390f9024e583c8ce42bb840202f416884b30cfa3c1c75c8e951a5e049c8ce828d26aa489214fc0bd0f0a15e407087210e1a1c5402e8145001207f410087eb04a60dc414781271762044caa285110a9e583c2d2844305a20902129c0090449090678587351d290386004822501c108a6238844106f903860048127017a0174004814502b21e140fe81f30402008c114829f056a0d3c07082532bca08440c0854d0aa21cf4aa2808d300223d493d83b90dc9038605e81590f0a002410081f303fa01740a2829f056a0d3c37a81070eca084c12080e0853f5c8c76d4229817a05643c286f50af20174004814503fa07cc10081071d520844aa582130a9215342a8873d2a8a0234c0087590e260a7c11482ab807e35da14fc023017a0ad415c818109de23d423242538012049c05e8785056a1be40fe805d020e3aa4aea87670482600415580db12d601745034241894609049b888af0dd2033c129424189460ad437c82410daa29fc39580cf0a3e094e4a580d3110508a66938ed91d623a3462e819d244a3b6a004c159001104de08784b91ab61b8491840318b9a1582004c0bd2e8e1e1401898210dea03dc02e8023041a1a44bac813700122ae40a68d45067e12f2004c0bd2e8e1e1401898210432083406695bb001234cc6e794b90162588a09bc0cd2e8e03dc05e81130ad62b2409b4031ae8e02f401886c3060d00c6ba380bd060e00c4bc7974705b2017405e86cb088204de0a2845880635d1c16c803105ae1c5415f813680635d1c16c82d71aea041c018825104a60d4204bc0d5303d00163de87c323061e7c0b98005012d04c627f84bf0675037663e819b0b6901ee8c883ae80bb056402e80bd0f0a15ec011810701e201ecba382010262043406e8471045213f4281850d025a0ee42a9829f24f21104205897d072e31aa14fc47105a2122c41283f5008647a2114c0bd0f0a017407892fa81bb037405e878500ba01ecba3822481bb02f43c2805d05b604c4084807b2e8e080407886f50046041c15a83710ec60d4cae284fd117e1cacc1d81f31caa0a7c06e887f096612d4a5d8083082a5aa41e087d712fa1e7c0148397012e08a46c185cf1a7d04c605e878500ba0d4cb8840df9b5a36ac34e8dae810f14ec2b5957880f7049c1a580cd287d017603d8133025602f43c28023020e021c2a68be70402017406f84b5096e0ffc95e80472a45037e09980df0256008c05e8131287a09841ff84b32a8a0e4c06c4261808e5512098c2010a9a008c05e83e52a4612cc1ff803f2a89017605e8785010e1d9403d8be70402017409581071e0e3c14784869d0509021e03d8133017a1e1437a82190ee9017603d81330262037c095850d09fa02f43c286f5004611c41dc877504c20b44043856b2e8e087c02e889d15720aea130c4710046041c05e88f707fe122c1309452810f080423881310256008c05e82d10ad60aec221808712090ee623880bd0f0a15343b28be708ce08048c782d084c301c4adf407b817a1e1403d83532cdd01ee05e878506a602f43c286f50ec603c405e87850b0e0ee41e990e5021a1184ba386f5093e01ec3ba98410e261c8429284b503fa1bfa03dc57b017a1e1407885872e8e08041dc90e5021a0f4c230849f08c61bd401187650aa613dc2608bb104c212cc25a88e500f509862bd80bd0f0a1d942a984bf17a2110c5c1826104ba094c38a95311745118e37a80bd0a8e1534288877508c61c4c39085252d4212d48b586fe88c3) (ReplayFast.packedGroup 6 0x334002825e8453080422080bd11e1034e0ac8229019a08040dc8227000a21f403c83c107d6110472080d304bf097c80240d3817a13bc16880d3015a290424c845a84bf020486690bb230e532a114c0cd04025e2c0dc8005017a156c43e807907820fac11490cd219e42ec8128801200a1f545448e18824703340028f3f0246404c3f680c704d63f847128abb09d1095695082fa846f06bca5f41f3867a5422075c0050d064544ba740cd83e60334075836f120103ae066863f2e8e0bc40ac8ac0819b03ac1788255000a03ac07482dd019a08dc2b688c6846f03a40668237000a03ac16c820d21fe095416e83b084ab001407582d9041a43fc10580e9046e1b7417182dd017a5e3cc1d8b0d035606a48ee8229019a3c944d7825e846f03ac1b9836f05ba08ac5f4833a81d75d1c12a823706e6082c1068ae101d203ac2b5832303aa23cc28f8571004602f4221844509aa0e4c08992a711a10c8e044938302261354a034255ae8e0dcc1b3820b041a2b84011800508a21dc44c2930309f603a429e8bab01d64e0c221839511fd08de1b784930ef6001412a88a701d203ac2b5875d046d09561b7849304a90c4601180051036147c19a42f182b20bc4093800505ba03341b642f1862200141bc425f9bfa362c0588cc280bf0014a8484eb0e36049c11380f10b020af4113829f0672017a123c0051af2354412e8d1c827f049c11380050212089412f8bbf027e467416088c6827f0894084825f177e001409f8719048e0faca9384b906d9091e0848225027e097c38c8bbf0782080400282471e2e34e474f836d1e060a34211966301f104fe37c82250212097c5df8525024e001409f42478df20894084825f177e14940938005048e04fe09f8728848f0424112825f07b21be45df8525024e089c0028719048e1f94178858518390bc600282250212097c5df871906d9097e12f8525044e008c00282fb11e60bc419185550e590c8e285892f0bd658c217dc00508250bc651a825f844e00140868ed10aaa5762123c2c1084a017a02bc03f044e01cc03c8a3500ae56c437a810d821a091c1008005041e07f40f98215042e089416082b520be41947ab8fa11b163f846fe906703223c9a123c1270ad2147c00286f3048d043609385690a3e0014379810d048f1be4567872d0e4a2f0402f8127000a02f42b681451d3e6004b9b410d824e15a428f80050de6080401180bd048e043485890af20620b5c34d86a3215a07f47b6834b1cee097c16080d501ae42d40da84d50a650436093810d05af0564142410d821a0b5c4d2831f13250b5e4ca810d821a0ca44e3410d817a0bec51782b306461dbc4ff405f82b2017c38c86f9021a039407887c1053f0394149821102790a560028bd9175a09745c4410d8562039413d86d505162ec4226828d0fba45440079577001e5664086857b0a2203c400282fb019a080414a83c1256261ac16b829f1f82434c86a8f011f010a7e14f8f891e563e1c21e869d264d0a7e0ce963f0f7a1f148c1882f300e18647e1869d1f890a562bd829f05ae290c14a8a850e760c7c8fb8f6d1f6242bc37785cf2f190b5e61a8cf7192e32146798cf50d3a184a02fc0e50df203c42bd8005017a1c9416b9747040205641a6813d05e22ec460e93ff00be1174220833f0c5e122c2f1864c867f08042208005017a4ac416881fd0c990bc607880e5027a1be410882ae85af0394b37828b000a1be439282d702d701140b542e19d023a0c34e8e7c83ef1be419f417f85c2478425e852311360ffc0d4817f0b2605640d6820d017a07da170c0bd05c21a2c2c98b5685c302f40ac91e104162c6c25e818b041a081c17880230a120b84536888d0c5a06dc5888b7513a211ac388870b081a2b8419f8933314e0acc2e042f1a3c202f4c3183b9084e12f4103820d0416062c58d8b570b2614241708a6d111a18b4b0942e182b2478405e80b305c20bc2213c3b90ac6056405e978f084e11142c98b1887730ee48f0852311360ffa225c6f92bd90ffe25e97f9035223041bc417f88c611841ff821d23c2008c05e8565266a2ae4088811728ae41e411c80f52266112c54d86f902fe23d4b6c892888c711841ff89fc88c302f41ff97eb017a5ff222cc111144e045a217c5e51b710ffe1ff91ed040e478425e8023017a159410d842f085a045ca2b80f5224e0752217c5650a4602f42ba87110e0a06ec897811118d2045a1ffd1e102b20824106820b097a148c05e978f03f252e42b28d490b2e2b6c5cc85ab2a3e4b6c09b850b048211bcbe084b087a72acc52843b9817a1a2a1bed36f19b607ac0f08d6286f306b4bf74311824e0c4425e40138a0a004a1b8c0051e2d0d46002843d19120d4412e81911cf90a9e153807886a3322412e8e45033a312a1a5c00511bd0cf608488c686770014463432d800a205c21e938704ea067462943079e5609d47e342d7821200141b642bf80be144215dc15901990a7e196851084c317743204025804a335c84f83c9214900960128cd507964282012c3c50049094e5708d00848360bc5704137a266045a002c167000903860709342821f02bc083c5772dad03860658f2480bb15ac5644009a25e04da002c159000a002429e80bd0f0a1bd4aa5400980ba0014086800903fa07cc10081071e1e3af46998e991d5600d40c892cf0f7a)))) (q (q (ReplayFast.packedGroup 6 0x48c2719045126609a48138e6f22a200fc0e881dc824700140934105800a04140918ccd07ca06d403c412782ce4262091c005022702c46ca4105800a3654082810d81623332084c3c105a5041600290451ec20f94134893305a639ba075c0051c0a3654059908481d3411438f80cc81c3081c7d440dd8bbe2a2a069c0051dd1033600290988197001418586e72111030642d82eb05da1d3205ec0230b89029e280813080eb00147734063800a494202ec0050859015e002868a8073001400180210057403c0f58d6c8043077c59a401381ba31f400987e718e9004e0ce8908801332f465b842318510016066800902fa00241b780130012089c06680050071004e004822700ae2c52004c0130212001469c80a70026042401080cd000a02f43538009027e3c6a004c005002604240108f1b002600140848f03000a004c06680a7017a1a9c03a81090ba6108c0048b2b01023b02004c0050026033405380bd0d4e017442d8009005601d406783c9078e018c79f8fd12012094438c8fe080c7108c040863522a611cc3ce879b1002458c422813b2e9100260028013019a029c05e86a70042002467c8c85027e00d403140bd818207f203ac075014f01742724075802604241b84013818207f400940638402002406680051946034c67a401d87924022009c0c1040200740108009019a0014009901319f23e2c6e084eb21b601d47e3818f2449004e00480050026091c0658063190a3cac10880b104bd018e06580c10026091c0028bdb052a02f40828201003a017400480e103460b0438c82930e3639dc14f821100c6097c0538213131228a417080b10f4d03860028f9704ba391a065c0c10026091c100800502da03a40708e77042a097c0658009000a02c464240e184020024066800501963cfc6428f871e960144166828322f5032e065922501c103a6009801d00121c641a840e1800a23b2065c0cd000a0cba009c0bd020a0304100801d00ba002406680052c320a440658f3f1aa232145d78f870056004c2f597a708463dc2065c01d00ba586414880bd020a03041008009019a00140658ca316a230d467a8013006a17ac069c5272f4d032e066801d00ba58641468f1d22a202fc148827b017a04140608201000a032c7c98bb71f8635642ea80130bbe17ac7e08fb3033a108c55e40138daa48f4b358023000a1bb438c810d2256004cbab40cb805e030410080cd000a01440c780cb201e36f4040816f0f9220fc2d1878a8197063c02880c129c623aa05ec0c104020074010805d0012001478d8f1718de3a7cba785d52c32038413d828d0bbe3ab454f8f10803b0174ba3820101960024066800503fa00747278c531c863a044a18d1c803b00140fe80cb001209a46a88c85003a02c46ee401d83fa0014a84805d23a24544007801d017a5862065c021000a41a406081fd000a362c0048cc300ba5424b0c9151003a003c0588dfd017b0854108832a80430174ba38021017a042400281fd1cc902f601086dd000a07f444f4021818207f406082010dba0014065810909d6008403ac1a32345008636e80c10402032c002810909d603343f6802100ba1f9400480bd00ea160413d828f0522034c196818f175e35447c3802b2f4e1054211841f1ee219341f386c9096d034e028816f0f921efc41f80d30bb25282069cd5129363e1a065c05d0012033400286831d3e3b041b68f17233a34e414696632449030602e974680eb001403a8e4680bb0334002812700ba030408485ac818300140608127019a393c02e8e4303b6347202ec0c1024e03dc00480cd000a032c7278c531a3a2e2c09281e31d0202dc2f48e7b0d8a017468940cb824e03340028109040604d2018ccf5217e434c6de80311f85030609382bb0196033c09380f7022615ac06040cb824e033400282bb026903060748ac880eb0014183405f833e434a02bc23303f500860048005190a314c13a8cf880135e2c02b8009000a362c5b78021019a3544135826904a2370468e8d79018e454402f86a7024d017e40685e5045205e2010c00900ae03340118005044e2dbc6c5978b1aa20084135826904a235346e08d1d2d56031c06591511156223c0fd403986e604d2004c00900ae00140da836f00720104b44895f046e3e542d582d505f6049cc0594a280730dbc02b8009000a34745b780cd1aa2091c13a8dc10daa032c01c80c10d4d00e602b8009048e001468e8d5104ea370401c836f036a00146a882c10e3209ec1468db71ab208ec2f994b7259d00261b7805700be15b400281b505821be400495491aa25a249db801705f1002637c945f007e0a3c9fc851f0011017e0028b6e80af0014069812303e606d402f8109173a015a02fc05f02465e2c0f981b504aa089c00280bd024e1c2438d8585028a113c075800f1aed017e091978b03e60954069857b05b201d402f42d9836a015a12fc00509d907cebc5800504be07ca09fc13f05a5097e12a812300eb001409391512c32005c00780732fc601d212ac123044e034c12f81b504a9097ebc580050de108a6188934282470564002978b019a1a9c5e480d3045206d412f8179024647440ed81091d3d097e002978b019a1a9c11481b503f508a646184bc81a75e2c066800501a61a9c0dc86bf1e9207ec25e40d38372034c359887d00f20f041f582290402) (q (ReplayFast.packedGroup 6 0x1a16002902e8d070014aa6467f800a233233ec005236d14260028508862b001418a42e7800a0b9a33cc00527bd19de00293dc89e700142794267800a099a337c00516310a5e00282968cdb0014a9242cf800a0b3a32ec0051789196e00295a68cb300145114657800a34ea326c0050ef91076002841c8c930014a204643800a533a320c00525ad18be0028dca8c5700144c34629800a60ba311c0051119187600294568c33001453d4617800a494a30ac0051c55184e00295128c23001493a4601800a3ad210dc0050435175600297be8ba70014be045d1800a23f22e5c0051cb1171e00290868b830014b9945b5800a318a2d6c0052e29169600296788b470014ae945a1800a56122c4c0052755161e002968c8b0b0014b2c4369800a0da22bfc0051f9d15c600292628adb001458f4561800a521a2aac0051a7914ce00294888a63001499c4527800a515228cc0050cb513ee002872e89eb001446944ef800a2312276c00510c513ae0028d5489d3001479044e5800a2d8226ec00516bd13360028d92897300147d344b7800a3662258c0052111128e002907e893f00146c74493800a37fa247c005207d122e002906a88ff0014840447b800a331a232c0051fc9118e002902088c30014771445d800a3e8a22dc00520ed11460028e00889f001483e444d800a333a216c005211d10a60028d96884f001484d4425800a3baa20fc0051f550ffe0028f4287cf00147b343c7800a3d8a1dcc0051e610ec60028d4086e700147ad4371800a31da1b7c0051a310db60028e4a86d700147344367800a35c21a8c00520450d3e0028bec86970014836433f800a2fe219ec0051ce50cee0028c4e867300146534335800a39aa199c00516890cbe0028bf6865b00145a34117800a045a08cc00502310446002811085eb001417a42f3800a0bca194c00519890c8e0029082862300146654307800a4242181c00520850bee0028cd085f300147b242f7800a3e92178c0051b210bbe0028c2a85d7001469442e3800a3d72170c0051cd90b760028dde85b3001464642d5800a317a15dc00520810ade0028e02854f0014682429f800a0bda14ac00505dd0a4e0028fe6852300147c7428f800a3fa2141c0051abd09960028ff084bf001464d425d800a30fa12ac0051af5091e0028cb28477001481e4237800a366a119c005211508a60029092840b00147d64203800a412a100c00519a507f6002909c83f7001477741f3800a38220f5c30f06062b620eec167000a2adc0028167044e2aac4da41b3800a20a46214197856e266a0bec40b2bad05e60028eec82eb2eec52b84cc82df0014772416d800a00b4a2081df16a9000e0028002828f0014a45414381ea5aa209fc0051be904ee6408cef312104d61de851100c2181a093c005024e3d3c1328f5c824f001413795f48247001419941138b9e06448e340e9800a4e349d540e1858e0a048bd40318be6451c3c7882d259d00ae1138031040e00aa018c00514aa00c202fccf521a6065c7e14031844e137401888d503d6017c67a4031844e00c40f58da91b6e30d46ac80510a3234e40a1836b1b49034e00285891ecd03361a7857e80f300146aa81e31f1d00ee01a92ce8067212430b4001800a049c0028001212a033400280d31b2a00cc7d48001212a02cc02980b1210a333407081f1035606cc84682170be603a46b480791f2a05d41e083e509ea005c83d803700761ff48c1817704f60b0201dc0051f2a425c01d838f1cde130c71240e9800a000484a81b3211a17cc7f5804100a62fbc5f881730f9220fc9f882c31f9e407cabb8e6f212e09b482294a700f20fbc16086f9054d03860028001119a4252069c0050002425425e80d3199a06ac46640d3800a365400090950162033610c8e04806700140008213212900060028033199a000484280b71b2900ce01980cd01c100ce0028001210a03a40708d95006602dc66681f1027e01540ba82151fd6411483886370102070c10887d51f521e3ca5e4033800a3654000908501663812000c00501c200040f88033199a03360d5816c806700140008d95041604d2000c00501d203847f58001035606b40d08ccd211a3ea4402811329821f3c417803320f6173409d4033af1e0382000c005024618dc25e8d950102070c3ea87d70f1e1e7c0a38ccd000244f400280d3024603340a38ccd0c6e038425e8d950102070c3ea884d0b2603a4a4e93c90dc641ec1e0908d0b9a2f1a000c00501d200040198037296239bc83d8fa907ca5e6a0a3c005097a36540898fa9042204d60588e0482270014074929d01023652074c00501d238146ca80b3210a00140c58113024612f40748e0501c207c47f58a890faa1e3c0208073009a01647d485f502ee09ec43e908d058235a2089c00501d238140898ccc81d300140a38ccd026a08447d4819301d104d60028147199a42340cb813482db048c25e414781c2062c54e413f800a17d409a413b8792185a09ac2111f5104c6105810d800a0812036d4c10f9a1e5c31b805100da11fc24b87e081c3001421480e0820b1be428840eb85864542070c0051c0a3654075810d01c20fc456640e1800a08147b0908d020a06440704105800a36540868005040a081c002810520f60dfc7b0908d1b2a00d403f8205028e3ea402994b30f921efc3c592cf017e) (ReplayFast.packedGroup 6 0x7a4bc78370874305ec17780b304b905ee05a80b7054d01ee674864908a101b621481e9078d01a64248543097605642f38ac9250e19a421b843b07260e8431d864102f615e403d810315b60484353806900d905ee0ac8ac9086e19042f386690c76150c1d0843b103212f425d87df0aea443c03d88d1020605ec26d978f0e221c540dd484982b221222a1c1590bce150c8b583a9074600a40238437087610cc6dc806c86db125c674822f8c92125c228406d8242158435383cb1a6a2ef40eb83832f7608bc37287990472062c425806d05230a440ed84ea80db01b4134836c90970ee403684e88a8705642a1843715911eeeabc862f0b26051a324c0b501620bc22a1c5e702b217a421d85431b7219222a1c5490a861544689464982b217a4001884b0f761922425c39701ea03cc40c91bb2f8612f2324d78f0c9246421fdc3fb024121262f38db890871d0407b874c895312a40904461abf60482227c69d089a107c3ca844e85ab0b5403a83c908c1210654b84cc907b14e408b46c18d821d8a41dd53f0ec520b602888298be60644a1d48258922121453448218af21d8a40ec6f50ec5206e24782bb07860c0a40bc44d089e0f24216481385b211741e484b885370fe414d8120901b05646dc48059b9a02c469547f7879204823f6c1c90b051fae25d98928fcf00b45fe82c7069d1f961a9820b041a4eca037c06f02411f8e0ff84408fbf1d8c00143b3876604823eec27509611c0638086628fb75f1c09045bb8ca216ea290c52102411dceb9f812084fb32fc6568cdd089a09f416283590ee51f6642a90548d3f41540c68fb489c71a7c13f40218042138a1e7c021079d144e01085128faf0084a7c468980421a220c3c021030d022e010808a8803008420047d1804220ea0bac02102e91f2e0108a208f8b0084a3d47c18042215a3dfc021314d141e01085068f770084a6e44bd804212f23dcc02115491eb60108aea8f4f008457647a180422bf23cec02113791e460108af68f1300845814787804226fa3c2c02115f51e060108a028eff0084530477d804226ea3bdc02113891de601089948eef00844e3477380422a623b7c021134d1d8e01087848eb700845874759804228e23aac02112a50d560108354885732ac0ce842a8b0f161c8684701af1e03ba35dc52521d11a7e25d8d6122d519d62a585450aa203dc35d4581804216022f4c159159116ee18680008a570fe409045298b2633ca278c40709db4de409044d999d2335c1628ca889071d4c63d42b399b20c441638ca08483183455e42358bd2199a090c159050a048411a8835048226a211ac759046a0acc090821d139e1d644e98559061a4a32120c1210482120cc2389ce89071d6411a831b09060bf4b1a44838eb208d42958529267509063ac82350636136424189cf147a156412044d98242136410e89ce89b31d643c08235846a265a241c21d024108d611a81218242275211ac483043a08d44aa4483843a274c3808759139e24944d496030ce620d4b7b84d913951206325810c846b0b6c04c87590906273cc4689cb209203c4276876306ca0ac41089506824308d401089d302b21d5c3c281210eb20c5e18581fa846b048411a89d3062e1d644d497dd12a90c5e83c802111f600840ac87570f0a04840fd41458602000a090c7590b760b5c3b98341062e0c940a2848102420d8c3aa87f1154244d490089d30e622dc43ad830b0a5613c434f95da82431d6415c896d2e36089406d812113a5120618b87590ede1d7a0a2c021062e04740a243178ee616ec16b89d30eee273c2ac83171396255433a848111b249f218bc021062d1dde0a089548ee71d644cb92e513a51dbe3ac830b13a5120e4e784832e76272a2ddc7590b7605044e7876313520c7cb5c89d28ec720843ac45bb92aa26a42dd87588ec313fc2a393fd17f91d7649c92c88eb300844dc475580420c2411d82bd09791d4e2c98200867b1d4c19e472f8e5e1c4a3a9c27503f91d46007874fa2a217023a3c02112d51cee29184128d271a4c0b442c1804203c496082c088270084209473781e225f239ac02102891cbe138826f1d091c4e7c583e704e6390a050c0a10396442a33bc0210ad619da277c0210e250ad607b84ee8407008415a82c104051c4e0a285708dff00844e043778ad20462198c02105690906180963484570084160422780460054006940709e907762a7811882cf14f42a881168043059c11583770042089c6e281dd01ee15c46a6422f8b525d32115c22f03ba00841138167066203dc3268057282619a2015c00104521a742134021804208ac718402182ce089ca5c80032ff25e3c010802a800b0014120429b800a0a6a37ec00529291bee0028a44826f001409b4459800a116211fc005047d046e002811a8b0700142c146f1800a488a377c005171d1b96002881c8dc300146da44c5800a1312368c0051771096e002825a8473001411c437d800a0df208fc005023d1b360028bc286b700141ad447d800a11f2143c005050d1b1e0029174854b001415244d7800a135a1c1c00507051b0e0028c788d77001459346b9800a222235bc00513cd1ace0028b1a84ef001413b46b1800a2a42357c00516e91aae0028a6c8d4f00148794693800a3522348c00514551a3e0028a088d1b0014525468b800a33aa343c0051459))) (q (ReplayFast.packedGroup 6 0x67422942a789fe5732148c4830c5d0a3e3168120850712b40904281894e0482136cda52d5a383a135c26b185a02cc620426b816a02dc68342699c1636740588cd68293143c286814884bb039c27a42438a8a0462093c127048638f413183348487049c72f4239877e06447db869d1f71080664f83c3079632720f4d0011ffa0f1465041db87860f2463d41c7868235120ddc0f515064e444c187c4834f201463041a3886e59ea089c3f9022604820adc15b0465066686483c92175064e67a83c9217d05fe281987082f705ec7918f7b03261c7c7a7417b8332063c7dd871f1f35044e01c817b0226077c64f417b82f60c8a0b9c173064505ee6d581df200105ce7b981e51b55052610694f48227369c6188dab01fb0fe43fb40d189420482060c9f7060226c205fcac900ad027e389872f0679025607b88cf271e4f62047c5fb0bee11b2043c0f7053d0096012852a80ff58c4090407d86360c9c3c04079941a0c04500406d8af2210a034c51f0fa623d201cc03900da021c31f815900f212f41038c59037500e6043807f00fa01a401c84bd01a202c404a81b703460b748ca82b6810f01f4034807f00f202c4377407f80fa01b4034803900f2082c1088219042a1b9420e84bd012a062c03f81db052211948ca94c10c861f240db87ff047209ac49f847d04a2130c455855480ff062c0478f1d185e0dcc1dc84e906fe18dc02885f529821f2441f878b038e02fc16182cd07fe01fc41586cf049501fe2eb915105f101f604382a70422021c1538039093e01e41d8806909d6063c03e84cd07920864214807f298101f60348079076213ac0c7805100da021c153820b050600e424f84dd09ca05642ee8219085217d431b81730f9220fc10a84bd036e0954135826904a212dc1b7836710b64fd41618527088e580c0e3807d013e14cc5648d130fbe1c1c07e849d1229027e0c78a3108f212443f040878072127c03c83b100da056403480990c9212f40438121079213343cc81b704aa177426e84e504d609a41288023096e0dbc1b3885b0daa4fd41a0809f044618e42fb85c4813f0304a824087897a0f0431684bd031601a401c849f00f20ec42ed84cd010e1ff44019183109e05242758213178e10a2043c06d00d200e403c8159093e0ec425e84cd010e12dc2f2864901322c1420a95bd2eaa1ab431e87ba810f062c1358255034613aca55807f8f9e20bc089406d80d201e4086806d0a12082c0bd406d80f201a4036810d0162082c359406d813e00e403c800100fe0564034817f010e0f041d8810d000212f40c581a7041a082c275806d0d6601442a182432981021e0ac817f00f2043401c934b041a082c043417f80f205fc086409f80f2043404f837d007201e40348001021a05640f4409f80f201a401c800100fe027c08641e9840e080204fc207050101fe24f81e906e501e603c8069013e13ac01c849f097a062c0d684cd02920f242f985cd294901e6034809f00f20974bfc803905a6204c01c84bd00d6023c0d482eb00fe0adc181828f0432085440b863729821f2441f81c705861b345918add05c209b418342eb807212f40d4808f079205240688493091e1f242328219042a20fc40b848b0c6e071c16182cd08c62c8c56e836b04da128a169c4bd03160254169845d05ba12e42e68219160a107c40185f130110b4e25e818b00a20b4c15b8219085a53043e6879730062c8c17042d380a212f40c58095029246543e6879730062c8c1b5425d816201a203cc069013e00e4bfc800100f20a6c0ac825d0403080425e820d04160a0421482a7099a13ac34e804f0a850a06105807f01621e5416e425d80725fe403c809f00d2082c1be807f01620254249919505b9080624f80d18162082c249407f8162082c15b4079aff200e400080d1013e01e4034879500fd034624f81e308c9027e0d084bc80ff0a3c0f184cc80d30bbc034825f01021a9c378803908f612f404a818b035a06840d4831105b2091c2f9809f04ba086410a844d065218dc14091690f9220fc3ff81c7058601fc341409f80d21a9c25e81ad0622068416c85f3007211ec2e6818b05de025412f808102961bc41bf80372272014c3e487ff0f160e4459180d080ff2c8c56e833b23260bea034c2ef065a0ccc169820b0c7e09740348c07097a02cc0d681b719d20dc4123826b04d2094417d833b01820ce2034c4bd031600e423d83110b9a0b4c177820b04ba01fc01b80950c5e081c16c80690f921ffc1c683c1040200e414d86c50622062c10382d900d21f343d1820b04ba014c2c984b50892027c08e873481a3034419d42d385de00e4000820705b20b4c18884bd03160834105844f13420972169c1e92ff20dc2034c20b2956097201cc06905a600e4378820b0c5e0e843a9807a80730b4c034803909b60f1c17882370b260baa26dc03905a60df6105862f074201ec2c98236807302dc058803905a6082c317807b0b2607ca01cc0b700d200040f182d32e0a0df42c9803885a701a4169978f02190f1e00084bd021a068403c81ad08e205ec05b8219099a10a42e3886085a7056425e80690002081c106820b074201ec1e384db0162013c21484eb0a861a7426681ad036e0f8c1d886af04d209ac1b782d3096d150e319818b27d6112425a862d1081136e034978f0d650f1e034800105de) (q (ReplayFast.packedGroup 6 0x3c406a80d700462482045c067092e08bc13482c500fb37cc0588d7280d3057c09a870100fa1d8c41084cf0dee035c06a85670976008c03487d30d0a05f439a8767025624ea03ec5a702be04d438085b1011619a40ff815f026a1c042d885a70cd208940af81350e02087403e8567093e040c1da97fb20f215d42d384cf0b622a1c37b866906ce10cc06b84bb004608ac215808d11ea0f4c47384a4811b0a140e7808d014a060c63d989130ba1d1c4b8981b1295022e0af81350e021bdc2d885a70cd20a142678367086601f406b85670976192c2d980230c1217ec2fb88e30e3e4b548c6835d0aea127c10e91250856040c1da97fb0116239c0e7808d01321aa463d886530ba01ac505897086bb057c09a87010dee12ec26780d7004616c42d38669104217ec219835d02ce1cd40fa88ac86bb4e3c081816e826b01f4b7340c9a1a23eec67690cf078a3dea03ec0d70ace12ec01184d109aa1bdc21f92ff0cde23d41de898100fa1c44c1c873480fb135497f802301ae16c42b3843f0a82057c47a835d11ce032425d86f709a20ef44c08061225e198409a840b231a08ac0098967041a085c043802500fa0faa205c14d0449057e2d985a702be1bb42b392ad0882135408c415f8882057c2d9840b004616c4471415f89d25e3c205815f0b62169c35d81a9150d13a60ac828509d213ae28486230cfe1aaa274c2250817056425e844122fe04348c792ad0b66008ca1585890a8e150420580470412082c1068207039225f4ada80470b4e1bdc35d953f09ce13a4200894504d113a602385a70c0e04d412f88f50721139670b8e130d3a385226fc73508b1032601180c911ce475a22fc6b508be0e5226ec5930cdd136e1d980d1077e0864c3444d786920faa266c52107660f1a25cc83507d512de01f97e8896b0d1c32b44ad83920faa253c20b2b32010408644a38d7a17f445e44a1984e02cc61d449f822219c4135c04708b109a6135826889371bd439597e90475124e0da866c891f1b2c3b198830dea0e5411d872a89172ae450c96d88907097c0904199892e066223ec2c307c111ee1f587fb060a1dea23cc4fd0a1a0dfa23ac23b06fd11a62fb88bc88cb0b5c0b78497092212642cd848508ca2c741d9866f274a106a232c46503f605bc5e5856b024634e4337841b07d61a1421f80b7041631bc760805506720b1c05793fd1df511962cd81fb02de0564142849903d603dc2b88ac915263c5a231c3bf08bb0ecc9d34453917a17ec2fb92d482df3c34070c0e11d2a05bc13882631e161c5476b4315adbe1d8a0efc319058e196c1f5419f858e0faa07ec2b7225e0482070c3151d7205bc07081df1a5d038607081ab062a3ae40ff8f070c6a34bc040816f0222595c785874908e645fc77e40e183fe3c1c18a8eb902de31942298ed708ba3c1407e819f22fe08c40d082851d4e1a740288f0901c2085c778445d835a1a4a229c45301fa05ac0884453835245fa07ecf0518ca03f477e431588a60c5416b44538d7207240fa8225041a05647838f09050a224434e8f050e3e185218ac69b03e20c540fc8f06889f1a7416b444787d610f617e83050efd10b62b285210b2d10ae897807688531d2478d441f86020faa20ec60107ff0a541f542438a6e090a1fed4630766566403984690a8e44ba0eec53b03b90fe632782d687ef093c08c43f585021dca1dfc407077d0fce19d851087e3157499b43ef80d6125c2948c7a87d70fac16b43ed847661021f5c9b507d608741f6876f06160fcc4d583f1136e0fbc399981b135a4694203849d0ce6085423543f38ede26dc1f7978487e326dc83c895107de1dbcc0d875f135a202c3398491092e26ac1d9986887df1dbc19283eda0f225421f5c76f13621ec415c8969044a15643b793e1106e21a441991e5061658d418c84990ca253ecb6e96d10ce61cc4a9f89b687d31a6c3ef43e587920fea1f1c66305090f86289803887bf14e42a5811887bb0ecc1bf43db876611b21ecc5572c0d0f5e39a811087a712ec03443cb84760ecc09043c7824255041be43c58bb21eda1e0c40b01410efe1d9846882f705ec34043b98fb214aa070c1e101c10b9610482e4876f1414c35435f86be00e2127c545049d01e603c87808183030437f43b58aea1faa1d8c06708550ea63358246874b14fc33a43a387a61d6a0f1c1e32f4d0b9e26f80388117022c173439d929e08da018c191006105f62b5817c873716dc26b43978aae11d2046c0f501190e561e084b487270f041d1439187820ea21c6c3c1074904861fe812086ff0fd4090437d87ee04821b9c39b02410dc624d812086df0f8c090436b87ca04821b3c39302410cf61cb812086770f7c090433987b60482196c3d902410ca61eb812080e301c40904327872a0482186c39d02410c1e30f812086070fcc09042fb8c4a048217cc3ed02410bbe1ee812085d70fac09042e187e2048216ec3e102410b661f7812085a70fa409042cd8a3a048215bc3b70241097e1da8120847714940904021906a0d24186825f004208ea12fc30d007100d601c81f5007207fc177825f01020c4401c8371006a0b6436894b500621f5201ac31106e2173c177825f0c6e02040018039006a070c3ea9147293e19f438a825b051a08aa01ac2ef006a18dc0408039031647549674199833233b20cec43d1e32) (ReplayFast.packedGroup 6 0x17945a18b410c12102c01d801304de22ac8998c4d0a3e15a49fa915505424604545440b848e31d40ec8c29010206f43de87c322c61e7c527841519861a3c333863103850fb610a8cb4878732e465d8cb7078614aa1e2c15903f10ad615a83ea87831c4466140dd8bee31d4123827107520374660424d84de3132100c2c9194907a61388c7483a315d439a40ef8a5603bc14d8025027305e40cf40ef840207a2064c24f09f5028e01f824e800b0324286800520f207541f583c103a2028c30886292b961d8a051c1d101e20f0409c810b0146054c83c80c901ca030c281857b049a44b4482804501de083441d41d183aa0fac05181530192143c286850309fa0f1402281d113010f1605183c102b207541f580050192143410692c526b2153405f8386878302b400241d5800a02b4051820d03a90d761f3847f0df603e20eac2c307820014064850d0a0603c409c810b10d6028c0a980e5220e26340ea8045007e081c2c0822506ba000a1e0c00501460f1436583c0878b0834a2543c1a0f20c4400243bd81460014064850d015a07d410691071885028e83c82ed000a032401180a3120a01143478311b1061d8a176c0c901ca03c429895c9029302841f5400582b20012050c2970c250016002907909660b4404580c901c6039407881ef048a028403d826919920b1c29883ea814341e4095821902ce20ec786408b8416032428180f1000a191c2bd81390216154c32280c301ca09340a9907901c6143c27e8159050a0b4425981ef048a022c25e8149035a06a45868627150d022e064850d09fa12d405083eb120a022c023837c83df056401f8073035608940a4cac90a11001606480e50186140c078857b000a055483c8123025605244828045117e07bc29882ed0b560c440ac87e50ec50c460e481591b72015a0a4c17d049a050a002c149019213f4bb885030a1a03941da8003052e15ac078857b02b2081c1888905008e011401f8005044a12d42c083eb06bb217c21e4005800a015c21f8c25072a0fea188c3c103a2144a14bc3bd07fd08fe2f38668829303c414b81390282032407180e50186143c286850309fa0524112815907820c441ae8011008a035c01f822b0ec608fc964873d0cc25b6449c8395060e1caa11fc1590ec612d41f5857b10761f9434a810d12721d3491c8711047d0d7601189808623011c2bd89812a8e053c0a98223021a1d8c3b291908567136403d826904a70b1c6644149897a05042b585030af605643b1867904a6003400f817d0286191439e88e30292235c50f976084a7140c078857b04a60acc482803f07c10ace0a7881902190a5e064812b02450326ae280352f120324ae2803500aa00fcbf4828f2b31032606480352b8a00fc0d5959884bf121424c8aac8193571401a8055007e5fa487295990192042cb8580f10af6056412f82d904160894086848b091d097e01a95c5007e56640ac828504ab082c10c82250dca0e0c3508560847f14ac012829b058e0b141008fcc811b152412a9178806b0564ae280ad2b8a023410c820b047e00d401180c921ca042cb8580f10af61d8c37a92372a7e1cf41f583e12b6a089414b82550966097c13ec06b0879097e2a685490ec61bd40b4823b04be235c17d951f0a56207c08642558a9a15243b1873d04aa0e541ae816884ab1524330918f008e179c49c83910d7617e4241423f806a0324b8595c502b208643b186f5246e144c11f953e848b0b442598c7a847f15342a48159050a571410c8211041602b401180c921ca042cb8580f10af61d8c37a92370e7a0fac1e995b518f60a5c15784b3072a095413e816905661a7412f89390afd05a63b1823b220900d604680c92e16571411f8039004615ec105821102b2089410c8285089a091401a8001021a1a740228169062100d619980350fbe1c749ff85dd11ad091622680390d160fac34180c72db61b5c122810d055a1c7c01a42bf89ce08aa12ac71d0e164ffc15f423f81925c2cae2823f007202b41088159044a086440e83c50d1209521e2c039004612cc1ca823b0fbe54fcc20873d06bb0ca412f875c847f00e404680c92e165714078857b0e3e1c341ae86cb015a082c14b84b3018e5b6c11f810d0fbe43e43a6435d8072023414d804701b2031c14bd5c504220abc2c0425584aa02dc15d40c981e25714872810b078a00340078045052e0d740648159017e0722064c29721ca042c07895c52e160f14006800f008a00fc1ae808d021a051c14a8531115609ec056855b0432084425982d1019106660cc852a86bb15ec205800306ba0fb42a9824b0b725df2205c3eb2fce0fb4105861287db0fac10583bd877a286a14bc3c5007e0114023970b2b8a03c4105829686bb0fac5d8835c852f04340a386650cc610541da80ad0422102c34585310cc2233c2798297072a097c1f6440b80060a140a383eb07a624341ca840b058e36947b68cdf1f62063c2cf440b9ffe3cfc6518f93031e03e21e9c485093227921e2d5c507a60fac1da820b078a0a521e9c3d304160ed41e2861287a70ed41e9820b1ff20b241e2903087a7082c16282c7076a3f441e2c0c70f050ed60aa81530b0a0fac30983b5077b0b1c1628fd0876b05540a9858507d6286c309435d97b20b14602422f850a131c24c892a839f419482f869d20cd04d625a83ea811b))))) (q (q (q (ReplayFast.packedGroup 6 0x41e412c85650aea08742098023222604ac27a85a302320a1c173915107d606ec10780a08377008c0a4821506aa56a40dd426da0f215942ba85930d0a20e4088861d01e6008c01381f5043a56440738d4506aa107212cc5e70459018603082a12e89071691e951a820b07cc058823681cf039c082407580ea0714000424d9bba32140588d5084971adc1ce80b11c41078626096cb01b2131208bc2490b95038e31c972a80cb15a40f040358ad203c408b8035023100be032802f02120ca40ac820b041a038c186833d04960962071c02f041a082c104815900ca072c0a9810906521cdc02784b3086a137a032c02f02a604241948e2306e60d9c10681590966082410583a9009f11bc39a866e805f388c1268065239e013c084836f06d60564109821709661a5c07187631f6200bc8588e0f19be208c7b640e39c46093417340659c460ec40718e2302b20194136824d280a0f5a071ce23049a05642598065015609b408483730ad2008c46881e080cb008c08483291c4609340ac84b308de153c29d953d044a0dac16e827b0782092c03291130231019691a88f500ca038c07387350456185a1e0ce230763179c086427b82120ca4711824d02b212cc237854d050a013c1b7820f04f6179c41d8385a15e42cc34e90b084f704241948e23049a0564259846f0a9a153c10782f50a76092c1b983a90e6a107428c81810cb1092e2a7853b280a0462027c3190496013c711824d02b212cc001883b0fbe14f42a8988303c1092e0278e23049a0564259827b0005013e12583851c460934084836f06d6056410c821309661a5c3b1802f9e7e328c8048def1f2600bc02788288497008c711824d049604321d4c15904da2632125c10906520564259953d0632179c1258047000a207c0fd891102561cd427d424b8bce056425982250632092c08483291c46168c1c386670bce056418c972b107609b448d8174870b0b1c1f5831902f2152407b85270ada388c12681592b560432188c96703db07b43eb42e78bce1e4a13dc6970ec509ae2d1883a849709ac084836f06d6388c1258735048d09ae711810906de0dac125819d0d9609b4135820d049a0c44259426d841602b412684b284d704241b7836b1c46092c0ce86cb034204241b7836b1c46092c0ce86cb0652088c878815303960c44259833d004e2414032425988de12ca125c1090652081c109821102b2092c12c84b303ba11ba125c1590496062c084836f06520b741088213040e083c12c9113096611bc2a6883b08250966711824d886e0432125c24b02120dbc711836b048d092e0c5810906de0dac711824b00261cd4002834d0455092e10781e8848f32ac1d88c568463081c086422d897650141ef4201a1e25f5a0fdc54f01e608b2084c159021107a60028734821304247118395268210dc21a810d02a60824105820d2d824d6428695c503c22344023850d2b8a0f5a0f0c735022d046e5b68b4f01622dca084c1090bce10dc1d383930236164c1d38565008e2cb471183a70726146c023875122b10766c2e897912965f743a341d19b6e38740588cf2830f183c1f741098aca388c0c385eb02120e14086811102a6164c5968225040e0824105820d28c626141368175033a1c6442f4187843a08940ac81870aca11c47119079021a08240e4820b03b2164c0e841d984d604420e8c52328c6104c2f088bd072216cc0078047049609b40ba806b18a60a4412c8cb0830f15d471184bb0a36456401181d103b20e7c83c810d03c2089410481c9041607340e59463117a24bc47a821d0b664ffc0738401030e164c0d341e1821a41e401181e11796059c106810d050a0894103820904160734a31892f034e1dd4003817483c3146c2c98225082507660e8851b22b2035402384bb1c460e9c9668853021a08340e4821d004615942ba95b7225a089411684dd0825074628d82310d961b2420941c58d3a10920dec49109322c9418587a68257005c06a84f4806b04ac01a41a186a61d8a01ac12f006905de2bd81d082ab1a441f5411f823e0faa09cc42903f501261e884e107a900260248053185207fc65e81f1193218d40048cc1048e1d2404084731c4632da029c247001207a46604049848e012463a81e51851012617384bd035a32ec1e28cbd041a04e2004c24700a632f40048c99009212f40f38c75035a083465d8139889e32fa06ec2e50ec501260048c9903e231d4123826f189a0ea40e4885a8013037402485eb001231d4123826f2686135462640dd80120ea2024c3c1196e014c0048cbd078601243658cc2809332ec63a824703c20a1434e8cbf042608646458013166630f2004c053009232dc00480dc809304e40298cbd185217b402483a72aee46b4147818b03420a1465d8c8b0be61a7456a8cbf043230f209cc053197a091c0f0841501ba32dc02482252aed03760298cbd048e07846148081006e20448a988450f36130c8b1953704020712029c05303fe0f1417340538bca014c64c880d03e9014e1d48c75185217942058cbb01ba16c431c863b0c7a32fc09c820f00a6322a09cc1bd048e04e465a40538102091c0ec85f5296a1f543c7805327ea0932029c1551686091c13d809502ee0fac02982c707da30f206ec6bf048e31d40ec8c290102179406e8667197e105442c440b8daa31d412381d91852) (q (ReplayFast.packedGroup 6 0x3142ba8159050a148c0bd8c7b017201dc03981510303062434f8c0d030106260cd819117663e6c0c0c70d225d05467b98ba91e460654897870d1e9d01de17594930e162bd403b40b9a21e3dec7dd90cf3072524c0c88ef929a2431204ec22504120c64062802f02b20a140038e2312e2252cbb1809d0f4a02e46f18dd91c2e37a4b0880ba818b00bc0ac8285044a001c24b848507b60314111831925ba03741f5834906821e740a1c971032e0d8c3f8895913d649a44cd40dd850a12143ce848512b227a4bee821d13d5031600382092d0a05641428497000e0f6c242879d000e0564142849707b61214112897103920fac10481f5000e0564142849707b612140178959092e0c7413482eb073202cc6f08e0d032a49ca017c19f005e0fac108800702b20a1406e849707b6081c1078151001608940c48181037603141688367122223440a1897d09bd03160c08285092e05442ba80c5065a071401388e709822d2a0e2c5751c462444468814307560ba408640c5892e121424880c50286275a062c18102a2009ca788521000e048428688750aea23443ce80071c46275c2c4810d04d2031449c831f063a1cf452441bb805e0fac108800702b20a1406e849707b6121424885e70bc20c9c2e382fd0f590626a7881510312005400383eb037608740038737080209a20ddc285093212143c8825f063609a20cfc00702b20a1406e8497001608940cf402f800e056414280dd092e002c112802f033f17f430294f1038900be1078207000e056414280dd092e0544005822529e2067c0e285e1005d067e24b81511c460adc89880ff07621ac20c2c90d000503767118207021a179c107821102a2002c0ac8225000e03740dd8185033e0faca7882b2830b081c107821102a201640c2826900f200bc1f541bb9c4604342f38151000e10ec219865f29e209a403c83eb0ada0a5406381bb002a03dc28a41bb81fe37b206ec211000e081c10780dd0016388c103810d0bce054402c80a0833f179c1d584bb0ada149c07f95aa81bb09a403c83eb0a4e2cb2005c159050a001c021804700160844107820704d203740cf807903470a1c1f5419f892e0cf41ed819e81bb010c003800b0422083c1348207008e056414285a303ba0e1c23583eb00f2125c19e82d080f331ec129807a8017002c03c804702b20a1400381dd01ba125c248848509320cb419e84671639037602381110016056406e82210e69037600380471c46168473d400b80f2010c0ac8285044a001c00580dd067a125c87540dd9c46001c112815900f2002c023828503ba037424b832d08ce067a06ec04302f631ea005c047008600340058285043a0774143907907d607b4196833d08ce091a03cc047008605641428225000e388c0d18079067a16245ac849701e20fac63d80dd000e010c0ac828500f20cf424b8c7b008e089471181a316b20fac2d18245037501e602382251c46001c0ac82850346090c0ee85a3008601e41b9938f092e03dc0788c7b07d603740dd8159048b20ec10a824481bb08740ec4079808e0894711800702b20a140d18043001a002c03c80dc848f209405782458e8e0bf403d4079850e41e410e83eb050a07b41e58825015e1d1c03d830100f229f45378a7708ae29e20f6c49703b231ea06ec0471c46001c0ac82850b46010c0f68393092e179c63d810d01ba06ea0f6c047044a388c0038159050a068c021800d001607b41d98825048a06ec11080af00f61d8c41a84468443068413541bb808600a40038e23037507b60038043038b08ec09041bb91423eec41690c88347011c0219891092e0cf40cf83b303ba119a0cfc4850922275a084c8dd0c0e0042050c91109e901d6497851080c324bc127402f919e0e1a008c8dd10ed001e0cf8007005e02842c9801102120a0c142857506de0ca416e8471044a01d4107820720f2068c23b841d00c21444151860312ce20d40f64075844a067c01780a10b26001c008810905060a141b781bb07d610f403a41bb844a067c01780a10b26162c003868500220424141828501a20a042ba836f06520b74711883520f2045488980750376071474c82711e2907161428a71140a11544b841bb906a072418c8223070e02bc2a480e70621001e0038109005e02842c9836f06d6388c1098246800f04240178283050a02842c9801106de0dac71180071c46004411840a1802204240178283050a0dbc194836b05ba388c05081bb04420674108820f040e0674015818b0aea0b7c1898385052e0a6410e81c50e4a61b486e8603260e1d241e78a1d07450886109819c83770894017810905ba5dc40088283050a0dbc711819f021a0724104821d02ea0e120cfc0111c4619fa0a4c295029102860cf810905ba00bcbb88011021200bc141828506de089405081a38a921404aa5820f040e084c20b817902e9067e0088549021200bc141828506de068c10782070426105c0bc802d033e00aa0d1c1091c460dac1b7819c81430044084836b1c460f7c086804702a6072c11040118142068c006802f20f20424068800b015e0a0440f81110b26004414385a304b215942f3857506de0ca416e8225037608acad4829905ce2a0a0ddc7270e5a23cc49740a1805e042414085e7050602840e686668143042416e836b06520dbc0178281050609641b9826d044a) (ReplayFast.packedGroup 6 0x7436087670ed6589200ec735001a03c42c48005025e15ac0038159072a101c222864b050a11c400181ff03ea093400e86090d525d9c43787f9000a0c6437f80c106c60d0cc2c401d882a074400e860d0c1e2af46d483c91869005639a8347000900360ac800d002a07e4104820d041652e401c84bd035a06a4142856b00ae0f8430e82870b262c341c281cf04960d643bd405782b2003400a8209041a015c2b584bd01ee608408c8763161a0de200ac00d297200541f04057801a52e41f040158ad6003407b8119008a2c8c56d856b01ee04642d585ef259205e40e38086801b003400a843900ae087403680890c3901b602b8015043a15d4006816d02b22ae4257874d00da0444044c0dd028d01b608183a480af003400a816d0872051c360806d00ae03c41a983bd0231015e0068735027d0056086800d802a0fac02b8209041a0564006821d107603340b3400d8ad60054570800d00ae081c104815302b212f43b1859320f2037c22282770ae204442008089008e239c15e82ac81bf1be4200835a802b015c104820d02b215acc1087630b261872006c05702b218fc62c842f0872082410684bd01be0fac0d98c4300ba037400a800d007206d424d40df8c3a608406e405d8586144a02bc15900ba015c55c842f0a2612f4249803880bb015c0e980df0ad6081c10584bd02b2105421b8431085e316407a805d067e4c24031405d885e12f40f2824d175e06d4984805c81eb2a045b78d51036a4c2444b40df975a0cbc0f28b6c803b3ffc00e8ca281bb164c36040d3833a10f205ecdb90ac102ae0698204814f388c3f140a58a72151c21f40a18a420df2046c7230e3e60e2034c17b0b39014e497862111c60a3c9b888b70e2d012625f8307017900be2b5865f1d65007e89797e880230fac2c288cf02f1002e0038e23044a0564005802f002e085410580310aea014c0248521064e136cb429599021a197c03484830242143428584ff056e02bc00f817d0202004449c86d907d60abc20080dd205a0d2c1648ff280d308940ac800b002e0854105803100a60124711810d0ac60fd42908575065a0c9c1b3870b060e008c49c84bf014e1444bb080a08093388c02483b10721012614284971c46158c2ba8099000e0e2425d839f221e146c086865f00925a1444c894b0e8e24bc09587d3131e009c050897102fa01a4c0d88d712f5012624b8adf0f5201ac30788090091014e00b820b0016388c02983b1074d014e0188575002e082c10a800b02b208940038e230a42014c2b296850b2a56640468121078e12ec05380af014a0432053c70b0fa5029607a987c811b13fc15b80af01ea04348aa94972cf5014e00b80070766119c01880ab014a002c1128073099a077401188f48063056414280070062125c02985e70bc20c9c0de85c680a7056401880170016014c168822f0756029405681fb00c9014e029800702b20a140188497090a126400b820b042a00bc00582251c460d9c08692870cbe13c453a8937014e023408487632b320672046c9111c46143428282b706722344050819d011a154a029c053002e0854017800b000e388c488838701be1a14232871f0e220cac32e40df802e0854018820b02b2037c39a82ed015a04a42c482d081bf014c0ac801700ef085441d405382b20a140188497065a005c10a80070a9a154423382d10ae207a42c44031802e085403b8053106a0fac0188159019b1cd405cc1d5044101de0ac87630063005c1058215005e001c7118f7b04663eec86790ad200a437c3ea878f006205c4864905b0e3209c48684053800e05ba00bc00700ee005c02980b78e6a05ba029c07702b20a140038052816b05641e98284802f01dc0ac8285000e005c029c49707b60f4a00bc2250016014c0398007044a002c03b805302b2529c00a80170032247c1f5873706a602d43b1843d046502d61128e23000e056401780770016005400c873706a60b043b18c4480a7388c029810d000e02d400985e100ee002c0ac8153039a072c10487370e6a059c78685c30ec502d602980130bc201dc0058159050a001c71184970922121424c83db163a244422192ad021a077427780b384120012029c01300ee00bc0ac8285044a001c71180b9092e121424c83db14ea014c05980b719fa063c67f40b3988e30dc61c871f031a30f2029c0b3016a1b6c029871f186902e601781f5000e388c63d8d0d1992057c0bd8020802701dc0178159044a001c71180b903ea004c63d989101073434664815f00434a7404180811a11004e1118319050a125c242849907b629d43c880130da206741588b2f0ec6008420f40b980ee00bc0ac8285044a001c711813b01720334242849914e903360038159050a31ec062c4e50162037a05cc00b000e11b41ed9699010a13e41dd80b880ef002c003807708da11ac1ed969909f20eec20780b9871a0e9c2d785eb155101de00392dd018a00bc0058159050a08940038e2300ee088c0fa80b902a2033463d815f031e4f6a0afcde30162355a0a8c2390aea62448638f730d3e431477c816f0b220604b9040cd8bc20bac648815f117902e60178077044607240fa81cb018a002c0ac8285044a001c04e80b92dfa09a4a3182ea81730fac0a9831b02ea259c06695e50e7a56d42d1409d844a1d1a03bc09d1c46001c112800b005e))) (q (ReplayFast.packedGroup 6 0x50e0b480df00d2125c2428089001213c40058661045202cc0fc82250f3a0c6425c8142833b00242a7843e82d312b406fc069092e0a3c25e406980d205a400484bd035a037c0ce850882d312f40d68161801215820acc00902b208cc15d871104cd0566004815920b63d3c138871120b10566004826304ce1c447bd4083805a0012034c2a504c20a942b5808903fe05a40ac81f5011605840598215041e00240fc93f52a4e085c06380d9007e31ec034808282b3177432f892f03ea022c21984f7055e16cc36a81590a0e1ca2157c9390bee002a130c0090cc203a4011826100150ab60978004854b00242208e23054712b408642a1841a002a14fc52106fd0a7615b83fa85331a6c49340bd8d3602f214ac69b08a50a4634d846881731a6c05c426b8d3609aa143c2c307790a16161847a85071a6c45e42818d364d0213dc69b10a509de3f683ea84db1a6c259425f8d3620ea12dc69b062908fe34d823e83d70b0c0f54095812a0faa05fc69b017d08d634d823484af1a6c21741f783ee0faa129c69b1b71093e34d83b6849b1b1c1f54247854a0faa122c39b07d5090e35883ea847b10441f54239951a0faa117c69b05d108a634583ea82f305e41f542218586319a101c69b1591045608a83ea83f32a841f541edb02e0faa0ebc69b03ad076634d881883a75bdc1f541cf8cae0faa0e5c64d07d5072634d8d3482eb0b0c0ba41c785861f2a0e2c69b157106f634d983c83771a6c3df41b38586201a0d3c69b30f906968e683ea834318741f5419f8c320faa0cec69b18b1065e34d9178832b0b0c621418992320faa0c1c69b184906062ea83ea82fb1a6cbdb41778ba20faa0b8cbcb07d505b62d683ea82d316941f54161965a0faa0acc8f907d5055e2c283ea82a31a6cad141478d364a1a09fc69b2b2d04ee34d959082571a6c88d4129870e0faa092d3b107d5046e7a283ea81ff03fc1f54109858651da082c52707d5040693e83ea81f30b0c42d40f7919e0faa07ac74507d503a63a183ea81bf074c1f540dd8e820faa066c69b0d31030635f828481670bd41f540a385e60faa045c29f07d5022607b83ea80ef08f41f540758d361d8a029c34107d500b61a383ea803b0b0c1aa40198af254aa00ad59d0451003600c892f225d002600a82810012014ca314009802a12ac1429079093a0a04238801d00a60024006894b0e8e25c4c0d821d12f5003604c82850c1e2b7c3d7886f0d52082c240400980ea014c00e801509560a04006800708e200b407495232592043420481c9040e082410683eb0ee2022c004806b033a1be403b88bd0b56177cada825a80ef169c2d989912b6a1c6412d402d802a01dc2c7802300ea014c24e8281095615d42b5800d0862199432f802d07d603dc47c821d0aea002438180f703922a841a081830a92195c1118469076e112c396400984560cc4004806b30ba1d1c4bc92e512cd00b60068665002a01dc2c7807500a600742559079050215d423882c303ea022423488bd094616cc2fd821d044612bc1aa808b00d6028c0168bb1167e0b2419940a3853a56a43a6810306d1022e83c843d03b20a42044c00d0586197c332858f0aea087420996830da61d3407981030e9d01de03a91ed002901d600a9079093a15d42b5800d000e164c2c685710ba61874342854b0cca197c03b806d815e245400c892e80b304141484053801a089200ec00d000e00740ff80e8803b005400e85930b1e12742ba800d000e07fca9192c90812014c02c9657082501660a78161125e262a029c1250bc605ac022814f125e1ca4b2b893511c62a2c3749761256a014a00ec00d000e016200ac00d000e005400e805983fe174a00ec00d003a008c04580150cee011439a81770206001409687c10ad6016416c80070356595c039945925690166006800700b207fc9644059801a001c2548285082a016408d81ff0aa60d14204806d03a2085c030406d85de0be42f1807480c31a742e49011218247146df40598952068200ac08b002a19dc011801d0ad6043402c873502ee040c002812d0f820184060824c80c3043421884a9001a001c20a833b05c200fc030854902d23dc46a88f3f1f0202042e68b2a80c310c4006874d174a140425f81a50d821dac39f4059801a022c086865f0cca19dc011801d0ae2016416c803f00c1016600e84a9002a059c02c8c551b8e02c468f40598432085441d8e9e802b01b439a8089001a001c03687350ba6197c33285710cee008c00e83710952005405982d90d86015402c80a3044617fca408926816701b439a856b0c3a02cc23d800281670054006800700da1cd42e9865f0cca059c011801d09521054360892f1076552c10c862f034e077c75b80f9092a1c441388ebe802b0034003806d0e6a174c32f8665002901b60ab8677016601b408640c186a61b02059c0b30ced022e33b801d06e2022439a820901150226006800703ea174a043d0a308fe0b1c7ff4015801a1cd42b88677002a008c00e82150e6a24bc11d80a300ef11ec317406d801a00541128123000a1f041a9834d0d820cc41018257233a0b0480e4015802a2f2a00ec00d003a015e1129462803b01b4001856b003a015a036c01d02ce0564036845f00ed01b62b5801d0c5e015e30e847a803b15ac006800702b20e5420384450e6a03c42c48005025e) (q (ReplayFast.packedGroup 6 0x244584173801226620b8c48905ad05a635182d682c3123416b415b89220b5a0acc49905ad033606682d682af1a9416b414d8c160b5a094c60d05ad0496004877c824700244f041138012277a07fc00912ad01d603a82d681ef1aa416b40df861e0002060c00905ae080c2dd40a185ae002405080c101be087405040df86f6620c39a40c580120b5c238849706f61a5cb07854d09d9028605082d70012124424c89da817b0ae437040a185ae0024248877d05ae002424889e105ae00242b284970a4203040a085750046121424889d712ae277cbee80bd12de2bbc4cc81a300120b5c37c8089092e0ecc29085650aea11c406280a1079617840239113045a0c1caf88189047a239a062c03f07f902f616b8009092e124424289d7076611c414783cb06fe01c405e92e5133102f600486f9057a45f488980bd04ba15ba060c2d70012124424c849708e210b44ed40bd80124e22053c0090caa0c3c1d78000814b518c63d407b89fe2d3c60583e5182d01e6288912b098203641ef4069800a168a02dc0cf034501262a4854b016500e602981ce80630024963402f861e00e2006d46300e60adc1bf400980d20024053800d00d20024106800b03ea1102006c05b05ae01a40248009021a1994018849700f61484006852b0906002c060808d053209a403681df01ed003602d82d7092e14840348225001200bc2ba807900860d9c039800d256a0f7a03cc00900d2016c0178575014900c60348225021a1994004805b005e15d401894630a4201e4052c0a501be1bf203cc05b28c614840048069005e15d4060804300e600342a487e7025100c6034810d0cca016c0248009006214ac29080c1011a120c15980c5025100c60048c7b00d2089402d856300620b5c035894b0e8e0874c2e981b064a25c405e8407018210fa02dc03100d2002402d856b0e6a01e43378171087e030410c841b041a0612060c069042e002a02dc2d700b6028c03cc069001600c400487350ad619bc21f405b85ae01d437a8143006201a4004805b0e6a15ac33b84b90cde15c4a15843f0a960864060806d04d207d40ef807901ef332425040c1808e01a411280f680b701a4004800b0cc21dd2018c0690062002c0919079042e0302018c03100d20024220866107c608a483c807506a60a1c37e4031824641e4060867701fe00fc10b806900920024018822528c6016c03940ff80d2012400482d7042e00c40cc40f7a8c60b4c6bb40c582ae03da060c1e90ced02f60248009082a125c8528d9d1fe609047b440a38ed601d2046c219001501ee004846280d30b5c04681d900d212f403d806f00e206ac00480c10ac202f4104820d0bce198406280ff02ee056c051825f018e068a062c009011a0b5c25e807b0356030405e85e70ac24bfc0ca40c1801201a425e807b03560b5c0248255077e02340e4806f00e206d406083830d421b940a6849b053103060048069097a01ec0d582d70092095404681c503b201bc03881b50412094c2f3866108f2029443a80c10ac60a7c285862b018a15d411040c5849a04946a240c180d212f403d82d7011a076403787350d85023625e807b03560b5c024800909d501ee16b8069001201242958327011a094c105807b0a120d7c359408d80f601a400480490a560c9c16b8161021a075c1c186a10dc901ee004806900925e3c295406985ae12f40248009092e01a40d5816300f6082c10683c5018901ee16b84bd00d206ac24b804900125e3c089406985ae125c024800902e60b5c24b80090ac212f4004806903b606d41c482d7092e0124106807b0b8e206c12b826680f712f4004806903b606d41c482d7092e0b5c004844104ae36c40f282671e9d01a616b849702c201a410682d70092002422d807b0b8d01a616b849702c20024034850900f718fc11f406982c20b5c0048f6f03ce42dc12b82712171016e02d84748093012403d8069001205ec08682a1088101a60608049001202340ac80690092002401785dd036e060c00585f7019a0a440b441838ad60124004843f0cde1cd40f582c082f701240048e2302d61bf20acc04900f706dc25e406980921c7c024807b0bba085c034407b8eda03042bc856b00124d842a685510306002c21f40698e3e0ed4485404985ae00240ac8143035a00bc02481b900d201ec17580a508821bf42ee80df807e0034039407b8372518a034d463060501260d6815905ae0024024871d00d201b61d0807a80d30024017814301be15ac10c81eb0262002c2ee92ff014a0674330927900d9012600481ad005e0b5c0ac814304fa1c7417d804900d208640f584f100164bfc036406985ae09842b58069052a05ec242830505fa1e120bdc26101be01a40048c7b054a05ec21e42a58012081c10782b284fb0b5c13080690012125c13e8c7a852b00241df92b30bba0a52130c1ad044907ae0788123055a16220d6c4bd037211f4034415985ae01a40d68159093209840f5800284c3037c13082d7035a056424c8485092e0844152885f044a002422e8a74854b00240dc805505d601cc01f86fc84c30b5c0ac8497090a12640d6806900120efc3c88145165d056606f8158835b0024b8b41438aea15e403a406980d20b5a06fc009035a12f40534069828601a424b800901be05a610c83be81bf037c0b48143048e17dc004802f0199) (ReplayFast.packedGroup 6 0x159401185930026017c1ee800f00660a6c16e8071050a03d420680890aa5003e025801502860fe40ad8593008204ec00585650026017c83c855f0e1a1c8438f802300de16a40389463057a01e4007803f022d01e60f0801e80e308740c3829b060a1d1c3bb875503ee0a243bc406f84fa06140dc863f0c7618f42358225042a518c077405f83d601042f38295028d010600080412195004e1fc804b0976549c02f981e8017056c1fc804b002a050c10e8565001612eca93981f0026096c02fc103045e029c00090cb1c4601061388f74802709ec003836b005d002e00a81430026044402580150286004c83c821d0e421c7c2b2859300be0104017852b0242120c711800b09fe172c066812b03660222020c0150b26012c0a1815b07f21c34390871f0aca008c037800d0082172c08c81a322660c1409d8000801b35dc0068009181d01be038806f09e9017e02f81b528c5017e10e81870e8e1ddc3ce8755057a1f440f44013a0f2087438687210e3e1594a0392b5015e017c2c98013096e00bc0c3809c8027040c95a80ab2ec2036403c84c1049e5c8401780130a5502ae023803f0a55017ea039079256a02bc2b28459007e18bc18281a0805309f40c480de802b02ac00a801784fa037a00ac0ab002e012c00a805f027602840698f7b000e00a403187131a8a031cb9682bd1c4a03ac03f40d38096005c085800701e60894069410b809602848688271046503ce025822501d71cec14094630331034e075841309f201fa02fc52d00010056055801700960052019c1af28c5005671181ff035207c400a90bf201e02842c380d301d60d14108821900be3f0c01990d881d70b6420940d3a8c6064a055c0170096192c0c483f9002a05a42c38007015607c41ce80d3006e078c13287492025034e861874908fd02ae02580170c96005405580d30826192c0868189002a05a42c38007031606d41ae87490496087c0d540d38312192c00a81690b0e001c2278413036a1a34bdc8219049502ae11d864b02d2161c140858f027100a6a2c8cf105020b3200bc0ab07f20624325804b036e005c2f1816b22fe462c0f881df00520e740bd81e31129005e055804b0c960fe40c4810d026212b410680170e465164167817a817f040c08581968157012c05590db03fa054409d817d0bba18fc31d80be8157012c0558151027605f42ee863f0c76000c05fc023060a0ad40bc828b1a8a0924397800f0362462a055c00104e209cc7c3816b1d0101ee1d980d1053d018608281550516351202cc5e70372002a025c02b009609f42f281b9030a002c3da404b8e2a000c38a802b00b201ec025867f2a6e083410b8296809700ac38a871900b201ec01187090e36012c2f6898b2a6e54c40f581650b6607c415a8297087a0c6410a82a905ae074422780612182108c6df404b8e2a02fc005810d0e2a02fc38c807b0e12012c055802303461594113811901e60894104820701d60afa03dc7190e2a1bcca86856902320224899847d1c46170202cc02b00461c2438d80592a1a15a402183f680b31c54015805911e60b9c08881b51f2a1c2438c87150e36539425e8d770456129c00782c10b46043439a916f03f20824103820d01d60ab40f282c502ea3d2c81a81911f2d01667ca8bad065e09bc5c4402b8e321c5438d819d00b200ac26084bb1c4a01ea02cd4e5173900ae38d87150e120ba405f82250e2a1c6c38482e9017e00ac37592b525261c6c38a870905d21c6405f802b0bca067408680a1015604c413b820701a60162055c2c3033100ae38d87150e321c24174802b037208940ce820d0426086411883e7015611fc1328205166607ca015c2250e2a1c640e68185005608c638d87150e120ba438c82ab0462034c13b41cd833a1c2438c87150e3623cc2698225039a035c6bb8199058647b408182df0b050b0e14082c285d3262cb2b42e78bca061216fc1a702765b62019c5cd0be21f1c01942dda7322d220f2c1e50b2600aa16bd0b1042a0d12169d7dd0225051e2f38147037213b2168d75d06c10b1ec418074858709b400383b300fd0ade1d9826c855f0d4c0eac0f103aa0462051c0a305ad050e0a182d680c3018416b42a9adc20b5a05cc0b905ad096615482d68013002412c42ad870a0b5a135c26b05ad061e0c382d685070a0c16b42a580120e9a140c00905020b5a13dc2d7001209ea0f7c00903dd09b616b800904d90a661ec82d6852b00241c9425f84be0b5a0ccc19905ad096e12d82d6817f002405f82d685230db416b428787d20b5a015c02b05ad08d616b80090469093e12782d6845f0b5c004822e84fb00242f442619d8a0b5a12ed3ed05ad095e46d82d684ab14d416b41bd801206f416b425380121b8a0ddc2d7001206ea0d3c2d70012069a126d63505ad090693f82d6847f556c16b423d96f60b5a116d4d705ad065e16b8009032d0886c0d82d684070f3416b41eb80124d5a0f4c45505ad05f6004817d05ad079ebc182d683cb171c16b415185ae00240a84147828e0b5a09fc2d7001204fa09dc00902760b5a0efc00922b504ae09582d683b73e7416b41d9a5be0b5a0ebd52905ad07260048c90838b4aec16b41b985ae0024a5741ada3860b5a0d5d0dd05ad06760049112832b194c16b41898ca20b5a0c2c0090f1a0b5a0c1c00913b505ee00489d882ef)))) (q (q (ReplayFast.packedGroup 6 0x6c00581450016003413680c1001f08a4056854d020212b40168135023e0802006c00b00be056c18582328017017c01c8033044a056c007800b0ef60fe42af87770dfe1d1c12e823b001a009c00a803106a600142d1826b05ca0864159403180be056c05b402780be003401c86ff0ef60fe4019815b004e0b0a006c03900161ddc006802904da620c39a8052801b017c01c877b07f21bfc2af8033044a1d1c12e823b00ba002c3bb86f50af2056c0078015001a00fc021811108f20f7439a879d06a602e4339803080bb017c37f800b0eee0fe40ad860904a6072407b801510da1c44917952727761e1a029c69702ce19bc8b7979d04bd00e6005821d0eed00d602f82f10846116a019c00f04fa06ec02e8000804f182401980f6801f003c013821d0dfd009e0058776801f003c13e84b9004d00cec22886c804f017c007864b0afa05840058027006600d4a868789277620dc434803900a6182407b40538b52002c3ad80752a1a08ec0098b20807315f403a82e7046a027a01ac05f0066003c13e864b0afa0584044800b0712001c01a8789277620cc0a3880f072e1e8201ac27d000e179c004856900ea304c0cb403380be009c007827d02c215f40448033000e0ddc04e403380be15f4013800b2a1a1e249b5838b090e01d4139847e804f017c041857d02c2009c13680b6804f020c2be873500be003c00580830eb215f4044802704fa0ecc256970f106244d40d08167030204ec03a81f9063201843dc9741013200ca013c05f0afa002cb8788330c36033c26480650f11003e02f800f012a017c2be800f004e09b4224970f106e21a400581a5095a1d6c1fc900f03b209842f881c10fde19ea013c05f02c2022400590cd038a06ec013875a801f017c2be808900ea003c12b8026801f15f403a86f5001d00c602f970f106220540b087e9257202641d6817f0a2100a614082b6804f037425684d70165005602f81bd0389003e0e9826c8017017c005800f002a05043aa951710f21dec1428254802b017c00580a10dfe155c01493ad24561e743aa973b0ef1003e02f800b02b600543c3800f0dfe09049dd8755106203c4900932b038d003e02f8565002a1e1c3bd80270dce003a00ac5bf097600c401a86ff0aea146c338802704f6005428c40358062044406a80d70b7e002c12080290eaa1e7407280fb015100c63bc803500be002c0e3888b23ca044406a80d70b7e1e0c55186872b021dea014c05f0aae100c0ed40278ef601a4037879c80171dec02f800b07f2157c013877900520a243aa4029801607b483c80a4804f014c01484ad03f200e408280e9026d002e02f8089006215d483c85230ef616fc3aa80a70ef2014c37c81cb001600a411c84ad007201dc0d181e70f3a02140138045021a05f403f40a7806241e401ac755014e1dea018c73500be1d5c03a8089005a1dec0528031015a046c2568034814f017c2af83f90511029602f877b0dfe08b43ce409d9c460a542f085e7021a083403a8258812f017c0ad818b014902560dd95e680ff017c399855f02a2192c8be86dd05ce17943a5863d0c7e21e4a8b8095056901e612b805e80e3543408181a680df079c02f406981a210b202fc113024a0c2c02f8069018212e4143405f80d20494050821d00be048c1858733064a490c405805302e5017e02f814101fd01a603481250602017c07f814103061564126831906360c7c0ea8173024614f4990821905b501a6092892503060874169812280bf0494060805f02ee060c29192d323da001c034806f02f6146467887110e0a0c2c57a82d5053901a603480ff00be060c10e81230aca049406082d3022901be092805f030608740918069066e03fa034c05f20f2060a02fc57d024a017c07f892500d201d418b4069802e049202fc57d02b205bc13682c7062e0492025c0dd05ca091a020c72b0e4e1bd403a4035a1e2067a019c0e328260612018c27d099500be114802d00d1005e06084b8802b0eec0734013802a1c3400580c10286012c18580130ad21c7ca93981f1c46001c00b807504b6040c117810d041a079200bc01500160c2c386801300960304a938007043a005c11581b50c8201b401a8734802f087402580150e1a004cc0f9527008e002c0608007012e008c06283570e6a0382009c0150e42005c00a80130436050c088803100be00bc1f94031802a002c060830b002e004c38f814300620444003803305aa01fa019d2b50aca1a1410d850d20f2043c317403184360a0413682c307661444088802f807e5d8200bc00b0616030400a80a10026164c03a871f05620b0c1b280670e6a1fd43d580bb01320b6c0da822a8027002c18580150e3e004c05087210182050c025829b019612c41a7817b225e0fe400081ff2e420b8c01f82750669004e005804b056203040038389061602841b280cb0fe605ec1fc940e8017002c37f804b002a1c7c390870d0286008c0ac812507f2005c01884bb0ad2549cc0f80d7000e00bc07e80130a3100c600a800b00ea04941fc801702b21e1cb9384b8805f00c415285ef0081003e28b83f907160fc439c81a08017049400a81430e1a1c84005800f25a6086c068805f005e001c019405fa25e12dc08840338016003c96980d1002a1c7c2b281a1060a0b52007c00b009600540a1907902b6157c1fc87210e3e) (q (ReplayFast.packedGroup 6 0x344f44029801a2582012c00d1345008600689f6803f0c24005401d864a002a007c011001e5cec05683b3027607d400e846f042e05248788d10803b004405683b301c60b9c0ff813b001e5cec0ee810900c5004602f801d001203440088075002a000c0ff82250e6a34e40888f111d3e024c161803f00e653c402688291d59007600480d1002201d400e87351e2d007602f801f002a001c21187351e05005602f827d032a579a008c05f0016004413e819500020bfc02540118012034439a821b0012000c06882c30aee0ecc39a8111007e1bd411d80191aee546415e917d0022053c0a985bd05ce0432008c0030dea002406882c307661cd4088803f0476006406180c8800700540018011051e12f400bc285001d0056008800901a20b1a008c00901a2005c02f800908e20344170836f003a182400a8f0318de108c0588f1702a2177400840158012034439a401180be002c0068011084603dc432886d226a48bcb878a4d2dde598400a40119c22082c10a80870021007600480d1003a007e39a8d38803b00240688017876601d4385830705f6008c46b86970eea08540274015955e02241214009801a00244b0805f02b602b4c4192dd00ea08cc1428015001d004e34b80748013017c00580090026056c0b7801704ae388c271804503e2232c00f801d063a05e40e78085044a153406383752c6d007e0228103029e0854010854d003e022c063906e803f017c022814f02b615dc10b83db08da513427c850b018e007c0b18291059201f200bc05f0016004c004815b002a388c0f881dd002e0c7400e82150043085c235401d80be427c85384231b39005e02f81dd0b46068c0bc82151c82028c2354013827e002602f815b02de15dc00980170012179c05f8013002e179c0ee801d037211aa00ec015011a004a00bc10d002a0a84009c00b00be056c00a80130ec20c6418e804903ea09fa009c05f003a056c00a8013002e07d4112802518f633240148217041e0f6c686815f00d60082014c05f001600340ad8c7b023a0acc134808909720ffc192835902da05f41d18a7d07720a34c48402580be002c0ad8015044a005c0fa8025042e084c014831d02f215342d1837503dd00a602f863902b6382c7b4909f1f5e026c01e882902fa4292012d46307b5007602f800b02b605bc00a8013002e07d408e845b05c61144149803d0136192400e831d0696083c17b8b33105206340c5832305762a3c047870f0bba036c14187da803b017c005815b0526116c00a93f10faa451c0ae82b905761cd404b856508c21c7c03d401780be056c00b801b806a000200bc2850546005613e80788027002c02f815b042a02642b98013063a03b4b77909f17f60d2c89b87b3084210642118827214e0b2c0fa8ff28027017c005815b042a004c22d82e306960c8400a8ce904220bdc0c7805129c6057200ac05f02b605bc04c811d00ce015400a80bb0f5e21bc00b81270e6a12dc03d401780be056c304803501ed0056bc481a30e69004e005805f02b6004c192800d097227fa009c2151ed2098c138826f209a42ac73a97890e320092006c05f02b6017c005800d07f20c2c000400d80160c2c005805f001a006c178801708b603040fa80910026005200dc00b002e0544060822528c600c414d4015801a005414940178016030402c40158016017c06081bf0386075c31b888110d20762009c00b006e04ec06087d5100207fc17185db071e130cb6c80ca801b002c00680c1000e00a401680150b26005c23f81f503fe09941f3801b0faa451c0ae80130179005600685650342017c005800d0a42034401480c1000e0c0411e860900660cec41c800b001a15942cc80c10aea00542a58111007e07d411294f11aee01ccacc82230ed2039c00e4033801a15943428521002a0a74057862e805b00b413d40318bba0a0a016c00b00be00a40608007001a0fe40168031071600cc180827908fe033c2c981108067002c02f8029001a0304003802d0062145c1c5856507f212b4019886701ee04a40a68039019e25240d0852f070210142c983f11ffe1b7c0a58847003500e60d1800c8067017c006861b00b61322018c00b00be00342af83f9006208744f9832506160b42018c01512b500b600580c1010a00342b285750a3653f406b802303f6069a014c00b0182001c0a8800d0ce606e431c85e519e200b4014803113e6017c00581d910ca480400a96c7064a256a018c69704f500b602f800b0ce6003406080d103b2033425c886723ca075a014c05f001619cc00681d910ce186c8f284c903ae016a00dc00b00be030400d8301046e109c04894b48037002c02f80c1038206fc0488dbe801b002c02f801300360fe400b8001018200340ad823305760c8c03a81f503fe091c14982f105c6075c040819b007622043de886922c652d40ec400d8016017c304801b02b6003411e8027809601d200dc00b00be0fe400b800108e2006c0dc80270c1208f41228286804f002c02f801307f2005c000801b030a18f40dc802904da11bc04c8281047611c406082c30082019c36e80bb26fe08fa00dc05f07f2005c00085dd0bca0a0411d80130081005e185800a802b41e402f800b002a01d41fc815b002e0c040eb8881110a21a43fc815706c219cc18c953f0a7a075200bc00b002a005c03a401581e2) (ReplayFast.packedGroup 4 0xb4021821d00190016000800f1c46000c13680b5027e006c002801300e9003e002800304da02d40078715024e004414280f905c60aec12883508023009c002400f801e000c13680b504ce004400a800500ea1bd411d8143000609b405a834f05761c7c14d80ab036a35da007c00500ea1bd411d8143000609b405a8001001e099c0088047002a0d3c15d871f01fa0234b90806c802b001403a800100270a1425c401180220b8c7bc82731c79004600887dd06690046138826f1cf1003e38a819d024d0016001826d016a00040028f7b046609c42d0826321a239ec015905a800b04fc7118044800300dc13e801f0001000e004801101a2000c16380148007002406880110006003cc4186c08007002400380110006001400b8048800b00240688011076601d405186f50476001423782a70cde04b400c400581e200240978133107a041a001c011015a004400285a30452000c1d9801101e204f427e80e50a1e00140ee846f21e20024068804d1a221b540098724809b0ecc008800503ba11bc00480d1002608340a4400b952a002a025c29900bd012637d805e808b390402f40438442002a020c20300bd00fe2da805e807b06b402f403b8716017a01cc55700bd00de0ca805e806b05c402f400d801a27fa019c00d12f100c600689f0805b))) (q (ReplayFast.packedGroup 2 0x4c018803b044a518cae08032802700140078029043a0034021802d0012164c00385230aca15d4a7e945900e209dc14280488023000c02b803e801f41e4002c02100060a04004802d0072000c4288833101e012c4188815007a010401a828102de1cd4018800d005e15a41574003800a41e400280030052) (q (ReplayFast.packedGroup 1 0x34021801d005a001c0018031097614641dd800b01ce0092001c0070006004403582250065001e002800f005208740068043005a002400380030b26) (ReplayFast.packedGroup 0 0x40028575001e008c0148523043a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39318 : (runProg 6 (evenMask 217) (s39318,get4 s39318 0) p39318).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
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
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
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
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h26 h64 h70 h76 h78 h87 h88 h90 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s39318 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3635,Z7618,(R u1 Z3 1)⟩,⟨(R u88 Z1136 88),Z5197,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1890,Z6614,Z1890,Z1890⟩,⟨(R u113 Z2613 113),Z7139,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3877,(R Z7781 u64 64),(R u1 Z200 1)⟩,⟨Z1365,Z5447,Z1365,Z1365⟩,⟨Z2057,Z6790,Z2057,Z2057⟩,⟨(R u87 Z2817 87),(R Z7289 u64 64),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u109 Z664 109),Z4476,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1523,(R Z5777 u126 126),Z1523,Z1523⟩,⟨(R u107 Z2233 107),(R Z6888 u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3044 107),(R Z7380 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u87 Z979 87),(R (R Z4956 u12 12) u76 76),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6206,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R Z2456 u64 64),(R Z6995 u70 70),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u124 Z3308 124),(R Z7482 u64 64),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3710,Z7698,(R u65 Z30 65)⟩,⟨(R u87 Z1194 87),Z5258,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1961,(R (R Z6715 u16 16) u70 70),Z1961,Z1961⟩,⟨(R u124 Z2663 124),(R Z7172 u64 64),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z4074 u12 12) u76 76),Z7798,(R u87 Z340 87)⟩,⟨Z1400,Z5662,Z1400,Z1400⟩,⟨Z2080,Z6813,Z2080,Z2080⟩,⟨Z2846,(R Z7307 u16 16),Z2846,Z2846⟩⟩,⟨⟨(R Z747 u16 16),Z4572,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1578,(R Z5821 u126 126),Z1578,Z1578⟩,⟨(R u107 Z2273 107),(R (R Z6918 u16 16) u70 70),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u124 Z3097 124),Z7402,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u88 Z1016 88),(R (R Z4998 u12 12) u76 76),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1775,Z6306,Z1775,Z1775⟩,⟨(R u49 Z2495 49),(R Z7012 u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3380,(R Z7530 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3767,Z7735,(R u65 Z64 65)⟩,⟨Z1296,Z5288,Z1296,Z1296⟩,⟨(R Z1992 u70 70),Z6740,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u113 Z2718 113),Z7200,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4108 u12 12) u76 76),(R Z7831 u64 64),(R u1 Z414 1)⟩,⟨(R (R Z1460 u76 76) u90 90),Z5716,(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6846,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2880,(R (R Z7331 u16 16) u64 64),Z2880,Z2880⟩⟩,⟨⟨(R u78 Z807 78),Z4708,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u87 Z1609 87),Z5990,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2319 109),(R Z6937 u70 70),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 Z3147 109),Z7434,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z1064 u23 23),(R (R Z5016 u12 12) u76 76),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1837,Z6430,Z1837,Z1837⟩,⟨(R u113 Z2519 113),(R (R Z7036 u64 64) u70 70),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3491,(R Z7560 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3821,Z7763,(R u65 Z128 65)⟩,⟨(R u26 Z1317 26),(R Z5380 u126 126),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2035,(R Z6771 u16 16),Z2035,Z2035⟩,⟨Z2772,Z7253,Z2772,Z2772⟩⟩,⟨⟨(R u107 Z554 107),Z4230,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1499,Z5754,Z1499,Z1499⟩,⟨(R u43 Z2212 43),Z6863,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u26 Z2953 26),(R Z7362 u16 16),(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨Z922,(R (R (R Z4935 u12 12) u76 76) u126 126),Z922,Z922⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R Z6068 u70 70),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2356 109),(R Z6963 u70 70),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3237,Z7457,Z3237,Z3237⟩⟩,⟨⟨Z1104,(R (R Z5035 u12 12) u76 76),Z1104,Z1104⟩,⟨Z1874,Z6546,Z1874,Z1874⟩,⟨(R u113 Z2551 113),Z7087,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3570,(R Z7596 u64 64),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3654,(R Z7626 u64 64),(R u1 Z18 1)⟩,⟨(R u88 (R u87 Z1176 87) 88),Z5203,(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨(R u109 Z1924 109),Z6638,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2628,(R Z7144 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z237 65),Z3881,Z7785,(R u65 Z237 65)⟩,⟨Z1383,Z5465,Z1383,Z1383⟩,⟨Z2061,Z6795,Z2061,Z2061⟩,⟨Z2821,(R Z7294 u16 16),Z2821,Z2821⟩⟩,⟨⟨(R u78 Z709 78),Z4524,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u26 Z1530 26),Z5782,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u107 Z2237 107),(R Z6895 u70 70),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 Z3082 124),(R Z7385 u16 16),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z986,(R (R Z4960 u12 12) u76 76),Z986,Z986⟩,⟨Z1731,(R Z6230 u64 64),Z1731,Z1731⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6999 u70 70),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3318,(R Z7487 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z35,Z3733,Z7703,Z35⟩,⟨(R u88 (R u87 Z1231 87) 88),Z5264,(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,⟨Z1966,(R Z6721 u70 70),Z1966,Z1966⟩,⟨(R u124 Z2671 124),(R Z7178 u16 16),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z344,(R (R Z4080 u12 12) u76 76),Z7805,Z344⟩,⟨Z1409,Z5682,Z1409,Z1409⟩,⟨Z2087,Z6833,Z2087,Z2087⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7315 u16 16),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z752,Z4588,Z752,Z752⟩,⟨Z1585,Z5834,Z1585,Z1585⟩,⟨(R u45 Z2300 45),(R (R Z6923 u16 16) u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3101 124),Z7408,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u88 Z1026 88),(R (R Z5003 u12 12) u76 76),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1781,Z6326,Z1781,Z1781⟩,⟨(R u113 Z2507 113),(R (R Z7021 u64 64) u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3394,Z7535,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3793,Z7739,(R u65 Z71 65)⟩,⟨(R Z1304 u90 90),Z5297,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z1996,(R Z6748 u16 16),Z1996,Z1996⟩,⟨Z2731,Z7217,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4118 u12 12) u76 76),(R Z7836 u64 64),(R u65 Z446 65)⟩,⟨Z1471,Z5727,Z1471,Z1471⟩,⟨Z2177,Z6850,Z2177,Z2177⟩,⟨(R u88 Z2885 88),(R Z7347 u16 16),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4732 u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u87 Z1613 87),Z6006,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2323 109),(R Z6941 u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3176,Z7442,Z3176,Z3176⟩⟩,⟨⟨(R u87 Z1070 87),(R (R Z5021 u12 12) u76 76),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1853,(R Z6448 u64 64),Z1853,Z1853⟩,⟨(R u49 Z2523 49),(R Z7058 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3500,Z7578,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3829,(R Z7768 u64 64),(R u8 Z154 8)⟩,⟨(R u26 Z1321 26),Z5390,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2044,(R Z6775 u16 16),Z2044,Z2044⟩,⟨(R Z2782 u126 126),Z7258,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4248 u126 126),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1507,(R Z5759 u126 126),Z1507,Z1507⟩,⟨(R u43 Z2218 43),Z6871,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u124 Z2975 124),(R Z7366 u16 16),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z933 u90 90),(R (R Z4941 u12 12) u76 76),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u88 Z1656 88),(R Z6086 u70 70),(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6968 u70 70),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3244,Z7462,Z3244,Z3244⟩⟩,⟨⟨Z1114,(R (R (R Z5040 u12 12) u76 76) u126 126),Z1114,Z1114⟩,⟨Z1878,(R Z6568 u64 64),Z1878,Z1878⟩,⟨(R u113 Z2555 113),Z7101,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3589,Z7600,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3675,(R Z7631 u64 64),(R u65 Z22 65)⟩,⟨(R u88 (R u87 Z1180 87) 88),Z5210,(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨(R u109 Z1936 109),Z6666,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R Z2649 u60 60),(R Z7157 u64 64),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u8 Z251 8),Z3885,Z7789,(R u8 Z251 8)⟩,⟨Z1390,Z5481,Z1390,Z1390⟩,⟨(R u8 Z2065 8),Z6801,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R u87 Z2828 87),(R Z7299 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u78 (R Z718 u70 70) 78),Z4540,(R u78 (R Z718 u70 70) 78),(R u78 (R Z718 u70 70) 78)⟩,⟨(R u78 Z1548 78),Z5789,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u107 Z2241 107),(R (R Z6901 u16 16) u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z3089 124),(R (R Z7391 u16 16) u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z993,(R (R Z4965 u12 12) u76 76),Z993,Z993⟩,⟨Z1756,(R Z6250 u16 16),Z1756,Z1756⟩,⟨Z2480,(R Z7003 u70 70),Z2480,Z2480⟩,⟨Z3328,Z7496,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3758,(R Z7711 u64 64),(R u1 Z39 1)⟩,⟨(R u88 Z1240 88),Z5270,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z1972,(R Z6725 u70 70),Z1972,Z1972⟩,⟨Z2681,(R Z7186 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z4090 u12 12) u76 76),(R Z7814 u64 64),(R u8 Z354 8)⟩,⟨Z1413,Z5701,Z1413,Z1413⟩,⟨(R Z2098 u72 72),(R Z6838 u64 64),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2872,(R Z7322 u16 16),Z2872,Z2872⟩⟩,⟨⟨Z761,(R Z4642 u126 126),Z761,Z761⟩,⟨(R u87 Z1600 87),Z5846,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2310 45),(R (R Z6927 u16 16) u70 70),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3105,Z7414,Z3105,Z3105⟩⟩,⟨⟨Z1030,(R (R Z5007 u12 12) u76 76),Z1030,Z1030⟩,⟨(R u43 Z1801 43),Z6350,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2511 113),(R Z7025 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3460,(R Z7545 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3800,Z7748,(R u1 Z91 1)⟩,⟨(R u26 Z1309 26),(R Z5312 u126 126),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2020,Z6758,Z2020,Z2020⟩,⟨Z2749,Z7238,Z2749,Z2749⟩⟩,⟨⟨(R u26 Z469 26),Z4196,(R Z7842 u64 64),(R u26 Z469 26)⟩,⟨Z1487,Z5734,Z1487,Z1487⟩,⟨Z2197,Z6854,Z2197,Z2197⟩,⟨(R u49 Z2902 49),(R Z7353 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4926 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1617,(R Z6028 u64 64),Z1617,Z1617⟩,⟨(R u109 Z2327 109),(R (R Z6945 u64 64) u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3182 u64 64),Z7448,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u87 Z1082 87),(R (R Z5025 u12 12) u76 76),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1860,Z6510,Z1860,Z1860⟩,⟨(R u49 Z2527 49),(R (R Z7067 u16 16) u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3517,(R Z7587 u64 64),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z183,Z3854,Z7772,Z183⟩,⟨(R u26 Z1325 26),Z5396,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2049,Z6779,Z2049,Z2049⟩,⟨(R Z2786 u126 126),Z7263,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4340,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1514,(R Z5766 u126 126),Z1514,Z1514⟩,⟨(R u43 Z2224 43),Z6875,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3018 43),(R Z7371 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z958 u23 23),(R (R Z4945 u12 12) u76 76),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1664,Z6118,Z1664,Z1664⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6983 u70 70),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3261,(R Z7473 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u88 Z1122 88),(R (R (R Z5045 u12 12) u76 76) u126 126),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1882,Z6588,Z1882,Z1882⟩,⟨(R u49 Z2576 49),Z7118,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3614,(R Z7604 u64 64),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3684,Z7693,(R u65 Z26 65)⟩,⟨(R u88 (R u87 Z1184 87) 88),Z5248,(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨Z1950,Z6694,Z1950,Z1950⟩,⟨(R Z2653 u60 60),(R Z7162 u64 64),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z300,(R (R Z4058 u12 12) u76 76),(R Z7793 u64 64),Z300⟩,⟨Z1394,Z5653,Z1394,Z1394⟩,⟨(R u8 Z2069 8),Z6808,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2834,(R Z7303 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z4552,(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1572,Z5807,Z1572,Z1572⟩,⟨(R u43 Z2247 43),(R Z6908 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z3093 124),(R (R Z7396 u16 16) u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z1003,(R (R Z4994 u12 12) u76 76),Z1003,Z1003⟩,⟨Z1771,(R (R Z6289 u16 16) u64 64),Z1771,Z1771⟩,⟨Z2484,(R Z7007 u70 70),Z2484,Z2484⟩,⟨Z3359,Z7522,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3762,(R Z7729 u64 64),(R u1 Z43 1)⟩,⟨(R u26 Z1255 26),Z5276,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z1983,Z6734,Z1983,Z1983⟩,⟨(R u113 Z2708 113),Z7192,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),(R (R Z4100 u12 12) u76 76),Z7821,(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨(R u26 Z1424 26),Z5710,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6842,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u88 Z2876 88),(R Z7326 u16 16),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z774,Z4658,Z774,Z774⟩,⟨Z1605,(R Z5956 u70 70),Z1605,Z1605⟩,⟨(R u109 Z2314 109),(R (R (R Z6931 u16 16) u64 64) u70 70),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 Z3115 45),Z7419,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u88 Z1034 88),(R (R Z5012 u12 12) u76 76),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u107 Z1827 107),Z6406,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2515 113),(R Z7031 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3465,Z7554,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3816,Z7757,(R u65 Z117 65)⟩,⟨(R u26 Z1313 26),Z5374,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2026,(R Z6766 u16 16),Z2026,Z2026⟩,⟨Z2757,Z7246,Z2757,Z2757⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4212,(R Z7850 u64 64),(R (R Z509 u76 76) u90 90)⟩,⟨Z1494,(R Z5745 u126 126),Z1494,Z1494⟩,⟨Z2203,Z6858,Z2203,Z2203⟩,⟨(R u113 Z2937 113),(R Z7357 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u26 Z894 26),(R (R Z4930 u12 12) u76 76),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1626,(R Z6050 u70 70),Z1626,Z1626⟩,⟨(R u45 Z2332 45),(R (R Z6958 u64 64) u70 70),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3232 u64 64),Z7453,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1100,(R (R Z5030 u12 12) u76 76),Z1100,Z1100⟩,⟨Z1866,(R Z6530 u64 64),Z1866,Z1866⟩,⟨(R u49 Z2531 49),Z7076,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3525,Z7592,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z3873,Z7777,(R (R Z192 u72 72) u76 76)⟩,⟨(R u26 Z1330 26),(R Z5406 u126 126),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u8 Z2053 8),Z6786,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R Z2810 u23 23),Z7281,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4364 u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1518,Z5770,Z1518,Z1518⟩,⟨(R u107 Z2228 107),(R Z6883 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7375 u16 16),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u87 Z967 87),(R (R (R Z4950 u12 12) u76 76) u126 126),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u88 Z1669 88),Z6178,(R u88 Z1669 88),(R u88 Z1669 88)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6991 u64 64) u70 70),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u124 Z3296 124),Z7477,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z1128,(R (R Z5050 u12 12) u76 76),Z1128,Z1128⟩,⟨Z1886,(R Z6600 u64 64),Z1886,Z1886⟩,⟨(R u113 Z2603 113),Z7131,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3619,(R Z7611 u64 64),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3639,Z7619,(R u1 Z4 1)⟩,⟨Z1139,Z5198,Z1139,Z1139⟩,⟨(R u45 Z1892 45),Z6618,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2616 113),Z7140,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3878,Z7782,(R u1 Z206 1)⟩,⟨Z1371,Z5448,Z1371,Z1371⟩,⟨(R u8 Z2058 8),Z6791,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2818,(R Z7291 u64 64),Z2818,Z2818⟩⟩,⟨⟨(R u78 Z698 78),(R Z4506 u126 126),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u26 Z1524 26),Z5778,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u107 Z2234 107),(R Z6891 u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3045 107),(R (R Z7382 u16 16) u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u87 Z980 87),(R (R Z4957 u12 12) u76 76),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6210,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2457 u16 16),(R Z6996 u70 70),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u124 Z3309 124),Z7483,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3712,Z7699,(R u65 Z31 65)⟩,⟨(R u87 Z1200 87),Z5259,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1962,(R Z6716 u70 70),Z1962,Z1962⟩,⟨(R u124 Z2665 124),(R Z7173 u16 16),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z341,(R (R Z4076 u12 12) u76 76),(R Z7802 u64 64),Z341⟩,⟨Z1401,(R Z5670 u126 126),Z1401,Z1401⟩,⟨Z2081,(R Z6817 u64 64),Z2081,Z2081⟩,⟨Z2852,(R Z7309 u16 16),Z2852,Z2852⟩⟩,⟨⟨(R Z748 u16 16),Z4574,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1579,Z5828,Z1579,Z1579⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R Z6919 u16 16) u70 70),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u124 Z3098 124),Z7405,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u88 Z1020 88),(R (R (R Z5000 u12 12) u76 76) u126 126),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1778,Z6310,Z1778,Z1778⟩,⟨(R u49 Z2500 49),(R Z7013 u70 70),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3388,Z7532,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3769,Z7736,(R u65 Z65 65)⟩,⟨Z1299,(R Z5290 u126 126),Z1299,Z1299⟩,⟨(R Z1993 u70 70),Z6742,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u113 Z2719 113),(R Z7201 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4114 u12 12) u76 76) u126 126),(R Z7832 u64 64),(R u65 Z434 65)⟩,⟨Z1466,Z5717,Z1466,Z1466⟩,⟨Z2155,(R Z6847 u64 64),Z2155,Z2155⟩,⟨(R u88 Z2881 88),(R Z7343 u16 16),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u78 Z819 78),(R Z4716 u126 126),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1610,Z5992,Z1610,Z1610⟩,⟨(R u109 Z2320 109),(R Z6938 u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3150 109),Z7435,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z1065 u23 23),(R (R Z5017 u12 12) u76 76),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1849,Z6438,Z1849,Z1849⟩,⟨(R u113 Z2520 113),Z7043,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3495,(R Z7563 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3825,Z7764,(R u65 Z130 65)⟩,⟨(R u26 Z1318 26),Z5381,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2038,(R Z6772 u16 16),Z2038,Z2038⟩,⟨Z2776,Z7255,Z2776,Z2776⟩⟩,⟨⟨(R u107 Z556 107),Z4238,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1500,Z5755,Z1500,Z1500⟩,⟨(R u43 Z2213 43),(R Z6868 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u26 Z2956 26),(R Z7363 u16 16),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z4936 u12 12) u76 76),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z6074 u70 70),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2357 109),(R Z6965 u70 70),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3238,Z7458,Z3238,Z3238⟩⟩,⟨⟨Z1105,(R (R Z5036 u12 12) u76 76),Z1105,Z1105⟩,⟨Z1875,Z6550,Z1875,Z1875⟩,⟨(R u113 Z2552 113),Z7089,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3572,Z7597,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3656,Z7627,(R u65 Z19 65)⟩,⟨(R u88 (R u87 Z1177 87) 88),Z5204,(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨(R u109 Z1925 109),(R Z6650 u64 64),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2634,Z7146,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z239 65),Z3882,(R Z7786 u64 64),(R u65 Z239 65)⟩,⟨Z1387,Z5473,Z1387,Z1387⟩,⟨(R u8 Z2062 8),Z6796,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u87 Z2822 87),(R Z7296 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u78 Z710 78),Z4530,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u26 Z1532 26),(R Z5784 u126 126),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u107 Z2238 107),(R Z6897 u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 Z3083 124),(R Z7386 u16 16),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z989,(R (R Z4961 u12 12) u76 76),Z989,Z989⟩,⟨Z1742,(R Z6232 u64 64),Z1742,Z1742⟩,⟨Z2475,(R (R Z7000 u64 64) u70 70),Z2475,Z2475⟩,⟨Z3319,(R Z7488 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,(R Z7704 u64 64),(R u1 Z36 1)⟩,⟨(R u88 (R u87 Z1232 87) 88),(R Z5266 u126 126),(R u88 (R u87 Z1232 87) 88),(R u88 (R u87 Z1232 87) 88)⟩,⟨Z1967,(R Z6722 u70 70),Z1967,Z1967⟩,⟨(R u124 Z2672 124),(R Z7179 u16 16),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z4082 u12 12) u76 76),Z7806,(R u87 Z345 87)⟩,⟨Z1410,(R Z5685 u126 126),Z1410,Z1410⟩,⟨Z2089,Z6834,Z2089,Z2089⟩,⟨Z2867,(R Z7316 u16 16),Z2867,Z2867⟩⟩,⟨⟨Z755,Z4630,Z755,Z755⟩,⟨Z1588,(R Z5837 u126 126),Z1588,Z1588⟩,⟨(R u45 Z2301 45),(R (R Z6924 u16 16) u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3102 124),(R Z7410 u64 64),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u88 Z1027 88),(R (R Z5004 u12 12) u76 76),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1782,Z6342,Z1782,Z1782⟩,⟨(R u113 Z2508 113),(R Z7022 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3395,Z7536,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3794,(R Z7740 u64 64),(R Z87 u70 70)⟩,⟨(R Z1305 u90 90),Z5303,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2006,Z6750,Z2006,Z2006⟩,⟨Z2734,Z7218,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4119 u12 12) u76 76),Z7838,(R u65 Z449 65)⟩,⟨Z1475,Z5728,Z1475,Z1475⟩,⟨Z2178,Z6851,Z2178,Z2178⟩,⟨(R u88 Z2886 88),(R Z7349 u16 16),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4921 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1614,Z6008,Z1614,Z1614⟩,⟨(R u109 Z2324 109),(R Z6942 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3179 u64 64),(R Z7443 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u87 Z1071 87),(R (R Z5022 u12 12) u76 76),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1856,Z6494,Z1856,Z1856⟩,⟨(R u49 Z2524 49),(R Z7059 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3501,Z7579,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3830,Z7769,(R u8 Z160 8)⟩,⟨(R u26 Z1322 26),Z5392,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2046,(R Z6776 u16 16),Z2046,Z2046⟩,⟨Z2783,Z7259,Z2783,Z2783⟩⟩,⟨⟨Z618,Z4252,Z618,Z618⟩,⟨Z1509,Z5761,Z1509,Z1509⟩,⟨(R u43 Z2221 43),Z6872,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u124 Z2986 124),(R Z7367 u16 16),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z4942 u12 12) u76 76),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u88 Z1659 88),(R Z6094 u70 70),(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6969 u70 70),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3246,Z7464,Z3246,Z3246⟩⟩,⟨⟨Z1115,(R (R Z5041 u12 12) u76 76),Z1115,Z1115⟩,⟨Z1879,Z6574,Z1879,Z1879⟩,⟨(R u113 Z2556 113),Z7102,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3591,Z7601,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3677,(R Z7632 u64 64),(R u65 Z23 65)⟩,⟨(R u88 (R u87 Z1181 87) 88),Z5213,(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z1939,(R Z6672 u64 64),Z1939,Z1939⟩,⟨(R Z2650 u60 60),Z7158,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u8 Z260 8),Z3886,(R Z7790 u64 64),(R u8 Z260 8)⟩,⟨Z1391,Z5483,Z1391,Z1391⟩,⟨Z2066,Z6802,Z2066,Z2066⟩,⟨Z2830,(R Z7300 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),(R Z4546 u126 126),(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨(R u78 Z1553 78),Z5791,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨Z2242,(R Z6902 u70 70),Z2242,Z2242⟩,⟨(R u124 Z3090 124),(R Z7392 u16 16),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z997,(R (R Z4991 u12 12) u76 76),Z997,Z997⟩,⟨Z1768,(R Z6254 u16 16),Z1768,Z1768⟩,⟨Z2481,(R Z7004 u70 70),Z2481,Z2481⟩,⟨Z3351,(R Z7500 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3759,(R Z7722 u64 64),(R u1 Z40 1)⟩,⟨(R u88 Z1245 88),Z5271,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z1975,(R Z6727 u70 70),Z1975,Z1975⟩,⟨(R u49 Z2682 49),(R (R Z7187 u16 16) u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z357 8),(R (R Z4092 u12 12) u76 76),(R Z7816 u64 64),(R u8 Z357 8)⟩,⟨(R u26 Z1414 26),(R Z5707 u126 126),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R Z2099 u72 72),Z6839,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u88 Z2873 88),(R Z7323 u16 16),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z767,(R Z4644 u126 126),Z767,Z767⟩,⟨Z1601,(R Z5864 u126 126),Z1601,Z1601⟩,⟨(R u45 Z2311 45),(R (R Z6928 u16 16) u70 70),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u45 Z3108 45),Z7415,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z1031,(R (R Z5008 u12 12) u76 76),Z1031,Z1031⟩,⟨(R u107 Z1815 107),Z6378,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2512 113),(R (R Z7026 u64 64) u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3462,(R Z7551 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3810,Z7750,(R u1 Z100 1)⟩,⟨(R u26 Z1310 26),Z5353,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2021,(R Z6763 u64 64),Z2021,Z2021⟩,⟨Z2750,Z7239,Z2750,Z2750⟩⟩,⟨⟨(R u26 Z479 26),Z4206,(R Z7845 u64 64),(R u26 Z479 26)⟩,⟨Z1488,(R Z5736 u126 126),Z1488,Z1488⟩,⟨Z2200,(R Z6855 u64 64),Z2200,Z2200⟩,⟨(R u113 Z2924 113),(R Z7354 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4927 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u87 Z1618 87),(R Z6034 u70 70),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2328 109),(R Z6949 u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3183,Z7449,Z3183,Z3183⟩⟩,⟨⟨(R u87 Z1083 87),(R (R (R Z5027 u12 12) u76 76) u126 126),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1862,Z6514,Z1862,Z1862⟩,⟨(R u49 Z2528 49),Z7069,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3519,Z7588,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3861,Z7774,(R (R Z188 u72 72) u76 76)⟩,⟨(R u26 Z1326 26),Z5397,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2050,Z6782,Z2050,Z2050⟩,⟨Z2787,(R Z7264 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4344,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1515,Z5767,Z1515,Z1515⟩,⟨(R u43 Z2225 43),(R Z6877 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7372 u16 16),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R Z959 u23 23),(R (R Z4946 u12 12) u76 76),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u88 Z1665 88),(R Z6166 u64 64),(R u88 Z1665 88),(R u88 Z1665 88)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6986 u70 70),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3262,Z7474,Z3262,Z3262⟩⟩,⟨⟨(R u88 Z1123 88),(R (R Z5046 u12 12) u76 76),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1883,Z6594,Z1883,Z1883⟩,⟨(R u49 Z2579 49),Z7122,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3615,Z7606,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3688,Z7695,(R u65 Z27 65)⟩,⟨(R u87 Z1188 87),Z5250,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1955,(R Z6698 u64 64),Z1955,Z1955⟩,⟨(R Z2654 u60 60),Z7163,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u8 Z305 8),(R (R Z4060 u12 12) u76 76),(R Z7795 u64 64),(R u8 Z305 8)⟩,⟨Z1395,Z5655,Z1395,Z1395⟩,⟨Z2076,Z6809,Z2076,Z2076⟩,⟨Z2840,(R Z7304 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R u78 (R Z723 u70 70) 78),Z4558,(R u78 (R Z723 u70 70) 78),(R u78 (R Z723 u70 70) 78)⟩,⟨Z1573,Z5810,Z1573,Z1573⟩,⟨(R u107 Z2269 107),(R Z6913 u70 70),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 Z3094 124),(R (R Z7397 u16 16) u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z1004,(R (R Z4995 u12 12) u76 76),Z1004,Z1004⟩,⟨Z1772,(R (R Z6290 u16 16) u64 64),Z1772,Z1772⟩,⟨Z2485,(R (R Z7008 u64 64) u70 70),Z2485,Z2485⟩,⟨Z3372,Z7525,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,(R Z7732 u64 64),(R u1 Z44 1)⟩,⟨Z1280,Z5279,Z1280,Z1280⟩,⟨Z1986,Z6735,Z1986,Z1986⟩,⟨(R u113 Z2712 113),Z7193,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),(R (R Z4102 u12 12) u76 76),(R Z7822 u64 64),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨(R u124 Z1446 124),Z5711,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6843,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2877,(R Z7327 u16 16),Z2877,Z2877⟩⟩,⟨⟨Z775,Z4690,Z775,Z775⟩,⟨(R u87 Z1606 87),Z5962,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2315 109),(R Z6933 u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 Z3121 45),Z7420,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z1039,(R (R Z5013 u12 12) u76 76),Z1039,Z1039⟩,⟨(R u107 Z1828 107),Z6410,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2516 113),(R Z7032 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3467,(R Z7556 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3817,(R Z7758 u64 64),(R u65 Z118 65)⟩,⟨(R u26 Z1314 26),Z5375,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2028,(R Z6768 u16 16),Z2028,Z2028⟩,⟨Z2759,(R Z7247 u64 64),Z2759,Z2759⟩⟩,⟨⟨Z512,Z4216,(R Z7851 u64 64),Z512⟩,⟨Z1496,Z5746,Z1496,Z1496⟩,⟨Z2204,Z6859,Z2204,Z2204⟩,⟨Z2942,(R Z7358 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R u26 Z901 26),(R (R Z4931 u12 12) u76 76),(R u26 Z901 26),(R u26 Z901 26)⟩,⟨(R (R Z1646 u16 16) u24 24),(R Z6058 u70 70),(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u45 Z2334 45),(R Z6960 u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3234 u64 64),Z7454,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1101,(R (R Z5031 u12 12) u76 76),Z1101,Z1101⟩,⟨Z1867,(R Z6532 u64 64),Z1867,Z1867⟩,⟨(R u49 Z2532 49),Z7078,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3528,Z7593,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z3874,Z7778,(R (R Z193 u72 72) u76 76)⟩,⟨Z1360,Z5414,Z1360,Z1360⟩,⟨Z2054,Z6787,Z2054,Z2054⟩,⟨(R Z2813 u23 23),(R Z7282 u64 64),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u109 Z659 109),Z4368,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1519,(R Z5772 u126 126),Z1519,Z1519⟩,⟨(R u107 Z2229 107),(R (R Z6885 u16 16) u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3037 107),(R (R Z7376 u16 16) u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u87 Z968 87),(R (R Z4951 u12 12) u76 76),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1670,Z6182,Z1670,Z1670⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6992 u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u124 Z3297 124),(R Z7478 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z1130,(R (R (R Z5052 u12 12) u76 76) u126 126),Z1130,Z1130⟩,⟨Z1887,Z6605,Z1887,Z1887⟩,⟨(R u113 Z2604 113),Z7133,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3620,Z7612,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3641,(R Z7622 u64 64),(R u1 Z8 1)⟩,⟨(R Z1146 u70 70),Z5200,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u45 Z1898 45),(R Z6626 u64 64),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2617 113),Z7141,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3879,Z7783,(R u65 Z232 65)⟩,⟨Z1381,Z5455,Z1381,Z1381⟩,⟨(R u8 Z2059 8),(R Z6792 u64 64),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2819,(R Z7292 u64 64),Z2819,Z2819⟩⟩,⟨⟨(R u78 Z700 78),Z4510,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u26 Z1526 26),Z5779,(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨(R u107 Z2235 107),(R Z6892 u70 70),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z3079 124),(R Z7383 u16 16),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u87 Z981 87),(R (R Z4958 u12 12) u76 76),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6214,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6997 u70 70),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3314 u126 126),Z7484,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3713,Z7700,(R u65 Z32 65)⟩,⟨(R u88 (R u87 Z1228 87) 88),Z5260,(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨Z1964,(R Z6717 u70 70),Z1964,Z1964⟩,⟨(R u124 Z2668 124),(R Z7175 u16 16),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u87 Z342 87),(R (R Z4077 u12 12) u76 76),Z7803,(R u87 Z342 87)⟩,⟨Z1407,Z5671,Z1407,Z1407⟩,⟨Z2083,Z6829,Z2083,Z2083⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7310 u16 16),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z749 u16 16),Z4576,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1582,(R Z5830 u126 126),Z1582,Z1582⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z6921 u16 16) u70 70),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 Z3099 124),Z7406,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u88 Z1021 88),(R (R Z5001 u12 12) u76 76),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1779,Z6312,Z1779,Z1779⟩,⟨(R u49 Z2505 49),(R (R Z7015 u64 64) u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3392,Z7533,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3773,Z7737,(R u65 Z69 65)⟩,⟨(R Z1301 u90 90),Z5291,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R Z1994 u70 70),Z6744,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u113 Z2725 113),Z7210,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4116 u12 12) u76 76) u126 126),Z7833,(R u65 Z437 65)⟩,⟨Z1467,(R Z5723 u126 126),Z1467,Z1467⟩,⟨Z2175,Z6848,Z2175,Z2175⟩,⟨(R u88 Z2882 88),(R Z7344 u16 16),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R (R Z828 u72 72) u76 76),Z4718,(R (R Z828 u72 72) u76 76),(R (R Z828 u72 72) u76 76)⟩,⟨Z1611,Z5994,Z1611,Z1611⟩,⟨(R u109 Z2321 109),(R Z6939 u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 Z3151 109),Z7438,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1067,(R (R (R Z5019 u12 12) u76 76) u126 126),Z1067,Z1067⟩,⟨Z1850,Z6442,Z1850,Z1850⟩,⟨(R u113 Z2521 113),(R Z7052 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3496,(R Z7565 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z139,Z3826,(R Z7765 u64 64),Z139⟩,⟨(R u26 Z1319 26),Z5383,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2041,(R Z6773 u16 16),Z2041,Z2041⟩,⟨Z2779,(R Z7256 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R u107 Z557 107),Z4240,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1501,Z5756,Z1501,Z1501⟩,⟨(R u43 Z2214 43),Z6869,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u26 Z2964 26),(R Z7364 u16 16),(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩,⟨⟨(R Z931 u90 90),(R (R Z4937 u12 12) u76 76),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),(R Z6078 u70 70),(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6966 u70 70),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3239,Z7459,Z3239,Z3239⟩⟩,⟨⟨Z1112,(R (R Z5037 u12 12) u76 76),Z1112,Z1112⟩,⟨Z1876,Z6554,Z1876,Z1876⟩,⟨(R u113 Z2553 113),Z7097,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3574,Z7598,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3671,Z7628,(R u65 Z20 65)⟩,⟨(R u88 (R u87 Z1178 87) 88),(R Z5206 u126 126),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨(R u109 Z1930 109),Z6654,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2640,Z7147,Z2640,Z2640⟩⟩,⟨⟨(R Z244 u70 70),Z3883,Z7787,(R Z244 u70 70)⟩,⟨Z1388,Z5474,Z1388,Z1388⟩,⟨Z2063,Z6797,Z2063,Z2063⟩,⟨(R u87 Z2823 87),(R Z7297 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u78 Z713 78),Z4536,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1534,Z5785,Z1534,Z1534⟩,⟨(R u107 Z2239 107),(R Z6898 u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z3085 124),(R (R Z7387 u16 16) u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z991,(R (R Z4962 u12 12) u76 76),Z991,Z991⟩,⟨Z1754,(R Z6234 u16 16),Z1754,Z1754⟩,⟨Z2478,(R Z7001 u70 70),Z2478,Z2478⟩,⟨Z3320,Z7491,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3739,Z7706,(R u1 Z37 1)⟩,⟨(R u88 (R u87 Z1234 87) 88),Z5267,(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,⟨Z1969,(R Z6723 u70 70),Z1969,Z1969⟩,⟨(R u124 Z2674 124),(R Z7182 u16 16),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u87 Z346 87),(R (R Z4084 u12 12) u76 76),(R Z7807 u64 64),(R u87 Z346 87)⟩,⟨Z1411,Z5688,Z1411,Z1411⟩,⟨Z2092,Z6836,Z2092,Z2092⟩,⟨Z2869,(R (R Z7319 u16 16) u64 64),Z2869,Z2869⟩⟩,⟨⟨Z756,Z4632,Z756,Z756⟩,⟨Z1591,Z5843,Z1591,Z1591⟩,⟨(R u45 Z2308 45),(R (R Z6925 u16 16) u70 70),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 Z3103 124),Z7412,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u88 Z1028 88),(R (R Z5005 u12 12) u76 76),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1784,(R Z6346 u64 64),Z1784,Z1784⟩,⟨(R u113 Z2509 113),(R Z7023 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3397,(R Z7538 u64 64),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z88,Z3795,Z7742,Z88⟩,⟨Z1306,(R Z5305 u126 126),Z1306,Z1306⟩,⟨Z2017,Z6754,Z2017,Z2017⟩,⟨Z2745,Z7223,Z2745,Z2745⟩⟩,⟨⟨Z455,(R (R Z4120 u12 12) u76 76),(R Z7839 u64 64),Z455⟩,⟨Z1477,(R Z5730 u126 126),Z1477,Z1477⟩,⟨Z2195,Z6852,Z2195,Z2195⟩,⟨Z2887,(R Z7351 u16 16),Z2887,Z2887⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4922 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u87 Z1615 87),Z6014,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2325 109),(R Z6943 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3180 u64 64),Z7444,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u87 Z1072 87),(R (R Z5023 u12 12) u76 76),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1858,Z6498,Z1858,Z1858⟩,⟨(R u49 Z2525 49),(R Z7060 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3505,Z7583,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3831,Z7770,(R Z165 u12 12)⟩,⟨(R u26 Z1323 26),Z5393,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2047,(R Z6777 u16 16),Z2047,Z2047⟩,⟨(R Z2784 u126 126),Z7260,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u45 Z634 45),Z4324,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1510,Z5763,Z1510,Z1510⟩,⟨(R u43 Z2222 43),(R Z6873 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7368 u16 16),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z936,(R (R Z4943 u12 12) u76 76),Z936,Z936⟩,⟨(R u88 Z1660 88),(R (R Z6098 u64 64) u70 70),(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6970 u64 64) u70 70),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3258,(R Z7467 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R Z1117 u24 24),(R (R Z5042 u12 12) u76 76),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1880,Z6578,Z1880,Z1880⟩,⟨(R u113 Z2557 113),Z7103,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3595,Z7602,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3680,Z7688,(R u65 Z24 65)⟩,⟨(R u88 (R u87 Z1182 87) 88),Z5214,(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨Z1943,Z6674,Z1943,Z1943⟩,⟨Z2651,Z7159,Z2651,Z2651⟩⟩,⟨⟨(R u8 Z263 8),(R (R Z4054 u12 12) u76 76),Z7791,(R u8 Z263 8)⟩,⟨Z1392,Z5484,Z1392,Z1392⟩,⟨(R u8 Z2067 8),Z6803,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u87 Z2831 87),(R Z7301 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u78 Z720 78),(R Z4548 u126 126),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R u78 Z1559 78),Z5792,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u43 Z2243 43),(R Z6904 u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z3091 124),(R Z7393 u16 16),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z998,(R (R Z4992 u12 12) u76 76),Z998,Z998⟩,⟨Z1769,(R Z6278 u16 16),Z1769,Z1769⟩,⟨Z2482,(R Z7005 u70 70),Z2482,Z2482⟩,⟨Z3352,Z7517,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3760,(R Z7726 u64 64),(R u1 Z41 1)⟩,⟨(R u88 (R Z1253 u72 72) 88),Z5273,(R u88 (R Z1253 u72 72) 88),(R u88 (R Z1253 u72 72) 88)⟩,⟨Z1980,(R (R Z6730 u64 64) u70 70),Z1980,Z1980⟩,⟨(R u49 Z2688 49),Z7189,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z4094 u12 12) u76 76),(R Z7817 u64 64),(R u8 Z360 8)⟩,⟨(R u26 Z1415 26),Z5708,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R Z2100 u72 72),Z6840,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2874,(R Z7324 u16 16),Z2874,Z2874⟩⟩,⟨⟨Z772,Z4648,Z772,Z772⟩,⟨Z1602,(R Z5868 u126 126),Z1602,Z1602⟩,⟨(R u45 Z2312 45),(R (R Z6929 u16 16) u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 Z3111 45),Z7417,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u88 Z1032 88),(R (R (R Z5010 u12 12) u76 76) u126 126),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u107 Z1818 107),Z6386,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2513 113),(R Z7027 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3463,Z7552,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3811,Z7754,(R u65 Z115 65)⟩,⟨(R u26 Z1311 26),Z5363,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2022,(R Z6764 u16 16),Z2022,Z2022⟩,⟨Z2754,Z7242,Z2754,Z2754⟩⟩,⟨⟨(R u78 Z492 78),Z4208,(R Z7847 u64 64),(R u78 Z492 78)⟩,⟨Z1489,Z5737,Z1489,Z1489⟩,⟨Z2201,Z6856,Z2201,Z2201⟩,⟨(R u113 Z2928 113),(R Z7355 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4928 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1621,(R Z6042 u70 70),Z1621,Z1621⟩,⟨(R u45 Z2330 45),(R Z6950 u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3184 u64 64),Z7451,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z1093,(R (R Z5028 u12 12) u76 76),Z1093,Z1093⟩,⟨Z1863,Z6518,Z1863,Z1863⟩,⟨(R u49 Z2529 49),Z7072,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3521,Z7590,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3866,(R Z7775 u64 64),(R (R Z189 u72 72) u76 76)⟩,⟨(R u26 Z1327 26),Z5398,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2051,Z6783,Z2051,Z2051⟩,⟨Z2795,Z7266,Z2795,Z2795⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4352,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1516,Z5768,Z1516,Z1516⟩,⟨(R u107 Z2226 107),(R Z6880 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7373 u16 16),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z960,(R (R Z4947 u12 12) u76 76),Z960,Z960⟩,⟨(R u88 Z1666 88),(R Z6170 u16 16),(R u88 Z1666 88),(R u88 Z1666 88)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6988 u70 70),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3263,Z7475,Z3263,Z3263⟩⟩,⟨⟨(R u88 Z1125 88),(R (R Z5047 u12 12) u76 76),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1884,(R Z6597 u64 64),Z1884,Z1884⟩,⟨(R u49 Z2588 49),(R Z7127 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3617,Z7607,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3707,(R Z7696 u64 64),(R u65 Z28 65)⟩,⟨(R u87 Z1189 87),(R Z5256 u126 126),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1956,(R Z6710 u64 64),Z1956,Z1956⟩,⟨(R u124 Z2659 124),(R Z7166 u64 64),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u8 Z309 8),(R (R Z4062 u12 12) u76 76),(R Z7796 u64 64),(R u8 Z309 8)⟩,⟨Z1398,Z5658,Z1398,Z1398⟩,⟨Z2077,Z6811,Z2077,Z2077⟩,⟨Z2841,(R Z7305 u16 16),Z2841,Z2841⟩⟩,⟨⟨Z724,Z4560,Z724,Z724⟩,⟨Z1575,Z5818,Z1575,Z1575⟩,⟨(R u107 Z2270 107),(R (R Z6916 u64 64) u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 Z3095 124),Z7398,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z1005,(R (R Z4996 u12 12) u76 76),Z1005,Z1005⟩,⟨Z1773,(R (R Z6292 u16 16) u64 64),Z1773,Z1773⟩,⟨(R u49 Z2490 49),(R Z7010 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3375,Z7526,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3764,Z7733,(R u1 Z45 1)⟩,⟨Z1292,(R Z5283 u126 126),Z1292,Z1292⟩,⟨Z1990,Z6738,Z1990,Z1990⟩,⟨(R u113 Z2713 113),Z7196,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),(R (R Z4104 u12 12) u76 76),Z7828,(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨(R u124 Z1448 124),Z5713,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6844,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2878,(R Z7328 u16 16),Z2878,Z2878⟩⟩,⟨⟨Z776,Z4696,Z776,Z776⟩,⟨(R u87 Z1607 87),Z5978,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2316 109),(R Z6935 u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 Z3143 109),Z7421,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z1042,(R (R Z5014 u12 12) u76 76),Z1042,Z1042⟩,⟨(R u107 Z1830 107),Z6414,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2517 113),(R (R Z7033 u64 64) u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3488,Z7557,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3818,Z7759,(R u65 Z125 65)⟩,⟨(R u26 Z1315 26),Z5376,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2029,(R Z6769 u16 16),Z2029,Z2029⟩,⟨Z2763,Z7248,Z2763,Z2763⟩⟩,⟨⟨(R u43 Z531 43),Z4222,(R Z7852 u64 64),(R u43 Z531 43)⟩,⟨Z1497,Z5749,Z1497,Z1497⟩,⟨Z2205,Z6860,Z2205,Z2205⟩,⟨Z2946,(R Z7360 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z906,(R (R Z4932 u12 12) u76 76),Z906,Z906⟩,⟨(R (R Z1647 u24 24) u64 64),(R Z6062 u70 70),(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u45 Z2335 45),(R Z6961 u70 70),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3235 u64 64),Z7455,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1102,(R (R Z5032 u12 12) u76 76),Z1102,Z1102⟩,⟨Z1869,Z6534,Z1869,Z1869⟩,⟨(R u113 Z2549 113),(R Z7081 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3557,Z7594,Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z194,Z3875,Z7779,Z194⟩,⟨Z1361,(R Z5417 u126 126),Z1361,Z1361⟩,⟨Z2055,Z6788,Z2055,Z2055⟩,⟨Z2815,(R Z7286 u64 64),Z2815,Z2815⟩⟩,⟨⟨(R u109 Z660 109),Z4470,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u26 Z1520 26),Z5773,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u107 Z2230 107),(R Z6886 u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3041 107),(R Z7377 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u87 Z969 87),(R (R Z4954 u12 12) u76 76),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u88 Z1671 88),Z6190,(R u88 Z1671 88),(R u88 Z1671 88)⟩,⟨Z2435,(R Z6993 u70 70),Z2435,Z2435⟩,⟨Z3298,Z7479,Z3298,Z3298⟩⟩,⟨⟨(R u88 Z1132 88),(R (R Z5053 u12 12) u76 76),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1888,Z6606,Z1888,Z1888⟩,⟨(R u113 Z2605 113),(R Z7136 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3632,Z7613,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3652,Z7623,(R u1 Z16 1)⟩,⟨(R u88 (R u87 Z1175 87) 88),Z5202,(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨(R u109 Z1918 109),Z6630,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2626,Z7142,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z233 65),Z3880,Z7784,(R u65 Z233 65)⟩,⟨Z1382,Z5456,Z1382,Z1382⟩,⟨Z2060,Z6793,Z2060,Z2060⟩,⟨(R u87 Z2820 87),(R Z7293 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u78 Z703 78),Z4516,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1528,(R Z5781 u126 126),Z1528,Z1528⟩,⟨(R u107 Z2236 107),(R Z6893 u70 70),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 Z3080 124),(R Z7384 u16 16),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z982,(R (R Z4959 u12 12) u76 76),Z982,Z982⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6218,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6998 u70 70),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3317,(R Z7485 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,Z7701,(R u65 Z34 65)⟩,⟨(R u88 (R u87 Z1229 87) 88),Z5261,(R u88 (R u87 Z1229 87) 88),(R u88 (R u87 Z1229 87) 88)⟩,⟨Z1965,(R Z6718 u70 70),Z1965,Z1965⟩,⟨(R u124 Z2669 124),(R Z7177 u16 16),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z4078 u12 12) u76 76),Z7804,(R u87 Z343 87)⟩,⟨Z1408,Z5672,Z1408,Z1408⟩,⟨Z2086,Z6830,Z2086,Z2086⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7314 u16 16),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z750,(R Z4584 u126 126),Z750,Z750⟩,⟨Z1584,Z5831,Z1584,Z1584⟩,⟨(R u45 Z2299 45),(R (R Z6922 u16 16) u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3100 124),Z7407,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u88 Z1022 88),(R (R Z5002 u12 12) u76 76),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1780,Z6314,Z1780,Z1780⟩,⟨(R u113 Z2506 113),(R Z7016 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3393,Z7534,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3774,Z7738,(R u65 Z70 65)⟩,⟨(R Z1302 u90 90),Z5293,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R Z1995 u70 70),(R Z6747 u64 64),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u113 Z2726 113),(R Z7214 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4117 u12 12) u76 76),Z7834,(R u65 Z440 65)⟩,⟨Z1468,Z5725,Z1468,Z1468⟩,⟨Z2176,Z6849,Z2176,Z2176⟩,⟨(R u88 Z2884 88),(R Z7345 u16 16),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4720,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u87 Z1612 87),Z5996,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2322 109),(R Z6940 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3153 u126 126),Z7440,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R Z1068 u23 23),(R (R Z5020 u12 12) u76 76),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1852,(R Z6446 u64 64),Z1852,Z1852⟩,⟨Z2522,(R Z7053 u16 16),Z2522,Z2522⟩,⟨Z3498,(R Z7566 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z141,Z3827,(R Z7767 u64 64),Z141⟩,⟨(R u26 Z1320 26),Z5384,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2043,(R Z6774 u16 16),Z2043,Z2043⟩,⟨(R Z2781 u126 126),Z7257,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4246 u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1503,Z5757,Z1503,Z1503⟩,⟨(R u43 Z2216 43),Z6870,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u26 Z2965 26),(R Z7365 u16 16),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨Z932,(R (R Z4940 u12 12) u76 76),Z932,Z932⟩,⟨(R u88 Z1653 88),(R Z6082 u70 70),(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u109 Z2360 109),(R Z6967 u70 70),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3241,(R Z7460 u64 64),Z3241,Z3241⟩⟩,⟨⟨Z1113,(R (R Z5038 u12 12) u76 76),Z1113,Z1113⟩,⟨Z1877,Z6562,Z1877,Z1877⟩,⟨(R u113 Z2554 113),Z7098,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3575,Z7599,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3672,(R Z7629 u64 64),(R u65 Z21 65)⟩,⟨(R u88 (R u87 Z1179 87) 88),Z5207,(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨(R u109 Z1931 109),Z6658,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2647,(R Z7151 u64 64),Z2647,Z2647⟩⟩,⟨⟨(R u8 Z250 8),Z3884,Z7788,(R u8 Z250 8)⟩,⟨Z1389,Z5477,Z1389,Z1389⟩,⟨(R u8 Z2064 8),Z6800,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2827,(R Z7298 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R u78 Z716 78),Z4538,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u26 Z1537 26),(R Z5788 u126 126),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u107 Z2240 107),(R (R Z6900 u64 64) u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z3087 124),(R Z7388 u16 16),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z992,(R (R (R Z4964 u12 12) u76 76) u126 126),Z992,Z992⟩,⟨Z1755,(R Z6242 u16 16),Z1755,Z1755⟩,⟨Z2479,(R Z7002 u70 70),Z2479,Z2479⟩,⟨Z3322,Z7492,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,Z7708,(R u1 Z38 1)⟩,⟨(R u88 (R u87 Z1236 87) 88),Z5269,(R u88 (R u87 Z1236 87) 88),(R u88 (R u87 Z1236 87) 88)⟩,⟨Z1970,(R Z6724 u70 70),Z1970,Z1970⟩,⟨Z2677,(R Z7184 u16 16),Z2677,Z2677⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z4088 u12 12) u76 76),(R Z7811 u64 64),(R Z348 u72 72)⟩,⟨Z1412,(R Z5700 u126 126),Z1412,Z1412⟩,⟨(R Z2097 u72 72),Z6837,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u88 Z2870 88),(R Z7321 u16 16),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z758,Z4636,Z758,Z758⟩,⟨Z1599,(R Z5845 u126 126),Z1599,Z1599⟩,⟨(R u45 Z2309 45),(R (R Z6926 u16 16) u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 Z3104 124),Z7413,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z1029,(R (R Z5006 u12 12) u76 76),Z1029,Z1029⟩,⟨(R u43 Z1789 43),(R Z6348 u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2510 113),(R Z7024 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3399,Z7540,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3799,(R Z7747 u64 64),(R u1 Z89 1)⟩,⟨(R u26 Z1308 26),Z5309,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2018,Z6755,Z2018,Z2018⟩,⟨Z2748,(R Z7226 u64 64),Z2748,Z2748⟩⟩,⟨⟨Z459,Z4194,(R Z7841 u64 64),Z459⟩,⟨Z1480,Z5731,Z1480,Z1480⟩,⟨Z2196,Z6853,Z2196,Z2196⟩,⟨Z2893,(R (R Z7352 u16 16) u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4925 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u87 Z1616 87),(R Z6026 u64 64),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2326 109),(R Z6944 u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3181 u64 64),Z7447,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z1076,(R (R Z5024 u12 12) u76 76),Z1076,Z1076⟩,⟨Z1859,Z6506,Z1859,Z1859⟩,⟨(R u49 Z2526 49),(R Z7064 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3506,Z7584,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z177,Z3832,Z7771,Z177⟩,⟨(R u26 Z1324 26),(R Z5395 u126 126),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2048,(R (R Z6778 u16 16) u64 64),Z2048,Z2048⟩,⟨(R Z2785 u126 126),Z7261,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u45 Z638 45),Z4336,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1513,Z5764,Z1513,Z1513⟩,⟨(R u43 Z2223 43),Z6874,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3016 43),(R (R Z7369 u16 16) u64 64),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z957 u23 23),(R (R Z4944 u12 12) u76 76),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u88 Z1662 88),(R (R Z6100 u64 64) u70 70),(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6982 u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3260,Z7468,Z3260,Z3260⟩⟩,⟨⟨(R Z1121 u24 24),(R (R Z5043 u12 12) u76 76),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1881,Z6586,Z1881,Z1881⟩,⟨(R u113 Z2558 113),(R Z7106 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3613,Z7603,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3682,Z7691,(R u65 Z25 65)⟩,⟨(R u88 (R u87 Z1183 87) 88),Z5247,(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨Z1944,(R Z6686 u64 64),Z1944,Z1944⟩,⟨(R Z2652 u60 60),Z7160,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z272 u14 14),(R (R Z4056 u12 12) u76 76),Z7792,(R Z272 u14 14)⟩,⟨Z1393,Z5499,Z1393,Z1393⟩,⟨(R u8 Z2068 8),(R Z6805 u64 64),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R u87 Z2833 87),(R Z7302 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u78 (R Z721 u70 70) 78),Z4550,(R u78 (R Z721 u70 70) 78),(R u78 (R Z721 u70 70) 78)⟩,⟨(R (R Z1567 u90 90) u126 126),Z5798,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u43 Z2244 43),(R Z6907 u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z3092 124),(R (R Z7394 u16 16) u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z999,(R (R Z4993 u12 12) u76 76),Z999,Z999⟩,⟨Z1770,(R Z6280 u16 16),Z1770,Z1770⟩,⟨Z2483,(R Z7006 u70 70),Z2483,Z2483⟩,⟨Z3357,(R Z7521 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3761,Z7728,(R u1 Z42 1)⟩,⟨Z1254,(R Z5275 u126 126),Z1254,Z1254⟩,⟨Z1981,Z6733,Z1981,Z1981⟩,⟨(R u49 Z2694 49),Z7191,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z4096 u12 12) u76 76),Z7819,(R u8 Z366 8)⟩,⟨Z1418,Z5709,Z1418,Z1418⟩,⟨(R Z2101 u72 72),Z6841,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R u88 Z2875 88),(R Z7325 u16 16),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z773,Z4654,Z773,Z773⟩,⟨Z1604,(R Z5954 u70 70),Z1604,Z1604⟩,⟨(R u109 Z2313 109),(R (R Z6930 u16 16) u70 70),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 Z3113 45),Z7418,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u88 Z1033 88),(R (R Z5011 u12 12) u76 76),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u107 Z1819 107),(R Z6400 u64 64),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2514 113),(R (R Z7030 u64 64) u70 70),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3464,Z7553,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3813,Z7755,(R u65 Z116 65)⟩,⟨(R u26 Z1312 26),Z5372,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2025,(R Z6765 u16 16),Z2025,Z2025⟩,⟨Z2755,Z7244,Z2755,Z2755⟩⟩,⟨⟨(R u78 Z503 78),Z4210,(R Z7848 u64 64),(R u78 Z503 78)⟩,⟨Z1493,(R Z5741 u126 126),Z1493,Z1493⟩,⟨Z2202,Z6857,Z2202,Z2202⟩,⟨(R u113 Z2934 113),(R Z7356 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z883,(R (R Z4929 u12 12) u76 76),Z883,Z883⟩,⟨Z1625,(R Z6046 u70 70),Z1625,Z1625⟩,⟨(R u45 Z2331 45),(R Z6953 u70 70),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3211,(R Z7452 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z1095,(R (R Z5029 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1864,Z6526,Z1864,Z1864⟩,⟨(R u49 Z2530 49),Z7073,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3524,Z7591,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3868,Z7776,(R Z191 u76 76)⟩,⟨(R u26 Z1329 26),(R Z5401 u126 126),(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨Z2052,Z6784,Z2052,Z2052⟩,⟨(R Z2809 u23 23),(R Z7271 u64 64),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4356,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1517,Z5769,Z1517,Z1517⟩,⟨(R u107 Z2227 107),(R Z6882 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7374 u16 16),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R Z962 u23 23),(R (R Z4948 u12 12) u76 76),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u88 Z1668 88),Z6174,(R u88 Z1668 88),(R u88 Z1668 88)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6990 u70 70),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u124 Z3295 124),Z7476,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z1126,(R (R (R Z5049 u12 12) u76 76) u126 126),Z1126,Z1126⟩,⟨Z1885,(R Z6598 u64 64),Z1885,Z1885⟩,⟨(R u113 Z2602 113),Z7128,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3618,Z7608,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3708,Z7697,(R u65 Z29 65)⟩,⟨(R u87 Z1190 87),Z5257,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1959,(R Z6712 u64 64),Z1959,Z1959⟩,⟨(R u124 Z2662 124),(R Z7169 u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z326 u23 23),(R (R Z4064 u12 12) u76 76),Z7797,(R Z326 u23 23)⟩,⟨Z1399,(R Z5661 u126 126),Z1399,Z1399⟩,⟨Z2078,Z6812,Z2078,Z2078⟩,⟨Z2843,(R (R Z7306 u16 16) u64 64),Z2843,Z2843⟩⟩,⟨⟨(R Z746 u16 16),Z4562,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1576,Z5819,Z1576,Z1576⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z6917 u16 16) u70 70),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 Z3096 124),Z7401,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z1009,(R (R Z4997 u12 12) u76 76),Z1009,Z1009⟩,⟨Z1774,Z6298,Z1774,Z1774⟩,⟨(R u49 Z2491 49),(R Z7011 u70 70),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3378,Z7527,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3765,Z7734,(R u65 Z63 65)⟩,⟨Z1293,Z5287,Z1293,Z1293⟩,⟨(R Z1991 u70 70),Z6739,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u113 Z2714 113),Z7198,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z406,(R (R Z4106 u12 12) u76 76),(R Z7829 u64 64),Z406⟩,⟨(R u124 Z1457 124),(R Z5715 u126 126),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6845,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u88 Z2879 88),(R Z7330 u16 16),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u78 Z806 78),(R Z4704 u126 126),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1608,Z5986,Z1608,Z1608⟩,⟨(R u109 Z2317 109),(R Z6936 u70 70),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 Z3145 109),(R Z7422 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z1063 u23 23),(R (R Z5015 u12 12) u76 76),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1833,Z6422,Z1833,Z1833⟩,⟨(R u113 Z2518 113),(R (R Z7035 u64 64) u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3489,Z7558,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3820,(R Z7762 u64 64),(R u65 Z127 65)⟩,⟨(R u26 Z1316 26),Z5377,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2032,(R Z6770 u16 16),Z2032,Z2032⟩,⟨Z2770,Z7251,Z2770,Z2770⟩⟩,⟨⟨(R u107 Z551 107),Z4224,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1498,Z5753,Z1498,Z1498⟩,⟨Z2206,(R Z6862 u64 64),Z2206,Z2206⟩,⟨Z2952,(R (R Z7361 u16 16) u64 64),Z2952,Z2952⟩⟩,⟨⟨Z921,(R (R Z4933 u12 12) u76 76),Z921,Z921⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z6066 u70 70),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u45 Z2337 45),(R Z6962 u70 70),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3236 u64 64),Z7456,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z1103,(R (R (R Z5034 u12 12) u76 76) u126 126),Z1103,Z1103⟩,⟨Z1870,Z6542,Z1870,Z1870⟩,⟨(R u113 Z2550 113),Z7086,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3564,Z7595,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3876,Z7780,(R u1 Z195 1)⟩,⟨Z1362,Z5443,Z1362,Z1362⟩,⟨(R u8 Z2056 8),Z6789,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2816,Z7288,Z2816,Z2816⟩⟩,⟨⟨(R u109 Z663 109),Z4472,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1521,Z5774,Z1521,Z1521⟩,⟨(R u107 Z2232 107),(R Z6887 u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3042 107),(R Z7379 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z970,(R (R Z4955 u12 12) u76 76),Z970,Z970⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6198,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2446,(R Z6994 u70 70),Z2446,Z2446⟩,⟨(R u124 Z3307 124),Z7480,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u88 Z1134 88),(R (R (R Z5056 u12 12) u76 76) u126 126),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1889,Z6610,Z1889,Z1889⟩,⟨(R u113 Z2612 113),Z7138,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3633,(R Z7617 u64 64),Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39318 ok39318)
