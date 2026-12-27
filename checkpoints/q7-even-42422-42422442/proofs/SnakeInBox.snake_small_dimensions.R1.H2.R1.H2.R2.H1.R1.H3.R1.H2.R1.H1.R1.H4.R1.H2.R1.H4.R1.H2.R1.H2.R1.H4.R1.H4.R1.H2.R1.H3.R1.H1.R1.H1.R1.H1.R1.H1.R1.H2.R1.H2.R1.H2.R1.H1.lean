import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s26089 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309929) (lf 57349) (lf 57349)) (node (lf 1400875) (lf 136353267253326) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 134150351650836) (lf 1712209) (lf 1712209)) (lf 13503584177088541573222)) (node (node (lf 7379454317793297612932) (lf 98966247473176) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 64324987297813) (lf 1044957720103157796) (lf 64324987297813) (lf 64324987297813)) (node (lf 729113) (lf 936838887815643172) (lf 729113) (lf 729113)) (lf 8121147447)) (node (node (lf 99516071190661) (lf 1687630) (lf 99516071190661) (lf 99516071190661)) (node (lf 139100905971885) (lf 6051198665889813790732) (lf 139100905971885) (lf 139100905971885)) (node (lf 1013431976714698912) (lf 104465013653546) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 140204578824383)) (node (node (lf 12953329817) (lf 9371720695450234617886) (lf 12953329817) (lf 12953329817)) (node (lf 99135754527527676485877828) (lf 765699907113009166) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789388489) (lf 16375513144) (lf 132506789388489) (lf 132506789388489)) (lf 3506487))) (node (node (node (lf 4630585349) (lf 3449251) (lf 4630585349) (lf 4630585349)) (node (lf 59926672416805) (lf 9150666023434607001652) (lf 59926672416805) (lf 59926672416805)) (node (lf 123709085573321) (lf 1062942981286101034) (lf 123709085573321) (lf 123709085573321)) (lf 62129856946281)) (node (node (lf 1206988890263601156) (lf 9371810764144247308312) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1499191) (lf 1062972119552196658) (lf 1499191) (lf 1499191)) (node (lf 1007691) (lf 11006312484) (lf 1007691) (lf 1007691)) (lf 13872496543863466164280)) (node (node (lf 12282159251) (lf 105565330604086) (lf 12282159251) (lf 12282159251)) (node (lf 106115691372703) (lf 738667307924226060) (lf 106115691372703) (lf 106115691372703)) (node (lf 7315726437) (lf 104457765847088) (lf 7315726437) (lf 7315726437)) (lf 3326217)) (node (node (lf 125906229469349) (lf 8855337962174994251806) (lf 125906229469349) (lf 125906229469349)) (node (lf 8560262138234951729288) (lf 882793497827508244) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315742763) (lf 134153572876356) (lf 7315742763) (lf 7315742763)) (lf 3547567))) (node (node (node (lf 1105927) (lf 3473791) (lf 1105927) (lf 1105927)) (node (lf 1062952877763625100) (lf 8855446067257749012544) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8855446076609906966728) (lf 1310776) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 132507124990184)) (node (node (lf 13892706443) (lf 113260301500446) (lf 13892706443) (lf 13892706443)) (node (lf 1107989974220062870) (lf 630578718380752904) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1663131) (lf 1044926379994775590) (lf 1663131) (lf 1663131)) (lf 8523833451)) (node (node (lf 972865490711134356) (lf 139650862661696) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 175926222979120) (lf 93467883945996) (lf 175926222979120) (lf 175926222979120)) (node (lf 15906676901) (lf 13153894448) (lf 15906676901) (lf 15906676901)) (lf 3408159)) (node (node (lf 126455112851590) (lf 7379562412976084877352) (lf 126455112851590) (lf 126455112851590)) (node (lf 59928820162573) (lf 8781397857995132813332) (lf 59928820162573) (lf 59928820162573)) (lf 62129722466349) (lf 3457359))) (node (node (node (lf 79791760605869319544422404) (lf 138548666662936) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 133602810945683) (lf 9396019212) (lf 133602810945683) (lf 133602810945683)) (node (lf 1777863) (lf 16375873652) (lf 1777863) (lf 1777863)) (lf 8121131061)) (node (node (lf 936836692953890952) (lf 138549740404776) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 66524279119913) (lf 747672308692598792) (lf 66524279119913) (lf 66524279119913)) (node (lf 1040479) (lf 11408900138) (lf 1040479) (lf 1040479)) (lf 139104664527069)) (node (node (lf 105014166282395) (lf 136353267253326) (lf 105014166282395) (lf 105014166282395)) (node (lf 5302198343) (lf 1071933684510556172) (lf 5302198343) (lf 5302198343)) (node (lf 15503777959) (lf 104465550524466) (lf 15503777959) (lf 15503777959)) (lf 3162411)) (node (node (lf 57727649128485) (lf 112162400469046) (lf 57727649128485) (lf 57727649128485)) (node (lf 8707800064226900869260) (lf 8707664924895688933396) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 139104396091597) (lf 3490139)))) (node (node (node (node (lf 1161938600137375748) (lf 3244397) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 15704883371) (lf 139653010145376) (lf 15704883371) (lf 15704883371)) (node (lf 53331750412361) (lf 90170691354660) (lf 53331750412361) (lf 53331750412361)) (lf 140203907735783)) (node (node (lf 2885804043) (lf 123155503644696) (lf 2885804043) (lf 2885804043)) (node (lf 134702859460787) (lf 14966620196) (lf 134702859460787) (lf 134702859460787)) (node (lf 8120901705) (lf 11006246948) (lf 8120901705) (lf 8120901705)) (lf 16712130803)) (node (node (lf 98966046916740) (lf 2064508) (lf 98966046916740) (lf 98966046916740)) (node (lf 138551150149804) (lf 846758103201513484) (lf 138551150149804) (lf 138551150149804)) (node (lf 942181) (lf 127554758180906) (lf 942181) (lf 942181)) (lf 1148553160883421374)) (node (node (lf 1008911880453079192) (lf 136350046027806) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 99135754527527676485861384) (lf 93468018163726) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136905372803241) (lf 13960183888) (lf 136905372803241) (lf 136905372803241)) (lf 3227961))) (node (node (node (lf 2483200005) (lf 3187075) (lf 2483200005) (lf 2483200005)) (node (lf 95119232770189) (lf 9371810780636921724982) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206735) (lf 12617777200) (lf 15101206735) (lf 15101206735)) (lf 62129856716849)) (node (node (lf 9887797121270128132100) (lf 9298077831044803428376) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 93696104730989123407855654) (lf 129757338239032) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827037) (lf 12617809956) (lf 1827037) (lf 1827037)) (lf 13872496542763149099064)) (node (node (lf 1253401) (lf 123157516910646) (lf 1253401) (lf 1253401)) (node (lf 105565935550622) (lf 8707601870102859120652) (lf 105565935550622) (lf 105565935550622)) (node (lf 7852630117) (lf 134148203675696) (lf 7852630117) (lf 7852630117)) (lf 3293453)) (node (node (lf 1026915284316102788) (lf 9372026940224896368670) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 5302231115) (lf 10738630676) (lf 5302231115) (lf 5302231115)) (node (lf 15906726091) (lf 9003074085033454960744) (lf 15906726091) (lf 15906726091)) (lf 3342661))) (node (node (node (lf 9597689991) (lf 92369177608216) (lf 9597689991) (lf 9597689991)) (node (lf 62126769446953) (lf 8855446073854818779212) (lf 62126769446953) (lf 62126769446953)) (node (lf 1531287651155116100) (lf 1098982773421408318) (lf 1531287651155116100) (lf 1531287651155116100)) (lf 132506990739664)) (node (node (lf 927828394254614662) (lf 138549069316126) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 31339772813337) (lf 639585917635510280) (lf 31339772813337) (lf 31339772813337)) (node (lf 794717) (lf 1044926379994841126) (lf 794717) (lf 794717)) (lf 16980599019)) (node (node (lf 2080595987) (lf 131954818023496) (lf 2080595987) (lf 2080595987)) (node (lf 106115624304800) (lf 882782497342357516) (lf 106115624304800) (lf 106115624304800)) (node (lf 9003074085041038983332) (lf 1099008059235991600) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3522847)) (node (node (lf 26940786663461) (lf 100067101294636) (lf 26940786663461) (lf 26940786663461)) (node (lf 100344827939109294114947084) (lf 846770198366470164) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 110016382146554406048989228) (lf 3391829))) (node (node (node (lf 11342520455) (lf 9371657641756916432920) (lf 11342520455) (lf 11342520455)) (node (lf 1089971177462849682) (lf 1062965520469164052) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 2023635) (lf 8560036937906308562980) (lf 2023635) (lf 2023635)) (lf 139104664576181)) (node (node (lf 114359947853960) (lf 100067101294636) (lf 114359947853960) (lf 114359947853960)) (node (lf 66524816023577) (lf 103363220209672) (lf 66524816023577) (lf 66524816023577)) (node (lf 2089183) (lf 8707664936990316838954) (lf 2089183) (lf 2089183)) (lf 1139548161054703836)) (node (node (lf 105014031999119) (lf 136354475212896) (lf 105014031999119) (lf 105014031999119)) (node (lf 15503794375) (lf 936852085981970444) (lf 15503794375) (lf 15503794375)) (node (lf 62129453998121) (lf 107764756545592) (lf 62129453998121) (lf 62129453998121)) (lf 3326251)) (node (node (lf 31339370061833) (lf 136351656640566) (lf 31339370061833) (lf 31339370061833)) (node (lf 1695823) (lf 1062930883168108564) (lf 1695823) (lf 1695823)) (lf 139104127590573) (lf 3440993)))) (node (node (node (node (lf 1138823) (lf 3342703) (lf 1138823) (lf 1138823)) (node (lf 1417261) (lf 139654620758136) (lf 1417261) (lf 1417261)) (node (lf 62127843418185) (lf 765703206855852070) (lf 62127843418185) (lf 62127843418185)) (lf 140203773452495)) (node (node (lf 13624254603) (lf 7084360455804573614104) (lf 13624254603) (lf 13624254603)) (node (lf 103915996881045) (lf 122607492284464) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711950553) (lf 8707664933691781955620) (lf 16711950553) (lf 16711950553)) (lf 17114783987)) (node (node (lf 3691192343) (lf 109963242962996) (lf 3691192343) (lf 3691192343)) (node (lf 8523358271) (lf 81373255860236) (lf 8523358271) (lf 8523358271)) (node (lf 1892581) (lf 134151828045866) (lf 1892581) (lf 1892581)) (lf 3252619)) (node (node (lf 10773348927599370633253) (lf 9150395795362336374814) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 114912455598217) (lf 9529917454) (lf 114912455598217) (lf 114912455598217)) (node (lf 9150666052579048063144) (lf 16376103028) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3522875))) (node (node (node (lf 11074084997) (lf 3416479) (lf 11074084997) (lf 11074084997)) (node (lf 130303739125901) (lf 8265042170506912530496) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027432137) (lf 1310768) (lf 14027432137) (lf 14027432137)) (lf 62129454063665)) (node (node (lf 11610988677) (lf 92369580261406) (lf 11610988677) (lf 11610988677)) (node (lf 105015642841239) (lf 1099000917376532542) (lf 105015642841239) (lf 105015642841239)) (node (lf 1810587) (lf 127554355527716) (lf 1810587) (lf 1810587)) (lf 136905708437736)) (node (node (lf 10330573028832560988168) (lf 139650191573046) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1144019871287656606) (lf 747674507715854348) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7852564517) (lf 114361826410544) (lf 7852564517) (lf 7852564517)) (lf 3195157)) (node (node (lf 1324087979945549830) (lf 100066832859176) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 13758980235) (lf 738671706507608084) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 130857722298476) (lf 16040943787) (lf 16040943787)) (lf 3457353))) (node (node (node (lf 11208351879) (lf 100065759117336) (lf 11208351879) (lf 11208351879)) (node (lf 1369155863667154988) (lf 9372081032898448162936) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 974937) (lf 13154648132) (lf 974937) (lf 974937)) (lf 16577880243)) (node (node (lf 10805698697) (lf 100066832859176) (lf 10805698697) (lf 10805698697)) (node (lf 66524816023607) (lf 765699906710355976) (lf 66524816023607) (lf 66524816023607)) (node (lf 1024093) (lf 114360350015526) (lf 1024093) (lf 1024093)) (lf 14020088513050675347548)) (node (node (lf 10671579283) (lf 113263388508236) (lf 10671579283) (lf 10671579283)) (node (lf 5167980613) (lf 9395634188) (lf 5167980613) (lf 5167980613)) (node (lf 16040927463) (lf 103366038847538) (lf 16040927463) (lf 16040927463)) (lf 3260709)) (node (node (lf 31339370061863) (lf 7379508371979579588652) (lf 31339370061863) (lf 31339370061863)) (node (lf 130306155323589) (lf 801722100888240148) (lf 130306155323589) (lf 130306155323589)) (lf 139104396091627) (lf 3539285))) (node (node (node (lf 10268778629) (lf 7084306412609045069848) (lf 10268778629) (lf 10268778629)) (node (lf 31339638579221) (lf 1728672) (lf 31339638579221) (lf 31339638579221)) (node (lf 2023623) (lf 765702100364902436) (lf 2023623) (lf 2023623)) (lf 139104664461493)) (node (node (lf 12013707411) (lf 131952938975276) (lf 12013707411) (lf 12013707411)) (node (lf 4228276267) (lf 855758700152291336) (lf 4228276267) (lf 4228276267)) (node (lf 12986944728738600517712) (lf 1062942977796014122) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 9335178535360133824700)) (node (node (lf 8191210140627843072142) (lf 138554572243056) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1035941177416278150) (lf 104463000387596) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 108807751488355205487591464) (lf 12751192120) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3309873)) (node (node (lf 92919941079177) (lf 112163608428616) (lf 92919941079177) (lf 92919941079177)) (node (lf 131405666967751) (lf 1098981673104474132) (lf 131405666967751) (lf 131405666967751)) (lf 9298240007368016167084) (lf 3539297)))) (node (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 24741897609229) (lf 9150404814656219037748) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912858317001) (lf 93469226237994) (lf 114912858317001) (lf 114912858317001)) (lf 1144046262788374734)) (node (node (lf 11476885643) (lf 7084369463003828371480) (lf 11476885643) (lf 11476885643)) (node (lf 1098981675319574692) (lf 127558314950704) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16711884953) (lf 936838887815708708) (lf 16711884953) (lf 16711884953)) (lf 16577781943)) (node (node (lf 10671562903) (lf 131953475846196) (lf 10671562903) (lf 10671562903)) (node (lf 4228309023) (lf 103364831576076) (lf 4228309023) (lf 4228309023)) (node (lf 1990887) (lf 1062947375842476080) (lf 1990887) (lf 1990887)) (lf 3178761)) (node (node (lf 99517413531813) (lf 7600878300367170224158) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107132035209) (lf 765699907515662356) (lf 128107132035209) (lf 128107132035209)) (node (lf 9150666052578913616040) (lf 8707800059272789360708) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3440961))) (node (node (node (lf 13221601413) (lf 3359103) (lf 13221601413) (lf 13221601413)) (node (lf 846771849111306380) (lf 9371846814931498893376) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 132506252353737) (lf 12617777208) (lf 132506252353737) (lf 132506252353737)) (lf 132507192107217)) (node (node (lf 1171471) (lf 100066161770526) (lf 1171471) (lf 1171471)) (node (lf 855784546461073558) (lf 1099008065611399276) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1728715) (lf 93469628776486) (lf 1728715) (lf 1728715)) (lf 136905574121688)) (node (node (lf 119307817394325) (lf 123158187999296) (lf 119307817394325) (lf 119307817394325)) (node (lf 1441187619047669808) (lf 765688906225369100) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15638241477) (lf 1540144) (lf 15638241477) (lf 15638241477)) (lf 3424537)) (node (node (lf 100616656707719) (lf 7084360464600666636328) (lf 100616656707719) (lf 100616656707719)) (node (lf 1053955576194228362) (lf 90169885884436) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 1941613) (lf 3490125))) (node (node (node (lf 1122313) (lf 113259898847256) (lf 1122313) (lf 1122313)) (node (lf 63225610018867) (lf 116007872430092) (lf 63225610018867) (lf 63225610018867)) (node (lf 974871) (lf 15570567272) (lf 974871) (lf 974871)) (lf 68727597867123)) (node (node (lf 14026907785) (lf 113260972589096) (lf 14026907785) (lf 14026907785)) (node (lf 35737953542185) (lf 738665108900970504) (lf 35737953542185) (lf 35737953542185)) (node (lf 16980353229) (lf 93462246850602) (lf 16980353229) (lf 16980353229)) (lf 1711436585663037532)) (node (node (lf 10551960982613777399830) (lf 138552156323916) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 112163609419908) (lf 8707664920497642422284) (lf 112163609419908) (lf 112163609419908)) (node (lf 16577847527) (lf 11945836594) (lf 16577847527) (lf 16577847527)) (lf 3211559)) (node (node (lf 57728185999399) (lf 123157382692916) (lf 57728185999399) (lf 57728185999399)) (node (lf 130305886822541) (lf 1062930883168043028) (lf 130305886822541) (lf 130305886822541)) (lf 130307900154029) (lf 3473751))) (node (node (node (lf 11342651529) (lf 6715389545532692463640) (lf 11342651529) (lf 11342651529)) (node (lf 64324987412501) (lf 950357388916310052) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777753) (lf 93469494558756) (lf 1777753) (lf 1777753)) (lf 1135041812513980596)) (node (node (lf 1220629) (lf 1490998) (lf 1220629) (lf 1220629)) (node (lf 1414197356559417370) (lf 107761266884616) (lf 1414197356559417370) (lf 1414197356559417370)) (node (lf 123709622460577) (lf 1044938479052324906) (lf 123709622460577) (lf 123709622460577)) (lf 14093884496544902398014)) (node (node (lf 123705863954585) (lf 139654889193596) (lf 123705863954585) (lf 123705863954585)) (node (lf 44535120437257) (lf 129751768203276) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789404841) (lf 1062977062656868408) (lf 132506789404841) (lf 132506789404841)) (lf 3522869)) (node (node (lf 92919873962120) (lf 139651399532616) (lf 92919873962120) (lf 92919873962120)) (node (lf 8781650092566125297862) (lf 7674728321559367811092) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 9298240007367613317292) (lf 3342691))))) (node (node (node (node (node (lf 90117) (lf 3342697) (lf 90117) (lf 90117)) (node (lf 1342130966025822218) (lf 131956428636256) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 44535523156041) (lf 765702107344224292) (lf 44535523156041) (lf 44535523156041)) (lf 13503521126143666995278)) (node (node (lf 1138699) (lf 100065759117336) (lf 1138699) (lf 1138699)) (node (lf 11363716797751741530132) (lf 1062965521542905892) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 6510288969) (lf 1044925280483147812) (lf 6510288969) (lf 6510288969)) (lf 8523800691)) (node (node (lf 810731505810817156) (lf 1835104) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105565801316524) (lf 6124985642184786214924) (lf 105565801316524) (lf 105565801316524)) (node (lf 1013431976446263456) (lf 107763548586026) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 1148555360443678942)) (node (node (lf 15100813465) (lf 100066161770526) (lf 15100813465) (lf 15100813465)) (node (lf 99135164195684672269221896) (lf 10738581518) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789388457) (lf 1062953978281427006) (lf 132506789388457) (lf 132506789388457)) (lf 3522871))) (node (node (node (lf 1409392645) (lf 3473785) (lf 1409392645) (lf 1409392645)) (node (lf 59926672416781) (lf 9298239976024551850036) (lf 59926672416781) (lf 59926672416781)) (node (lf 132505178595529) (lf 1098971778305130538) (lf 132505178595529) (lf 132505178595529)) (lf 62129856946257)) (node (node (lf 1207006482449645572) (lf 8265042148516679974936) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 34638441930803) (lf 14966734898) (lf 34638441930803) (lf 34638441930803)) (node (lf 614427) (lf 1044938478649671716) (lf 614427) (lf 614427)) (lf 13872496543863466033208)) (node (node (lf 10671546503) (lf 109963377180726) (lf 10671546503) (lf 10671546503)) (node (lf 140200686117047) (lf 6567779557548658819084) (lf 140200686117047) (lf 140200686117047)) (node (lf 7852597349) (lf 114354578456624) (lf 7852597349) (lf 7852597349)) (lf 3178765)) (node (node (lf 99517413499013) (lf 8265069173412979130398) (lf 99517413499013) (lf 99517413499013)) (node (lf 8560262142083443769480) (lf 1044923084413141012) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449960491) (lf 8707908152260916215888) (lf 7449960491) (lf 7449960491)) (lf 3195205))) (node (node (node (lf 1006706695) (lf 3506559) (lf 1006706695) (lf 1006706695)) (node (lf 35737416605737) (lf 9372026958916594040896) (lf 35737416605737) (lf 35737416605737)) (node (lf 1990867) (lf 104466222415934) (lf 1990867) (lf 1990867)) (lf 1085498367919587536)) (node (node (lf 10671480967) (lf 123155906297886) (lf 10671480967) (lf 10671480967)) (node (lf 9076653868811560468630) (lf 846753704886501384) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056347) (lf 11140464678) (lf 2056347) (lf 2056347)) (lf 1040507)) (node (node (lf 972861642219094152) (lf 112163608428616) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115691421857) (lf 801717702841729036) (lf 106115691421857) (lf 106115691421857)) (node (lf 16443547845) (lf 13959299120) (lf 16443547845) (lf 16443547845)) (lf 3440927)) (node (node (lf 1035927981128999046) (lf 9150449844055423057960) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 59928551661581) (lf 765693303735009300) (lf 59928551661581) (lf 59928551661581)) (lf 68726792233005) (lf 3539279))) (node (node (node (lf 9740205152083657170950) (lf 139648178307096) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 133602945163411) (lf 14966423564) (lf 133602945163411) (lf 133602945163411)) (node (lf 2023641) (lf 747687701318516772) (lf 2023641) (lf 2023641)) (lf 8389566517)) (node (node (lf 114358739894408) (lf 139649252048936) (lf 114358739894408) (lf 114358739894408)) (node (lf 66524279119897) (lf 8560036922513145774088) (lf 66524279119897) (lf 66524279119897)) (node (lf 778271) (lf 801734195918815274) (lf 778271) (lf 778271)) (lf 139104664527037)) (node (node (lf 88521357582479) (lf 138552290541646) (lf 88521357582479) (lf 88521357582479)) (node (lf 6912811079) (lf 1098955282677432332) (lf 6912811079) (lf 6912811079)) (node (lf 1908841) (lf 9003074055346641010738) (lf 1908841) (lf 1908841)) (lf 3195179)) (node (node (lf 31338833158153) (lf 113261912113206) (lf 31338833158153) (lf 31338833158153)) (node (lf 8707854109071898132620) (lf 9002812830075578630164) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139104396091565) (lf 3318163)))) (node (node (node (node (lf 1106053) (lf 3309933) (lf 1106053) (lf 1106053)) (node (lf 128654404575370) (lf 136355548954736) (lf 128654404575370) (lf 128654404575370)) (node (lf 62127843434569) (lf 1062939682751217700) (lf 62127843434569) (lf 62127843434569)) (lf 132507192058063)) (node (node (lf 9597722763) (lf 136349643374616) (lf 9597722763) (lf 9597722763)) (node (lf 99517816152213) (lf 122608164356138) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973286937) (lf 801730897383931940) (lf 5973286937) (lf 5973286937)) (lf 17114800375)) (node (node (lf 98966248267908) (lf 2080894) (lf 98966248267908) (lf 98966248267908)) (node (lf 1564735) (lf 8707529812508821061644) (lf 1564735) (lf 1564735)) (node (lf 876647) (lf 9003074050948594499626) (lf 876647) (lf 876647)) (lf 9408965512754617893054)) (node (node (lf 1351717) (lf 138549069316126) (lf 1351717) (lf 1351717)) (node (lf 128106595147973) (lf 78069084061710) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789159081) (lf 15570796648) (lf 132506789159081) (lf 132506789159081)) (lf 3359035))) (node (node (node (lf 4630814725) (lf 3219847) (lf 4630814725) (lf 4630814725)) (node (lf 130303739125925) (lf 9371846809433940754486) (lf 130303739125925) (lf 130303739125925)) (node (lf 16174948559) (lf 127554087092272) (lf 16174948559) (lf 16174948559)) (lf 62129722695761)) (node (node (lf 1207006484530044932) (lf 8265069170114444247064) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 93696104730989123407855638) (lf 1826872) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810643) (lf 9002866882067200196644) (lf 1810643) (lf 1810643)) (lf 136905775554793)) (node (node (lf 31337759301653) (lf 131953610063926) (lf 31337759301653) (lf 31337759301653)) (node (lf 139650863194294) (lf 9002749775282748817420) (lf 139650863194294) (lf 139650863194294)) (node (lf 7315693637) (lf 458800) (lf 7315693637) (lf 7315693637)) (lf 3326221)) (node (node (lf 1026919682362613892) (lf 9298275992726942973982) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 5167996939) (lf 6272631656766815633428) (lf 5167996939) (lf 5167996939)) (node (lf 15906726059) (lf 129757942218856) (lf 15906726059) (lf 15906726059)) (lf 3375433))) (node (node (node (lf 10134560903) (lf 94568200896536) (lf 10134560903) (lf 10134560903)) (node (lf 1369129474381414440) (lf 9298240000213807661152) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1531274456746983444) (lf 12751994942) (lf 1531274456746983444) (lf 1531274456746983444)) (lf 7852679219)) (node (node (lf 9597722761) (lf 139648580960286) (lf 9597722761) (lf 9597722761)) (node (lf 66524279136309) (lf 6124985639985762959368) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510321741) (lf 11140530214) (lf 6510321741) (lf 6510321741)) (lf 17114816755)) (node (node (lf 2080595979) (lf 136352864600136) (lf 2080595979) (lf 2080595979)) (node (lf 12953567392) (lf 936825693676109836) (lf 12953567392) (lf 12953567392)) (node (lf 7449944167) (lf 15838576688) (lf 7449944167) (lf 7449944167)) (lf 3178789)) (node (node (lf 31338833174565) (lf 105564659515436) (lf 31338833174565) (lf 31338833174565)) (node (lf 130306155323595) (lf 8707628896098669903892) (lf 130306155323595) (lf 130306155323595)) (lf 110016824881924623630434348) (lf 3424597))) (node (node (node (lf 92919001325703) (lf 92369177608216) (lf 92919001325703) (lf 92919001325703)) (node (lf 133052988022930) (lf 122606553661476) (lf 133052988022930) (lf 133052988022930)) (node (lf 1728663) (lf 91270471270436) (lf 1728663) (lf 1728663)) (lf 139104933028069)) (node (node (lf 3422724115) (lf 109962706092076) (lf 3422724115) (lf 3422724115)) (node (lf 66524279021593) (lf 1044909887320358920) (lf 66524279021593) (lf 66524279021593)) (node (lf 1826975) (lf 9002812842170206535722) (lf 1826975) (lf 1826975)) (lf 1139548161054703804)) (node (node (lf 8191075032088930599054) (lf 138553498501216) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13490512007) (lf 1062952875548573708) (lf 13490512007) (lf 13490512007)) (node (lf 66527500509225) (lf 129754989428792) (lf 66527500509225) (lf 66527500509225)) (lf 3178801)) (node (node (lf 57728186064937) (lf 139650191573046) (lf 57728186064937) (lf 57728186064937)) (node (lf 61028331806735) (lf 1071938082557067284) (lf 61028331806735) (lf 61028331806735)) (lf 130307497500845) (lf 3473761)))) (node (node (node (node (lf 1204359) (lf 3375473) (lf 1204359) (lf 1204359)) (node (lf 26941055131685) (lf 139654889193596) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192781) (lf 11141382182) (lf 62128917192781) (lf 62128917192781)) (lf 9372026984762366017742)) (node (node (lf 10403045515) (lf 7379508360984463310872) (lf 10403045515) (lf 10403045515)) (node (lf 134702859460773) (lf 14160429104) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101272217) (lf 9002812838871671652388) (lf 15101272217) (lf 15101272217)) (lf 16577880247)) (node (node (lf 2080563219) (lf 112162266251316) (lf 2080563219) (lf 2080563219)) (node (lf 35738356211743) (lf 738678309214519308) (lf 35738356211743) (lf 35738356211743)) (node (lf 1925349) (lf 97860293378096) (lf 1925349) (lf 1925349)) (lf 3293443)) (node (node (lf 10773348923201055662084) (lf 7084369466302363254814) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 128107668906181) (lf 12617629710) (lf 128107668906181) (lf 128107668906181)) (node (lf 8855486620552901755048) (lf 114361960628286) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3350935))) (node (node (node (lf 13221568645) (lf 3441021) (lf 13221568645) (lf 13221568645)) (node (lf 103915460010125) (lf 8855337980866691924032) (lf 103915460010125) (lf 103915460010125)) (node (lf 132506252353741) (lf 97867272749106) (lf 132506252353741) (lf 132506252353741)) (lf 13577312605488510795824)) (node (node (lf 13758472325) (lf 94568603549726) (lf 13758472325) (lf 13758472325)) (node (lf 135802505322675) (lf 14161526846) (lf 135802505322675) (lf 135802505322675)) (node (lf 1827019) (lf 9003074047650059616292) (lf 1827019) (lf 1827019)) (lf 136905708437720)) (node (node (lf 88520954929301) (lf 109964048269376) (lf 88520954929301) (lf 88520954929301)) (node (lf 139650796011678) (lf 91268860657676) (lf 139650796011678) (lf 139650796011678)) (node (lf 6778560549) (lf 127555966140464) (lf 6778560549) (lf 6778560549)) (lf 3277077)) (node (node (lf 1324114369164148775) (lf 123156577386536) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 15772278987) (lf 846766899831537684) (lf 15772278987) (lf 15772278987)) (node (lf 16846250155) (lf 134156257230956) (lf 16846250155) (lf 16846250155)) (lf 3375437))) (node (node (node (lf 11208417415) (lf 105563317338136) (lf 11208417415) (lf 11208417415)) (node (lf 11216124835161333661736) (lf 950340894631034892) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 729111) (lf 13959954512) (lf 729111) (lf 729111)) (lf 16846315699)) (node (node (lf 14026924169) (lf 105564391079976) (lf 14026924169) (lf 14026924169)) (node (lf 31339772715033) (lf 1062937482117349384) (lf 31339772715033) (lf 31339772715033)) (node (lf 8389369933) (lf 127554489745446) (lf 8389369933) (lf 8389369933)) (lf 1711436586065756252)) (node (node (lf 10671579275) (lf 123158993305676) (lf 10671579275) (lf 10671579275)) (node (lf 55530505183301) (lf 801717703244398604) (lf 55530505183301) (lf 55530505183301)) (node (lf 16577798375) (lf 936846584397103154) (lf 16577798375) (lf 16577798375)) (lf 3309861)) (node (node (lf 26940786663433) (lf 7527082324569524437036) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724033677) (lf 81367618945044) (lf 114912724033677) (lf 114912724033677)) (lf 132507057873101) (lf 3359063))) (node (node (node (lf 11342520453) (lf 7379454317788934766616) (lf 11342520453) (lf 11342520453)) (node (lf 64325255864371) (lf 1004396186398179364) (lf 64325255864371) (lf 64325255864371)) (node (lf 1630359) (lf 846770199440212004) (lf 1630359) (lf 1630359)) (lf 9298276040563618513076)) (node (node (lf 12013723795) (lf 136350985551916) (lf 12013723795) (lf 12013723795)) (node (lf 4228210715) (lf 1044909887320424456) (lf 4228210715) (lf 4228210715)) (node (lf 1585320401457348696) (lf 1098971775351849002) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1139544861982818492)) (node (node (lf 8191210140077751713934) (lf 139654083887216) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1646665) (lf 107761535320076) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205353373736) (lf 13153894456) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3162419)) (node (node (lf 128104447402149) (lf 113263120072776) (lf 128104447402149) (lf 128104447402149)) (node (lf 131405666967695) (lf 12617678868) (lf 131405666967695) (lf 131405666967695)) (lf 8855504637150434525356) (lf 3162467)))) (node (node (node (node (lf 872488965) (lf 3375481) (lf 872488965) (lf 872488965)) (node (lf 59926403964965) (lf 9150449850652492824628) (lf 59926403964965) (lf 59926403964965)) (node (lf 123709085573325) (lf 103365502828586) (lf 123709085573325) (lf 123709085573325)) (lf 1144046262788341966)) (node (node (lf 13624500363) (lf 9150404799263056248856) (lf 13624500363) (lf 13624500363)) (node (lf 1098981675319574676) (lf 134154579509296) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1117015867454455960) (lf 1044925280483213348) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 2039929)) (node (node (lf 10268893319) (lf 136351522422836) (lf 10268893319) (lf 10268893319)) (node (lf 8523341879) (lf 1062937482385784844) (lf 8523341879) (lf 8523341879)) (node (lf 1990891) (lf 1098976173398310960) (lf 1990891) (lf 1990891)) (lf 3211529)) (node (node (lf 95119098552453) (lf 9371810767442782191646) (lf 95119098552453) (lf 95119098552453)) (node (lf 8560262142083443769540) (lf 87970862727188) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1925227) (lf 114362363281476) (lf 1925227) (lf 1925227)) (lf 3473729))) (node (node (node (lf 11074183301) (lf 3383707) (lf 11074183301) (lf 11074183301)) (node (lf 1062952877763674276) (lf 9371864829330008408128) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15101206729) (lf 104464342564920) (lf 15101206729) (lf 15101206729)) (lf 132507192074449)) (node (node (lf 1215988393071165446) (lf 105563719991326) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1107989974220161190) (lf 16376389748) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056403) (lf 91263223595046) (lf 2056403) (lf 2056403)) (lf 2056315)) (node (node (lf 119307280490633) (lf 131954281152576) (lf 119307280490633) (lf 119307280490633)) (node (lf 175926223028280) (lf 846770197829599244) (lf 175926223028280) (lf 175926223028280)) (node (lf 15638241445) (lf 1044939574134423600) (lf 15638241445) (lf 15638241445)) (lf 3490073)) (node (node (lf 127005875314855) (lf 8264952085320225423400) (lf 127005875314855) (lf 127005875314855)) (node (lf 1679437) (lf 747678905762365460) (lf 1679437) (lf 1679437)) (lf 62129722662989) (lf 3359055))) (node (node (node (lf 40134926082057) (lf 123155503644696) (lf 40134926082057) (lf 40134926082057)) (node (lf 11289920813158069854226) (lf 122608164110348) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 12618104422856315682838) (lf 1071986464424575084) (lf 12618104422856315682838) (lf 12618104422856315682838)) (lf 8389566579)) (node (node (lf 14027071629) (lf 123156577386536) (lf 14027071629) (lf 14027071629)) (node (lf 35737953542169) (lf 8560027915313891016712) (lf 35737953542169) (lf 35737953542169)) (node (lf 138553499295948) (lf 103365501911082) (lf 138553499295948) (lf 138553499295948)) (lf 139105067245805)) (node (node (lf 10551960982613777399822) (lf 139651667968076) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1026932878649892996) (lf 97865930522636) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16040911047) (lf 855787295239290930) (lf 16040911047) (lf 16040911047)) (lf 3227943)) (node (node (lf 57727112241161) (lf 136351522422836) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306960629901) (lf 1098959680723877908) (lf 130306960629901) (lf 130306960629901)) (lf 139104396091621) (lf 3490135))) (node (node (node (lf 13490135177) (lf 7527046284777389129752) (lf 13490135177) (lf 13490135177)) (node (lf 31339638464533) (lf 116009483042852) (lf 31339638464533) (lf 31339638464533)) (node (lf 794713) (lf 801730896981262372) (lf 794713) (lf 794713)) (lf 1135043461982748852)) (node (node (lf 3556974613) (lf 1572928) (lf 3556974613) (lf 3556974613)) (node (lf 106115557138605) (lf 134149546344456) (lf 106115557138605) (lf 106115557138605)) (node (lf 1013431976714764496) (lf 1062952877561839658) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 14093884496544365527102)) (node (node (lf 12953329823) (lf 92369580261406) (lf 12953329823) (lf 12953329823)) (node (lf 48933166948361) (lf 130851279847436) (lf 48933166948361) (lf 48933166948361)) (node (lf 136904835915977) (lf 15570108472) (lf 136904835915977) (lf 136904835915977)) (lf 3359031)) (node (node (lf 127554691580068) (lf 113263388508236) (lf 127554691580068) (lf 127554691580068)) (node (lf 8191291231262545068174) (lf 107762072190996) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1957999) (lf 3178857))))) (node (node (node (node (node (lf 90119) (lf 3178861) (lf 90119) (lf 90119)) (node (lf 129204227498123) (lf 136354475212896) (lf 129204227498123) (lf 129204227498123)) (node (lf 53331750412365) (lf 90170691289124) (lf 53331750412365) (lf 53331750412365)) (lf 140203907735787)) (node (node (lf 1006739467) (lf 109961363914776) (lf 1006739467) (lf 1006739467)) (node (lf 103915996995749) (lf 1062972118612672548) (lf 103915996995749) (lf 103915996995749)) (node (lf 8120967257) (lf 1062939679261065252) (lf 8120967257) (lf 8120967257)) (lf 8523800679)) (node (node (lf 83572884127876) (lf 1966192) (lf 83572884127876) (lf 83572884127876)) (node (lf 138551351550132) (lf 6272559594774731063308) (lf 138551351550132) (lf 138551351550132)) (node (lf 843877) (lf 114360618450986) (lf 843877) (lf 843877)) (lf 1148555360443547838)) (node (node (lf 123708011454617) (lf 105563719991326) (lf 123708011454617) (lf 123708011454617)) (node (lf 99135754527523827993837576) (lf 747675606690611214) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 136904835899561) (lf 12752224318) (lf 136904835899561) (lf 136904835899561)) (lf 3178809))) (node (node (node (lf 2483134469) (lf 3506553) (lf 2483134469) (lf 2483134469)) (node (lf 59926403915789) (lf 7379562420672666271798) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448521) (lf 11409817642) (lf 14027448521) (lf 14027448521)) (lf 62129856946225)) (node (node (lf 9887797121270128132100) (lf 8265060162915189489688) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 31339772796967) (lf 127558314950712) (lf 31339772796967) (lf 31339772796967)) (node (lf 1007643) (lf 1062952877159186468) (lf 1007643) (lf 1007643)) (lf 113643491687329514818043960)) (node (node (lf 12282224791) (lf 112162400469046) (lf 12282224791) (lf 12282224791)) (node (lf 140200686117023) (lf 738667308461096972) (lf 140200686117023) (lf 140200686117023)) (node (lf 7047258181) (lf 127550328602672) (lf 7047258181) (lf 7047258181)) (lf 3195149)) (node (node (lf 810742502202318980) (lf 8855364983772758523934) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8560262142083443753096) (lf 1062937482922655764) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040960235) (lf 127557308317776) (lf 16040960235) (lf 16040960235)) (lf 3227973))) (node (node (node (lf 2617319431) (lf 3539327) (lf 2617319431) (lf 2617319431)) (node (lf 62125695672361) (lf 9372062987713613070400) (lf 62125695672361) (lf 62125695672361)) (node (lf 1728659) (lf 129754989854828) (lf 1728659) (lf 1728659)) (lf 132507124990160)) (node (node (lf 13892706439) (lf 131951999451166) (lf 13892706439) (lf 13892706439)) (node (lf 35737953558581) (lf 6124958618387998687240) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956932425629850) (lf 855775192826708006) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 17114833147)) (node (node (lf 972865490711134344) (lf 113263120072776) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 106115624304800) (lf 76969572433932) (lf 106115624304800) (lf 106115624304800)) (node (lf 16443547813) (lf 1099005860212703280) (lf 16443547813) (lf 16443547813)) (lf 3473695)) (node (node (lf 126456052375686) (lf 9371810772940340330536) (lf 126456052375686) (lf 126456052375686)) (node (lf 100344827939109294114947140) (lf 6567806583544469602324) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 110016824881924623630630988) (lf 3293521))) (node (node (node (lf 9740205152083657170948) (lf 6346391613663047041048) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 100067639189650) (lf 1004392886789505044) (lf 100067639189650) (lf 100067639189650)) (node (lf 1777815) (lf 747687701855387684) (lf 1777815) (lf 1777815)) (lf 139104933028083)) (node (node (lf 114359947870348) (lf 1409068) (lf 114359947870348) (lf 114359947870348)) (node (lf 35737953443865) (lf 846770197561163784) (lf 35737953443865) (lf 35737953443865)) (node (lf 1843423) (lf 846774597889441834) (lf 1843423) (lf 1843423)) (lf 139104664395965)) (node (node (lf 105014166282391) (lf 139651802185806) (lf 105014166282391) (lf 105014166282391)) (node (lf 4899528711) (lf 9395699724) (lf 4899528711) (lf 4899528711)) (node (lf 66528037642313) (lf 129754318340146) (lf 66528037642313) (lf 66528037642313)) (lf 3244331)) (node (node (lf 57728185999397) (lf 123157516910646) (lf 57728185999397) (lf 57728185999397)) (node (lf 8707854107422429315212) (lf 97866467393556) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 132507057627309) (lf 3375457)))) (node (node (node (node (lf 1138821) (lf 3342701) (lf 1138821) (lf 1138821)) (node (lf 128654404575370) (lf 139654083887216) (lf 128654404575370) (lf 128654404575370)) (node (lf 62128917192783) (lf 1098968479770247204) (lf 62128917192783) (lf 62128917192783)) (lf 140203907735759)) (node (node (lf 10403029131) (lf 138548666662936) (lf 10403029131) (lf 10403029131)) (node (lf 134702322573477) (lf 14161362986) (lf 134702322573477) (lf 134702322573477)) (node (lf 8120901657) (lf 7010564478907416199204) (lf 8120901657) (lf 8120901657)) (lf 16712130791)) (node (node (lf 1237015) (lf 100067638165556) (lf 1237015) (lf 1237015)) (node (lf 4362592311) (lf 8781316788803793485836) (lf 4362592311) (lf 4362592311)) (node (lf 942183) (lf 129753781469226) (lf 942183) (lf 942183)) (lf 3162371)) (node (node (lf 29140078370853) (lf 139648580960286) (lf 29140078370853) (lf 29140078370853)) (node (lf 110514274869385) (lf 9529851918) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835670185) (lf 15839232108) (lf 136904835670185) (lf 136904835670185)) (lf 3391803))) (node (node (node (lf 9463472261) (lf 3375485) (lf 9463472261) (lf 9463472261)) (node (lf 103915460059277) (lf 9150593966940080570422) (lf 103915460059277) (lf 103915460059277)) (node (lf 123709085556937) (lf 129753110380592) (lf 123709085556937) (lf 123709085556937)) (lf 62129722695729)) (node (node (lf 11610988683) (lf 9150593950447406153752) (lf 11610988683) (lf 11610988683)) (node (lf 93696104730989123407757334) (lf 1728700) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810635) (lf 104464611000356) (lf 1810635) (lf 1810635)) (lf 136905641238745)) (node (node (lf 31337759285257) (lf 136351656640566) (lf 31337759285257) (lf 31337759285257)) (node (lf 1144019871287656606) (lf 90169349013516) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7315693605) (lf 104466221613104) (lf 7315693605) (lf 7315693605)) (lf 3162383)) (node (node (lf 1026919682631049348) (lf 94569274638376) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 13893214411) (lf 738671705970737172) (lf 13893214411) (lf 13893214411)) (node (lf 16846282987) (lf 130857453863016) (lf 16846282987) (lf 16846282987)) (lf 3408201))) (node (node (node (lf 11208302727) (lf 1245208) (lf 11208302727) (lf 11208302727)) (node (lf 11216124835161333661736) (lf 9372026976508780085344) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1531287651155116052) (lf 936856485370658884) (lf 1531287651155116052) (lf 1531287651155116052)) (lf 16577896691)) (node (node (lf 10805698701) (lf 1376296) (lf 10805698701) (lf 10805698701)) (node (lf 35737953558569) (lf 666607515399782408) (lf 35737953558569) (lf 35737953558569)) (node (lf 8389402717) (lf 12617826342) (lf 8389402717) (lf 8389402717)) (lf 17114816747)) (node (node (lf 253979) (lf 138551887888456) (lf 253979) (lf 253979)) (node (lf 12953551008) (lf 1062926485121531916) (lf 12953551008) (lf 12953551008)) (node (lf 7047274535) (lf 15972810800) (lf 7047274535) (lf 7047274535)) (lf 3195173)) (node (node (lf 22542605918217) (lf 138550008840236) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713566560397) (lf 9002776801278559600660) (lf 112713566560397) (lf 112713566560397)) (lf 110016824868412175078228012) (lf 3473749))) (node (node (node (lf 110511187370119) (lf 6641584554839210524696) (lf 110511187370119) (lf 110511187370119)) (node (lf 1482805) (lf 122606956314666) (lf 1482805) (lf 1482805)) (node (lf 2023647) (lf 765702099828031524) (lf 2023647) (lf 2023647)) (lf 139104933028021)) (node (node (lf 10134659219) (lf 112161729380396) (lf 10134659219) (lf 10134659219)) (node (lf 94300641405253634983526424) (lf 9127198728) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1843297) (lf 97867943788586) (lf 1843297) (lf 1843297)) (lf 1139548161054572732)) (node (node (lf 8191210140627843104918) (lf 139653010145376) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15503843527) (lf 1098981672567603212) (lf 15503843527) (lf 15503843527)) (node (lf 108807751488355205487820840) (lf 134153036005432) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3211569)) (node (node (lf 57727649128457) (lf 136352327729216) (lf 57727649128457) (lf 57727649128457)) (node (lf 100949364644900102929465414) (lf 1098959680723943444) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 139104127393965) (lf 3490145)))) (node (node (node (node (lf 1204363) (lf 3457393) (lf 1204363) (lf 1204363)) (node (lf 26941055131661) (lf 7084369478396991160372) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192777) (lf 93469226172458) (lf 62128917192777) (lf 62128917192777)) (lf 1144046262788374758)) (node (node (lf 11476787339) (lf 7527082313574408159256) (lf 11476787339) (lf 11476787339)) (node (lf 134702859460757) (lf 14965735472) (lf 134702859460757) (lf 134702859460757)) (node (lf 16711885001) (lf 97867541135396) (lf 16711885001) (lf 16711885001)) (lf 17114783975)) (node (node (lf 3691241495) (lf 113261777895476) (lf 3691241495) (lf 3691241495)) (node (lf 69823350956087) (lf 765699906978791436) (lf 69823350956087) (lf 69823350956087)) (node (lf 1990885) (lf 103366038798384) (lf 1990885) (lf 1990885)) (lf 3350935)) (node (node (lf 10773348927599102173188) (lf 7379517371482252951582) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 119310502109321) (lf 129751902421006) (lf 119310502109321) (lf 119310502109321)) (node (lf 9150634525732254580904) (lf 129755123646526) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3375425))) (node (node (node (lf 10000375941) (lf 3506557) (lf 10000375941) (lf 10000375941)) (node (lf 130304812884133) (lf 9150485886046581620800) (lf 130304812884133) (lf 130304812884133)) (node (lf 15101206733) (lf 855781796473192498) (lf 15101206733) (lf 15101206733)) (lf 13577312605488242360368)) (node (node (lf 13758734477) (lf 1294366) (lf 13758734477) (lf 13758734477)) (node (lf 105015642742935) (lf 14966833214) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056415) (lf 129753378816036) (lf 2056415) (lf 2056415)) (lf 1121531563521933528)) (node (node (lf 84122774184073) (lf 112163071557696) (lf 84122774184073) (lf 84122774184073)) (node (lf 1581121) (lf 765688905688498188) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 129754989428784) (lf 15906709733) (lf 15906709733)) (lf 3375385)) (node (node (lf 1324114368224616454) (lf 136350717116456) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 13893197963) (lf 8707601874500905631764) (lf 13893197963) (lf 13893197963)) (node (lf 15772246187) (lf 134156391448686) (lf 15772246187) (lf 15772246187)) (lf 3391821))) (node (node (node (lf 13356032135) (lf 109961363914776) (lf 13356032135) (lf 13356032135)) (node (lf 1466419) (lf 950349690724188172) (lf 1466419) (lf 1466419)) (node (lf 778263) (lf 1062977066146562152) (lf 778263) (lf 778263)) (lf 9224480056519836713138)) (node (node (lf 14027071631) (lf 109962437656616) (lf 14027071631) (lf 14027071631)) (node (lf 66524279136297) (lf 10738532360) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101305037) (lf 129753513033766) (lf 15101305037) (lf 15101305037)) (lf 1711436586065690716)) (node (node (lf 86871821664394) (lf 131955086458956) (lf 86871821664394) (lf 86871821664394)) (node (lf 11953940561512800755716) (lf 846774595876175884) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15638257863) (lf 1062947375842525234) (lf 15638257863) (lf 15638257863)) (lf 3326245)) (node (node (lf 57727649128487) (lf 9150395803058917769260) (lf 57727649128487) (lf 57727649128487)) (node (lf 130306960662733) (lf 103364025516052) (lf 130306960662733) (lf 130306960662733)) (lf 132507057873069) (lf 3408215))) (node (node (node (lf 13490004101) (lf 9150341748868272947224) (lf 13490004101) (lf 13490004101)) (node (lf 29140480991253) (lf 116009482977316) (lf 29140480991253) (lf 29140480991253)) (node (lf 2023575) (lf 8707628904894762926116) (lf 2023575) (lf 2023575)) (lf 1135043461982863540)) (node (node (lf 12013756563) (lf 139649520484396) (lf 12013756563) (lf 12013756563)) (node (lf 1414197357364789274) (lf 9127264264) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 1585320401457348688) (lf 11408965674) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 2089087)) (node (node (lf 10805829785) (lf 138555109113976) (lf 10805829785) (lf 10805829785)) (node (lf 40136939708425) (lf 114358605185036) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803303) (lf 1044949469739221048) (lf 136905372803303) (lf 136905372803303)) (lf 3227955)) (node (node (lf 128104447402121) (lf 123158724870216) (lf 128104447402121) (lf 128104447402121)) (node (lf 131405532717255) (lf 9002866873271107174420) (lf 131405532717255) (lf 131405532717255)) (lf 9298240007368015970476) (lf 3195235)))) (node (node (node (node (lf 1409359877) (lf 3408249) (lf 1409359877) (lf 1409359877)) (node (lf 59926403964941) (lf 8265042163909842763828) (lf 59926403964941) (lf 59926403964941)) (node (lf 132505178595533) (lf 882798996190953514) (lf 132505178595533) (lf 132505178595533)) (lf 1144045712696983758)) (node (node (lf 7453250302387237781643) (lf 9150449835259330035736) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1098977826827436180) (lf 1728560) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1007709) (lf 1062939679261130788) (lf 1007709) (lf 1007709)) (lf 66528306077753)) (node (node (lf 12282175639) (lf 138550545711156) (lf 12282175639) (lf 12282175639)) (node (lf 8523341855) (lf 10738565132) (lf 8523341855) (lf 8523341855)) (node (lf 133056612319460) (lf 11945787440) (lf 133056612319460) (lf 133056612319460)) (lf 3227913)) (node (node (lf 125905692598437) (lf 7600959365160463040542) (lf 125905692598437) (lf 125905692598437)) (node (lf 7969930299079227113608) (lf 87970862792724) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449976939) (lf 127556503011396) (lf 7449976939) (lf 7449976939)) (lf 3506497))) (node (node (node (lf 13221666949) (lf 3408255) (lf 13221666949) (lf 13221666949)) (node (lf 1062944631225090188) (lf 8265069192104676802624) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16174948553) (lf 129753110380600) (lf 16174948553) (lf 16174948553)) (lf 132507057856721)) (node (node (lf 1216014781350232070) (lf 109961766567966) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 1107989974220161174) (lf 6124949611188743929864) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1728667) (lf 855775192826642470) (lf 1728667) (lf 1728667)) (lf 8523849851)) (node (node (lf 720660063086346376) (lf 136352327729216) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 175926223028272) (lf 8707628891700623392780) (lf 175926223028272) (lf 175926223028272)) (node (lf 16443613413) (lf 12751192112) (lf 16443613413) (lf 16443613413)) (lf 3522841)) (node (node (lf 100066833784966) (lf 9150395800859894513704) (lf 100066833784966) (lf 100066833784966)) (node (lf 59928820162629) (lf 7231871355800711905300) (lf 59928820162629) (lf 59928820162629)) (lf 68727060930637) (lf 3408207))) (node (node (node (lf 9740061028098481635332) (lf 131951596797976) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 100617462112403) (lf 1098994316951322636) (lf 100617462112403) (lf 100617462112403)) (node (lf 1777875) (lf 15839002732) (lf 1777875) (lf 1777875)) (lf 8389599349)) (node (node (lf 14027071625) (lf 131952670539816) (lf 14027071625) (lf 14027071625)) (node (lf 66524816023605) (lf 90169080578056) (lf 66524816023605) (lf 66524816023605)) (node (lf 794719) (lf 1062942977795948586) (lf 794719) (lf 794719)) (lf 139105067245757)) (node (node (lf 10551960982613777367054) (lf 123159127523406) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 125357748953220) (lf 103363488710668) (lf 125357748953220) (lf 125357748953220)) (node (lf 16040911015) (lf 12617924658) (lf 16040911015) (lf 16040911015)) (lf 3309863)) (node (node (lf 31339370061861) (lf 105565330604086) (lf 31339370061861) (lf 31339370061861)) (node (lf 8707854109071898132676) (lf 9932505108) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 132507057823949) (lf 3359067))) (node (node (node (lf 13490266249) (lf 8855211858086892765208) (lf 13490266249) (lf 13490266249)) (node (lf 64325255864357) (lf 122606552809508) (lf 64325255864357) (lf 64325255864357)) (node (lf 729161) (lf 90163711967268) (lf 729161) (lf 729161)) (lf 2023543)) (node (node (lf 10182836929063844724740) (lf 1638472) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 139101174472885) (lf 5460875833932270125068) (lf 139101174472885) (lf 139101174472885)) (node (lf 8302034753247350751392) (lf 1098981674580869162) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 14093884494345342271550)) (node (node (lf 15100813471) (lf 9371702681051725103134) (lf 15100813471) (lf 15100813471)) (node (lf 57729259970569) (lf 134149814779916) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835915945) (lf 15838576696) (lf 136904835915945) (lf 136904835915945)) (lf 3408183)) (node (node (lf 127554691580040) (lf 136353133035596) (lf 127554691580040) (lf 127554691580040)) (node (lf 8781650092566125297806) (lf 9003074038853966594068) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 69826572574827) (lf 3211625))))) (node (node (node (node (node (lf 155655) (lf 3195245) (lf 155655) (lf 155655)) (node (lf 11544125578) (lf 138553498501216) (lf 11544125578) (lf 11544125578)) (node (lf 62127843434573) (lf 801730904363253796) (lf 62127843434573) (lf 62127843434573)) (lf 132507192090831)) (node (node (lf 2885787659) (lf 112160387203096) (lf 2885787659) (lf 2885787659)) (node (lf 103915996995733) (lf 1098994318561935396) (lf 103915996995733) (lf 103915996995733)) (node (lf 6510288921) (lf 1098968476816900132) (lf 6510288921) (lf 6510288921)) (lf 8523800631)) (node (node (lf 98966248267922) (lf 2031736) (lf 98966248267922) (lf 98966248267922)) (node (lf 138551351550124) (lf 666609713886167052) (lf 138551351550124) (lf 138551351550124)) (node (lf 876645) (lf 9003056036550084984874) (lf 876645) (lf 876645)) (lf 1148555359906676926)) (node (node (lf 15101075617) (lf 123155906297886) (lf 15101075617) (lf 15101075617)) (node (lf 99135754527527676485877768) (lf 747675607227482126) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136905372803273) (lf 13154877508) (lf 136905372803273) (lf 136905372803273)) (lf 3211577))) (node (node (node (lf 4630618117) (lf 3539321) (lf 4630618117) (lf 4630618117)) (node (lf 103915460059301) (lf 9150449851752004452406) (lf 103915460059301) (lf 103915460059301)) (node (lf 132506252353743) (lf 10737877040) (lf 132506252353743) (lf 132506252353743)) (lf 62129856913457)) (node (node (lf 1207006484530044938) (lf 8855355973274968883224) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 93694038668630720082395158) (lf 129756532932664) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12765696389844770045978) (lf 1098981674178215972) (lf 12765696389844770045978) (lf 12765696389844770045978)) (lf 13872496543862660726840)) (node (node (lf 12282159239) (lf 113261912113206) (lf 12282159239) (lf 12282159239)) (node (lf 140200551833759) (lf 846766899294666764) (lf 140200551833759) (lf 140200551833759)) (node (lf 7047258149) (lf 129749620293680) (lf 7047258149) (lf 7047258149)) (lf 3244301)) (node (node (lf 1026919682631073957) (lf 8855446048566051340318) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1663051) (lf 1098966279941685268) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 129756331606096) (lf 16846266603) (lf 16846266603)) (lf 3293509))) (node (node (node (lf 2617368583) (lf 86871619387416) (lf 2617368583) (lf 2617368583)) (node (lf 62126769446957) (lf 8855446071655795523656) (lf 62126769446957) (lf 62126769446957)) (node (lf 7852302357) (lf 1540256) (lf 7852302357) (lf 7852302357)) (lf 132507124957392)) (node (node (lf 13892837519) (lf 136350046027806) (lf 13892837519) (lf 13892837519)) (node (lf 31339772813353) (lf 639585917098639368) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810525) (lf 936839987327336486) (lf 1810525) (lf 1810525)) (lf 16980599027)) (node (node (lf 972865490711117960) (lf 123158724870216) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12953567420) (lf 103363488645132) (lf 12953567420) (lf 12953567420)) (node (lf 15369543845) (lf 15570108464) (lf 15369543845) (lf 15369543845)) (lf 3490079)) (node (node (lf 1384489) (lf 98967589650476) (lf 1384489) (lf 1384489)) (node (lf 100344237589254090412032012) (lf 765693304271880212) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 110016824881924623630630956) (lf 3375445))) (node (node (node (lf 10268778631) (lf 9150296712871999160344) (lf 10268778631) (lf 10268778631)) (node (lf 133053122248883) (lf 116008409235476) (lf 133053122248883) (lf 133053122248883)) (node (lf 1728711) (lf 7674593222366639472676) (lf 1728711) (lf 1728711)) (lf 136905641320629)) (node (node (lf 114359947870344) (lf 98967589650476) (lf 114359947870344) (lf 114359947870344)) (node (lf 66524816023593) (lf 74770549178376) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827023) (lf 7010564482205951082538) (lf 1827023) (lf 1827023)) (lf 139104127525053)) (node (node (lf 105014166282383) (lf 131956428636256) (lf 105014166282383) (lf 105014166282383)) (node (lf 13893181639) (lf 882808890453426188) (lf 13893181639) (lf 13893181639)) (node (lf 66528037642281) (lf 134152364916786) (lf 66528037642281) (lf 66528037642281)) (lf 3309867)) (node (node (lf 57727112224777) (lf 131953610063926) (lf 57727112224777) (lf 57727112224777)) (node (lf 8707854109071898083468) (lf 103364025581588) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 139104127590605) (lf 3408225)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 15704875146) (lf 138555109113976) (lf 15704875146) (lf 15704875146)) (node (lf 53331750395977) (lf 11007164452) (lf 53331750395977) (lf 53331750395977)) (lf 140203773485263)) (node (node (lf 11476770955) (lf 6715425574329711493144) (lf 11476770955) (lf 11476770955)) (node (lf 134702322573461) (lf 14966669354) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101272265) (lf 7231925407792333471780) (lf 15101272265) (lf 15101272265)) (lf 16712130743)) (node (node (lf 2080579607) (lf 105565196386356) (lf 2080579607) (lf 2080579607)) (node (lf 4362592287) (lf 9002677717688710758412) (lf 4362592287) (lf 4362592287)) (node (lf 1594336947366314084) (lf 130853293113386) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3187075)) (node (node (lf 10773132750418941878276) (lf 6715425577628246376478) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 128107132035269) (lf 1071934784022183950) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150666052579048063176) (lf 15973449838) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3506491))) (node (node (node (lf 10000343173) (lf 3391869) (lf 10000343173) (lf 10000343173)) (node (lf 130304812884139) (lf 7600959383852160712768) (lf 130304812884139) (lf 130304812884139)) (node (lf 132505178579145) (lf 130852622024752) (lf 132505178579145) (lf 132505178579145)) (lf 62129722499121)) (node (node (lf 13758472331) (lf 9298239960631389061144) (lf 13758472331) (lf 13758472331)) (node (lf 105015642841255) (lf 1827004) (lf 105015642841255) (lf 105015642841255)) (node (lf 2056413) (lf 107763145932836) (lf 2056413) (lf 2056413)) (lf 1121531563521933528)) (node (node (lf 10330573028832560988180) (lf 138550679928886) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 139650863194270) (lf 747674507178983436) (lf 139650863194270) (lf 139650863194270)) (node (lf 7852564549) (lf 107764756545584) (lf 7852564549) (lf 7852564549)) (lf 3293455)) (node (node (lf 1368103) (lf 98967321215016) (lf 1368103) (lf 1368103)) (node (lf 15772262603) (lf 6567779561946705330196) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 134155988795496) (lf 16040943819) (lf 16040943819)) (lf 3424585))) (node (node (node (lf 13355786375) (lf 98966247473176) (lf 13355786375) (lf 13355786375)) (node (lf 1369155862660481064) (lf 9298276037806919712880) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 729159) (lf 1062957274937262148) (lf 729159) (lf 729159)) (lf 16443662515)) (node (node (lf 14026924173) (lf 98967321215016) (lf 14026924173) (lf 14026924173)) (node (lf 35737953558553) (lf 8781316786604770230280) (lf 35737953558553) (lf 35737953558553)) (node (lf 761933) (lf 107763280150566) (lf 761933) (lf 761933)) (lf 2072701)) (node (node (lf 221195) (lf 139651399532616) (lf 221195) (lf 221195)) (node (lf 1613893) (lf 1098955282677366796) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 16375513136) (lf 7449927719) (lf 7449927719)) (lf 3227941)) (node (node (lf 57727112241189) (lf 139649520484396) (lf 57727112241189) (lf 57727112241189)) (node (lf 130305886871693) (lf 93468420816916) (lf 130305886871693) (lf 130305886871693)) (lf 110016824881924623227781164) (lf 3490133))) (node (node (node (lf 110512261111943) (lf 6715371531134182948888) (lf 110512261111943) (lf 110512261111943)) (node (lf 31339638579237) (lf 14966587440) (lf 31339638579237) (lf 31339638579237)) (node (lf 1826967) (lf 6567806592340562624548) (lf 1826967) (lf 1826967)) (lf 136905641205941)) (node (node (lf 10403094675) (lf 123156845821996) (lf 10403094675) (lf 10403094675)) (node (lf 94300641436780481776779288) (lf 846774595607740424) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 12986944728738600517712) (lf 103365501976618) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1139548160517701820)) (node (node (lf 8191210140627843104910) (lf 136355548954736) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13893165191) (lf 12617613324) (lf 13893165191) (lf 13893165191)) (node (lf 108807456308923179341512744) (lf 1540152) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3244337)) (node (node (lf 57728185999369) (lf 139650862661696) (lf 57728185999369) (lf 57728185999369)) (node (lf 100948774286038799349235726) (lf 9932570644) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 9298240007368016167116) (lf 3514795)))) (node (node (node (node (lf 80273610948740) (lf 3482023) (lf 80273610948740) (lf 80273610948740)) (node (lf 59926672416811) (lf 8264961099116549947444) (lf 59926672416811) (lf 59926672416811)) (node (lf 12396716465226540220488) (lf 801734202898137130) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 1080995317913796814)) (node (node (lf 13624270987) (lf 9150395792063801491480) (lf 13624270987) (lf 13624270987)) (node (lf 134702322458773) (lf 14966816816) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564270233) (lf 103365099323428) (lf 14564270233) (lf 14564270233)) (lf 17114783927)) (node (node (lf 10268893331) (lf 123157382692916) (lf 10268893331) (lf 10268893331)) (node (lf 69823350956063) (lf 87970325856268) (lf 69823350956063) (lf 69823350956063)) (node (lf 1925351) (lf 855781789896425520) (lf 1925351) (lf 1925351)) (lf 3547567)) (node (node (lf 10773348927599370608644) (lf 7527091324072197799966) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 128106595131529) (lf 738678309751390228) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150666052579047833768) (lf 8560226106682844512324) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3408193))) (node (node (node (lf 11074117765) (lf 3539325) (lf 11074117765) (lf 11074117765)) (node (lf 130303739076749) (lf 9298059838636526469184) (lf 130303739076749) (lf 130303739076749)) (node (lf 16174948557) (lf 11946688562) (lf 16174948557) (lf 16174948557)) (lf 132507192107241)) (node (node (lf 918828891447050372) (lf 98966650126366) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135802505322663) (lf 14966980688) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826971) (lf 134151425392676) (lf 1826971) (lf 1826971)) (lf 136905708339416)) (node (node (lf 88520954912905) (lf 113262583201856) (lf 88520954912905) (lf 88520954912905)) (node (lf 35738356228145) (lf 6567806579146423091212) (lf 35738356228145) (lf 35738356228145)) (node (lf 16443580645) (lf 134153036005424) (lf 16443580645) (lf 16443580645)) (lf 3408153)) (node (node (lf 10847144912192706764806) (lf 139649252048936) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 15772246155) (lf 9002749779680795328532) (lf 15772246155) (lf 15772246155)) (lf 9224444023324234301610) (lf 3457357))) (node (node (node (lf 7305658333200028598407) (lf 112160387203096) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3691421747) (lf 1004392886252634124) (lf 3691421747) (lf 3691421747)) (node (lf 974919) (lf 1071984265401319528) (lf 974919) (lf 974919)) (lf 2007157)) (node (node (lf 10805682313) (lf 112161460944936) (lf 10805682313) (lf 10805682313)) (node (lf 66524279136281) (lf 6125057697579801018376) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980386013) (lf 801734195516145706) (lf 16980386013) (lf 16980386013)) (lf 14020088513050675347548)) (node (node (lf 1302559) (lf 136353133035596) (lf 1302559) (lf 1302559)) (node (lf 125358017413317) (lf 7010564465713276665868) (lf 125358017413317) (lf 125358017413317)) (node (lf 15638257831) (lf 1098976173398360114) (lf 15638257831) (lf 15638257831)) (lf 3162407)) (node (node (lf 31338833174537) (lf 100067638165556) (lf 31338833174537) (lf 31338833174537)) (node (lf 130306155323533) (lf 855765297221992468) (lf 130306155323533) (lf 130306155323533)) (lf 139104127639725) (lf 3424599))) (node (node (node (lf 92919001325701) (lf 94568200896536) (lf 92919001325701) (lf 92919001325701)) (node (lf 64324987412517) (lf 122606552743972) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798002143725928598) (lf 9002776810074652622884) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 1117027414004498612)) (node (node (lf 7748434236364146507923) (lf 1474612) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1414197357364723738) (lf 12617580552) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 1585320401457315920) (lf 855787294702420010) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 14093884496544902529118)) (node (node (lf 106113677910169) (lf 139654620758136) (lf 106113677910169) (lf 106113677910169)) (node (lf 57729796874309) (lf 127552744914956) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789404873) (lf 1062963868517138488) (lf 132506789404873) (lf 132506789404873)) (lf 3375413)) (node (node (lf 128104447385737) (lf 136352864600136) (lf 128104447385737) (lf 128104447385737)) (node (lf 131405532717199) (lf 104463537258516) (lf 131405532717199) (lf 131405532717199)) (lf 9298226494919463764140) (lf 3309923)))) (node (node (node (node (lf 2483101701) (lf 3424633) (lf 2483101701) (lf 2483101701)) (node (lf 26941055082509) (lf 9150593965840568942644) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448525) (lf 1044928582776586282) (lf 14027448525) (lf 14027448525)) (lf 1974385)) (node (node (lf 1155085) (lf 9298023787849274884120) (lf 1155085) (lf 1155085)) (node (lf 1098981675319459988) (lf 1826864) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 761883) (lf 1098968476816965668) (lf 761883) (lf 761883)) (lf 13872496543863466164312)) (node (node (lf 10671546515) (lf 139650057355316) (lf 10671546515) (lf 10671546515)) (node (lf 69823216672799) (lf 6272631652368769122316) (lf 69823216672799) (lf 69823216672799)) (node (lf 1876069) (lf 12616925232) (lf 1876069) (lf 1876069)) (lf 3293449)) (node (node (lf 99517145063557) (lf 8265042151815214858270) (lf 99517145063557) (lf 99517145063557)) (node (lf 8560226109437932765320) (lf 855771900063236116) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315742795) (lf 129755526299716) (lf 7315742795) (lf 7315742795)) (lf 3522881))) (node (node (node (lf 13221798021) (lf 3441023) (lf 13221798021) (lf 13221798021)) (node (lf 1062952877763674252) (lf 8855365002464456196160) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16175079633) (lf 134151156957240) (lf 16175079633) (lf 16175079633)) (lf 1085498367919587536)) (node (node (lf 10671480971) (lf 112160789856286) (lf 10671480971) (lf 10671480971)) (node (lf 1107986125593821334) (lf 630578717843881992) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2056395) (lf 936839987327270950) (lf 2056395) (lf 2056395)) (lf 1024123)) (node (node (lf 7969714099905612644488) (lf 138551351017536) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1441187619047669808) (lf 9002776796880513089548) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15906676933) (lf 936856480001851440) (lf 15906676933) (lf 15906676933)) (lf 3359007)) (node (node (lf 126456052383911) (lf 7084369471799921393704) (lf 126456052383911) (lf 126456052383911)) (node (lf 44535388872717) (lf 8707610881700160389140) (lf 44535388872717) (lf 44535388872717)) (lf 68727060930605) (lf 3440975))) (node (node (node (lf 9740205152082650513412) (lf 136349643374616) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 133602945179827) (lf 14161117196) (lf 133602945179827) (lf 133602945179827)) (node (lf 1827033) (lf 15973220462) (lf 1827033) (lf 1827033)) (lf 68727597867061)) (node (node (lf 87970460827784) (lf 136350717116456) (lf 87970460827784) (lf 87970460827784)) (node (lf 31339638497305) (lf 747672308155727880) (lf 31339638497305) (lf 31339638497305)) (node (lf 778319) (lf 1098971775351783466) (lf 778319) (lf 778319)) (lf 139105067180221)) (node (node (lf 88521357615255) (lf 131955220676686) (lf 88521357615255) (lf 88521357615255)) (node (lf 125358017388676) (lf 1062926485121597452) (lf 125358017388676) (lf 125358017388676)) (node (lf 16577781927) (lf 8707718984583891894322) (lf 16577781927) (lf 16577781927)) (lf 3326247)) (node (node (lf 26940786647049) (lf 109963377180726) (lf 26940786647049) (lf 26940786647049)) (node (lf 8117504253868195217548) (lf 801722101290909716) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 132507057823917) (lf 3391835))) (node (node (node (lf 110512261243017) (lf 9150359763266782461976) (lf 110512261243017) (lf 110512261243017)) (node (lf 64325255864341) (lf 122608164306980) (lf 64325255864341) (lf 64325255864341)) (node (lf 991321) (lf 103365099257892) (lf 991321) (lf 991321)) (lf 8523817079)) (node (node (lf 99516071190675) (lf 1671244) (lf 99516071190675) (lf 99516071190675)) (node (lf 139101174472877) (lf 720657313635139596) (lf 139101174472877) (lf 139101174472877)) (node (lf 1013431976714764448) (lf 12617859114) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 115457101795695841518534718)) (node (node (lf 123708011454623) (lf 9150359766565317345310) (lf 123708011454623) (lf 123708011454623)) (node (lf 57729796874249) (lf 666610813934665742) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803301) (lf 15972810808) (lf 136905372803301) (lf 136905372803301)) (lf 3424567)) (node (node (lf 127554691563656) (lf 139651667968076) (lf 127554691563656) (lf 127554691563656)) (node (lf 8781650092566125265038) (lf 129752305074196) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 69826572574799) (lf 3228009))))))
set_option maxRecDepth 524288 in
private def p26089 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20ec3f7873f0fda056424f84f29d9f0c547678ed89d2b3a5441c4f1789d20c940b684c30e093bb6776873e9e2b0fcc30b4f138d9a1b2c28e4f11806a040c787c015016d1d1e22186cb0ca91cde3a3873706793c3606383fa9e1704547614f09899a13743ca87e5105a0cf427a862f0da93c1e29a85f09e0b1fbc3f64e7f8b4a18dc73f4f0381e20992780c10f1d853bfe26b86ec9d4b15fc7524df18aa214d46f84efd88a613ca77dc6670cde147277ac68b09d2199433586c51de93be629b86789def1afc3694d5b84ae356a77ac7031de71814304851c9de312640a04eef85920aaa757c4e11d5d3bb641d87e49dd713ac190812502d93abe27987e510761cfc41c8eae9dd312647514ecb89c23b2a773c153017e05aa39ac2db0e693ace2408eb28f071e843c14ee594323b8e19d87c98fda1cde3f7879c8e6b120408780fb025e1cd439b883b10621cfc3e48159093e113276bc4c91dad3b8624a85870d6d3ad675a87c89dbf1f9476ec83b10713b6e26c85e10ddd3b662708687062a1be276bc0fb1d713b562708687063e1be2769c48709e53b4637c8ecf907220ec766c79506753b2e2668e8f1d6e20bc22888310fce13ca764c14d0d7e138c08a825706320bd43c688310e820562755c4e51d553b1e6f286d29d8b20c44174ec389c60c3c0a681589d831f3c3f788350da50e261c48ebf8f921eb641887ac9d7b1b4c75dcde514311f2e41087ca9d7311ec2268de914313ade27086bd1d1e1be44178eb5906220f2759c44d025e3ac63e488310e6d3abe0ac84590df13ab63e488310e813aae2488e9c9d5315443814ea78da613cc6f2cde5105d3a9634584e90aea147436686050e053a8e08e81409d431994335851c9d3f1fbc3a34e9d89ae13fa74dc7ed0fde209274cc33b1d2f1cfc74ac83b0f293a4e08e869705793a4618982d118753a3e35e86d29d1b054c0b64e8b8056064a3abc08f1c25158602f875710521c622afc5610abe11da744c5b10c293a1e34b87049d0b146c07a826a9d0700d405b473b904a1fbc39d4e818a6a164273fc5350be50836047822d041939f62d5808f0462083273dc5571cbd39e6371853d0bed39de04c84c49ceb125423b43e78aba16c41f381c49ce716ac1044e6d88ea050a3b1c5a30ea106460238763036a141428581911cda1d423b1c7570eb220a4415874b0ec60644283875089f3118423184f89ce3154430a480f81e20a3c70b47518112080a399c733101e1d42737c095041539b6020874a8f4f1f8c3d34e6b879e0f6c26245cd8b421732734c5530a39399e1b580169ccb02140504e638a6e164a6f8c6370b251ae601e8df08d631ac423186b88fff20643ff4e618b4a17c272fc05103891c9641587249cbb20ec40d4e5b8eca1c44708470d8e1a002272cc6270ad9395e2d984c49cab0f641af477380760a440d6473d90521dca38bc1310e2e1cf2729c4bf07c51bce3ba88190ec91bae37584af0de5394602a84769c9f15442c94e4d8aa21642721ce43100d392e01b8233034939262d08e409c8f01440e04e458e4a390e415876c9c83021c1e1870e9c43004c084480d8a1e1d6441587f48e1f1724402870f1c411c5638a880c9c7f20a43ab4e3d807e151c0d54e3b8a520f0c33185cc8eb720142e447118e221d6a3fcc50f0e2a1fe22d4c5ef0b4e16a42624e398eae20a43b54e37824e0b0271ac5450c9e06b400782689c6720ac3b14e318b56082a3c2c77310521e12717c0410e4538b601f854706b538ae01f87618a8e0d72020c8290ec1001e003804104b60a840e14e2983b20a941d2800704b50f9e008820a87c30f9c25683e09c4f17340548e2590161ca63f187289c471c9c3d2c8190f4938863b082029c3f00fc2a381a89c3b20243a7c8190e9d386e2da809b041938660788e178c9e09aa70ac5450c9e09ac00781ac9c2716c410545f98a2a06b22fac5f50a2617e2708c0470369383e41d873e9c1b14e42c74e0b88b61d0c41087d69b43193c146867695f72bec1be8da09b6b36d46d74da3882215946d14e09808a381e2a681b49b6b36cc3108db49c0b07f40fc853b0b1d380e04d84c495f72bd434e8afa9c03147430585f29bff16ac1074dfd8aba169430e44f989ca13e438184bf07f11ec640b87b09bf71394247843b09f937e600585998a860d722cbc5990a22165a6f0c4e5092213fa1c9c4e71bc10e2e1c9838b08ed37de2d886169af337dc318862f1af137de692862b1a4d37d66e681731be7054c00b43a58a9a06da1cfc3a508c20e7a6f8c54306bd37be2d785ad098937b624b81429bd7125c0a24de98fce15ce41887c88ae315cc28285709bcf054c04e4de590621f9a1e3c3a9078d115622c84550df1378e2738367075a10641fd442189ca10846f0c36707fd10b6272842d09aa13ea6efc3ad07b93776329826a9bb72b7c57381d915d5186e2d8820e8c33186c28b86189bb31a5c1974dd7893205126eac4e3029a1b0c0ad8dd38df2051e3a387ef108504f60a384650279374604c820c9b9f16842e34dcd823e05440b94dcb8a6e163a6e4c2dd0675371e162830d1b8b095c1554dc384ae0a0a6e0c48d05ae1a8a50cc4dd08f61324279489b9136286451382c91435226e44e889b058a225a50cc2db059e28626dfc11502b136f60468091098936ee2898db9807606b26dbc0f104d1) (q (ReplayFast.packedGroup 6 0xea41f64f3b8f760fb2797c03d06b53c661d683fa9d633ac422543cb8796131275ec5ff07d93ae629c83569d1b06840cf835e9d171d4c39480aa9c933754323404f824e013c23b4e098242005a700c4070b7a37d61e283ed0f761eca6eac5a51c01370e24c866690773e8c7d44831824a3a32415c4cd1d79137626e8f188e7f137439f482989d637d2410c14d1ee1207e2648eb88e6b138c39a4819890a3cea40bc21d1c9120461628dc2900f0c746ea480389ce3cba3fbc5331d151fbe1438e188f43076c704415b89c6056a27bc4dd09ed0fbe26f83ee89eb137427a46f989c21be20aec4e302b91bee27086fa8def138437b46ff89c21bfa1f6c4df07d91e463d087908ef31e843bc44a78fde129a3edc7ef0fb51c7640c871c8f1320643c447df90561f7a3d1c82b0f451cc641587308e9b20ac3a647f59056201a3dbc8170f6d1f5e41087d68fe7208440f47d990621f623dac8310f691f7641d87dc8f1720ec3c547938f2620423f1c79310051ea63c987a88f8b1f8c3e2472f8fc61cba38fc7e30e3d143e414850e8e1b20a4386472d90521cb2287c7f30a1d1f863fb850e8fbf1fd428744a78fc2129a3eec7dd094d1f663ef84a688b71f6422d47d78fae116a3edc7db08b51f563ea845a9fef19fc7b7c6c3029a3dba277c4dd09dd3fd608a815989c605627f9c48709e313742784ff18412146c103801504d53fbe08c816c8dfb138437e4dc18d023702754c4e91d513c8e2728f229f5b12647d64e9d89d23a726d0c5451b4138561468e149c6b0a3471a4fed8aba37da32ac4430ca903de22280f68a03139428044ff89ca13fa27ec4e509f913ee27284fa87f7139c1fd450389ca140a1fec4e707f90fe627383f887ff139c1ff470b89d21c2a381c4e90e051c1e27487069fd704746eb417189d605c20b5c4eb02d505b6275816c82df13ac0b7470589d21c12384c4e90e113dce3628f729ef30c8c7b047478d221d1a216c48f085937362758dcc9e4f1acc3588f790d123c9a7f4c6cd0d9618247528efb0d6105ce275817286d30da423b4fe7890e286438b87f09fcb12542c386ae9fc73b9c00b4fe19e961a8a754c6951d513f7e3628e869f3b03ec7ce4fdd8aa616527edc4e706ce11da7ecc27f0502325a773c4eb1dcd1ee641a87ef0f713f5e3e788349e53139479447ad8f5a1ed27eac53b0b253f4e08e81428ccf1a2c35986b70cce3a927e8cebf07013f3e05f80c3002d13ce26e84f29f9b1afc7534fcb85761b4a7b8c10f1ee13f26271810f02b13e662048f989f8f105431a4fc589ae3e1a7e1c0f902813f0636486c70a391fb63ce87ef0fda28623d7c8210f5d3e367c686b09f7b176c7de4fbf89ae3cda7dec5d10a393eee33486711de53d7627086c31eb93ee6353881b107320ec27088390df13ede2728e9c8eeb20643ba4fb59d361a9a7d9c68f0cda1aca7d8c6c309c20c6c34386f89d5f3abc7d7c45308a2374a7d6c68f0d6d3eae33686b09e6f13940be8f369f5313a430687030e0e1a5c1944f0d89d60d9c2128f0c9f4f0b547d2c6810d4d3a1e27583271d0d3e8e275860d018e1c0c2388f2e9f431eec3d54f9f8166005a7cec6611d653e6e272843f09f53d6e2718f5a9f330d841c34f97859a092419f4f9589321aca7c9c6b70aaa11da7c8c68b0d653e261a883808e270a647c4829a801300243f187129da7138c7694f8f821e04ba7c6c6370dd53e2e1738c409b7f138c18f8dbe9f1300ec0d44f7f892e01ec07480e7011602dc01c8035073a04fe239813e90471a9c2ff8f7f10451f3e3f787ce9f0f1394249818309fd1eee41d87ba8c2737bc2a886129f0b135c7c1c4e502f2124c27f4f81825e1ce43cc4f7f8c6a205640b88149efb119423a86b29ef713642f086e89ef31a342ba86ae9eef13643744f758ace1a9a7b9c4e90d161c12211c11909d605d40b58145028202fc2114ddb998207bc6ed442381fe3d4a1c9c42307253dc635f867f1edd3c762718f1c905f1a8c15dc2bb105d3a5e187810f06763a5c7614f6f863a374e2708dd29edb11347aacf550d453b462708ed09ed711cc23882bc9ed30eb42624f3989ba133435e8f38857720c440e42b9857211d415d4f67821e3aca7b2c6bf1ec7197c3694dd39ba605627b0c6971e8313a47a04f5f8cba11327aec67f06223b427adc1591d2e0cfa7acc07b1bd53d5e2728f369eab15cc40e4f5380e2019c00b4f518cc21a8a7a7c67f1d6d3a9e26e8485099a3a9a3bec2f50efa1e36418878c9e9b0d44224477b90761dea72ece5d0ef53d2e76e881a8fa720ec3e9845a9e931a4434a851c9e8f0c4c74cce991e153b562528ed48f3f1e843cf4f4590821f0640b87c09e87178421b83e29e831b143824efd89c60c7c77e4f3f8cbe1a8a6e2c6810596371279ec2fd06993cee26e86810d860c6c79cc6f91dbe13ca79bc43f0a013cd6186833a9e6712242b286a689df120c20a84ee9e63031c6f14f2f88560ffa796c68f0d653cae35e8ed49e53135421984fa9e4f15fc28e8f258ba21b243744f1f8a76069a746c4eb06423bac7468151002d3bf635e8f1f1b7d1cfe3ca879d10761fbc39f87ed1dfa0562769ced3021e1fc40ac87498f421d22791c4d5086a13f23bfc8210efd1ce641087389e431a34344851c9e3f051c76a4f1d9d32056278dc831105e1b5278cc7950f3a) (ReplayFast.packedGroup 6 0xfcc32050e7822a1a04242831f21ce430e86184f287930f243f35157899a13c21f6c4a107d9194e13386530ca21c12351c6a31e961bda8aacdcd22a605cc41484c106de0fea8a9c47302460fec8a8c3b5002d453e1ff83fd08e613040b9514d841616c42d586449f9f44dc7e74e578416386c72b4fcf9f9e37ce89b817102de048c6f9514b9e921c228a4c07300d2005a87cc03721f1451e24384f2a28b1b0c41c5143897e0f721d0c46508e60e828a0c3dd097e3dea89fd0bd1fe944f61b780c507f544ee28d8676a21f01f488751398d0e3ce289bc151023e05b2851d0a306a944d621e80e8a00f0544803477d829a1afc3be46d98d460aec36c5133802a082a898c4d90bda1bba897c21f044a2f62896c151098944ae11d91298482023c10747819b8a1e0482d498f8222043c4c750178246405a75ec41107520d8475e511f89aa447a3bec25706321df46e2512788521402825c111021e22e278bd04b09fe1f6e23184651e2d1a9e3ed86a6a09712c42578325209644961928704886713542195123891e10ec28151218852185a88fc4350a0144762de86bf0da9446e24784390a053d567aa84489b8b04546e24eb381f63aca88cc51b0be51e0674f87809f9b197c7e64dc586323712871c4cd21c5445e25388349d833b042264b4f969e086466f51158e9e1c9a889c48109a2198c82387cb10663bda888c5c30da9443e2c5843d073d438e32f90e2a21b133440c510b8bc60902639cc73221a442c66d510d8426087c59d510b84322d1a639cc7f18e608545934b3f8426087c59f51098a3219da883c03b220b15140d64f6789923d9a881c5e30475440624e84f2a1ff15542a98476a1fb11ec240847d11450f263da83c8a19714dc86550fb84261fda41cc83909e143e62a08237035943de063816aa1eb13ac2748332a1e719842678f6c88970d4422550f19fae3a3a877c65f1fc31af47f086f8a1db3c1427850eb801a082a759c4d11d6543a62138500a1cf127c24e8dd28f071e0c422443388661402872cf4b1f61438e4178f649c6738cc3b650e18d023f847d850df823a37aa86ec6710dd5436e38a85c88eb717843ad50d98d1e3b8241cc8390fc9042e2ba86b0820f042c00781068ef33b748174283889a1f443bc8282a1af19743514eb38222198c7594fe98d161c147f48708a1ab155c0e250d3886e038a868cec50e81433e2488f2c8f6f11f43db50af89ae124485750cd9d8a1b4a865c5350dd5432632e8fcc9d670b2475950c78c9e19da862c0fb059204ba861cdbf0fc9107620e83fca18300cc1af50558cbe415285fc449069e0f7a85eceed143142be362868b1ee61c0c1a18f910d6e1bbc33586650aa242ba85dc6631ded42e60a68fc88cdf1a3c7c883230d6e1c14384866f0aa23c4a85bcf130e0542d650c8319029a1f947078ff49d5f053418e86c31d5d42ce01b81aca16314f4857c5a50a3942b67118354a157163435b50a986463c4c3825051829a4142853c5bd11d942960ef8d2aa1471ea43aa50a18a7e0d6a84fc565091219fc27083a906c217fc1f688250f7d42761b88476a13716f41a88d9ea01b04548065099905a1b42847cec50fa920963d787d7070e043484747db8fb6209284bc6870fae20fa41bc54306ad1e4617a8791106d209e3a48826a12b3c14279509385961a8a848c0f90285423e02c8144a11b04740a2508b86ce0fe227ac8351e0a13d2844c06b02364192843c5e1086e1922842c49920fa420e23a8140a10316247d54f2789323c9a83fc3611ee141f624c907b8b121ada80cc4c908f6103c1a89018a0f3162435850778ad63e9a6efd0430de11d6e20e8dde8a1f143c3ad50758d161ada839c079027941c6362906f8d161c0a836c079028941ae275847108ce1c2c0b084c4a0d31a1c80950678b0a1472832c4990285418e2c5843d073e07fc01e90618a8e0d7a82fc4750289417608c8144a0b70c640a68ff4a0b316942f95057864e05b282ac2e30d45414e3e088410df90e261a884cf0712112a828c31d1f91413e01c835aa09b138408886870fb6210c37b4f4587da3d1437b504b88ea05b2824c6570891411e26880fb0cc61132822c1250d2e0c9c15e5043897e0f92820c5b90c8140fe34b83270e1540360a6900ca07b20fc08887d68e8b1f043a2503b81f63aca81ccfc1098940de22c86a2a06b1a4c12f86549dab129437c4dbf9c1e3b7476a8dbea05719fc37b473ba0561cec7d25033802a040a75fcebf089103de09080f6a0630254709502f8d8640b633f86f887ef37bc1fb83b89f4b0b5c7d2501f86a2407a815c11105ae04c2814c67f1e71409e04580b6a04b12442814e09824e3822811c5b90c85408624884faa03f132432e8a191bd337a4224501d8dbe131280dcedf09e51ede1a8844b078a1edc3e65019889615cc3f384f09fa3133c1a88fd108951eb61c087ad0789405e08f8016a02b19fc809c6bd0df140461a88c4ea01f01641c140f784ba03da33dc3ad07f119d633d85150ce9403636183191ba50dd634084810cba13446e0881b103a1f4c2b983750891402e264865d201313c46f4844ca00f047c07b50058aba07123f0cdef0c2d002600487e0a0071a5c38250018a720d6a7ffc0d100e620a271bc1b91c6d3fee7fd869e9ffb00fc2a381ac9ff7115c1c04ff98c1a3ea636287029ee3))) (q (q (ReplayFast.packedGroup 6 0x2a0613f8a809f4b12347d2520d85fa486a76cc6bd1db1220e26a888293b704644ed42b580a60ad267cc08f19f1454604a8206a20f12447c85057824a415a823c481208d219e24988669e2f05fc78b50af852e441a74fc4d720411f76361831120591e3e8578eaa8e0f0bd43c7878d1d3e20f490643ff87fe0ff41b791508d231a543488f131de61c1a1fbc4e30d7e05343ee4097898a025c1fb482f8cfe20bc7474df5875237d2700c3a909a63802352c68105ae1a9290ec175023205147738f529ad335ac5ae83c31ad1486e33686eaa433070415f521780f2164a760c6631d8143b68768834a42b1a1c6af46d1907a3b14368521385f60d32908c68b15312ede5d78bed04de2eda907c4c30ddd079e2648838839b079c0e643a1874237aa906c14d24170c7437cc6f9241311640ac52078b1207f2902c2ff0699480e8fe8cf1044233628fec2130436349a202c69723f90f26265840507520f248ce5201968a2d7c10b8b38a3ff12647d951fd823a11da8fdc66d23f312647c8517583320a621dac0c1076a0fea2d3d1750bde169c38150678afa419a8fbc5510b5a147274ec4931d39402e242900aa3eb3b7c7d851f3893a129476950e5891a43947d24a7f952e29fc5455183801600340644b57808e460a53fc21314fd29b601b8b5694d729b45354a6f811e081a536ca6f042629b28f8c53b006e06a28f7ca9504462aa2547c557037d298e54f8a63042a2a3a8f6c53b03ee47ae01881a8a3bf07d48ef51e98e3e1d4a8f3c72d0179463e10a918ea3cb155c0e151e38632266a14ec2af053947863a580410ec5205e2958816a3bf155c02681c2a3bb168410151db8aba06fa8ecc5ff1201475e02881bca3ab16742e451d3862e474618f89dca39f0c7445a51cd916a472e757890aa39301340e051c7809a06f28e2c04d2387155c0e051c181ba191a806c687201946fe39480a0a37b132475751bb930a0c744f751b9865e0af28dbc045234946d602691b38aba07028d8c76d049d06de02281b6a35f0dfc2b751ad8b46080a72ac53f007239528d5c6272353152c2b751a7808e46962a781b4a347176428e4e07808e381a8ccc4e709d216c48cc51a18aa218728cfc0950c35467623d84f6a3371a1c23d8f38a333157430e5189a312092a552c55d1c8d29f6012818e85530aa45528a9503c229f2653c49309fd2a6624c86b6950309ec65342a985522a640f28a76855307740f58a80854f0aa422c82a6a32f009c1aa8e23014546561099193803e064a8c8c52d231a38742e4518f810e462a78ac5a50aba18e478a518d804a064a1c8c3911c59462e2d1824f231338cc1014ca38aba384c7e0800d0132026c65184c4a30b011c8c25187849e391405251858a9a460e1278e3903694606282850b0b9145fe02f917d8f521c82791c087040511d624981831e450ad623a87030e0a157415a81c482d3193c134416382d2058c1a5517b84f609c463d5177a2ee09ec1388c90a2ef327413a8d54a2eb16942f7516b9752303c13d8c40a253182c1b683f8a073136481c5053872e14e4019835ca01314d429e86ae9f6b03bc04980169dc7120c8ab4d778bfe3af434390529aeb3b8c2794d5f8906105441c4c7f968e31fc1128d349a6744a4104435b806614e41cb835a98b735dc691862d1ae9315e2d58541045617ca617cc5b185e18b462b4cf9845200dc05b4adb8456459a351c67f0d4507360e68c9b18d2075c56d41cd839a072c0f18ae2839b2bcc0e68cc899cf20543f54ca389b20d7a56fc53f0a861baa56cc9490ace235256bc8dd0aca23520f3c1e703c207540f68ad683cf2b640f381cf15bd324e6518d3895b3324c56c4ca39952087c5b74c8d99f2328c1098d3297c7003400a810496af15040d44b5388f640224edc17702d90a8e151834693230b545f14883883613ea43fc5651b15219e0c28fb68ca715140d342f1806e0692151cf7305fa220c4ed917504ae0bc4441917505fe0bf47b98fb505462754164887e85473ed415182f1110645d48b58f7905fa194c17f8f410d8a1c1c7b9899102f6219a4c8c4690d8a13a44c88b570eae339a4c8c213042e32345a98d5e90cf219c4c84fb5830245aa5abcb5719ce088c7da86e71abd219e164831910cd264618c89909a3b16c41064883a2d606044414ce384ae3562441c2fd1ef2220c1784b538b4a15047a442f19ae20a8c7bc82fd0ca60bfc68e8b5305e233d25a9cce311ca084c10b82151916355487c8b529a3b1b146ab870685473de417e865305fe1b1438382a31aae45da151cf7905fa45d43298d3d054634728bccd1d1a5609cc138826f1a9e2f748838c88a2ef344c69082f119b145d67bc88f8996731dc6598217190d45ce5958cb30446321a8b8cc89165a088c65a516ba2d60bfc36287071aae312c8b7c2f1184945b61378c0e9f6b386c2d88dd19ba213126abc5b10411324e0ed8c6297c712142b38fb509e5275e4eb8be31a32084c6484be3842e086c63d4bdf802a04224ebcce919ae0884637488391060b5c16588809107220c17189d6975f2f7c5f18c9304fe2eba5f1c27d04f62f8a5efcd5717be0a04645516b9ef20bf43298c36a2d3031c30b51678a82069a8b2c0350211397e2ae8e5ea22b44540c95163890a13ca8b0c07301d1457e26584f0a2bb0c947e7515b8996104c27851598c92) (ReplayFast.packedGroup 6 0x1440e152e1806a0412353c48d05ae1a043534f19883e3c622cfc59f11f54b7e18c83f6a5bb145c2f852db86460d2a96cc83f0fe61a7a95fc07901d13ad680a8eb5257d4b5e2dc9201043a088c66c528989a24a226a2c07d0b1635148874ed3906a3c1427743f7899a3b4a1d3c3f7074e0f8a86bc47f21ad4b5632e87cca0ef122483b52d3886e03a261dc56510a90cc60ab83311875203640691a4a5a325341a88958a59f01e40a281ff03f2046c86a52cd80ee040409e459f8b3e242281bc43707c1196681b833a8b3f1964959826d1e8e167a32cc6591205167e24292b70fe21e7c3f38ec50fca1e2c70784cd029a167a7e1c43701c93d7e1d6841f07c51bce93c88868cb349fc249865d09a23bdc41688351c1e1f3c7618fc31ebd167e18786bf1dee0fdc76182f702b60cf417a86d50cb2167c089808904b6085c37952cb89264aa2964c4d10cba3bda963c84b03322122962cdbd077149fe42682e918811cde4918403124d13e618988f8884f0d4493f907e82b31cdc0ac43f989f2183421384ad095e0fe42388702a0ff100c83f52c38fca4ae46e952c1890a4ada95fc4d11ebd42fe3e783a7217d4a9e2448565254d4af605a80e89e8f0b447a34fc3821a3f0a95dc2e911014ae624f84f2a56f133427952998cc24a6295ac681022a4a9a81bd0371e391bce3798202a5670cd4958c305188d4abe26986d509420f12956c43d0c9140de3cc8453206d4aae1248340a55310fc28147cd88221f32952c5bd12cd223e16882dd05d2223a1c0c3a904920e0293fd27f254928961a892a49383289416a89c0a54f0d8435347cd899e0d442b287cca54b11fc267844886d31a641b44d979b2e4a8e29f83568f9b12243e64e958d8a0ca4382439d86ce10941ce43398fba3a5419c52a1823a01fc6f6529f865a312a94ec4d31ded4a6e33886690a394a6616e814d061e4a642298f1ca5330c3c0a682dd1b923c7481b8798a52f1c443934ffb85ba3d727c4c4111f111f3622487cd0ae61ec440e8ffaa06f1fcc81b47ad86c21eb27d2c5651f494a5628886169447198432e8a22942b0b8c16b8a14a52719fc91750e98e4a1c6a7b1cf63103913e6306842721d213e427d52919de61c0a947c6970e054a361d49098a517162c321528981f63b02943c2131951163e29a858ea4d30664934511185a2045478e444f8752113a3d0c4d3222115863d080450ac14a1612183408da719743694f1b86763c743cb84a51e354a0e94180169b83370419d52299c1e3b749144dc18d0212343ca87990ef61fcc39c82ab1b8209e409752839c1206e403480c525030dbc02b527f8f821f3293ec0e907e6037a93dc05b026149e61748e969aa3325c6a8827517cd1e463c88ef69cf715740fe45ef8a2217ba50ec1f91cf607fa2b5c56b143949de8e48144942f0b5450b4f6d88fe3db293ac2c105721a4c135513580f644d2830c03f20c149ce1ac83571c5a00cc29c81fe95bf2b7c1ab5271841e144c28b8590a4df00ec0d5526d80764942935c0f104d5026e04d820ea233145488c526980d206e40fc52678b823172932c3b30989498e0ff81f90aae372a930c199048140061c790009ebf11fc7af525f8a8206aa2f7c5170bdd4976231846505792b4e56991ed18a91b4635e86d0a4b70c8c8015259987a2b4e5d2812d15a5495e15c82c1024209aa91cc1fb247207fa5f0c26f17c10ace15982b108ed495634b8708a1331afc1fb90988da31b4480a525388be1312339c64f0ce5418e03e9062a4a315040d6524f8a8a06aa877c67f21dd493616b86810fe61dfc6e082ab0cae095414d524b8d8a1bba7b7c67f1edd43ce17190f2a083158c8205249890a132c3308de8a48f379477b52458cea2fb291dd23b1059490e1918346a2231afc8885241863a40ba91fc511038905be063816ea47b0d9c1da50938d02424a6f4c40f06a237a427846738a8a19ca91dcedd202948b6171922ca47301340e2513b8a2644ea91bc0f9089548d62659146a46715143785231863a451215dc2bb0d411e6e40a879a9edf043c7b74f639d8a3d8a916d0f308b23e72915c317245a383c76e922aa45f0c5c78e84a51da13d6e0a6830f1eb548b61748ecc9f3b133c7ce522b862e48a681684a51f913d167078edd02b612948164e8d87520d847a24da98af2160c7894ad98416144c0d64ad795b215ac56b4d49815a02c400b4d459d1a07fa66fcd731afa0f0c5b24cb39966337c11082131a15337e6a4821b19bd341e6a28da9042e341a913c5130a2e1652841c45d08d605027a8c46321053cee1a8856b1b393afe5858b0104422c1a411c4690886204e13582be827f118409f436b86d6015a1cec3a3073a14e41af46a988fe3d422ddc83d0f1a0bd2227c4cf0fb10e062ff83810c6a113c79d8812870319fc41140659d7e0e02031c063000201921a9c4110b760d4c1e246a18d421144354506d823a41b27aac489099e0d443308f549d6f19fc18b8eb69e8b19fc36185ff1e890ce61238338a1e7123407d90f2a44b0c441868930a44713843e95221885213f4230846507f64646260816a8897133c2255185844a46426bcc1d523092646340899098b735e462d511d89a6447280fc483203d1cee246873a871311f41c44fd188fa3f4290fc66310551a9624686a4a43708547914b5389922d4a8cac1df2329)) (q (ReplayFast.packedGroup 6 0x69274dc4850aca13bc74d869ea67b20d4782919ca67712640a28141009200bc7da533980624cde29d81aaa66b41cc03c877303f14cce2228108a03b1b9c80e53319a8e1a746a7532fa0e601e43b981fea65b193c133532b82323b9c0b580e702a23d4a937c29724dd4ca6021801b00bd31fe04a820e964f31fc5934147862e1af437d81471f910d261908348942b1a34344851d1d422852993c01103814c961428227262a09ac00a8ad8a647089c1034ca583c24632026c04d03e2020264dcc7d193607546324bb1976209e464f4c7f994a31fc10f8b6a994b08941108b46964f32945938c7ea643157c84e4eff8d8a3bfa447c335111e226a2d9c5b304114c7e08c81771bd54c766008d8104f632da98dc33501fd4c6634b870aa62f1a5c10785b30e053e9e0638fa702fa12b425883fb08e605aa98ac00f001a089c105851b04d54c4e1be8354a62310fc81244238846054490e530f8b5639ba6e0c1111b81438e24290e29ddb416c77692c09f5f049c15e44f7829a1b0c7d784f6a61b178431f5221899a3e728ccc2db1d2d3e9e0be92208b6b11ec7d3444b88fa112a04dc5b501352096244882486eb04441ba4ca3a332328a8bcc26d22f14c2e0c3834ca2a7047c8a950a98d2e42a2984c3af0b6d4c1e2669247256d4c1614693038c9e19e2905c14d1dba383c361920aa4130c5c2ff86fc96a703ec5a945dd8bba192237ece0f1dba1bec37e84a52411440676e8f0889bb0c5c3ca879d09ba3b74782910108a94c0611f925f04712c9e1118b26a5f31a3435b4ec1899a11ec76052c38a7636e2519c6bd0da928be32b8e8e9417282c2ff8a0086c728bc1b18a32945f105451750c3a0ce07fa18fc487021e0c7c34390c323e6127c6e94a158afe1ac244cc10f02b9224650a8891059622623e4c7c909ed48a68f9810f090a19fc91492c2a47b109491e51d18b02474293fc42501c548de03e81fea44713347b251d18aee147284fc3b101393d6e08782e91eb537b62668e8e80db01b46f65093883e422e1d683fca0bf19848494fbb8d7e133495b8fb99bca1b527d3c4c908913e7635f85bf0da93cfe16e8f3e883b0eb420e4f6989ce3da27c5c7a30ff910661d6841921153d9e34b83230e113d0e2c58e1e9e67036c3244e9d86da200a746c0fb1ecd397608782e31f39372e26c8f4286c710541b1436586ca20f2517c40d145d310e181880c985319843e64a3f8e8e3bca4dcc46320bd259e80c89349257159c7d3483b8bfe24da406c6c51db51b0636292f11f761c0a1f7c09f07dd1a462f680b5060249822cfc4111d1913f6362883a89f336f405b447580fa4af21c0c6910e090d963c682f686c7102451f435f8a7e0d7a198d1d1063228a215ac2b510e20b8444842b585c60bac4dc40ff81fe23ea156cc0f0392304a155c0f10076042212cc33d0f2a3b743ee415b9d52163c6e586e881ff3e2c0e383810912167c15a927f01fe056c27c833105ba240c26b8475092641b427e92f9080210a44b381150d023ccc40d877b05560964156895b12a20d8491142ad822a1a04799881b0ef60ab440e87b51dba1594244892b1d22488c37e849d09421b041b2836306a62032495c5651f710cc62cf83811f160ad493f80ff09f2056c49584d708ea124c83684fd080210a419882d112cf24c4492909f124d0cc62cf927f09263e2c07f815b20da4be4198492b8b3e3e2c93f80ff02b6055c48b8c4105a230a449444f982b612244b3897309ae11d4249867f12aa41b427e892b085204544af836124461f1c91b907282b73a7448140ff87023e2c93f8c4105a20b7472e848918861fc43cf87e51c1e41cc07c807901fe13e40a692ef02b623a480c80b9124a02d406f40ff8912310c3f8879f0fca383c839814d061e4bbc0ad80b900f223dc47280ff24d2352406f4e5d856a24126e2cdc51cba3cca01ec03d0b314bbe123833ca59b08946164f458cc21cd2629c73f0679310e20a84f6856b3e2c620927f20e603e403c82dd0b3e3d5c1c082b51886245c48f8317143240643f289131e8a10dc9774c43a4fe167c1c08f8b18820b4416e82b51eae055c6148931237a24a2614cc5318520cbc6214c53a0da118c08e9073050e46e215ad07300f2311c47b8ad50d8a0dcc9668291052a07fc0fc8f7b056a0d640a28c5108c60de4381863b18a54bfe0fe81f90b0606b297ec2e91099439e8738850a56b1e4c3af4fc78aca3f1a8d8c317067542f63ef91b09f173e2c4664fb98912138c49892b512c93d7e84a879c9d2319fc7dc473389b202d42f68f5e832f1ccc0cb4a2b85ba0b9c174886c8703167c93f90bd09263a7426b8dfb070201e48368157065a0514748810d1fee28aa1c0d0bd0b3e135c93f849309fa10a42008dfb1eae3a7423a894f11aa252456b8943128a0b9c1c052fb81be03a421280c8a5f30c4c18b893087df037c07480b908020fba85ed27f11fa42f486f830f029a444449450bd91fa49fc7ac810d217a3b0a673c73f067518d667386349eaf135c7ab52f783a646da614c33718514bd60dc836aa5e703ec48f52bd88624af2978c6c51ef54bbe05c80e6a5db4bb41748854a5db3a5c42a47b18f621faa975c4af0e09433635f84d121994ba62f28240a5cf3b1477b438386c2100c1c146d98b7a1a0416586d8a5cb15943d6c3a90f59437e03d90dea5c7) (ReplayFast.packedGroup 6 0x192485886468ef71dec6e34c1f8a321a6460ec26b0579306e0bd834a983306041a64c17859230ca60ac0212625304630285b68bbb16042ee4c039992078465d4b8183020d2a58cc257058e354a568c43107c521ce01a8e20837b475c0de800b1be5194e8b386530dd521b60c391268c47060c3114761861a356a39ec0fb0f7517c629a86370be1192e0238e1101761cbc3ae450d87a64002223c539209d0186096801d00c10e867a88a9883df010c02f40eb81d6085c61840eb983203ac60e876127b2300c2dc8211088e14346118c1b10e606940d3803b006214ec5cc8ad10742307c13f81ef025a21b2286c21127ae151443981a9006e2c62223cc1b27b2300c0758c1d0ec20dcc43981c70b7208449e38c15278a00dc9e48c23216614ec60f862d0d3a15c43fe87a3088e2e649ed8ad100fe041a075c76106e64f6460182110a8e00fc70f81ad038e09b460c80eb15a247b40f88c1f182a3044290862d0a9a15bc60d87fb27920a1471f873d1846305c3258e2881d730649ec8c03007e08440758c232792306a075d3d9180608442a38e1f038e1d841b980eb182207cc60a8c1f0c5a1a7460d85710ee620045cc871f025a018a075d3d9180600fc1088547035a09b470f81c70ec20dcc0228b811732007409680610e3203ac60b8285183503ae075850c97034f6460182110a8e1dcc60d487385220a4c9e98b988ec32e0456893d9180616e410893c7182a4f1401b8c1b0ec24d4470f81a5183e3074148837d03da2e6460c813d025a21ca3b0c21127b2300c2dc93c7278a00dc60a8c1b2792308c5c08ad1038e1d843b982910a76151c60f8c1d06fa18b49ed87a710024f442b853db80424c4c1dd8109002a3a0a3b0d3d9180616e49e393c5006e2e649ed876118394f6e10893d9180616e49e393c5006e306c9e493d3888e308a5c0d3d9180616e4108803123da307c29093c7182a4f143168c1b2792308c9e981c703e2304460c854d0d3a15b43fd8e3f1c22032c5c053d3842200c49e48c231c3e069460e829127a54f6610d8c24a7af08442a290b3279f4f1c9e24b19a79e2c629eac44718a14f4e2238b98a14300cc85053d18d3a30629e7cc45043a306a9e6c27f025a220258ad3cd162a084c58953cd843e085460153cb850a37729e4c29322094f1e9e38223043a30529e3cc21042a30b29e2cb171636085c58a53c380f2375a9e0c18301fd1bf618b86fc88ab20f43a086c308aa3b0a9dfc4950d1e42aa3ddc7bb08950fbe34b82c0878f0d841d483ef078d4ef603c80dea7771a1c8a24f3585a23cd27f0c65d0cfe3f829dcc6c720694ede0c090728f771f1c3dd907ea76b061c6f053b382f60d129d8c49102fe140a9d7c17f1f6d4eb60c18eaaa757126421143898d623e542b18388a6af14dc87f85929ea704640ba8ee726ae3d4a69fc3511a7d4e2e3f6938aa75316bc1dc53a7892a164a1fbc14d07ed1abe29c86aea08f1f9c2b99046a74b045c7784ddf89b217b46ef53a3892a0e8a937c54524dd4bae34592eb1bc14c4e29293128ea338fc0208e110a161d4212dc27304b53d3e268865d1e9d0e267a889b901f201641c44f6d8cc20b8c7b64dd19c3616ac6e84d6384de358a96ec44304d51e460a687909357198433189aa93070c3c1868982880b13a420252c5a58a1312511ca23180931b610e8c6c949f144496e4a23982a086458b4a219446293c3318a20a743261418c89dca73f124c0c1906ca73b16cc6ab87029ceb164c2c8868f1ce94e6e33f92d924813f666c8869d1b152f9e5f38fd91ad943762ed90dca7332a6429b91f88f0b05e4311425b85da1e1412d4f718a5a08948c646f78f763b747b884570ded4e5e2438f38a72b047415e50cf9dd23fac0178108945f28bc8675393891a3a423dcc7b90dad457e6f2915ea6774cec0b847078d86053418e8706a7230bfc1a3538f8d860c6c2ddc2570b763ec2814c48520514e367af833ca12b114484a538b86220cea9c4c6bd1d9d4e1e20d908aa6c701540e050e3899a121c7af93629dab1a0487147918d7e095c3c8473f890a406c3ee44dd8f2a137439f8edd08a23b52097c11105ae04ba767c2cf1d9d4e1633f82e91da14e0e6c68ca9043633fa27bc4f724161f923e4c2db090e1f2419d538185d23d7272dce5b0ea14dfe3458708a6fb155c723537b8a720d729bcc5a10ea14dde1de837906a94dd61c783568c47124c28144178c460fac20b537384ea09e460653718bca0f829b7c39726bd4db62a781c916ad4dae11591eca6d318948ea53678c46475212dc64b04b506562988281005206528f4c02123d2017a286c2a50a194d963af8769036a00141015363859e3cd29b0c17d224542de3068f49216d4d7e29c8594a6bb10ec24784faa6b70c94151532b818e10ac99553598232051490e935781a64d560a8816a994f06146534fa788523e9a9a9c11b02ea030c0b5516f989645bc61b5351846647c29a7d34f04f609d46ac534f97de09bc5f240fd81d603f29a6cba904ea30da9a5cca917e609d46ae534995ee0df46c3428f851e36da9a3c6270c5a36c298fc0ef02a94bee2f78e809bd7060403d8deb022e046c6a4931f027a4bec006921302114d160cd8108a3d347a43fb5343830248129a0c18100f604f2286ce3f0e7a06dc286825aa2fb14941be806322fa0d5299fd25f047e)))) (q (q (q (ReplayFast.packedGroup 6 0x1b3460843ef823a0fba728c181277937a634b939c9bb714ac9bb4d258d164e62664c2cb1da9329610f8ca49983132c6f44823888a208a65dc21726f1277e64d89de8be316942f8404d8062013264dc285262901be093806e94db08dc5364c8382224932634d06d259d310e7bc8c4298cb123482a482388d6208a3dbc4cf0f6d28ae05a92e8856b28ac15a406f80de4bd2631d0f5038a014c7284c5383ea4722346c68d0aae2a62601c5110a3219e2589c14d099a314a579c53321461fda575c32b00b20cca573c52d032503d614480f51c2d2b8e7428dee95c308841118b1283cb32741118b2483b7076c0f28ddb03d607a457141e583b62b8465d81ed1991076e0f281db03a6075457941db83ca2b9c0ed8d2483cb07440ec81d715d5073e0f281cf193607440ec8c8283cb318c60181dd03ca3302631cc6518c607ac63441cf8392073c85852db89b20c2262ac1a7034a144c8754c2f8a5a464a615cc2f185618943138c54985730b43108c2aa597054c10352ab832614147085275824a49d2944c24d1c7206ca93bc1832595410624c817720b91f1e23f84df06c21f1a3dfc4631f510fb63df883f07d93f463db90411fa1483e0c39310a2c7061c891440789a6101a89fc4d502fa3782866c321183542ee0c092da93b70c944ed50ab82ea04647ac509785d235ba353c36102221a9a83bc5651af5354e35f84df0752354a82fc3111e9d41360be911ea07733fc69c82171b19402e21b80b526e13f8624a90aa9e5b17b49064de988f637a25d8c61d0c812ebe1928c1a96732ce45d7827304ee2ec264cc4990d1e3ba46408c991e593e96206919c9f3b130c3744f998bfe27a27a5c4d5086a13ea794c17524ed3b7e08c817502813af62488f289d6b044484b8fb09c3b1b0c2ff86fa9c03053489f4d7f85ca4aaa64fc481251130ce3128a32903b435c32e90cd10392ede17d926096732ebc5db827104ea327a58cc1f726712b660bd8f3c942712ec25a8476941f120c7cc4a0b816601d40744a078b3a14b42e38e1d23252806258920e93fb0b8c81d49f789ae13ea4f9c03b052206924f4c36106a238024f1c5452609277e113828515b127663178252939f168490d4841899a4cf485d47d58b7a23fa1c4c65707111f0647e835111fd1e0e5a28b2504262ce222dc6c3205a3b7c8b1443385fa2422211d2b708a2404a0f3cfb1139d0166211890303ce05ec19083251f4e1e0c22d87c102222414988843f223610cc5088a010a0627dc4fe84e10d0e11e402c47c193ce4c444f447ab89be016222dc1e7091a116c1908325061623e416b8fe112151e0e19088f908b6079c0bd83250616242c8348783107a23dc76287ab120e123416b8fe08f574ed426392131f3a239222dc3251082242a02cc40306c2133c1a887d50fa6116c3da87ab0f820162420c1e7084605ec190830b1082276475589089083079c211817b06420c2c42089d993ca281c3c18f3d13b121064208fbf121121067d386c303ce05ec19083250c32277c420890493bf0c844f48a0f1402282c9d78479091e41341b089f690830c2c816883f10821fcc3e09123223e278c4ef89e11f4a27c24f1c9e31f4a27ca4efc5ff1d7a277c16b8d7e83cf079c426442383ce213450988f7064a242c211830b0f05284e21181e7064a0c2c4fa82fd121221344fc890a94130c2c89c49f9890e44e24fac17b188d27ae03a81a888470c8447c41e786420c941858b19264230cc4fa89eb13d21b0c33f847f0846124c0f389e493eb4c8418589f5099211ec9dd830b064a04640bd8b191eb24c8461989f5099211ec4fc8a11233a1fa43f99077136e41cc07c900b1e7a284a4fcd3bb13f127d608c817b1eb20c949a88a0913ea2c649a88c33140a05ec7d8883f0fe641dc4d98eb520e530ce9d58b19823205ec1908f4b24ee12647789321028a3c0c03891c726b22c644d88c33266e493c3584b1991ee2c644664f4b864223e448388f7064a242c23f8fb11e96417a9a8c17b0232124c0a28f530c453ad69d58a05064a28240bd830b01f23ad479e8a06a6434c84481817b02323d649a888fd081224029a8c401023205ec063816b098205441fd846124394c862008784a62717943224be9a2ee2fa294ac1dd198543560fc90d503fd49de08c93c28b771b0c2dd512d86361e0a893c5890c911e0e34387831f611e6e2b28e908c671e6c319415b8d8a056a88bc4911f6543060838bee87db0d8420585ff07da40aa858c1cb1a4941ee33493b89e1f1a3c78750018d1e41ea7c7c4c107b93bbe00681ac8f071e0c7774a1d943a037a777c11104ae3bba787c49120f5101e20385bd0d7a28cc37bc5ff0dee20b26a9d117223905b608c832b02d909661888258878f124c6a98f90870700d4787810480b30e0c02c83c69c5305f4988443985b603ec7c7439b892210e42c38ee10d6211c41cd47c78fa61f1c5124e218cba109a6f9c4290c45371e2d2929520b10e6e1cd93a30a8643026adce512641019623e835108060d840324d53830a40949088ca7095e41bc31d8ea90d164e6443391230852164c30b90730a360d3414a86789a4711148964cc7857e32fe0fa91c48eb713643ad4c99823a203c15f428f8c9e0a3a640c11d24ed319e34685750d6d30ce6198d23198e072464c4c33986632040e88c669867072c0ee8cbe9847) (ReplayFast.packedGroup 6 0x41c361834301f62fdc5f78bdd030e240c50c881f0fca09f4139878b17722f9417c82f3179e4c9464d85f885f309f41398bb905f2085410b8b1121f22ffa801d1710442087c5bc4faf8a7616421f7c32307dd391e2a893a68f7f1efc7db42b9857215740df81c10d2e3eba60ecc1d2005307e89b812502e249d460f8e46a73303cc92d53798d1603cc3825377830201c409e406d823601b299dc4310bda0f82287c5290a1d3fbe0bb811926763fba4d8c9b112f513d6266911d082613d29bac31b227126c64d890b511b54dc62128616a66b060403c933503f214ec0fe5359a01638ac515535384ce4cb43288f94a6a301641a550d780b2306a351c49d0d4533760be8eaa990b1a3c7ca4b4d9652321466e821916993f2e26886bd05d219fc32e8fcb21ad320e19e87950f3a108e76e8f05084504be39c8c8301f204ba6adcd5b057d4cfe5ad8c95043233b265bc26f04e632da858c10721620a6299ec34305450b9e46882e712594c86990933d1a3609bc643533d84fa09cc63d53219a5231f413b8d1299cf05341878ce6a62311a46f78f20a6030a3492751d58c42475296fc52b004e0d52869d0d301d2059c06452b38cca19521f1c4d907c5158600d8560a56307cc55252578a8208d43b94e33842e32ec719824e82df0c940bd816e915b11fc23d84811159495661883431a7132b6656826f1ac13076365869724ae3d9c2ae81c10026049c60e514b8d961b34779914aa2bf162491c515d85ae35ba819cd3304764e0c4724fe38bca02d41f14ef9994209c464a4ea78826457c88e4ddd8cba3a9a4edc1bb0581260e00690328ec34d4c7f1465f882a2102079c8f713b6495495880f326223b243b089830646197a4c1c92d1f9a24a232fc69724aa03cc08e82bd1bba004c36293110ec21b2c4c1867507de4ac43668709068e1574184851d0cbe06740e0465f9df225a432f931c9df33f348ae931c93b7130c079925513b64ac498886cb0d8a22dc4618fcd118e47e477c9210a56303cc2578ca724ab49544264fe780b63f9a92ac8f726221aec64f40f381e623ea86fc14d25bd2fb617180fb0cc22fb2861c781119135b60c090de81e703cc47b49ab8cba3642161c189188d03ce3628335060a0b0c95989ab0ec21a2c36586cd097613a46b682671bba03cc6c2832703124c84861849121fe14726b6c6c5066a0c144d58761020e35b290fc68b0922441c29b86b6a1871a2c0c493210a6e441a6b6cd5d1ade30e61388bf28ec31b2c34586c523f23be454c42c3866a0b0c36292b0866f03ec42d42c38ec21a5c18586c5066a0c1436586cd09860b0c19b812502e626ac63f9257057a06ec9358f1320ce4c5406680d1047e430c70a86b093574c443628335060a19d43318d90866f0c2c3b082c3066a30e40c483370d8a0c1433a8d91061e26aa19bc6cd0d8a12bc7878491220e495427d8c0322410b0e61c876106164c443628335060a12bc3318107066e35b4161818909222fcc92a84fb1f364d7407d85fb085210d442a885d10b227a442b4d6d8d8a4c443b086971872198c19b830b066a12bc6ee801301e635b40c484911426495427d935d07e2156c1b84d6d9bba0c2c6b68dcc866f0cd41828675066d35b698884d10cc6095490f8ddd001e005461c86c5066a0c14366820f019a35b290fc2db01f6120414142c3898604940b98697058535b699f930118e621da61cd3110d8a0cd41828663187219d46c843379ada0cdc69b4c3986161d8436586971306047425d84e90932495c0a1855f00f247224c1c11d24d60af23b0c30b0d8a0cd418286cb0986099c1878761267a260c61c8fef117130e64478c3893071b1419a830526221b2c133830b0ec21aec90f8983267a1b1419a83052622223c33a86631ad94cf63628335060a4c44365826706161d8435d933d193e214299ec6bb26221b1419a83050d96099c1858761267a487e90f89e4a67b12bc6f0898382f2260a99cc03b266d4c8635b8a9909220622161c2c3154a495298ac5410a7a2a02959c6c525654c463628908a5bb111496e50958d860c4419d8ed1212a1e72982c46908d60af297ac22f1ce514e629c93749c8b391412752e995a238aa96bc52b259f18942ce83c30b91381e0ea8e068e1b011c386525383aa4a5c703524d8422355a72cc2271aad1a760fd81cf1359152e32e88f28a47152c29181eb0d3a3962900c54f03650d7e019835ea2fb036411e4f4d8c52093a6cdc5350c7a164a6b1c035266534d62218445051209aa66dc45d24a531d62a791a7256a180a3aec75d0e5e02f2582c211042e2cec3b98b04968f34d45a3821d19b52fc696b9201042a33c259ed2d71a4d2ca6594821f0446085463a4b29963e2ca41098b3c963f085c1108b1e9507087c1118a8297cf09f46b143a58ff61ff471f8725074a000405449bd85ca26f230ac5110a2618525bac47d1e992dce5ba8b731b360f046cf4b7596ea369c1df8b7896eb0ef41e18b7497670ca4947832e95032f9c5408bb304fa2fc28aec66312e937666ec83289cd31a4c73450b181e2041258ac37700551e0e3c18b1518fa08546384b15843e086466c4a23962a288a357c357106e1aba851c65d1449137618b84dca0ab260c9d04ed582f64572579c02122f913de18784f6805700ac579412f891a04ba505c4311415019626780649823)) (q (ReplayFast.packedGroup 6 0x2f546978d151a6204b413883bf11290ade2e885db0bc202041798347085618f41dc81fd056e0abc0dd8fbd1f82110c32a86e1098a239454b8a8b042a296a409c6eb2742062e472808b968e022c0c5821516d5062e67d808b8446085c59d40819ef23cf4045834d05fe020490180f5031601cc8f681ad0c9219042888513085618720c5c0f501ce037c21590b30a22144c29d8bb081eb43e48f7925081030d3417f88e501020d2c1a682ff1e7a31dc07a86e70dc61b7c2f08e7303163c4459c92dd055e07e453588128317041c53240f5869a31dc04082ff1e7a03d47f88d5714f619042c4939c81eb02041a5834d1e7a041c10d8b2b18ee25ec9dd827b04e21b9436e89d71a6a0abc07a864f03f207ec06c85830af2191428e85af1bde29cc99e4081869a0bfc79e808b01024cbc63b818b01ce037c21b8f1110d62cac9dd897b04e2275c70b89b7802a26d600780b692f744dc8fe8bb5175921ae79e808b0316039c21b834d05fe037c7888f5706960c8463b830b1ef21b8c31e8b390d620abc0e7809683170d3417f932f18ee020479e818b162e17845358a231e222ce496e88138dce1b7c2f08a651b7a098e01680b683170d3417f932f01021b8c58b40c19c2e0afa04bc9b3136e26d4435922912f5022e1a6834b0642025c8c1934f042245848a88f7918ee022c064801300a2049c081818b0436033c32486450aa2030430e868f0a36204a0c5c2110dce1b8c36f85e1204e2992045c08b1306086c37386e3018b1b7c53240c1a69e0d2c1908097230608448b091511ef2031410d80cf0181031610885e125990306108864904361544813861d25b6144c28d86771e49025e1a5934f042245848a880970bb62c5a04bc42b09ce0d2c9a7821122c245441a68c77012e030481392db0bc20eb45959129020e3f047bd9275031609d2060c097269e0d3463b80c1018a10ac1a5821122c2454410d80e90dce1b8c36f85e104c629949358e091f7a375434c8cc70c8d299610d87830422299204bd34f069a31dc1a5821122c2454404b80cb005e1e0c10d86e70dc61b7c532cb39161e4b745328d12812f0d2c9a7821122a24584215834d18ee302c0608321001e055407480b3006a025c371915918122f6c67982131a5145665878b97181b09fc6064b0f84fa2c3a04bc4e7165645643228551154a3f0441180970dca4eee9dd8cb2981701cc0fc80e9056e0abc0dd803518164f6613a8b2b0317275c0c58271176945861908f79069a0bf49ec8bf108564f6c859916103594f6e29d854122b12fc68c181ad24a214ec9ec86410c92034c0fe81b9037603245f8861ca7b3459c78f81a70c82456428885130c394d3e90288e4a65f26b46078c3103ba3102966d0271445098e349801704c61952156c9ad1862304c15681d51e3e3162156c2ad1861480e72581a523df00c406f517799c208846864f7f98f22d346444c0b8dc61b7c605408194de081c8a880e501be0044006843d01013c9e21583fa9aab10f47bf4d13950a321a66cc5db0dbe1b8c17982ff00f24cd4997857913720abc605c6551f792cae5958c0a942b12646338ea1142a3e52645c6e70dc63c9a63ecd6d22a239cc6ab8a6f0412190472885171932489a439cf7905e60bfc17e907300f24cd44dc8fa91cbe40144398e50987b004c0058108985b344c64582211aa930860758c3c9817336463e4c0597be4c7a594c1a513e64dda58dcf210d652c5e0758b1b162e30b258dc0eb18412c5e1098c0a95c32c5c5708c0b043e2c6a58bcc05259a2c5a10dcb2904353fbe10391511df302640b54eef85e60d2a738c3e50881016602c8fee8bf30c841a542f38bf20bcc63b4cd78446335a5ecc27f16c92c2e5858215043a2f62585cb07042e2c2a685c209040e2fc62898eee967b2fc459e4c7785fa23da638d229109d31b63478f7d05812d36109821719692cd6109821f1681086610c8c889643169431b8e7084372d3410d822518d9086e590821b16692f8610d8d4a9657480c5f04a859656085463b4a73950a085c5394be198e2085c64e4bb5a26e085c5da4a9181e245920c5c2132406088413e818b1a15295e8f78a9114ad2aa6110917717c22fa2550d34f1df22ee254ac22116b209bc5af4a9195220884550826f15512a4654a826f152147be8f793d9150a088c53b53d984de08945504a7b820e2ce253cca7914f54f5e87f8594a2f7157c87f81ce84eb45ec9eb8bd304ea344a9ebc27b04de2f428bdcc7d22f62eb210ccce104322d429e9cd4b044a2d425efc00d17bd2a1e0478e8294f32a1c96e827314f14f465968c89042a31e29e3c6df1ba14f1609b93bd805e040a549c223152549d696e9274a3fb080410991fc97fb088c64e4a6584fa09fc5d68a651602374410a8baa97b70a045e98213178d2c3e13d8bdb043e08841098b0f17fa39f45e6531da63a4ee69dc93bb84fa09fc5dc53b997de0a0465053a791aa236c46b80fb20314e8e29d8772a7431514859539da276082273bce77040d44ce8bc8cf50426085c10a8ca11afa43e45b24cf184ce099428d9132896b12a425a86e88317062c678827b04de44dc40789d6a3fb336413d8bc304362f6266cd1fd19b14cf663e8a75175a29dc8bd927581ea131289bcbcb178608845d545f9a67a242a179c18105e50be61388d7085e7213417f88e505fa) (ReplayFast.packedGroup 6 0x6437586570566100421b843d0856036c1f38b271aae19042b1845b096e1b2437784c709e21f9c3f485730fe612f43528b530b6a15541a8851712891556489920d12ad145e5a980651296483448844bd924a248c0328926896f1bac2a2851d0af243ac0d4445b8a3619a4875910485670414322864920621d5c07191ed0565113e07a834c87cf23ac66088ec87932b8415642ef820a0bf468540f585e60bf4082915105de396407a86450c8210dc8f68cf901bd0bbe0828c7700320bf46788a7b0dc60f2417182c905be24b4468858905dd0f2608282f305fa31dc00c8cf114f61b8c15b84370792309c1f38c9d17d2087c7888b5e87cf041417982fd18ee006467883c9044230221e4c8e90592338a177c64107ce07ea15bc6452062347407242b3964e2392158cd570c81094608282088217133c5ba410580320bfc1a6817b068e178c37583331dea041411485450216083c7a48011001a3ea480286092536204c0d586530c7607f2085c2ff0bc61bac2a28605227619143208fa9033210f47ee410585fe178c8858d3301b6181432240a59ce616cc3774097992e33bc1098d1e811b19142a886488103036c79985510c89006600c808105e6023447285e3221608ec05680db0c361912046c01901020bcc108808d164e29bc9c1408d81020414052810705e6084404b80190b7217847398c73013e033406d808d0d8e19943768f8d150212b41fe891307922452046c5e1042239cc6398a7f02f602342e885db05663ef42ba8c670d62117436d86e12589029683d920d014a3ef2082c097020a0202046c211096212f425b84c314023744639808d136a055204bc081012e10ac00c82f302161914303903282170204179809704a2041c158842b0032061c7bc85e30bc2176c73988e518e60acc06b80cd0a32110c36382b700160bbc31b83fd095a1bb4332810a85df07fc0e081cd13650ade2f185e118e610ac27380b7002a36f491e83ff0dc22c845408f8d191a07fc4dd856b143d094600c808105e6437483d82510bc62394159c5e10ba239cc63980cd1baa3a7428e42b1810205ec0c38986821725a448b885b1cba254a04bc08102f6061c7bc80970bc2075a04bc081030e3de40bd82f303ae3b6c21b90870d9246843224019810205ec0c382f31ef2006486e907b012e094408582b1210e075a158c08105e6006486e907b012e0944085817b030e3de41588645086e075a158c08105e6006486e907b012e0944085817b030e3de48fb8edb03ad094621586490c8a1544303851c8217020400c8097241a0416179834706163de4128409781020bcc00c8347061641ec86e817b030e3de42f185e10ba2147405280970cae0a34082810b03ae094648384c908b6242a0ebc88912ba230c4b6814d20a21b0c3a089530243137c22741058d32158c8f6863d0af2155c8f882bf01c6043405c88ad020a25a426484f30fca383c0ae88c6820b04144b684c909e61f943f48e0f0fe60574350886905d625f2082c67f0d3e1de440d4097803241ec04082f321ba17440c383470a3a029434c85e3020a025c8e885550936075a082c6990e260a6c0cf81bb020a048415f409781020bcc00c90dd20f6178c2f0818702f60d1c2e8851d014a1a64830830b1ef20abc04b86470ab6075c24d8d4513d60e7a04bc0dd03fa025a0ebc2b114261bb425484ab0565025e0d4803103b6025a085c42b1c910296336810a804734dc5b6821519f9006604082f3056e178c375854500323ccc05680b1035616242a281ab03e644ec6d08e091cd20afa00cc081056e178c40982f30dd6061c11f80231c7a49bc927900b0016003400780190ca6035421e8e17014a186c32040a585420bcc2f1823f04220cd430f863b041e145c91381c10d36029412882ef0f1222040428abf03ae2cba440cb8503ae2b1a3c4cb8b010a2d12177c2ef0f1202145ae47899592074c5c342ef83d2074455e8085158909464d7888104a61dbc388878904a24e9c1774251800a094404281b1166109465648b8725ee2e3a052c0a511260944129876f0eda1c443fa8a7315822a5a449c25111262b340e98bba912707a40e88aca84a3224c5e940a594d6029444088f6814b23dc54582510eda1c940528b5c951709c40f48aee94d726bc44082531c7229aa440c8811a3d29ae129876d0e4a2a2c0508a969027037458c864880470a8404082f3056e178c11f809b1b96071c37582111ef20cd430f865301aa10f42158e2d102619040f98589020e44ec6d0820f010629ac129876f0eda1c4439287f515162a5c560802301412b065608bbf177a4b5c5e04ac1a40206c40228ace952f041c54b8afd1606469c5864a9791ee09c45aa4a8b94e602945988b61236e2b02539cb7f1776469c5f540a5804635a40524a6b9a3e224e08388f711032f541388d14902716c431d8e7b0c39194e071919f0c890ade040817b05e63de47fe8653221e342c40990f924a20034007803102aa0adc0718bf111ca0bcc68588130bb64944449803124da43e42f0834711021b8492a8a5b912a2b946778bc9279a33f244ac21516dd224e25f91291f8122066858ffd0dda3854435c86b110208545ae8b5516122da4561889316cd22065728cef179233940968271110121ae4358b4516862d2c55f8b071692224e138812d06f2224a435cd1f15d2))) (q (q (ReplayFast.packedGroup 6 0x13400c81811e7a1b3c0a0818b02762c5c5438ae0834b069415b822117cd0696137827322e5062e00c8181028202dc17f8f3d27461dcc5948dbb0c921904288842b02c721cc30e413b866a187c09a81c700f207fc2c18f2f027632bc65a8c890a56094c3b687f51b9e171c63c859b041104ee09d82530ede1d3c3fb8af9185e367a09dcd4b15da14b46178a070eaa353438a8d571b9e338209ac181135a078c0388067026a04ec9998163031634ac54f82b322f632040e1418b82c6078c0ee81c903c22aac6658d7b22f632048ef416383c6328464481eb03a232c465f8c6a8283174417f8e79003201340c08f3d016e49b42ed834b1916050463b80c51e0649ac66c82af0a32165434e40c5818a356464a827d1acd050600c81811e7a02dc17f926d0ba22f7c1058e83144502de17f801903023cf49db81630bc2174473c86e70dbe459c05b8c7d023a420c9bb814108be13e40d28a6518ed02de0b185e1009a174417f8e7900324edc0c08f3d22ce0ac410680b7042626b40c58b390559084e17f93b703023cf48b38c7707924edc8b3818104c612dc1098bd10502346a25bd167180d0ac60b185d10bc20bfc73c8019276e060479e916718ee0ac459c43c9a6e62e5c13b8ba685630ac40b182ff00324edc0c08f3d22ce33c451142b182c60bfc00c93b703023cf48b385d10bc239e402689ad03164c74156c2ff0bc24a8c4e989d119163cec4ea416380324edc17f81811e7a0ab432082b102c6347462a91db07910ade5918c7b044632420b1c2b1055a19040b1801905fe060479e93b703022ca409e91db01b2086c34e42b1855a058c00c93b705fe060479e8c7d16520d2c09e80d90436239c34e82af15410ab60b18019276e0bfc0c08f3d1e3e0ab463e811d1dd204f47a880d9197e086c15f88e7263a14dc86342ad8032058c31d8181069604f47a88f53096d062e0c08f3d05fe4edc78f808e82c700649db82ff009a0604324808d056e062c04085950a2a14dc79e82ff1e3e04f47a88cbf02c6047415f826b136e086c0d2d31d11cd058e17f8f1f011e099c0b1418b9e7a0bfc78f8ee926a6023c0b1d3d918ed023e0eb89ac810313642ca935f0a6e4502026c019030244d402680b51e7a10f42ee90b3089e17846b690870b16062c58b82ac809b00640c08deb1aa9006602682ff011e440c2f1823f01621bac00c816302f6036c040864527220694927929b0c0a0cca0d2c04d05fe023c88185e3047e058c37580cd1e66084400c83350c3e071c0cc81f3265a041c15888f7187235720b1d205009b013447240c5996e328413b8d80812332cc0b189d6809b024463b804d05fa023c00c80c50dc64cb44eb81a5165609c44bd40c581220bf408380c487cf1e0c1f393208937475c8e380de818b024463b804d05fa023c00c80c5167202de05b8266818b086c37380c487cf09bc1398a8484c731bc6758281178902de13286c7002a003c7bd80b6834b024417e810682c709cc595404d81220bf40478ffd04c6013478f81a522ce27cc843803107cd013604882fd1ffa443c131801905e63d5c047834b009a002c0068031007603a496980df08560f9c2e8863d1cf207f4358849b21ea03240e2816314e2157a1f3c2f30a2e2ea462e8b1d15aa310462883c3025a21ea026c09105fa3ff4887826300320bcc04781ad24a214ec320864907ce013406982f30c3e12f428b84f118b1145e17993ce89e32e0c6bc8c12897b0bcc61843e781be397c97f426381220bf400c80371c9642cc87c853b0c82192484380d9016e004480292fe81230064048908707ce098c01b84f121ba06a41a680db01ae12f2278d251220a1baa25ec0370c8e02dc0fe80112009116e72a839e8537002c00880b681eb4cc4695409184c60d340bd90cb00320d1c07a8091215e0a2c37587130af23ef43a38332812303d41a38263069a05ec865808f00320f9c8f880370af23f0476d80b70122116c375829b0c6e3ef432884b79f520cca22dd29b0ba2304419943e791ca023c0d3c2ef1a7103d607a826311ca47b4865808f0032069c0d690b31ffa162c007803b011617841f38a5b1a710f9e0b4886a85df225467f42b199ea34ac5c88ccb04a61d443b541d78562075c8ef82b31a56072466542b383964a52158cca1191207a40e88add23be31aa131c08f020a2392128c9ad03c7075c6508c8903d22b720ebc1d715ea077457641d783c642920c5c55723be4b8c073410599fe4a1c69c40f581ea036c1a640f58c7a062c047c3e7020a0ac408280f511ca0f9c17986eb0cae061c047844f0032158c1598b2703ae47b477a865304a225a421e842b04c60b5c49442b387ce03d408280db0eae19120ebc0f505e6041447283e702f6061c047844f164e47b4329842b03ad098e45288ab00ca228a128cd1f16ba088c6b540f59eae04140478019069a0bf463b885b19e2279412b8c16811f03d4082844f10ae09442e885b1011e190421e842b0ac6215442c82630dd6195c032426381ea09442e8808f0b621904082844f10ae132c00c8851020a31dc12b82fd19e2113c42b842b10b20ea421e885506c2158c20085391fa201941a8828105de323a047c105089e191481882b301ca039c047826285670bcc159444f886e178470d86450eae372a07ac0f507cf04142e8820881eb113c07a8487020a) (ReplayFast.packedGroup 6 0xe8a44bc2dd257522561f58c74912702e4403488181e63a1a0acc30f02b106e636191011f61049e09381b9057d1d163a2907e90f73bd46424875886e3f8a439c10f05b63c7218ac3151aed21c67c9837081030ed404044599da20cec22c84511f0121be172928490d73b7480948698d7a327a40dc07920b9204e9aa80808b0f179421b8a2b2016190c2c38e2a902301e47e948038b6208f21cdcebd07351cbe08c84eb093205d490e872f02a243da3c4c68f27291dee2af82be8ef302d46ef407380e6435208dc11b00ce05123bbc0df1bce01cc8a4901726a919ee18091748837106c33d455f88ee157c9b14747a48e2862397c11909321a3c9d58ee9219e42ac22280f11ab51c4e8fa8a188dcf1acc73186b68dc31cbc05d444da1e21132364c58b25591a9e8308d868bd717ac8d146a58a22160c91c46a18d9e198c9224469857a11a40ff436b82ce03a2091c12306d51a7e30d919f1df11a760098117213915fe5cc8aff102e2e822bac6b10aea15fc7528f13206919c676392b68cdf14642ed46698d16126435b921f03063e1c97584af1d520acc7f583288c17154432b866b103e0acc848428384ae2044141877708a611443bd4607896205aa2efc49120e917768be81f88bb7146c30b45d18bda3dda2ddc0c7212516d60638f18819349f406445a782421d022cac66d220d160690f85a68ad7030c02b455589be15943534539905a28ca28bc17d07250e761d985b680f7125c03d839c8a1f16240cc923889fb18646d844f982360512278c1770bf104060809376897b060490944b78bbe160432444a7a7320bec92144718d1640242d3446984ba4522227c2fb11c910be19083468703452c1c0441d8b6641ba1ffc11d09323fac3478ee915321acc4078cc6871701ec95e436f8d2e13a436292f11ff20e2c1b743c9829a3bf21c9d05709863a1a1b3c5e5023210dc80580b502ea0d9a1b7c26318850d9e7ac836f06cd0e2e38285e5086e02d480583e30656192425c83b121a60e2c6fc436f81d20394829919f0c850d9e715823c865710dc2f2900b20a61922159c07b242d0ac67d685890932319c64c42ad89b20bfc2f6924a84c7203418092f10cd219c436284e90bc2136436083811de611a47a48dd9075e4c2496584c484a303cc837423b86461264337937882e7324c0b1ce7d02090506217928a827f02bc7cf4103859e0c54243833b02063b3a09ac31d029a16ea081c49d1ebd03062878a32816f0c7470e4097894e20d47b240818856031c09a8081016e04fc04b810302c605048a480c10c6e07fa060c0c70856038c060841d07fa0ffc25684bf076602c498a851d0bee1bb4327934a828310ac063813f012e05040b1d0f92292038a0a0c0c70282025c09f81350856452494180e3016239f408289c68283025c06380c1027e05048a481ff0c6e200c1b781c4828345240fc4097818e04fc05b817b010204d42158097020605cc31b91db04c605040b188ce82e705ec0b941639502058c0b48d5082e710ac06383fd097e453c7d1832a8207040c9e2803501c50506156925e812f04fc06380c1012e050431b88cf04c607048e4800b24be078a0a0c125018e030421584eb07fa0e4c401864709721184238836f0a6a4f5c15886b28183182c74e4097826a020405b817b027e094406381250856025c4018f270c6e13040b981410476308c32680c084771ac411d414183820abc005810324be4d2a04bc135010202dc09f825108560dbc0928471002e0d9c230817b0562070435982bf01c209ac28a851b0b2a083c156809715021a749e28140855b459c018814084a302dc09f817b018e10ac27582511396177c156914f07fa0e4c401864702ca12e425f846108e20dbc1b693d71f461acc15880c70656453a158ce1724310ab64e585df0c1618dc46982630382472400581ab03c5098e0e781db0062497a128c135027e10ac1089167229a041211dc0e11add04fe05b8135027e08ec2158645055a031c21580e30562181c895826304a10ac601b9336855b035c9e28b19164e09044e3934b1c2e2a0211dd149018e10ac071813f0b0608ec0f98141216508ee063842b01c604d411d826384224e0c70d875707f908ee063842b01c604d4472823b0162186c1ff421385b60b64424418b81f6214a09fc42b0c9102de06380b681c3062c0284081818e10ac0ba811902d61304793808100e203848b2813e826b031c09a80b7885602da106d14901cd058e0b182db058a21ba0b1c9bf059221c20a0c0c701c602c46a49153250104ee0eb81ce826b04d4063842b06060c142f1813b22aa453c058861b01c600c411e413b826a0c0c18285e302ea04ec063842b02ca05040b182331026038a0c5c2b505b60b6443a41638656186c18183050bc608f406b80b11a92040c941836f00ae0abc55081e3119d05062f1842b0c8904ee27e8304826b031c215817b016f039c072802d0103031c00b9153232244f2028c2b5112e26f450d404d936e459200cc019183200640c08f3d05fe02dc09d84d9086e421c2f08645011a4e8c1a5804d026a01e499a92bf0b06039c05980af1ac63f0472f805106423ed47b480c8809b0bfc09d844f016e421c9d185e10032060479e821b1522275c63b8437011a191426c804d165609cc659803d07ba1d6c1d78a1502c6020209dc0b705fe)) (q (ReplayFast.packedGroup 6 0x22b2567c54d0ade1f8c9b24603a5ee4ad43014acd9b12111c565c1ef14b52b2631091a8958f093c3b7876b0ffe010410185070a1615ba002c01b0e520012562c01b1cca43a40f740058e3e0284002805e95872dbc6c48aaf0422069c8f68c571b16191c5359031010a2e4a557c3bf004e2abc05585070a4a1c8c6c5804126d62b067918cfe957f143455ec7530e5239945154aaf804e0efc85680aa8aef07b43ff871d2356017c0f78d8f008a2e4c78a8ccc869f0dcc4738d8d0a82009c1a78d89073e0efc05587270e461e9402083550a0e14bc6c88f2319fe16ac62b822b0bee15dc2c5929b15b5239e01382230786239c71180aa8ebb2dbc69c80271952324c0ef87f723d21d4c00291be808f021470380470eb92a2e0138a5115161c9c39187a500822abc6c5852506ee0d52557c63726d6363c54fccff010e46b20eecca90fee07746b74a97810e009c5458a6b0e46362c0208a7f235a363a545ca5101552a1e06e8c46950307c48da4a7f8aa207dc7ea4a7b96de006c69c8ca91926077c2999115015529ce6c4801b030a13b4111852b078602ac39387230e561e943968715182a4b3c6c58d8f0c7611041f483f31726010c04280bc86fb07b48c78cff0b560df429291ab0ffa20043a6871f0a1a4ca46548b93045639ba535c37714d529c60558e2526cd29ae1df8525232d299629f904e888f0dfc1bc8d8b088e361a52dcb93019a311a528c3c1077e36348508d86949b035c6234a4b87d6257a524c0db188d0d7e1af8d86945f0f0447f4a2b81a62e4a511ce2d1b0d286e5c9875119991eae23e87aa93cb0fcc6fb49d19af233320c2c185120605f4623483b907625024ddd22512820c6c49049ab859e35ba4a9c8fb061a23e22d4c8fb0a7b0c4448543f1a3b2242a161c119137506160c282c3116a240c29e927707e216a421f9021095e3c3c94786090c0a23ec42691991d2e0b948838efb119d0fc61f885a88a7324f44298f6f12810fc693b83f9087e362447d833112ae217c4b091991d2e100c48d82e51296351446f4331a4f22132161d30b120506160c283f10a720b0c26b935d06622b7c6c385a90ddf22fc1a888bc8ac3211c46588c710fe0c4436182e927250cc619884d726ba1b1477f86ef12a63aac74f907101ba036c2d28adf1a722bdc5b78ea11d5215746c58ccd269207b42b0495389ae056c6c5887f12a6217493c896e92a7254c93c890692a730ec42f487f918a231c2b288bc8663135c9ae8853117621fc4a083311ede24f488b895290ff135c43f859512a7243c083818b17e521fe499893b10fe24f2198c32d066236120acc14d02b114e60c2890309ae4ed429c83f1116a2134485810f1fee241a410c95b06a2253a3c7d00d125914e61f8818512061e3c7bc8d6f120e213416b88f887e314e41f888b50b530cbc6c28405861e23ea1f8c539030a1b14481849309ae27dc3778aad0a7a4a3c202855b07e114f682a89d08a7306144338902830b14f429c8185120514f645a85391206124c29e818301fe448c2d4895512de25241a8868b0d5e361a2d4c183224603fc29e85a912b226ac4ba45a99f0e131c6f98183224603fc29e85a9135619a64b0814d1aa516a60c180ff0cd2255a1f8c5a507e1160620389608a7b27944a945398b52208429c88c3118a22fc46488470b7a36342f78581118e14f4854915d117116a641085a90a7126ae34584910b021abc6c68d870b7a4b422d4c9031212241447f85bd1b1a16045568aaf223a20b4707905b120e286c25784c30b5214f629e89aa9437496c47c42bb8cba0aea410c8b5188e23ec29c818911fe213450d897124f23c044b787411042441a50dc90913e744748688f008b031a2c2c04953917624d449f893b13e62502449c4d314652086762865725391f5633e88928a73254c3ea882112aa23144b8853912e5208647f8909109a22d4485905121a244723eac7d510ba2554462897112e6134c806920b1042279c4168a2f12dd1f563ea8908934f269c47889550b8625c24d3c9a711ca17044ac49a78b7e429a4a9ca1b0b72269c4b58953118627cc4b649a7949a29244d38a4b0a73134c9058538943736344b592a512a5048671791ac816f1b0c090883d016d27ce4f9911c942b35bc1378d5c942703ac62248af843e2ff2454c21118ee0c22453c8a9115e170c45348a98b7e17044544a079fae428a500c26f168527ce905882c93d702d47e14825864205ec60f40738016066c03943ed8cfe13842b283ed06c220924edc6630cc229420c2c185188d1a6634c89da8d4b067435249e5865e0c3c6c249d980f207fa33dc4631d290a9e362928f0c0a182483d929b1de63ef41534549a0c64a82153c1a10b0615220d7c67b03f609540d782a693af05d462049d5886e4c324e9c0b525a511a671b812508d207fc7ff8ee690ff056c43f43f187e2185a4e8c3291b09272e3f983ec938f091c6a349bfa5363ef437449bd88fe197422649bb8c0e3e0a04bc6bf012d26d61878b129367088c4ec46038a9e180a40dc1751035038619a80e0935f14848ea49ad816a4cea4c5c223163d25f61438f0292f70c8c749495d845a2a1a473c3c325bd19ce34492b2851b0a3433948ad8042376a286c527194900e601c850c91570b746e0464b8112192a22ac31d08a9229607d8f6c91474f044c543a39cce) (ReplayFast.packedGroup 6 0x1c02e8d8b0a4207b48d7405d96de088c00d8005077602ac39587150e461c9c388871d0e521dc402089cf19fe04146c4862f23020184666804503a606dc4d989ab00b901862d8855103e64c9c10740079b12363469c8d8f0c8a4d9c97b89af0a1214a46668d8b1b22155c0f9926f249e4c042c98d6f17e609b46ae837303d2001c03041058776088c0828d8f0176362c31681ed049d02ee396801b0c7615444f28b93008602140b18ccd03a606c4386805d049602ec0888149059e0c4c78e41638aa214ec7f681f31bc6164a082d369135e14ac2948d8b1b0e364401f838f0b3100ae6c6801f1a7200ac108903b0eae2bdc0b18d890c5e00141dd8d8f0b3a041470f81c7032a362c290837f159220043e28417030906560f98ccd0c060fac0c2d1511725058e00283d30be604166c3852b15ee00141dd81051b1607b49a48c151f162b22082c59d0c4a00842958005077614ec8f890b303e635bc1368ccd25ee153c3ac875f0ff21fd439887a30f2617141aa86010d9e196c1bd84d11b2211344f1812d01fa3572015c16311c9007e57b8d39000a0eec654801f03be06140158b6f192629ec6c380ab07a214fc39387230e5236243a7871100821dc4286919314fa362c28285070a6236440828f4d1b1e17c45608aad2062328c5c98e11199904161e88d891a7200ac6498ca903be3d346c785510bd6193c50a402b9a7232a40ef801f07760f5c1ec8d891b0e14cc1bc802b06aa084408287a90e4207bc56e418595ee34e465481df003e00141dd8d8d04422b9c3a98729030a02ac5b741859a723634654822115ee007c0ef8ae70e9a1db40c28d890c5e093a0c2c005077634e46c68ca90a5a088457b801f03be2b9c3aa871526d2363c3a5804102c6033c5c98cbb0eae33fa0b1c0b5000b001445681850a8200c41af816300fa06a20b1c185032a0d3c456835f06e62dbc69c81631b1636243188211045633fc0438ad5158d0d7e0ca8b6f069e36240b18d8b030a00147168a511b0e0ddc4a1434f950e00120b1c185000a22b49b591ed06b633fc10882371b0e2dbc0b18d8915860dcc5458a9682c722b40c2800523da08dc5b7835b1b0e009c1cc8162830b34e400288ad030a36240ca8b6f19260d7c6548025077e02ac0eec7270e9e07720caca4d000906166548d39000a03645b78c93004a06141cc8abf1b1506166548005115a03645b78025192634e48508d87157a077201cc0d1188d001657b800500722dbc0c28d89032a0d3c830839e869f00e40c288ad1a72038c1be834f261e0bba1a7c1851b1234e4456837d1cfe363c3148af7000a00e45b78195069e23c47a18d8686fb2bdc002803916de06146c481951a7208441a786a6832b38b46c383bf06f2250a0c2caf71a7200e45b7801b000a22b40c28373032a362c0f6843d18ae069c53942319ce60bba0cacb6f115a18f462b8cff034e021c050872300823c8c8d6859b1b1e15449b8418595ee34e401c8b6f003622b400285411c5a361c0b18d8b269214942bb8727030a2b846c7818f8c4e0df20c2c211045602840438cfe82c72dbc456818509da18f462b844119fe069c04380a10e4601048d68d8f1be20fcc0e381f3143500e60028d3915ee22b467c8237006e29b467f9027172600e45248d8908b639fc0f98d8f199a18a42d183eb0c0500e657b8a49088e3622002cd3915ee32a40ef803906e6058c5b78c930eba00146c38753231a08c453e416395ee00e469c88ad02c60dcc65481df003e2b7c6c381952326063c118c5311b221ae411841958ea61c7c565403995ee34e465481df007236242938b6f1926038c0ca8d8b06fe14340028752832b324c5b78d391952077c0c28195128600142098771049d0656456853503be007c0c2840f081210541bc88d7015623b44a889551b0e1c9c39485d50bc6031c2bc85891e5e1d3c3b890b712b222fc4ab8bf3032a094c4ad84cd1d6d149e01c8d8915ee111e22388fc80732bdc69c8ca9003e22b40c284ed00722dbc64985271b162ba42864527830a13b4456803919262dbc57b8d391952077c00f853515d21fdc0c78d871e5e08c65f9827b1add00e657b8d391952077c53280cf1b0e2e4c02180391b164d24293821123d100e60218a651b0e34e465481df0c7a00e4220821104620fa43fb8cff0e9602248f348ad915a2dbc6c688e7145e3622473c8e7150e2bda511c63b14fd239e20088ad16de363469c822315da288c1b988e71b0e0e3c6c581ed14e703545628b92944722b45b78d8d14e6288a576cb6f0036363469c82231952077c7b88ae98ea61ca4566ce651726035606a8c4694b70ef44a148ad949a34e46c68af7159a33e467f8a491b1218bc4568d8b03da38cc52d48ad9a722bdc45681e91add22b66c68d3915ee2b3467c8cff207629246c4862f1c662e4c57492b1199a0114456824f06e61dbc3b5871d0082017c00191dc95d3363469c8d890c5e19144824acd95ee34e46c68ca9003e077c1108c2f0ea61c7c5248acd06e62b2a3b1d0fb0e9601043b18ae581962e4a570c63920b12b7e0ef91e90086296a293cca90a4e2bdc0218d3903be007c6c3934903de47a439081050fc646ac2f9c7571b1d00e66548d390a6a18f401c85f320b2361c2d58d8f0a6633fc08291e123292b769878b9295ab07ac6b748ad9c5a111c6c3802122fe))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c00283bb008e2dbc0318cff010e029c394877115aa093a031c541006208ac81881a9172607c44e840479a7218c41dd83d914da361c0e381f10a4a0ddc666854d008b15bc3fd87fd1c7e1e8c0da800106a90096010801b0072362400f800723da07dc10882371be22dbc1b98397155e361a010c01f02e632a469c80251b16078401c8d89003e00141dd8020804b32a400f81731a720014003801f0036011466681c90776011c67f806316de009405587270e461d3c02081930a0e486a031cd39008a33340e483d91b0e1fdc3a5875115c9011e00d801f000e34e400283bb1cfa2dbc01280ab0e4e1d3c388919f1726011466681c9255501162a88c52803700e46c4801f000e34e46c78629003608440b980310a8206a40e381f1199a011467f81a70b460412022c541006206a40f88ccd23da362c73e8b6f261e2e4c1f58046803700e46c48d391b1e18a400f8007000a0eec00d80631b16020c67f85a3008a0f645368d87038e07c41bb8525159e3332041c0391b1e006c0318647003e362469c8629045623c2031c01f000e00141dd936b23da33fc11b80458b462dbc015cf23010e01143b3401b8072362400f8d39000a0eec654801b1b160784010c02b16de0f6458a8d86803732a401c8d891a72363c31480211726006c9b68ccc804300e46c48d391b1e18a400f8007000a0eec0108ccd0392018c5b783d91cfa361c3b18cfe80c7009472280aa804300840034039803e001c69c800507760f441eb8d8716de009c01c80310a82018c10882ef23da06a46c581f1199a028c6c79031172602140418e068147001c01c801f0a8200c40318211035207c466681c7000a0f5c5b783d11b0e009c1dd80d5172602148d38083a52e028a031c01f0072001c00283d716de0f446c380271a720eec0418d8f00c6362c05d8cff010e02a43938711150233347038a2a8177001c01c80831b1e018c6c5801f0a8200c400283d716de0f446c380271a7208ac06981a9172607c473292531999020e00f80390a82001c018800507ae2dbc1e88d87004e34e41dd806119fe16ac9b5822b1b1606a431381c70416020c8c34061810e04840544039803e00141eb83d11b0e34e464981dd003e00141eb8c9316de0f446c38027159900860fa937c803f001c69c80050776363400f80611b1618b405e8d8900422dbc11180bb1b1e2a046668d7900722e4a05dc521135e29c44058003008b1ca40534021817a36246c680611b16148469c862d003e001c00283bb00422a0466681d50a9a02ec022805f172633fc1149030820b225457240219b1a02f403086491a72362c31680070196008205ecd8d00c2362c69c862d003e001c06c8b6f044602f46c78a81199a034c6bc8b92817b3634002800700c203645b78d390446362c1dd89af10161ca400283bb01a62e4c04280a6817708443ab903a80c3001c00f81f71a7247146668061000e007c0fb88cc80c70e64511406183a235ba015c0251d16143200fcd390056007c3248d8d1b1218bc482405f8b42017686d93648057363469c801f1b1218bc0028ca9044214b41dd801b199a07240158d8f008a2e4c8cf8cff0b421724402880900821d3c8ee800315cd01163178b57049e390c8c0402b839208842969367100a202471f874f234a000457340219b1e36240028b932116292a00fcd8d1a7232a41108005077629245b78241004a007c666801b1b1618b40f0850d230a1d4c2ce85a10e52363c67f80a90106384a00fc0251a72088400381c9157a2b9a00dccbf000f34e400283bb15ee007c003802b0422018c6c4802116de0bbc2d580451b1607b41bf801b1cde2e4a00dc01b010a4ca487480a2808b2bdc0028d39003e001c015821100c6362401082ef00ba333402280bb1b1d0116002802116de006c1dd806080430eec1ec8a6d1b0e071c1bc80211b1618c460a8af30f4e20042b88d6f1fb204b48578bf2804300840e381f31ade3334022805f0e321c6c71f87a306aa141429781b71b220a841528e351ab9018e108800507760f441eb8d8716de0bbc01085ab00c6363c31c90311726010c04280a30e4e1c8c3d2872d182a362c2a880bd07d2185a031c00507ae2dbc1e88d8700420eec0c78d8b00ba3334030d2f70eb21c9405180831c6101762ab81f3264e38c2015c007003e2bdc69c8005077600ac6c4805d16de006c05587270e521ffc38e877100c2362c0f6837f0c6215c4129909700c50186002801f000e34e457b802b00ba2dbc00d83bb01561c9c3888723008201840828cff1e46142c0b18ccd008a074c0da41638c6e15442d292b103e637c46f18616820b001c002801f1a722bdc015805d16de006c1dd80ab0e460104030822b017740c4071406196de363c54f822b261e038a02ecaf70056362400283bb07b208dc5368d8706f201741cf88ea80bb00840e381f3199a011402f87190e3638fc3d183550a0a06d2015c00507760f441eb8d8716de008405587270e461ca438887a50e3a01043b88c151b1600ac666804503a64bdc6c780bb19fe3c8c28581b4805718f41eb8b6f07a2361c1dd855703e6366c740837306aa141c2978f231b2233fc2d58efb15b5001e00f8af71a7200141dd8d8d00562dbc00d822301561c9c391872b0e521dd43ff87110e3a010438a8771139e33fc0828d8907c218bc2a3803f2302) (ReplayFast.packedGroup 6 0x77e0ef912301fe07ba0efc18303c2104a0bcc8a302f1077605e8021060a4d847c28fbf03ba27fc48f894f185225ca0eecfa703ba128c49a41dd8cfe055c11b8259054a43cc48c40bd817a241a095d2771be616044b740bd804204ac05e82fd05f607748b1822b12b623d40ef894e8457197423f84d11d1e20d43e787c108910776464897922c6061c7b78861092649dc3118df307b225c205ec0bd025600840ee862324ee4f0421d83eb1189077605e812b083623ea05ec12b017a3f1445140bd825605e418088e5017a14e445d40bd817a218c93c88ca817b135c9ae80bd1eae4c6c2b040bd84563e6c2318465270202f20cac6f3117d05e60ee893e825708c4268824f02f200848b18fa70cba04ac0ca894f1dee3f5c51241958cba1af4747882d1dba40b41858c1a8257197423f895b10ae250c4a884e10cfe26f40ca812b1d1d093e0bc82310d9e00841279361036e417c210894e849f101449a423182f210cc11841798f0a006c06981788463128421e830111ca135c010936102fa3e9c7df847f0a0210041188973129e259426788210b824b92118d3611f4e128c118824e894724cc49b859f127508c61748231120910f621e893e894300844ff84a109ae0c0449a885711da0ba41188f3712a912860108958892b2ea49ea8c6089130bf44ba445b820e218c9798c00889b24748798860886b3b7492041ef917a22dc24481ee885b2534614891c880b25644ab88571f96256a010c4d51f0e00821d3c11d057d0dbe27181150d02382c82d40218042213205ec853108e0c3c0a688630e0e444412a91b910a100860108f4b0922241a010c405074e3d2c248846508c6447c0be8187086a0c0c2f680b507c202f41f185d1075e150c33b851906de00849c0842c86df1ccc7d4836f0c2d10b64659199123d10161d3911f030e0c04472844d11f5008688f817d030e22ec08784e3085a24cc7a58479080a250485c867f0d861d0c3a487d7108a0d8437f8021126d1136174927908990dbe1b78e94889b3d2c2488463223e05f426a842d1eba232c36088c510fe056c4e341e189a219740f0810f13fa247c7e5890e83c322ec0f088ca874f3d2c24883a7120d00862fd8020874f113488f8187060e02d421a8f4b08f213541d3911f08b305f445a441b8836242a226cf4b092225d488f818702fa232493c893e889724ec4b9938913cd111e1f88d4c8453120449d895f129225cc11489e6882f0b8c2ff8416888320ec49d41b7836e24f221ec97512f24e04430412b86c204ac8474421940e4b2217bc6c305ed106e35e81e1062e4e1442641dd83ba218220bc48d0cfe229433086a28827213c16e819487e73d3c49841b792821af40db882d1dba16a480a42bb8d7e207415d86810aca248a0e4d13f03910fb64f988fe87d722f496a88be87d3086c47243d988020f6205bc14d016d0f664ba8979129a0fb44b143d789a6112c3db87cb094220cc36a43a78d7e13440db83d70b720e9c41643d78d7e134432e81b7213242fc41a43d389c23ad21ccc39912e90f4609f83e0877f224444d439f916e0b2c45c43999236217c4348976872f25dc18e88c685770aec0db43658d860d921afc35f23c628a21bfc31d13090d7e8e9835e86fb246c4ba885f01f61a821bdc82712550de626f92a686bf0c6c4c94355848e2392198c33506624f0445a4331866222d215ec28705790d4e428900d108d0d3e2ff892686732414161890b11fe04c44168edd1db20bbc47c8491109a060c84642ef93e622d2161c90b120a072647f81599f4e101c4804147862e134c35e84e10d9e0cd41838211039211540a68e970f1a051c17b82e523160eac3ec414b9d8a11520a4c7b51d8a4aba098c5bd112502e6087919902b2246c123830111e5002618b810f245e3c7419d84510d061a1424f84a3094a05240a587950f2e1e6422c8e0f24121bf43da87391132258c2fd85fd026202e4021801d08424e1c004894d06a62562152c2e9091a0c44361879b11f9096617482539eba27fa127c86310c2217418887dd108a1e7c9778dc910960c04427423186220ce2115c17d04560ba49c08230846f2174431884f108e215433f82dd1f4e1aa44e5885884633a5c465422b90ba218c12382588393043c0ac417982f20722114c36109c21a1c81e8ed881830304747420b862e0b6c07d8873094a11620f7c6bd0cfe3d8c79f41e19f96211a0efca070f41077617489791192043c94941d191423d3c44f41c9892641720dbc4d10da506d651c8a35146e0656268865d08fe20ba0b1c4e90e02058a0c9cea11635063e08f935480a7014c5474055987a4222029c5572386015402941858422082a0b9c5cb0a0e173a0b1c4c50132186a096c6c522610486018924e820b12c47c740d5892a38aa05ec4af1ca502ee257904280a7014c73a40ab8a76393a054c2b501c20b7c44e40a78b661c0a051c54d0ad902162d88df7247a083a041c933127a24d4213893680c7033c32440478aa2156435b40458422082201cc53b1c99009660186b08043106c23088828007029c00180aa803f085c6c1401b82f20b0a003c5a1043a396a002c005077634e4003801f0072362401080310a8200946c5801b042206a40e381f1199a01146c383d9046101162a686310a4a0ddc022401b9a7200e46c480251b1618c4010801b003e)) (q (ReplayFast.packedGroup 6 0xcc4114c96f13e6217a0cbc975127e49e443040fd85723d9a014cbff1aca32d46cf802901fa14cc0cb420b8012061c0c181ef0922199a0f7c1ef02fe10fc00483f902f2242447d890725da08a42fd86470c8a158c2dc820b09a64a3c35d8a070da908a693c81c88417138c105893310a624841ba873a841710847a3892283df23ec004817f02ae0c1c21f84b7121207bc194838083df4d7426384af0956123c004817f0042139434b8d45252240d412f86570ef6043476181dda5ce1d020bfc00908b205fc26b8501087e10a418087bf11ca05e40108dc724ce241200dc01b0dd105fe22c8179001205fc3458de10bbe409425787030bf618ec891842903ba232446288bd13d223020eed0250852448c01084910012177c3458de1095e1c0c31d84711d5212ac9758f1707260c1c6318df70c2e144c2c981990bb905fe22c8179001205fc89181dd1192231c46292d5117907768918f170726077449e893f12764b5449941dd920e24240ee82e905a2213417384931035077640e86810576279a0bfc4592236008421f80f702fd072642f886110b2388442a417f8f8231420acd2d112c625342018c4c828f1b1426b8f9b08c63ea474a86090c0a41ec4df40bd8c660d0200dc293043500264858159003602f401081c903de409475588ff02fe082c11481dd004202f40048159039207bc8128eab11fe082c1a882fb028e17d44d38d9e845323fc8128eab10c22324214809d12c624bc34381150f55082e200894d129210a435e81310dee25120bfc021017a05640e481ef11fe40940bf820b0452077621481dd12323e6448a4229801202f41a88eab00420bec0a385f5134e313a105c17f004202f40048159039207bc47f8de1098e40942008eab12e210a44b183d90bfe269c3dd82fb01f624720f7c1870011072605e920f001105fe0ac88fc8257041c07d812a82b3458c004401b9216002405e8159003621320acc009039202f424893af02fe37842588fa722c63bac0ac890883933e9c05e8e29001205fc6f084b122c63bac24893af00420bec0a385f50392006c443888d110a0d446cf88a70b7a21f200dd3b12082034c00d41c9890207242fa89a7202223f20e4c9f113c20f4c1b089fa82b30a942408869122208dc48a4147906e3ae435840f79d724a8c32440b78e720b4c93d4009817a008400484d7275a33749ae80b71282256c43188cb129e051c0f7891e816f02f40048e9f0852124466e93ad09ae3e6c9ae8021016e24d442988bb1266110449b907f0f861d2482840b7817a002474f8429092233749d684d71f364d740108147016e052c18880f71d99052e12c884f058a214207bc311029603dc6df86fd069e279a0a5c8bf1b7e249205bc49109ae3e6c010868f0d5e00840a58107109a00840ac820b123202dc48a4159916e1bbc07d8bfa8297215c45f820b1225051e05e80091d563a7c06d8cdd222e0c0419689bb11ca135c2728ab316e234f411182151b2a4f1c68040f7918a22f44608d7711710026485800911f5013e1d4836108061f4c3d983c48013002402780bd013a060c127409d9f0e12ac0c1912324ee12442728fad190a04749cf9356809f49dc01082c3121100260ac804f06a6013c0a581590042002436183571d9e0fb445c404f909a02f424883050d1e1acc32b814b060e00840ac88ff1212134c19c8e8f106a1f3c027912304520fb40a3404f8042124434786b706b61acc14a84e501ba035c06884fb16e612ac25684b10bde08bc02780f7013a452400b80750dcd052e05e802102b223fc0a581c910c2211c1e488508393056405e8491004223fc182814b065a0c447cd84ad087e1b0c1838ecf0456364c45c87371d2e44a41728230829712447cd84c70d1e3c3c86c86b30cae0724430884702963a3a0e4c1c91d1e20b441a87cf241608a608588bc801325c449788c9059e00220e4c481129a2324470810b021e0b9402d87170fa1056605e849109ca3e9c9b0817d1c5213fc25584b103920564347812502d611dc061887082b33e9c0ac8963129a25c418a892e82b33e9c1cd815904510f664b1894d12e24b442ff81de839302f4714802112b207244aa439b90b2101c42e41dd89a607721ccc4d30f720f120f7c48b03dd0d66780814d0b4d0d5e2258970854b2434434892e84b30b3c16d890c849f0c4494f423786c20f4a118c50f11a108ae1cd80bc82f3008447f412b88060d443dd8bf90bf63ae4951863e817b008405e81790255077e1b08df48257077c09541ef899e03ec1a88eb10871077e26b8f8726ba252c42f891b12ae041c07d835117f620dc830835706b230045dc8515001e09dc1358be4825704ac4ab41dd86a211f433190f1089104ae4ba897702560e620bcc179004207741798c770cc2135c6fd88671eae21b40ef895b129e1f344b941df8cc219fc0ef90f310aa1f3442e41df90ae255420b895083bb05e405e80210cea458c0ee895b12f2253c32e92d508b649dc4b941dda2c619fc1158959085a077493b897083bb11344ac4179817a00840ee817909ae3e1c9ae81de83c31b8c6a541df83be27fc48f922d10c5077e33f81df126a243c879885283bf19fc44b81df03c20c5c768922f094a043c32c8661109d078645b8f551179077e45f922b10ad05e605e81dd02f219d426888fb03be197446593c108b5) (ReplayFast.packedGroup 6 0x20e2df80659f724b02029c0eb18b900865b28d2b044635f200dc211060d002600d8009004203cc029818700ca135c17f80190f7e3aac4368dc70dd244ec30b851122110196029818700360024079802100ca1244345920f20de4094214921f220e1adc33c8ea90bb501968b180f324b63c5c0418ca71be649dc263809d017203d407b80d90cc24b542b2806512c503de46289e712de28844af8681022a1f1a07ac94d1296248c4a4866308fe1b6205cc955117e24944ab894312a20b2c340811506f1027648d8913123a244496a8918810719d48b180f324b63c5c0838083013a02e442b885f021a217205ccbed06fa0b24496409d9e2e03cc92d91630106041c33a818707f210fc95484630e0617ec04e81c910ad02765f68957129604ac4b040839236244c486891d109e24444c7865d0d024b543e3891907f22452029c01b001203cc010805309ae3e1c9ae808320de3a7c2fd8429013a24d4487818b12661eec49b409d80a6020c74f84290802006c00480f320de17ec26b935d1f0e008405c885710aa21641a8907f08fa133c04e40b98042014c26b8f8726ba020c66e801b001203cc83785fb1d3e10a420080b9233222fc42388bd0e7a230205cc913109e244448a84cf09160d4483f809d813a1ef42dc857320921ba2041c8fb0012020c02984d726ba056c7c3801b004205240a580f702b203fc07a81790216051c05c885e82f31e044b7415989ae4d740ad8f87029603dc07984e502fa3e9c7db87bf08ba119477393a9098a05441328ce31236246442789110aaa24520a4c4d71f0e145c07f88b5120a042c483814789ae4d747c39279021b30a442a410b832a255a07fc91b116e49e442740f793ce248c83b892c81eb231c1cf887f1af5020e02984d726ba3e1c00d800901e600841fc8f37087e3e6c74f84631f523d042fd830b0606178c3748657010603dc07f80f503223d1442a842710b103fe48d89131222109c48a40f7917e231c45e8427118103d649a873510ad036648d80bd92ea231c764892c80a7006c182404f917a416c4914029916a3d6c426401b82f200240bf8157003600a426b8eab05fa0c043df8dfb0a0223940a385fb080210a402785c100a6027449b931b12c102761a884cf03bd014e499931b1295013e07f896e8053006c00480210052013c2488de1204a11c4257906f00a60bec1e38f911aae269c149829501b1014e0bc801b224600a4004804f0bbe158c81284291bc212bc83785fb017a1004345849100421abc23892eb02fe055c02980f5013a0ca207ad09b126627cc42a40539292257c49d80650712014a06cc84d24b203641f440bd92e225344b1847d06c241fc7d08f88809f00a400d912302fe05e401080bd05f617d44d3804f01ea10a42818461076a081c483865d120a4b546d98d0d1a9623ac1498b4c81eb133c07a866912dd03d6267865d01ea4b54946894481eb25244af83510752100c35f8398809f05e400d80bd099e008401482fb134e17d48918009091225c44a692d108fe10442b2804f0f5a258a027c41110da10a4257804f1b323aa470640bd8052006c891817f02f202f407f896f127a252c2de841106a20f5c0a480f901ea1e5c83984931d46237c49683131f2d03d60bf801b005202f407f893d045205e205ec93f263625d2014c01b224605e4004802107f210fc01492772552140423184af0e0617ec3028609039202f417d925b1aae03dc0ac80f50c9223942e1810b070649648f68b16821703a48f6821a81eb17ec2f885f70a8248e40df81cf11be235471088d8817b006c014927703dd00a60048de10bbe4094257863b20dd006e0bf815702f20024010802909ae0bf418088e503064d742ca814702b6006c49d8853127a24cc2e0848d099e10442b28351009e10a43d68936809f15942088d971b45006e004802909ae4d742ca817f02ae0bf40c1814702b60c0447281790036042c2008429021a170412380bd0bf63ea433e804f1a961b8c07a404f89c6217c4b0894b099e12040878351009d03d612380f4817b06440f080bc8323217c4b0894b0e8a3c0205ed331017904364b7894912be279c23f836106dd042e0ab867b13ed006e010800902fe055c01482fd028e0c0447286c509ae37a4947810b01b610a46e3801a821700a417e830111ca0084004817f02ae060c0a3815d0d8a4a3c7b084d726ba16540ad810b0c1e18440c886e320b204342a080d7070607fc14e81cd11be3d6c4244191a5361ba2086c02905fa0c044728021001205fc0ab81470d8a4a3c6f484d726ba16540ad81790dc64a8c82c854102ba04343c1415d848e2412086d33112de252c2088d3e821700a44fb846500121b1494783010d2e135c9ae8595004205fc0ab82fd028e056c0bc8dc70dd20a241498837057e15745b980d7053607fc0e0402982fe055c004820b030e060c0cb84910d16177c01483290e0a1c2425786cd0aa2448427d405390ba257c35f835880530c1c10880210922002423885df02fe05e4136910705120a4c14a890911f6441c32b868b0922055c02986af021616f41778028821721744a48f011d5a042a029c4d3220e195c90f868b092213949ae93bf0af612ac257877b00a641bc382810d010a0c2c48285bd196a343478d8cd503ba072c0c8815c832f060c0c3820b02fe065c0ab817911f6))) (q (q (ReplayFast.packedGroup 6 0xe1a089c8fb01eb113c041c211060e023c07a8183032a044c10880330932020c633819722be12646338177001226c40dac1bf0275065e14982910d623df48f69064832b0654047834b26a20cca0cac0f5022600cc04782b1030711ec35f81950cba28420b7d00327a645c207ac0f502261334019808f030205bc185833305623abc0bfd029131105e610c8b3527a105be5c0811281eb044c266811902ee28643f38ec501ea28ca0acc409141e1ec47f9411381b208440898306828f20b4211883482530c441bf4113899a04a486b8113090e3abc9ba88b881eb084407a4129828e1334094414782f613342fc81299d5e22d2089c4cd1d5e211a019c0330139043619e81018f2a13747078edd093e127437c40338066242207acfef01d500ce019890481070d0c64282890f1100ce041803301b203d46428657051237b49838789105a1144185886a814f11ec05340f581b21af407a83110226213207ac8fb05f603d4472403381b2133401980658e7e241a019c0d901060194019810c80930c840808fce80670bec35e84cd1d5e00cc6ee815912fd00ce17d811d064205dc0b8915122de0a1c144813d092a01240198830821b036435e8ddd13d9019606c810d05f604a435e84cd111601942df88768253121c17d92b7260e1f9c76292210a95043604781b681b3023c48540a7828e3212041c08f12160434041808f12161afc1888113011e03642668eaf014e22e49d588508227133424392b7271a3c243f38edd1d8a30cc37d40d98622029c1f9892c814f0c440dc40838106029c08980d901ef13343898eaf1171036606c89e727560c6c4fc885c81b34eac17d84cd02522144474848724423a9c07b8835124a249c78280c71bc60362094c6871f620c6c41e8ec524424e5c4254113811e044c09489a9216a279a094c2fb01ea23d2089c08f12e64eac17d84cd011e23d44319221090e20d475380f71e0a256c4b284ef075a3c344a740a7811e029c08987131241044e1af8a291c02266a053c08f1282029c086c71313cd029e4a086bf099a26ec49090690d0e20f44218d5f1d8a3c14499911d126a060c8ce4083814e023c266810d05f6020c08981291032279a094c48505f61afc2668ea7221a23a407b9221105a20d476e8f05248240ac2778997133217ec20c8994822723cc4968fb1107a3b14910896e810725dc49880831dda26a2041c2fb12621afc26680831dda2602086c08f014e0d7c0869029127904365228a291dda266a07ec1891895029e05390d72192289a053d0d7099a023c08680fd014e1afc04784cd02260c6c3438d5f025242ac51a89c1036904a604781d11139044e2668a451322271207ec4cd011e03f4086c96f1032290a07ec307014e023c07e831b227211e4242881b113903f60cc8a45114212147538a3b02ea01e407e40b985d63dd205bc56721c9029e04780a711f2121c95b87e50fce3b747628fb124422832053c0a713ba0bec4e440a7811e029c24392b70fca3b740f340a785f6121c95b87e51dba3ec44f7408f813a02e405b8dc3011e02dc053810d121222d40948905099a339c4da814d061e1afc78482491c1e1e2c7618f0b05ea114c089825b260d056e243884c816f023c0538909109a121c95b87e51c1e3c0445a40a78172029c345816f02f1029e0478335060e242405c808f014e41141448575016e213448288cd0fda35fa05bd045050a0494193869924d2411412f825d0d1624142348d4909ea161483388ff1e261764401903e814f023c42690e311f1023e05c80b71b8602dc47d82fb017247e4149829504763494908868b09324edc9a086e71c9e293c9bf80a702b6023a0bcc4991dbd05be14a8f948293126435a81478cae4c1a07ec0b5143902de0a388fb0172052405b857506460a2407e40b791f605245d78147109a02e4004868b1dc243f44d88fe90616412c45a90b911f223f405b874282b313242df8fb91431052647d80b905f6051c004819702920c8c0bf8f6724b617c42a884bf0d9a37a407e8617050e0a241428f9118da118455291c907f623940ac80eb24b222220acc0db043505260cb88fb028e05bc0048889001225ac0048a030d7e134400489b105f605242df824502f2195c0ac86d682f30bec05c81490d6205e42f881c082f3158c05c82fb26fe41bc20e81790d9a3c1a0e0c0091a4e0b4c494419791f60bec472890901ea24120b7c8fb017205ec192937f0d16449436684c30fb61adc2a8816f0c2d0656266867083230b4c7f34183881a3cc449b4147828e1a5c47d80b906461c1436586cd20ce05fe19186970d621adc144925c82f3002444482fb0686056c61080eb05222b4a0adc343162d051e0a3809c82b320b44948e0f20b6261a0a4c00911dd051e0a386570292056446490b5125d056626487468293052405c81470cae1a2c89289090d7620aa0a3c1490172051c83c86b10afa16140ac815b109a242426491470fce3b1491088c521be279a0adc47b139a4adc3f28e0f02b621e482d886482b723a486f88b282b31a2c789912482930c1c0a3c2fb11f504ae8cf823c822b0b44772410d8d3602e2036c697023213a424b92a100da157c0e084bb0aba40fa085c85112a60ba419d40ff886e4c4a07bc4cd2442103487640f59d76488206cc4ef124502e648489070d7e377404ec0091205) (ReplayFast.packedGroup 6 0xc2648b885b12d63acc494412b82564732181c8471d5e218a07bc30914320c0c18380f70fc90c1e2648306861313244648eaf12f10c1e1319047228d0c16427885d0cbe2152181c8632226247a180c86307ee232a17ec485025e1d0c3f492b91fe90bee82d884685df21441fb88b885db22dc48b8c71123d0bae48e891b123222dc48684cd0d02437c4278deb1222197474d411f85d624bc4f38923099a047a175c2cb0d0233244b888c91b8a2532053c0a70bd2391a174c11702d10b9e7bc890a835f06647d8883f0efe1b0c18d90e11d22195c2b181ae8173123405c42e5a276083a149cccb238e2bd20dfca09068d0646088819083730a4c50f82c71459029e0cc81bf03722f8c85892e1014e37fc5db42d184ce4cb432886b2859f15f497c406b80d613e2166c863090e4c1a161d23b24450af615e8976845708a448388f7258233243f488510fe608aa15ecfcd123d06e60df80f103710aee49488c312da04d448b42b9847202f486f890c854f1ac40ed8121039d0a96014834326f10a8601881ce853f30f40a1429d91c2234466488ce853701644d8420b8932082c35886b3163226e214cc2e121dd0a5645a84cd23950a4e1708a16852330f409e42878cfe197496c9014817b08e405e82871992430a144c92d10be44b44bb42879f9a24ba142c94712963324491425d90923dbc45840b784ba0c7c46280b7118d09764b988cb12ee053418c837b1f91096e12d84cd1d5e0972132c84f21be22da131c91f1d5e22da12fc78f12ed0976465891f1d9224c212dc8cb116e44b445c425990c6211c427824f826a2142123ceb31171091618e831b117108ee11d88f8848725e4497891d225a2182032c48700c908ee18d890a8473230c4b58929122e1df44b44237908225d2118c3fb07fa0db4744407580ea037c0748425230508be46788db11be235c92488d4845719fc63242299262247c66489768257133448440ff816a179421b900b01fe27ac95f8e3d025508664078c8480f7378c03d420ba4de048409e420984fa2e5a0f7c11902ea1d820f4c40f1dc5079e27784150ad218d20f0c17502324f0c345849921561adc75486e682db05d40b64177a2da30da0b8c2ff13e901260bb8119064205c477580491d0a45a208fced31ec9020621581e108e6047c04041e1818e3b9c40941df89b216d42338f6883bb00a42f280b5201610dc324808d047e07749b7865283bb00a493040a9838e02a2012c57d0049018610a80608217088c08541d180522b8a0e6c88f077d072e01488a8839300a41a341c180120d320dfc029053d06e60148298836f00a418441a380520c0a0cbc029060906563638672830700a46b1417f8052392a0aec211226504be014812e8293111434e411580522ca2089c28924e90436236931082172c144c541038646307207ac175265503661368a7881832cfc54240a78052068c14f8035047100ce5378ad10065023e7dc84ee80db00a41a4403389b2386c7398032805300240148902806708241038a6f07ca144c006835c805300cc05380d9011e47ec0148907090a132427987f10f3e3cd447c402980660c044728033011e00a406c82fd0d2e098c26480a723f6241c24286c50e0a0c2c9c6806d054e1524939408f80660bf4053808f0182241c3f68f350215030601980d90052029c18090811ee61324185815b01824e32047c029006603640538fdf011e213448392791169036606c80a7120e242c264873e81b300cc05380f50052420418080d91f56065c0eb88e30e26234206cc0d9021a090c42588f5020623a2086c84911c6040c46840d98fda036207ac03300523ecc23c84c909e61fc43cf91ff2102029c18080d901832394036c243119900a608680a7005201b406089e7022a25ba060c0a700660c043f6833b25de23cc16888e880db00a401982fd12a500a601980a70602030407a80a706160c3c482810d0052029c019830106aa00cc3628697023a0b0498c85fb057a241c45a806d143223f43f588151f8d043601980a70602030401480a7006647ec29e4101862e043207bd20b108d036619e831111ea218c43788e2805300cc17e80a70052254c18080c181820362014c03301ee03d418080a7018204040148906820300cc18080a701823dcc7d9830b08f213249c640f781ea00cc18080a701820c9c7b989070fda4bf41a040f580660c0405380c10a7a03663f6833c818305741aa88f0814f00cc17e88fa811f00cc17e866d0d1615d474a4083862e0402024c1770091019680d8fb08067242404e80d9099a023c1888eaf00ca05fc03280f702261a3c03284cd011e3abc18880830d7e00cc30f847b212a320c0a38ecb0292286479c8a331dc2196c2b185890fca1fa422b8685117a22c476e87af03d21bec1c283870b3a0ef40604065814e023c2668064814f4eac089408f81ea023c0c1811301ea023c05389211376466a089c0d90226133403280f50226023c0c1c93d0b5240a2089c0830d7e1334019861f02260c4484a8ecb1906051c51985290306121c17292b71e721f9434186851dba1bec2ce90bc830709b40c1885122720b342418849258e21542c4923683073b2c2668147146614a4641869b0c3e0a843478ee110aa120c95b8f390fca1fa422b86830d0a3b743d786fb0b3a03043ef840f0f0e1ff4176852303d2)) (q (ReplayFast.packedGroup 6 0x64024818100f226e483e89d31bd602b403a93b701f21af476040ad807201240c08079137241f49db8019217603cc1a687030d4a25f433a8a3e80e3252c0f489568093012402dc0591205012686b80390032242402484cd04c6198c024807100b60c1c423405b899a3abc166404980720064484804900b200e45d78103136209448ed82a70ac61a2c770860d00e21334056884f1222245402d8158815b01645d78103136201c433180b1015a22d2058c2df058e2142056ce8d109901c601c804900b2060410582b1015a0a6a024c04900b3061c0e04049920601c441280390032012402c8909057a03fc05c80b081ff217c1cb80b787ee231a058c2c305d901c601c8019009201641158908809300e45d78103136201240588d6e80b302dc03884f11bd6060401c801901fe016405cd1cf121501c605b823b007200646f5818100b202d41b392d32016126c4d880711c564dec0e740b798322ebc25389b1009200e4058c61f015a05fc11382351c7a2d9467a8d7d014f205c6b9407592f2247c4bb894f12b613347b28de503d101661178059123a244448d901f1225016602c8075046e252c207895680eb11ec14c80658cc22534660895880b3253c4ad89db19810126024890d05c224b2024c2c705aa246a023caeb276500e602380391206061c902404780720bfc023842f1ef2046a023c059008e01d401c80a700923cb456c88bf108e22e426580648093029c024803905fe27d446340a780b2011c37a80490072097c7968eaf201a132c49240758072060479e4047807205c402380590162047a02cc0b10072016403a8047014e2b6446540a7809200e417f935b118e19b49068fab20e2029c7c84075923e4d6c45b4059809200e403a804700b2218c9c8830b2172383c3f2923512ee3cb44ad405982ae00e4151830b14321f94707831100b101d60588039008e01d4185884f2172383c3f29235123e0ab448940758546247a024c12b021e19fc05b807500720bfc024842f090a04c44628847205e20fc42187f31e0a02e48ad825d0d2222fa098c12b021e01d401c84852452217490587e522b6215c3998fa510b104ae087803905fe012421791ce823713248e6410f80720b9c02440b780ea00e417f8049085e02c405b884f1ede22da05bcf79123d01d601c82ff009210bc7bc81811bd60d14185811b1216241433f84c9090a01d408788bc80eb12140958691016a17b456b8241273638ac32b8778809304c4023811b00720bfc4fa8075016e0c749148048816f01d4242869b1172211c16b80b7035e097203ac863119624c403a82fc8263011c08d803905460c2c9ad8a190fca1fa47078059025e42e445c412b8992121409584350fc904ae277915b1285047e48688b7063e213a08dc0b111ed043e20a91448193043c8f98dd2816309b401c8047020e48140bd84c908f60bfc2798bf30fca03ec707830300b33de417d88508093439c4234047a68600e60238039219a012201cc03902550126023804900720c54014805912f224bc4b8891d04861b0c18d938f0d0e42ac24f8d5f1299016618a8039009205ec01484cd00b2247c48689190d7a0c6c7d88321107a210c4888ec51e0a42ac36a8131109e244c19684750c5e233c1698d2a80b323e402c80b1225a2132058c0391215016618a80390012012401490ab0476016435f84cd04520a14161892d242a25ba024c04900720c5401480090575012601c8315005201244bc88c9125e04d448e4049862a00e401484cd01620604024890d123e22dc48c831b0d7e3cac190883d12223b141c5911d122502c612d8258809300e40244075848a24c418c88ca8093242c45a813511f100e6484831500524e6401c4047813a0c5201cc047062a00a4079800900721a2c9bc9125061601247f0830905de0994889830480930c54014803901e61a2c892906f054a00244d891db054e3aa40da802902fe02ac03a9336807300e402480731da9012618a8029001208e418a8029001202f418a802905d500e618a802901e60024024817b064a06f408d80c91daa236c05880390062076a064c32502f606f418a802901e60324058803903b600c47e7403980723ebc2a9870a8163073c97d8ed5001a02c4938823c823705ec18a8009023e3b5450585970236236a08fc17b062a00a476a8a0b0b2e032408dc2a103b5032614e88de8093011c18a802900120122056c13b238e078a024c84d017a0ae445b4047862a00a40798181009241bc24c8d252422046c02382b3028a045c0568e4f04164af404284711a9208f2056c499028a045c09e8029268a31a2024c315005203cc2748009023e0c8c4bd83ef26324b7402480b1016a02b426d81d10aba0604014861701924edc0789282819315748d991c90521012618a8029023e25ec079832326320fbc2ae80490d2e060401481b9276e01e471b8e5117be03220dcc55d154a472406f411f862a00a408f93b700f20cc41198c3d21a9047e6f58315005200242cb8b81064a26c408f81b91a5635ec0ea81ed0525047e18a8029120e047c17543319bd6060401480f300f239444dc87031cbe381475481fc865b121c8ab431593ea0c52190c90d242a246218ac34d030e240c18a812a862f24c418c8300862b0d1c191830b069a060450c87e51c1e0c54177892e862b0bec188d0b91169) (ReplayFast.packedGroup 6 0x292119c211274108be1088d0a845b1ccc472422b935a2392114c21114dd089e8be88e4844b0844718420ba0162392104c2112791081e1088ffc840b08442d941ed842249420f4c2111ce5079610891ec83a3084481841cb842245e20e4c21122cd070e10890ae837708447f841b78422387a0d6c2111c3506a61088e148347175c472419d846a23920cdc19b11c9066610881ac832b08cc4724191845a23920c6c22711c9060610288e4828b0664472413b842206a2097c5e511c9049611e88e4822b067447240ff842206da07bc211034503662f688e4819304941b440b5816a2392060c257125102b619b891680cb0bcc63b8029015a00944728065181d02b601288e522ce0bc462a93ce80db01b470b80ac817b02cc7e740a3829a028a048c02511ca04ec5dc40338066060401288e503960d32019c181004a07240c0834d04da02f400c8867006601e49db80250192239477780c1092e2f7c06c8f7900b206ec157820701224e8c3b98ffd0c2a281493690af025d02460ff92630b1e024206cc03304da03da060c033030241b407b40bd806601e49db80250192060405e89b909320ffc5c0868d18c500ce01988cc817b11742358144806706041a681d1038e060401281151702044463b80330dc602f41ff8d6d0b2e073c15780c4817b06040e881c7004a045408880330dc6064405e86df11ca31dc0c680d925ea179c01480ff018214640e181cf0b22126416881948183009447280c104ce04fc73580ef167106460e3846f03220aa47ac85968067071c012811503a202f408884d903ca386c01941e5804a23940888c77031a071c08a8f7e83a3006401281b7183107260db834c83830d8c5188a3d08162902036c06d038209ec60641c1987e0a04604406d80da2e9a0dfc111032d06f66db80c481c30ad407089c2825704ac55541af835e234c1638920835f0b6416288d0830f2aac544826f154504ae544827d1575016e620805b181d03063c180c1025609fc13e8db7035e061c5d641b9951a2a7410a8a5e835f36dc1348bc7179a003c13e9251175506967ca81068323117c23686b2830f0854580412f8cc2341c57d8db5148d03ae05e80250052342c0c3802511ca03ac097410b83220694138810b1785069666b8b3683232c2c10b821d04e22d0a0b8cb3d032209c40b841919a322d6410a8ce8825f061c0978c5c830f0bcc088417196162f2a0b7c2b71a32087c5ac40bd817a009463b81b6826b4cb498e40bd817a04d40148025136e385c026931c827744bc75f40bd825e02f209ac12f004a239409a821b005200940268aa0826b04d4012812f11ca06dc37286dd02de05c409d8a6f004a23940acc2b702b22ee209dc02511ca05bc70d895d14ae04ec73b4171804a386c53a8a771ced05be0b7895d02e2061c1128a011689061e68c826f1a4d05c610f8a9482df2aa413a415984e2079209dca751506295209acb39004a00a45ef820682634c840d28c2d115e2d8c13b8b24825f027401285f5005204bc92b8ffd05e61b8c24a412f8052009488c805904ce17d463b86e3018904ae1f3933e818303045a78c86823f178c472411b890e0b6c6ba4111804a06da087c4af2285040e6958cf5042e35f207fc067052103de01293b700f230f406490d5247e36e2064c1fd258607e205ec02502de239205cc4991cda2a62045c08b016f08fc4724095861a095c19d87950f3a1e2c782809509e502c608890c48107020c8d840ada69a303a051c31d06ca40ba04ac49f093a0bd2040c38d072a11da03ac1d9014501c605783b107c501b61048b9c80b301647bc890b219a46f445a4065831a233202cc0591211016e13e8c6080b3433414a86cf004a06dc921404f8cba241a024c0951cad011e7fe8437206e19242c190b280730874670402580b60094014803902f62ebc0368046807300e400c8909099a009401481c90616306402484a7060628643f28e0f062101262668025005207241858c1905de012418180650601012601c8025005201241a68c1900b21a2c7708a190fca383c17d804f032226c40cc850f0b1207fc30491c080cb121c0df404980ca00e400c88c9029a25d401280290092129c4bc867f24820c7442180c91e0a21846f5894d26b2467420789588093019401c801912ea2324012892f0632012417e886080cb0194253807101fe01d48e7902880eb129c48540718072019425384cd004a00a40c08deb06964d64185847b00ea25dc463894b00e2255c80c83510fd2103c07c87af246204f422b900e80eb11ec266865d00ea1af433f8287202a1b4441c883d0ae611241bb8a5a80eb253c660895a80cb01240128029068e0c2c1778065016e217a032d2c10fca1fa4707812f05f5012625e802580b623dc01c8019121200e401290cd015a006403280f6804b02b4024803900ea162400c802500ca02c40bd8081069a48e411382350466449c320861d0b5e1ddc0698e5f240d02c612d8847062e096c12740ad80ca2ebc25380ad048e211a056c039009201d4253907926f20c2c5d7865700ca13343c882ee80eb019403a80ad219a019403a8229051208ec16140ad9f9a03fa03ac039003201645d784a7017901960c08039009201e44e980651bd64edc07c89112032244a032c039003201240c08079137241f46f589d300ea01944ba40758072)))) (q (q (q (ReplayFast.packedGroup 6 0x36405a8049015e013c0ba815b00960f84071914900fa00f4803404b808e100402588f70f920254428404b90a62d4c48740478296214c48782c9124100fe00f801300ae1b14023832723b608e401f81211c7a08ac05581db1199011e02b80130056036400f86c509b202d42758047005238f41f284b909821f8434a8704808f036400f86c509b202d405b80470095015e47d8909032e02d402b80b70b62083c00988cd002246cc4828049099a065c05a80b70b62083c0a9800d002a07bc0ad809b233e004c2fd801f09d609240f388fd0862021456883e101ca038c34a855109564adc1ca80810fe203240b2879f12a632f469d81d9067d015e00980490bf616e402b81750486018446e88e111aa133435f808e80c3241447d8909099a09240f388fc80af16e4024815b1f762422027c18f01be4524090404b89d6186c04d8011001a054c262846b1051011e8cf8046809341344814047808e03340454047817a022a015c3ad083e44f400f84d90d8a077c0a98250803f004c482801f0bf616ec1f840238a82084200fc90b0046007c826890314321af43f28edd0b521bea011c9090026241401184d90d9e011c06c822d007e00ac71e80488057011c011822d016a0364009890509b21b3c1dd819b0092012c0158619088d00ae0158b790006021c3918041235a13f2015c6250b4218640158b7a80973384686862f0c5a3414684843126f5012605a84eb07760f9425c84c1009601246708d0d0c5a189468486131a1d012600187230082021c02491dd1b3d012e26084b916a22de4316862516ee184c5bd40498006009c39587150092352c03084fc809314ac2e64047803e03dc002403f8052036405a82370dd612fc26c86db25d20f92011c4d90046036405a818d046e026c97480ba804713640528029045d007e009801f0c3205ec48283f118bd007e0bd8013083e031c1d685b5227a08c40c780af049e11cc3034013802602d401f8437046a038a009c03f086e008c2f08013008e038a009c023086e1784038803f00ae405c02480d7009602342a38013009e3f02009c023011a081c014880d086e178401f805700960f3403890170092035c26c801904a21bc40098e2b00d201bc09181410b160e8c2d88cdb02c226ec00f408d886e008c2f0803f00ae012c03890170092035c26c875b07ba043c1d780690de24bc401481990a2214ec30e89d480d308cc94d804f8af202344ea404b89b206dc09d817f021e48ca011c03f086e008c0bd818f01ca039c0258049886e00fc02440238046242200fd15519ee34b46fe801e804710dc01f801b009e015c01185a9249a242c0579017009205f40348902815f02bc0a9909e80930394024816b14da06dc0824069899a051c51985b92075012e025813e809f10dc01f8057009e01240bd8068809310dc07280af009101a621b803f00ae013c0118069015e01240be81751206242426688fb109a242c39f8487120e3eec2c4902280d310dc01f80e303ca191a02bc0370062038a027c0cb027614ec3214049831e0832011c437004601243228023009202cc76a80af0c0a061400d903a809302cc057803f086e13ac2a083db01960f3c02486091de60e04789844304a213140098161041901260659017086e01240278da90c8d013e01f843704a2004c034805720d60832024c43703e6191a011c03f086e038c01181e9008f40dc0db807d1c55008e21b803f01ca05ec00d80e30062022c06581ed00d2011c0b0909f002e006c12c802320f2013c484404780d23734414914902be427a01fc0bf007e04bc112804709b201240bd801b07b6069a024c0bf007e04bc112804707b6150421b825b01d100fe023803f09b203fc02480cd206e022c0db8e2b03a20502024c437008e136401f80ff0c8a0744509403f841638ac36480bf0186082c01f8017008e38ac2a380b509b238f40148259011607747f2823b0b623c82023c0470092003c06581510482082c05a83af1c7a00a463f808a82a3011c024800f019610dc09d853b0c91032e2a0813b025d012621b8047018604fc05f8017007e082c1f081c9005202fc12e4047817e030c21b8247008e005c01f83d0808f091c21b80470c8614ec0248141001e0664715820a8093030c05f8247028a067c00b815109d6111402481450052022c0668a12808f098c12380c7017e030c21b825f008e00a40a281a1033e074400b808b0196023430e851d1e923c4c406826104ae1952046c5791cf5011e21b8247011a091c21b825f008e0454063861d0c920e0458c816704790996012819684c7091c21b912684bf02fc06185af0b5a094212ec225034d095e14b828d200d091e05f812f044a15040618437048e09441e7825704b700c40cc8029034d096614b89e3200d095e0618247017e04bc2e98185086e178412c8251079e095a12cc0bf025e174c0c284370bc20f6c12bc0e902f6006c0d3425189d6348c127c017027e093a123c12f0a8210dc12882470331094625f84af006e093e01f83de848f00a4002424596b62c4413c8b7c84330864781421184223982024c211009101ce03988e484870e2c47240478422011a120c87511c9009601288e483bb0774472423f842247aa096c12d11c908f64e988e48477161c47242398ba2239211bd13111c90136108804c846b0cac47240a58422) (ReplayFast.packedGroup 6 0x26605280b1030606fc05586e50056203c0c386dd0052459407784c500a236f40fa913b0166026409c9263047a03d41dc40b383ea008a028c029014a02c40c1802b037e02ac40781870dca1b746de8035202e30f48e180a50156203c29b865701f2009401486770c9a0afc0eb8050816302bc05280ab00522f7c17240af805e0492055c0a500560314014802f24d62a445ef851b041e0492054c18900e10296015931d00da14dc01490c681473894001409d928224f405188ba811b36f404681248133125c083404b809624f4171885280d301a449e82cb124102564ab90191295023e7728968804f009c29583c31c4d021604a8274809b400c042804d16de00a4015802116fa02640cc8515264a023a042c223042a3634686802b004236cc04e803b1936021204ec2231b1a00a40108db30056085468681990a2a4c946b282731af90266015803b1936091204ac159043e08845af826f02dd023e5b2827316b5023604c8e0280a300ac00488db11a2234c26480508117126416740859aca09e45ff408396321ada021ccbb00861b843b3405580aa02140418a5304fe2972042c05514d209fc55c40838b72088c02a8a6704fe2a6a040c03302d901a616e806880e71204058406f8436049202fc21700bd01ae0ea8ace80cf071c0da4051858a0a0a01fc03f00a1008607f80210412003401482330056070c37181a9264605c2010c0670b72008401482330056070c2a281a9021501a6162892c80cf082400689df004200a411981c3005601a4111806680d3072c015406796b609c4588404d9682085c5bc4021805208cc026802080ab29645498aa6809b00a437182090a8a4c0c006802b044a0572025c2dd05b6217a01fc26d0152038201ecf770099002e01281970cd600a401e932d002a00ac01f926f024206ac05c800b23ca0ca482a804b1a2e34841388bd68097015c01581af15e2074c662403f805200f49968025065241546b88cad005500f624c80150052009408e803f032e199437286dd00aa3eb408e868f093200a401e804b028500f608e802f0052009401e80670136470c1608823065e058c5d940559f5a1a3c0148ee9009749ac61e91c3074d00fe9378121028500f606b8124802b00a401e804b002a015401f8fad009305a414793a4802b00540ca818d004a01ac30f804b007a195c017802b005219242008049200203540838069031615fc5d24069801200ac01b88c316a6211a024c009004a01ac01e8029005609943328ef500d20cbc1338107173e30d40c58271006e03049c588ca802b01ac025803d005207fc00a93bd00910056025801503fe00bc89386410c36089a035c06b007a045c9e1406b807a1264035804b005201cc0ff807700dd01ce01e849900d600a40cd806f802e2f7c842403f809600f4017802500de151401f83a100e630ac4824073805200940cb86e5180a043454c403f8cae0184015803f03162e8c5d28b9b0c5a24ea037c03d00e200aa025c03d004a01bc03987ef009501ce01482190d5a3bc475182e880df015401e8029005601bc0158029027a2c64550406f80de01c60bb8c4080df066c58c810901da375a02ac029020e009401e804b8cae00ac01f818b175100fe0158009006e230c76b8846807b00bc0148009004a062424c80550d1e0474408803d03064ccc5ef803b043204948dc861b262d00f601280090312126402a881100de163401e85890d1e00bc025858d023a1a3c24c8029032e086433286e52372049c602803e809700240c4811d08ee12a425984e700962adc06d8e7080df009400481891f5a01560128197004a00240c4807300f2126401780290dca1b74335932d0652415402a82cf032643540e28ab5156606340fe86ab0b1a01bc6f784c5073a0edc0a4801680df00a40158c051ac20be45fb402f804a00bc08f819680db2a840154069a37604a401b898c80b700dc45a4057916200dc469402f837e067406c81a300d200ac371931d0052031493585191e061a4c0d2805b023a4b74078812b17be042401781e300ae3f6c1dc901d243a4c7a02bc58f00ad016e98e813900b501a601586e3263a0186014810680af07fc466404f87aa0f2a025c009038200dc0258a03134210244d2404b8012013c025840b133d013e20a840d1339012e00489a3147a00de01580372532241a01bc04b006e0cd40cb804f023a027443d9071190a12643058fac809f00ac8cc884c8097242c19a819702ae0cbc01b809d029a0c3c015800909ee020c08084550e0e100416c878d04aa09bc13982711ed60bdc982925d00961b8c6258ab501fa2fdc6ca813308ee18bc33e8e33100d012e07b8157001231245fa8cab156206240998137032a11dc3ea80e2809300ac014806c807f13a42c290ff20ce3c4c9328370806f23e4189802b058a3a62015c02911ed008e0ba905c802700fc00f8013009615042d2802309b21b14015861701ee49342ad855d0dda01240e181a9200e00dc8a4823e806f013c01b81a6809f405c2b58016809700fc07b924d2075012605f80ae807f00fc0cb8004807f00fc0a2819b003e01247e7817501e63a1c4a980471ae10126009802b0cde007c01f814501e604540cd83270472099c02480c3017e005c80381071e5219da024c01f007e051407982390cae04b40c68013005619bc19382670616)) (q (ReplayFast.packedGroup 6 0x440bc80ae800700bc0088d7d19ea02a46b940018002027c00881790002027c00880ae8003027c01480311632013401780010356493c71e851f000e021c02285a1004e000c01c8b72808b021c6d58d9f14d6369c01cc0dd0089009e0158d4f1a82198c01340038b4200bc001872b0e2a172401c805a808b30c462e8c5918a216843168e40807300ac2d0862d1c7636ba003c03100520004927809f009a00bc58c8011005634246868ce1000e344431686630131000604f8031009a00bc0148b19002207c40008d091a1a338465c862d1af22e240688c24800f004404f8031009a00bc68683bb07820f0c68283911a05000604f803903e2071c018804d005e00a458c8001000e351c6618d4b0a9a1684022852100920172026c02903da0052003c1f10002330c0148b191a8e15340e3802f1a96001c3158b8d01a6350a000c09f0072071c0148b19042a00bc02680510002015c31686311b4e092c3b5875100a9015e10a802f010e36ac2d09188800308540178087005600dc16280571b56273c3b287670e221ca40d880010141015e316854d0c62192c6d3805581a62e52028c04d042a00bc043809f0072071c0148b19005601446d58d790a9a2e5402082030a0e015c02a80d316e501063b280410e221dac0d982c50499015e2a68057049a4a243b782cb0ffe01d202bc2dd058a0e9403a4055877601f47164051809a085404f803903e2071c0148b19005601144e787650ed2010438887150ed6093416281b30a0a01248c0404d842a00bc043809f007207c40148b1919a6335431685210b42011438780498b4208741dd83c11c5a0e441b98da519a201ac6a1404580522c6410e802b038e07c440b8d411b3a333c29089cf0eca01043ff876b00ea0b741264039802200a46958cf5042a00bc0928d7d163235ec31680391c7a029a01ccd7d0a4218b42d081c703e2332c2a6806b00be0dcc1dd8e2d19bd00d60158bd91621008e0088f7f169a2f8200ac011009a352c01c8b508023008c0058015031a00340118011023201140244011806a0044011800b002a0094100809c806b0044011800b014900460088023006a0464022c1750d3d00460088045002a063402881cf00a901460088045002a06340fd4011808a00d430d801100a246ca02ac015004a015a028c023002a06344ec40458046002c00a818d001900d60df86c5251e005438186950046002c0c6802f001a019c320802124722372011c015037e0094014804500a21b14440802320de00d2011c015008a00a4028888100460634015861b13062a82028c015004a005c01580090136012c2d480511206213400a8025037e005c01781910056046c3e484cb08020f8c0514051802a009447d4049802a00bc3208021120901160148107001200540128189031a45ac0154023802a0634014932d00c100860248dad1b5618946a3401581ee07a40118229008a0084005802b0052002400a808501224cb402c80ac804708a4022800b005200ac0d681bf00a212d401190790d62041c07585850afa015481c4045837e00a402281bb040a08bc89d802b167200a401e813080cb00a49bc801680c300ac01480c51e064c72024d3471a9618843168d4c802f0184024800b001200a40838033002e00ac5f7804705b64efc42d8855103e40649dc801f10ad018602480330052002c083802b04262fba024c0330052002c083802b10a6012446982df17dd012600b80090016214c015893914321fa439c807312423b5c9df93b91266007c4b34033801601ec4264017801600ac01480090312041c0468ba8802b0184005c1bf002a01940058033002e00a439781750091018e031806e806701dc0198017005203cc0df800b1dea078203bc033093201dc0058081243a03bc8034077802a1264014868f1f5a047415f855723920a7c8e1400b802e03dc005406d96f218b45bb405b9b3e18b46ce402389623e7200bc015190a1264014802b1f2a1ac47be8689002e4ce40de4017805600a40a18b1904ce2ce200ac4990056008c00a86b11efa050c0fb931c802b06fc011803300b603dc00a84eb005e01dc03f90890116126401486e51d421b74335866500f2401c00b8153076e06042db806d021a020a03cc4990052099c13581130d1e0ecc0a4405b80461264015802920ca3f4c08c8117002a05a40108aa08047008c0df807913720bcc794805b11f5008e0df807909321acc05882f301ee008c00540b1805230f424c8feb20ba005401090d481570a2c155403b807601ba054c0870b42009a052c0370056232c7fd88c68147094c4ab4099814605ca046c08d0315023e0148a90811b00dc07d884680f703ec015405180ca06fa01ac051005200ac0838035127a2fb44294035805601ec004804b061a023c1868035109901ee0148107005624b45f6885080a300a499688f90056012c6714035915600aa006c0090056009405280ab101e01440548035026e00340f18056806b00ac05280990155003601580a5037e02ac40781870dba1b940178029006a0034999808c806b029402881bf263e002401580250156203c05480b1027204cc0c386dd0dca14dc01780290cee44ec221864d098a11dc01a809b024900d609b8035016a033406d83b907ea01ec3229262816300ac04cc80f00e101460528029020e014404c807903f1) (ReplayFast.packedGroup 4 0x9e0258d2a80470224021401b802200a48b2803b021100660078025005601a400a8bef0052275c0834015916a003c012803711f5003e07b8001002200a40df82f3003203ac00d80150372298c06f80e902f21b7c02781ed0126003c0aa935b003d006e0df801b00461b8c01c401b837e0bcc008802921f2014a000c001004e035c00d802d005600a408480f100e1009e00d80010056035c8b5401b80020044014819521f2040c0008195005243e41198045005609fc01a80310052000487c81950466009c0158bdd0036072a01ac02b0002065401490f90466011413f8273004e2ffc6b2801b803603c49e5803c806300ac0008195005243e4119804504fe09cc0088217179e02ac6764001804e0004008802b005229845a08b65009200c458c8b51009a2ddc0178b7900da010459981f1249e2df43588035007e04dc58e40418a4216840f5854d00824d9402f91dd0e2a1f8c1d5814f0b8e01d42698096809300045b2802b00522cb413d826f16222d6c07893c51639009e0008011005200ac012802716ca0124596827d04f609bc5be8b111c324cfa024c027004a00c40264027804e009401490f90022035c0294045802234446d982171a9d009e01380230049009e013803980564c7404780c4804f1b8c088402380223dfc0119176800f))) (q (q (ReplayFast.packedGroup 3 0x940158029002e1a2c0798703002606fc367818b20c2052c0018b64800f002407c8015001e00940158029000e005c44081351541001e003800f004a00ac00d8026800f002c00780250056006c02580068037002407c8015000200660ba813c801700cc004c015001e009401480090016005c440804721810036364890500421864063927e801300a400780250056002402590c0800f00540ab801119ea003c0178d7d00022bd40118b91000e003406780630031002600a800f005e00040158175027a006c078800900e1006662d890480130054855800f004a002400c802902ea220447d802b003e310416e809512d1) (ReplayFast.packedGroup 2 0x9400180650056012c2d48d708007003c0038195002a055c01780250002004401580290016220400b801f037e012c69586cf1afa2bd467a8b650006008c71e8e2d172200341c7836a8017003c00a8157005e009400080110052002c0e68d2b1afa2bd467a80231722059c620400b801e001c0ca8009002a)) (q (ReplayFast.packedGroup 1 0x400a800901f200640078007032a002400a802f004a00040088029000601940058881039a35f457a8cf516ca168400e8087040646fc3b3400b801e) (ReplayFast.packedGroup 0 0xa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26089 : (runProg 6 (evenMask 217) (s26089,get4 s26089 0) p26089).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h23 h29 h30 h42 h64 h72 h78 h87 h88 h92 h93 h106 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4133 u14 14) u23 23) u78 78) u87 87)
  have u81 := (R (R (R (R Z4134 u14 14) u23 23) u78 78) u87 87)
  have u33 := (R (R (R (R Z4135 u14 14) u23 23) u78 78) u87 87)
  have u97 := (R (R (R (R Z4136 u14 14) u23 23) u78 78) u87 87)
  have u41 := (R u45 (R u43 (R u42 Z2103 42) 43) 45)
  have good : Claims4 f s26089 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3799,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1042,(R (R Z5569 u23 23) u87 87),Z1042,Z1042⟩,⟨Z2049,(R (R Z7292 u64 64) u128 128),Z2049,Z2049⟩,(R Z2809 u23 23)⟩,⟨⟨Z191,(R (R Z4966 u23 23) u87 87),Z191,Z191⟩,⟨Z1327,Z6332,Z1327,Z1327⟩,⟨(R u43 (R u42 Z2246 42) 43),(R Z7428 u88 88),(R u43 (R u42 Z2246 42) 43),(R u43 (R u42 Z2246 42) 43)⟩,(R u43 Z3009 43)⟩,⟨⟨Z499,(R (R (R (R Z5108 u14 14) u23 23) u78 78) u87 87),Z499,Z499⟩,⟨Z1563,Z6902,Z1563,Z1563⟩,⟨(R Z2485 u128 128),(R (R Z7611 u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3252⟩,⟨⟨(R u72 Z820 72),Z5221,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1858,(R Z7055 u16 16),Z1858,Z1858⟩,⟨Z2666,(R (R (R Z7768 u64 64) u92 92) u128 128),Z2666,Z2666⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1108,Z5647,Z1108,Z1108⟩,⟨Z2080,(R Z7328 u16 16),Z2080,Z2080⟩,Z2841⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z5020,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1360,Z6520,Z1360,Z1360⟩,⟨(R u45 Z2309 45),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u107 Z554 107),(R (R Z5128 u14 14) u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1604,(R Z6934 u88 88),Z1604,Z1604⟩,⟨(R u49 Z2523 49),(R (R Z7644 u88 88) u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3359⟩,⟨⟨Z924,Z5281,Z924,Z924⟩,⟨Z1887,(R Z7181 u16 16),Z1887,Z1887⟩,⟨(R u49 Z2688 49),(R (R Z7832 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3620⟩⟩,⟨⟨⟨Z88,Z3884,Z88,Z88⟩,⟨(R Z1147 u88 88),Z5779,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2096,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z2096,Z2096⟩,(R (R Z2888 u88 88) u128 128)⟩,⟨⟨(R u72 Z330 72),(R (R Z5066 u14 14) u78 78),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R Z1411 u92 92),(R Z6721 u92 92),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2326 109),(R Z7507 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u45 Z3119 45)⟩,⟨⟨(R Z614 u92 92),(R (R Z5156 u14 14) u78 78),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z6970 u64 64) u128 128),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2555 113),(R (R (R Z7672 u64 64) u88 88) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3462⟩,⟨⟨(R (R Z985 u81 81) u87 87),Z5373,(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨Z1959,Z7212,Z1959,Z1959⟩,Z2750,Z3684⟩⟩,⟨⟨⟨Z165,(R (R Z4919 u14 14) u78 78),Z165,Z165⟩,⟨Z1290,(R (R Z6099 u64 64) u128 128),Z1290,Z1290⟩,⟨(R u107 Z2228 107),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u42 Z2962 42)⟩,⟨⟨(R u72 Z401 72),(R (R Z5086 u14 14) u78 78),(R u72 Z401 72),(R u72 Z401 72)⟩,⟨Z1428,(R Z6796 u92 92),Z1428,Z1428⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z7577 u64 64) u88 88) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3201⟩,⟨⟨Z753,(R (R Z5175 u14 14) u78 78),Z753,Z753⟩,⟨(R u43 Z1789 43),(R Z6998 u92 92),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2617 113),(R (R Z7711 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3517⟩,⟨⟨Z1002,(R (R Z5524 u23 23) u87 87),Z1002,Z1002⟩,⟨Z1992,Z7244,Z1992,Z1992⟩,Z2774,Z3739⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3813,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R (R Z1090 u81 81) u87 87) u93 93),(R (R Z5580 u23 23) u87 87),(R (R (R Z1090 u81 81) u87 87) u93 93),(R (R (R Z1090 u81 81) u87 87) u93 93)⟩,⟨Z2054,(R (R Z7297 u16 16) u92 92),Z2054,Z2054⟩,Z2818⟩,⟨⟨(R u1 Z206 1),(R (R Z4974 u23 23) u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1340,(R (R Z6348 u64 64) u128 128),Z1340,Z1340⟩,⟨(R u43 Z2250 43),(R (R (R Z7433 u64 64) u88 88) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u107 Z3028 107)⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R (R (R (R Z5113 u14 14) u23 23) u78 78) u87 87),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R (R Z1570 u78 78) u93 93),(R Z6908 u30 30),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u49 Z2492 49),(R (R Z7626 u64 64) u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R Z3262 u128 128)⟩,⟨⟨(R Z826 u78 78),(R (R Z5232 u23 23) u87 87),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1863,(R (R Z7106 u64 64) u128 128),Z1863,Z1863⟩,⟨Z2672,(R (R (R Z7786 u30 30) u64 64) u128 128),Z2672,Z2672⟩,Z3583⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1127,Z5671,Z1127,Z1127⟩,⟨(R u72 Z2084 72),(R (R (R Z7334 u16 16) u30 30) u88 88),(R u72 Z2084 72),(R u72 Z2084 72)⟩,Z2850⟩,⟨⟨(R Z272 u14 14),Z5034,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1382,(R Z6556 u92 92),Z1382,Z1382⟩,⟨(R u109 Z2313 109),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3078 u64 64)⟩,⟨⟨Z565,(R (R Z5133 u14 14) u78 78),Z565,Z565⟩,⟨(R (R Z1619 u87 87) u93 93),Z6942,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u49 Z2527 49),(R (R Z7650 u88 88) u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3378⟩,⟨⟨(R Z932 u81 81),Z5309,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u45 Z1892 45),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2713 113),Z7844,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4905 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1219,Z5828,Z1219,Z1219⟩,⟨(R u42 (R Z2176 u41 41) 42),(R Z7375 u16 16),(R u42 (R Z2176 u41 41) 42),(R u42 (R Z2176 u41 41) 42)⟩,(R (R Z2892 u88 88) u128 128)⟩,⟨⟨(R Z352 u87 87),(R (R Z5071 u14 14) u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1416,(R Z6738 u92 92),Z1416,Z1416⟩,⟨(R u45 (R u42 Z2330 42) 45),(R Z7526 u92 92),(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u45 Z631 45),(R (R Z5161 u14 14) u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z6975 u88 88),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨Z2574,(R Z7683 u88 88),Z2574,Z2574⟩,Z3467⟩,⟨⟨Z990,(R (R Z5419 u23 23) u87 87),Z990,Z990⟩,⟨Z1967,(R Z7218 u30 30),Z1967,Z1967⟩,Z2757,Z3708⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4936,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1304 u81 81),Z6218,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u107 Z2233 107),Z7406,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2979⟩,⟨⟨(R (R u72 Z405 72) u88 88),(R (R Z5090 u14 14) u78 78),(R (R u72 Z405 72) u88 88),(R (R u72 Z405 72) u88 88)⟩,⟨Z1432,(R (R Z6820 u30 30) u88 88),Z1432,Z1432⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7584,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3205 u128 128)⟩,⟨⟨Z767,(R (R Z5184 u14 14) u78 78),Z767,Z767⟩,⟨(R u107 Z1818 107),(R Z7003 u30 30),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2647,(R (R Z7734 u30 30) u92 92),Z2647,Z2647⟩,Z3525⟩,⟨⟨Z1006,(R (R Z5529 u23 23) u87 87),Z1006,Z1006⟩,⟨Z1996,(R Z7253 u92 92),Z1996,Z1996⟩,Z2778,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3825,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1095,(R (R Z5585 u23 23) u87 87),Z1095,Z1095⟩,⟨Z2061,(R Z7307 u16 16),Z2061,Z2061⟩,Z2830⟩,⟨⟨(R u65 Z227 65),Z4981,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1350,(R Z6452 u88 88),Z1350,Z1350⟩,⟨(R u107 Z2274 107),Z7440,(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u43 Z522 43),(R (R Z5118 u14 14) u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u29 Z1576 29),(R (R Z6916 u64 64) u128 128),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u113 Z2506 113),(R (R Z7632 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3322⟩,⟨⟨(R Z905 u17 17),Z5244,(R Z905 u17 17),(R Z905 u17 17)⟩,⟨Z1876,(R (R (R Z7136 u64 64) u92 92) u128 128),Z1876,Z1876⟩,⟨Z2676,(R (R (R Z7796 u30 30) u64 64) u128 128),Z2676,Z2676⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1131,Z5756,Z1131,Z1131⟩,⟨(R u72 Z2088 72),(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),(R u72 Z2088 72),(R u72 Z2088 72)⟩,Z2859⟩,⟨⟨(R u72 Z285 72),(R (R Z5057 u14 14) u78 78),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1398,Z6624,Z1398,Z1398⟩,⟨(R u109 Z2317 109),(R (R Z7482 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R Z590 u16 16),(R (R Z5137 u14 14) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1623 u87 87),(R Z6949 u92 92),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2531 49),(R (R Z7654 u30 30) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3413⟩,⟨⟨(R (R Z957 u17 17) u23 23),(R (R Z5328 u23 23) u87 87),(R (R Z957 u17 17) u23 23),(R (R Z957 u17 17) u23 23)⟩,⟨(R u109 Z1925 109),(R Z7192 u92 92),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2720 113),(R (R Z7850 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4909 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1225 u8 8) u23 23),Z5872,(R (R Z1225 u8 8) u23 23),(R (R Z1225 u8 8) u23 23)⟩,⟨(R u43 Z2213 43),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u72 Z384 72),(R (R Z5076 u14 14) u78 78),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1420,(R Z6766 u16 16),Z1420,Z1420⟩,⟨(R u45 (R u42 Z2335 42) 45),(R (R Z7556 u64 64) u128 128),(R u45 (R u42 Z2335 42) 45),(R u45 (R u42 Z2335 42) 45)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u109 Z657 109),(R (R Z5165 u14 14) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u42 Z1742 42),(R (R (R Z6981 u64 64) u88 88) u128 128),(R u42 Z1742 42),(R u42 Z1742 42)⟩,⟨(R u113 Z2602 113),(R (R Z7688 u30 30) u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3493⟩,⟨⟨Z994,Z5434,Z994,Z994⟩,⟨Z1981,(R Z7227 u88 88),Z1981,Z1981⟩,Z2762,Z3715⟩⟩,⟨⟨⟨(R u72 Z178 72),Z4942,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1310,(R (R (R Z6290 u16 16) u64 64) u128 128),Z1310,Z1310⟩,⟨(R u107 Z2238 107),(R Z7413 u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2990⟩,⟨⟨(R u65 Z440 65),(R (R Z5098 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1477 29),(R Z6840 u92 92),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2457 u16 16),(R Z7593 u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3209⟩,⟨⟨Z775,(R (R Z5188 u14 14) u78 78),Z775,Z775⟩,⟨(R Z1833 u97 97),(R (R Z7015 u64 64) u128 128),(R Z1833 u97 97),(R Z1833 u97 97)⟩,⟨Z2653,(R (R (R Z7747 u64 64) u92 92) u128 128),Z2653,Z2653⟩,Z3550⟩,⟨⟨Z1018,(R (R Z5551 u23 23) u87 87),Z1018,Z1018⟩,⟨Z2028,(R Z7263 u30 30),Z2028,Z2028⟩,Z2782,Z3764⟩⟩⟩,⟨⟨⟨⟨Z35,Z3854,Z35,Z35⟩,⟨Z1101,Z5595,Z1101,Z1101⟩,⟨Z2076,(R (R Z7322 u16 16) u92 92),Z2076,Z2076⟩,(R Z2837 u87 87)⟩,⟨⟨(R u65 Z237 65),Z4992,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1355 u92 92),(R Z6476 u88 88),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2278 107),(R Z7447 u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u107 Z545 107),(R (R Z5123 u14 14) u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u29 Z1584 29),(R (R Z6923 u16 16) u30 30),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u113 Z2512 113),(R Z7639 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3351⟩,⟨⟨Z920,Z5251,Z920,Z920⟩,⟨Z1882,(R Z7175 u16 16),Z1882,Z1882⟩,⟨Z2680,Z7819,Z2680,Z2680⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1142 u88 88),Z5760,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2092,(R (R (R Z7353 u16 16) u30 30) u92 92),Z2092,Z2092⟩,Z2869⟩,⟨⟨Z300,(R (R Z5061 u14 14) u78 78),Z300,Z300⟩,⟨(R Z1407 u92 92),Z6694,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2322 109),(R (R Z7500 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨Z604,(R (R Z5152 u14 14) u78 78),Z604,Z604⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z6961 u92 92),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2551 113),(R (R (R (R Z7659 u30 30) u64 64) u88 88) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3434⟩,⟨⟨Z970,Z5342,Z970,Z970⟩,⟨(R Z1939 u97 97),(R (R Z7201 u64 64) u128 128),(R Z1939 u97 97),(R Z1939 u97 97)⟩,Z2734,Z3677⟩⟩,⟨⟨⟨Z141,(R (R Z4914 u14 14) u78 78),Z141,Z141⟩,⟨Z1258,(R Z6062 u92 92),Z1258,Z1258⟩,⟨(R u43 Z2224 43),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2947⟩,⟨⟨(R u72 Z392 72),(R (R Z5081 u14 14) u78 78),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1424,(R Z6781 u88 88),Z1424,Z1424⟩,⟨(R u109 Z2363 109),(R (R Z7568 u88 88) u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R Z747 u16 16),(R (R Z5170 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1779 u97 97) u106 106),Z6988,(R (R Z1779 u97 97) u106 106),(R (R Z1779 u97 97) u106 106)⟩,⟨(R u113 Z2612 113),(R (R (R Z7696 u64 64) u92 92) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3500⟩,⟨⟨Z998,(R (R Z5516 u23 23) u87 87),Z998,Z998⟩,⟨Z1988,(R Z7234 u88 88),Z1988,Z1988⟩,Z2770,Z3721⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4954,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1317,Z6306,Z1317,Z1317⟩,⟨Z2242,(R (R Z7422 u64 64) u128 128),Z2242,Z2242⟩,(R Z2997 u106 106)⟩,⟨⟨Z459,(R (R (R (R Z5103 u14 14) u23 23) u78 78) u87 87),Z459,Z459⟩,⟨(R (R u29 Z1491 29) u30 30),(R (R Z6868 u64 64) u128 128),(R (R u29 Z1491 29) u30 30),(R (R u29 Z1491 29) u30 30)⟩,⟨Z2479,(R Z7600 u30 30),Z2479,Z2479⟩,(R Z3234 u64 64)⟩,⟨⟨Z810,(R (R Z5192 u14 14) u78 78),Z810,Z810⟩,⟨Z1850,(R (R Z7033 u64 64) u128 128),Z1850,Z1850⟩,⟨Z2661,(R Z7759 u92 92),Z2661,Z2661⟩,Z3570⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R (R Z5558 u23 23) u87 87),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2043,Z7272,Z2043,Z2043⟩,Z2786,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3800,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1065 u17 17) u23 23),(R (R Z5577 u23 23) u87 87),(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,⟨Z2050,(R Z7294 u16 16),Z2050,Z2050⟩,(R Z2810 u23 23)⟩,⟨⟨Z194,(R (R Z4967 u23 23) u87 87),Z194,Z194⟩,⟨(R Z1330 u30 30),Z6334,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u43 Z2247 43),(R Z7429 u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u43 Z3011 43)⟩,⟨⟨(R Z506 u78 78),(R (R (R (R Z5110 u14 14) u23 23) u78 78) u87 87),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1566 u78 78) u93 93),Z6903,(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R Z2486 u128 128),(R (R Z7617 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u72 Z821 72),(R (R Z5223 u23 23) u87 87),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1859,(R (R (R Z7067 u16 16) u64 64) u128 128),Z1859,Z1859⟩,⟨Z2667,(R Z7772 u30 30),Z2667,Z2667⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3862,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1111,Z5648,Z1111,Z1111⟩,⟨Z2081,(R Z7330 u16 16),Z2081,Z2081⟩,Z2843⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z5024,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1361,(R (R Z6532 u64 64) u128 128),Z1361,Z1361⟩,⟨(R u45 Z2310 45),(R Z7456 u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u107 Z556 107),(R (R Z5129 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1605,Z6935,Z1605,Z1605⟩,⟨(R u49 Z2524 49),(R (R Z7646 u88 88) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3372⟩,⟨⟨Z926,Z5293,Z926,Z926⟩,⟨Z1888,(R Z7183 u16 16),Z1888,Z1888⟩,⟨(R u49 Z2694 49),Z7833,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3885,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1212,Z5785,Z1212,Z1212⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7362 u16 16) u30 30),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z2889 u88 88)⟩,⟨⟨(R u72 Z331 72),(R (R Z5068 u14 14) u78 78),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1412,(R Z6722 u30 30),Z1412,Z1412⟩,⟨(R u109 Z2327 109),(R (R (R Z7511 u64 64) u88 88) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z615 u92 92),(R (R Z5157 u14 14) u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1654,(R Z6971 u88 88),Z1654,Z1654⟩,⟨(R u113 Z2556 113),(R (R (R Z7677 u64 64) u88 88) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3463⟩,⟨⟨(R Z986 u81 81),Z5379,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1962,(R Z7215 u88 88),Z1962,Z1962⟩,Z2754,Z3688⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4920 u14 14) u78 78),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1296,(R (R Z6100 u64 64) u128 128),Z1296,Z1296⟩,⟨(R u107 Z2229 107),(R Z7399 u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u42 Z2965 42)⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R Z5087 u14 14) u78 78),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1429,Z6801,Z1429,Z1429⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7578 u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3202⟩,⟨⟨Z755,(R (R Z5176 u14 14) u78 78),Z755,Z755⟩,⟨(R u43 Z1792 43),(R Z6999 u92 92),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2628,Z7728,Z2628,Z2628⟩,Z3519⟩,⟨⟨Z1003,(R (R Z5525 u23 23) u87 87),Z1003,Z1003⟩,⟨Z1993,Z7246,Z1993,Z1993⟩,Z2775,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3816,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1091 u81 81) u87 87),(R (R Z5581 u23 23) u87 87),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨Z2055,(R Z7303 u16 16),Z2055,Z2055⟩,Z2819⟩,⟨⟨(R u65 Z221 65),(R (R Z4976 u23 23) u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1341,(R Z6416 u30 30),Z1341,Z1341⟩,⟨(R u43 Z2251 43),(R Z7434 u92 92),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u107 Z3031 107)⟩,⟨⟨(R (R Z511 u78 78) u106 106),(R (R (R (R Z5114 u14 14) u23 23) u78 78) u87 87),(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨Z1572,Z6913,Z1572,Z1572⟩,⟨(R u49 Z2495 49),Z7628,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3263⟩,⟨⟨Z883,(R (R Z5233 u23 23) u87 87),Z883,Z883⟩,⟨Z1866,(R (R Z7108 u88 88) u92 92),Z1866,Z1866⟩,⟨Z2673,(R (R (R Z7790 u30 30) u64 64) u128 128),Z2673,Z2673⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1128,Z5679,Z1128,Z1128⟩,⟨(R u72 Z2085 72),(R (R Z7338 u16 16) u88 88),(R u72 Z2085 72),(R u72 Z2085 72)⟩,Z2852⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z5037,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1383,(R (R (R Z6568 u64 64) u92 92) u128 128),Z1383,Z1383⟩,⟨(R u109 Z2314 109),Z7466,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3080⟩,⟨⟨Z568,(R (R Z5134 u14 14) u78 78),Z568,Z568⟩,⟨(R (R Z1620 u87 87) u93 93),Z6944,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u49 Z2528 49),(R (R (R (R Z7651 u64 64) u88 88) u92 92) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3380⟩,⟨⟨(R Z933 u81 81),Z5310,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u45 Z1899 45),Z7189,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2714 113),(R (R Z7845 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4906 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1222 u8 8) u23 23),Z5864,(R (R Z1222 u8 8) u23 23),(R (R Z1222 u8 8) u23 23)⟩,⟨(R u42 (R Z2177 u41 41) 42),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u42 (R Z2177 u41 41) 42),(R u42 (R Z2177 u41 41) 42)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u72 Z380 72),(R (R Z5072 u14 14) u78 78),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1417,Z6750,Z1417,Z1417⟩,⟨(R u45 Z2331 45),(R (R (R Z7530 u64 64) u92 92) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u45 Z633 45),(R (R Z5162 u14 14) u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(R Z6976 u88 88),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2576 49),(R (R (R Z7684 u64 64) u88 88) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3488⟩,⟨⟨Z991,(R (R Z5421 u23 23) u87 87),Z991,Z991⟩,⟨Z1972,Z7223,Z1972,Z1972⟩,Z2758,Z3710⟩⟩,⟨⟨⟨Z175,(R (R Z4938 u23 23) u87 87),Z175,Z175⟩,⟨(R (R Z1305 u81 81) u93 93),(R Z6236 u16 16),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨(R u107 Z2234 107),(R (R Z7410 u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2983⟩,⟨⟨(R u1 Z414 1),(R (R Z5093 u14 14) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1433,(R Z6824 u88 88),Z1433,Z1433⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7586,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3206 u128 128)⟩,⟨⟨Z772,(R (R Z5185 u14 14) u78 78),Z772,Z772⟩,⟨(R u107 Z1819 107),(R Z7005 u30 30),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2648,(R (R Z7737 u30 30) u92 92),Z2648,Z2648⟩,Z3545⟩,⟨⟨Z1007,(R (R Z5531 u23 23) u87 87),Z1007,Z1007⟩,⟨Z2006,(R Z7254 u92 92),Z2006,Z2006⟩,Z2779,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3826,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1096,(R (R Z5586 u23 23) u87 87),Z1096,Z1096⟩,⟨Z2063,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2063,Z2063⟩,Z2834⟩,⟨⟨(R u65 Z231 65),Z4982,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1351,(R (R Z6454 u88 88) u92 92),Z1351,Z1351⟩,⟨(R u107 Z2275 107),Z7442,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u43 Z525 43),(R (R Z5119 u14 14) u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1578,(R Z6917 u16 16),Z1578,Z1578⟩,⟨(R u113 Z2507 113),(R (R Z7633 u88 88) u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3325⟩,⟨⟨(R Z906 u17 17),Z5248,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1877,(R (R (R Z7144 u30 30) u64 64) u128 128),Z1877,Z1877⟩,⟨Z2677,(R (R Z7807 u64 64) u128 128),Z2677,Z2677⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3876,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1138,Z5757,Z1138,Z1138⟩,⟨Z2089,(R (R Z7343 u16 16) u92 92),Z2089,Z2089⟩,(R Z2864 u64 64)⟩,⟨⟨(R u72 Z286 72),(R (R Z5058 u14 14) u78 78),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1399,(R (R Z6626 u64 64) u128 128),Z1399,Z1399⟩,⟨(R u109 Z2319 109),Z7484,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨Z592,(R (R Z5148 u14 14) u78 78),Z592,Z592⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R Z6958 u64 64) u128 128),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u49 Z2532 49),(R (R Z7655 u30 30) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3417⟩,⟨⟨(R (R Z958 u17 17) u23 23),(R (R Z5335 u23 23) u87 87),(R (R Z958 u17 17) u23 23),(R (R Z958 u17 17) u23 23)⟩,⟨(R u109 Z1930 109),(R Z7193 u30 30),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2725 113),(R (R Z7851 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4911 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1227 u8 8),Z6034,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u43 Z2214 43),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u72 Z386 72),(R (R Z5078 u14 14) u78 78),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1421,(R Z6775 u16 16),Z1421,Z1421⟩,⟨(R u45 Z2337 45),(R (R Z7560 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u109 Z659 109),(R (R Z5167 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1743,(R Z6982 u92 92),Z1743,Z1743⟩,⟨(R u113 Z2603 113),(R Z7691 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3495⟩,⟨⟨Z995,Z5435,Z995,Z995⟩,⟨Z1982,(R (R Z7228 u88 88) u92 92),Z1982,Z1982⟩,Z2763,Z3716⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4943,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1311,Z6300,Z1311,Z1311⟩,⟨(R u107 Z2239 107),(R Z7414 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2994⟩,⟨⟨(R u65 Z446 65),(R (R Z5099 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1480 29),(R Z6843 u92 92),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7595 u92 92),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3210 u128 128)⟩,⟨⟨Z776,(R (R Z5189 u14 14) u78 78),Z776,Z776⟩,⟨Z1837,(R (R Z7021 u64 64) u128 128),Z1837,Z1837⟩,⟨Z2654,(R (R (R Z7753 u64 64) u92 92) u128 128),Z2654,Z2654⟩,Z3553⟩,⟨⟨Z1019,(R (R Z5552 u23 23) u87 87),Z1019,Z1019⟩,⟨Z2032,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2032,Z2032⟩,Z2783,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3858,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1102,Z5614,Z1102,Z1102⟩,⟨Z2077,(R (R Z7323 u16 16) u30 30),Z2077,Z2077⟩,(R Z2838 u87 87)⟩,⟨⟨(R u65 Z239 65),Z4999,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1356 u92 92),(R Z6486 u88 88),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R Z2294 u106 106),(R Z7448 u92 92),(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3052⟩,⟨⟨(R u107 Z547 107),(R (R Z5124 u14 14) u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u29 Z1585 29),(R Z6928 u16 16),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u113 Z2515 113),(R Z7641 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3352⟩,⟨⟨Z921,Z5276,Z921,Z921⟩,⟨Z1884,(R (R Z7176 u16 16) u88 88),Z1884,Z1884⟩,⟨Z2681,(R (R Z7822 u64 64) u128 128),Z2681,Z2681⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1143 u88 88),Z5767,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u72 Z2093 72),(R (R Z7354 u16 16) u92 92),(R u72 Z2093 72),(R u72 Z2093 72)⟩,Z2872⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R (R Z5063 u14 14) u78 78),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R Z1408 u92 92),(R (R Z6712 u64 64) u128 128),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2323 109),(R (R Z7502 u88 88) u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3105⟩,⟨⟨Z606,(R (R Z5153 u14 14) u78 78),Z606,Z606⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z6962 u30 30),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2552 113),(R Z7662 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3437⟩,⟨⟨Z971,Z5347,Z971,Z971⟩,⟨Z1943,(R Z7205 u92 92),Z1943,Z1943⟩,Z2746,Z3680⟩⟩,⟨⟨⟨Z161,(R (R Z4916 u14 14) u78 78),Z161,Z161⟩,⟨(R Z1278 u17 17),(R Z6068 u30 30),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R u43 (R Z2225 u41 41) 43),(R Z7392 u16 16),(R u43 (R Z2225 u41 41) 43),(R u43 (R Z2225 u41 41) 43)⟩,(R u42 Z2952 42)⟩,⟨⟨(R u72 Z394 72),(R (R Z5083 u14 14) u78 78),(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1425,Z6788,Z1425,Z1425⟩,⟨(R (R Z2381 u78 78) u106 106),(R (R Z7569 u30 30) u88 88),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,Z3189⟩,⟨⟨(R Z748 u16 16),(R (R Z5171 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1780 u97 97),(R (R Z6991 u64 64) u128 128),(R Z1780 u97 97),(R Z1780 u97 97)⟩,⟨(R u113 Z2613 113),(R Z7697 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3501⟩,⟨⟨Z999,(R (R Z5518 u23 23) u87 87),Z999,Z999⟩,⟨Z1989,(R Z7236 u88 88),Z1989,Z1989⟩,Z2771,Z3722⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4958,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1321,(R Z6310 u92 92),Z1321,Z1321⟩,⟨(R u43 (R u42 Z2243 42) 43),(R Z7423 u88 88),(R u43 (R u42 Z2243 42) 43),(R u43 (R u42 Z2243 42) 43)⟩,(R Z2998 u106 106)⟩,⟨⟨(R u42 Z475 42),(R (R (R (R Z5105 u14 14) u23 23) u78 78) u87 87),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1556,(R (R Z6883 u64 64) u128 128),Z1556,Z1556⟩,⟨(R Z2482 u128 128),(R Z7601 u30 30),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u72 Z811 72),(R (R Z5194 u23 23) u87 87),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1852,(R (R Z7035 u64 64) u128 128),Z1852,Z1852⟩,⟨Z2662,(R (R (R Z7762 u64 64) u92 92) u128 128),Z2662,Z2662⟩,Z3572⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R (R Z5559 u23 23) u87 87),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2044,(R (R Z7277 u64 64) u128 128),Z2044,Z2044⟩,Z2787,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3810,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1078,(R (R Z5578 u23 23) u87 87),Z1078,Z1078⟩,⟨Z2051,(R (R Z7295 u16 16) u88 88),Z2051,Z2051⟩,Z2815⟩,⟨⟨(R u1 Z195 1),(R (R Z4970 u23 23) u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1338,Z6336,Z1338,Z1338⟩,⟨(R u43 Z2248 43),(R Z7430 u88 88),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u43 Z3016 43)⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R (R (R (R Z5111 u14 14) u23 23) u78 78) u87 87),(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨(R (R Z1568 u78 78) u93 93),Z6904,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u49 Z2490 49),(R (R Z7622 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3260 u128 128)⟩,⟨⟨Z822,(R (R Z5225 u23 23) u87 87),Z822,Z822⟩,⟨Z1861,(R Z7083 u88 88),Z1861,Z1861⟩,⟨Z2669,(R (R (R Z7775 u30 30) u64 64) u128 128),Z2669,Z2669⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3863,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1114,Z5663,Z1114,Z1114⟩,⟨(R u72 Z2082 72),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u72 Z2082 72),(R u72 Z2082 72)⟩,Z2844⟩,⟨⟨(R Z270 u8 8),Z5031,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1362,(R Z6552 u92 92),Z1362,Z1362⟩,⟨(R u45 Z2311 45),(R Z7457 u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3076⟩,⟨⟨(R u107 Z557 107),(R (R Z5130 u14 14) u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1608,(R Z6936 u92 92),Z1608,Z1608⟩,⟨(R u49 Z2525 49),(R (R Z7647 u88 88) u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3373⟩,⟨⟨(R Z930 u81 81),Z5294,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1889,(R Z7184 u16 16),Z1889,Z1889⟩,⟨(R u113 Z2708 113),(R (R Z7836 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3886,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1214,Z5787,Z1214,Z1214⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7366 u16 16) u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R (R Z2890 u88 88) u128 128)⟩,⟨⟨(R u72 Z333 72),(R (R Z5069 u14 14) u78 78),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1414,Z6734,Z1414,Z1414⟩,⟨(R u109 Z2328 109),(R Z7523 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u109 Z3134 109)⟩,⟨⟨(R Z616 u92 92),(R (R Z5158 u14 14) u78 78),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R (R Z1672 u88 88) u92 92),(R (R Z6972 u88 88) u92 92),(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R u113 Z2557 113),(R Z7680 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3464⟩,⟨⟨(R (R Z988 u81 81) u87 87),Z5381,(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z1964,Z7216,Z1964,Z1964⟩,Z2755,Z3694⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4922,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R (R Z1301 u81 81) u93 93),Z6176,(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨(R u107 Z2230 107),(R Z7401 u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2973⟩,⟨⟨(R (R u72 Z403 72) u88 88),(R (R (R (R Z5088 u14 14) u23 23) u78 78) u87 87),(R (R u72 Z403 72) u88 88),(R (R u72 Z403 72) u88 88)⟩,⟨Z1430,(R Z6809 u30 30),Z1430,Z1430⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7579 u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3203⟩,⟨⟨Z756,(R (R Z5177 u14 14) u78 78),Z756,Z756⟩,⟨(R u43 Z1793 43),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2645,(R (R Z7729 u64 64) u128 128),Z2645,Z2645⟩,Z3521⟩,⟨⟨Z1004,(R (R Z5527 u23 23) u87 87),Z1004,Z1004⟩,⟨Z1994,(R (R Z7247 u64 64) u128 128),Z1994,Z1994⟩,Z2776,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3817,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1093 u81 81) u93 93),(R (R Z5583 u23 23) u87 87),(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨Z2057,(R Z7305 u16 16),Z2057,Z2057⟩,Z2821⟩,⟨⟨(R u65 Z225 65),(R (R Z4977 u23 23) u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1342,(R (R Z6446 u64 64) u128 128),Z1342,Z1342⟩,⟨(R u43 Z2252 43),Z7436,(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u107 Z3033 107)⟩,⟨⟨Z512,(R (R Z5115 u14 14) u78 78),Z512,Z512⟩,⟨(R u29 Z1573 29),Z6914,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u49 Z2496 49),(R (R Z7629 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3317⟩,⟨⟨Z894,(R (R Z5234 u23 23) u87 87),Z894,Z894⟩,⟨Z1867,(R (R (R Z7117 u64 64) u88 88) u128 128),Z1867,Z1867⟩,⟨Z2674,(R (R (R Z7793 u30 30) u64 64) u128 128),Z2674,Z2674⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3873,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1129,Z5699,Z1129,Z1129⟩,⟨Z2086,(R (R Z7339 u16 16) u88 88),Z2086,Z2086⟩,Z2853⟩,⟨⟨(R u72 Z276 72),Z5048,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1385,(R (R (R Z6598 u30 30) u64 64) u128 128),Z1385,Z1385⟩,⟨(R u109 Z2315 109),(R (R Z7467 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3092⟩,⟨⟨Z579,(R (R Z5135 u14 14) u78 78),Z579,Z579⟩,⟨(R Z1621 u93 93),(R (R Z6945 u64 64) u128 128),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u49 Z2529 49),(R (R Z7652 u30 30) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3382⟩,⟨⟨(R Z934 u81 81),(R (R Z5313 u23 23) u87 87),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u109 Z1918 109),(R Z7190 u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2718 113),(R (R Z7847 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R (R Z4907 u14 14) u23 23) u78 78) u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1223 u23 23),Z5865,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u42 (R Z2178 u41 41) 42),(R Z7377 u16 16),(R u42 (R Z2178 u41 41) 42),(R u42 (R Z2178 u41 41) 42)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u72 Z381 72),(R (R (R (R Z5074 u14 14) u23 23) u78 78) u87 87),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1418,(R Z6754 u92 92),Z1418,Z1418⟩,⟨(R u45 Z2332 45),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5163 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(R Z6978 u88 88),(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2579 49),(R (R (R Z7686 u64 64) u88 88) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3489⟩,⟨⟨Z992,(R (R Z5429 u23 23) u87 87),Z992,Z992⟩,⟨Z1976,Z7225,Z1976,Z1976⟩,Z2759,Z3712⟩⟩,⟨⟨⟨Z176,Z4939,Z176,Z176⟩,⟨Z1307,(R Z6244 u16 16),Z1307,Z1307⟩,⟨(R u107 Z2236 107),(R Z7411 u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2985⟩,⟨⟨(R u65 Z434 65),(R (R Z5094 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1437,(R (R (R Z6828 u64 64) u88 88) u128 128),Z1437,Z1437⟩,⟨Z2435,(R (R Z7587 u64 64) u128 128),Z2435,Z2435⟩,(R Z3207 u128 128)⟩,⟨⟨Z773,(R (R Z5186 u14 14) u78 78),Z773,Z773⟩,⟨(R u107 Z1827 107),(R Z7007 u30 30),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2650,(R (R Z7739 u30 30) u92 92),Z2650,Z2650⟩,Z3546⟩,⟨⟨Z1008,(R (R Z5548 u23 23) u87 87),Z1008,Z1008⟩,⟨Z2017,(R Z7255 u92 92),Z2017,Z2017⟩,Z2780,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3829,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1098,Z5588,Z1098,Z1098⟩,⟨Z2066,(R (R Z7320 u16 16) u88 88),Z2066,Z2066⟩,(R Z2835 u87 87)⟩,⟨⟨(R u65 Z232 65),Z4983,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1352,(R (R Z6456 u88 88) u92 92),Z1352,Z1352⟩,⟨(R u107 Z2276 107),(R (R Z7443 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u43 Z531 43),(R (R Z5120 u14 14) u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1579,(R Z6919 u16 16),Z1579,Z1579⟩,⟨(R u113 Z2508 113),(R (R Z7634 u30 30) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3328⟩,⟨⟨(R Z907 u17 17),Z5249,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1878,(R (R Z7169 u64 64) u128 128),Z1878,Z1878⟩,⟨Z2678,(R (R Z7814 u64 64) u128 128),Z2678,Z2678⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3878,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1139,Z5758,Z1139,Z1139⟩,⟨(R u72 Z2090 72),(R Z7345 u16 16),(R u72 Z2090 72),(R u72 Z2090 72)⟩,(R Z2865 u64 64)⟩,⟨⟨(R u72 Z289 72),(R (R (R (R Z5059 u14 14) u23 23) u78 78) u87 87),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1403,(R (R Z6628 u64 64) u128 128),Z1403,Z1403⟩,⟨(R u109 Z2320 109),(R (R Z7485 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3102 u92 92)⟩,⟨⟨Z593,(R (R Z5149 u14 14) u78 78),Z593,Z593⟩,⟨Z1625,(R Z6959 u88 88),Z1625,Z1625⟩,⟨(R u113 Z2549 113),(R (R Z7656 u30 30) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3432⟩,⟨⟨(R (R Z959 u17 17) u23 23),(R (R Z5337 u23 23) u87 87),(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,⟨(R u109 Z1931 109),Z7198,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2726 113),(R (R Z7852 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4912 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1254,Z6042,Z1254,Z1254⟩,⟨(R u43 Z2221 43),(R Z7388 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z2942⟩,⟨⟨(R u72 Z388 72),(R (R Z5079 u14 14) u78 78),(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1422,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1422,Z1422⟩,⟨(R u109 Z2357 109),(R (R Z7563 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z5168 u14 14) u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R Z1754 u33 33),(R Z6983 u30 30),(R Z1754 u33 33),(R Z1754 u33 33)⟩,⟨(R u113 Z2604 113),(R Z7693 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3496⟩,⟨⟨Z996,Z5440,Z996,Z996⟩,⟨Z1983,(R (R Z7229 u30 30) u88 88),Z1983,Z1983⟩,Z2764,Z3718⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4949,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1315,(R Z6302 u88 88),Z1315,Z1315⟩,⟨(R u107 Z2240 107),Z7419,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z2995 u106 106)⟩,⟨⟨(R u65 Z449 65),(R (R Z5101 u14 14) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R u29 Z1489 29) u30 30),(R (R (R Z6847 u64 64) u92 92) u128 128),(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7596 u64 64) u92 92) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3211⟩,⟨⟨(R u72 Z808 72),(R (R Z5190 u14 14) u78 78),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1841,(R (R Z7026 u64 64) u128 128),Z1841,Z1841⟩,⟨Z2659,(R Z7754 u92 92),Z2659,Z2659⟩,Z3557⟩,⟨⟨Z1025,(R (R Z5554 u23 23) u87 87),Z1025,Z1025⟩,⟨Z2034,Z7270,Z2034,Z2034⟩,Z2784,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3859,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1105,Z5620,Z1105,Z1105⟩,⟨Z2078,(R Z7325 u16 16),Z2078,Z2078⟩,(R Z2839 u87 87)⟩,⟨⟨Z244,Z5018,Z244,Z244⟩,⟨(R Z1357 u92 92),(R (R (R Z6490 u64 64) u88 88) u128 128),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2300 45),(R Z7449 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3067⟩,⟨⟨(R u107 Z548 107),(R (R Z5125 u14 14) u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u29 Z1588 29),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R (R Z7642 u64 64) u88 88) u128 128),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3353⟩,⟨⟨Z922,Z5278,Z922,Z922⟩,⟨Z1885,(R (R Z7178 u16 16) u92 92),Z1885,Z1885⟩,⟨(R u49 Z2682 49),(R (R Z7826 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1144 u88 88),Z5769,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u72 Z2094 72),(R (R Z7358 u16 16) u92 92),(R u72 Z2094 72),(R u72 Z2094 72)⟩,Z2878⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R (R Z5064 u14 14) u78 78),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R Z1409 u92 92),Z6717,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2324 109),(R Z7504 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u45 Z3108 45)⟩,⟨⟨(R Z612 u92 92),(R (R Z5154 u14 14) u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z6967,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2553 113),(R (R (R Z7666 u64 64) u88 88) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3439⟩,⟨⟨(R (R Z983 u81 81) u87 87),Z5349,(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨Z1955,Z7208,Z1955,Z1955⟩,Z2748,Z3682⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4917 u14 14) u78 78),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1283,Z6094,Z1283,Z1283⟩,⟨(R u107 Z2226 107),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u42 Z2958 42)⟩,⟨⟨(R u72 Z397 72),(R (R Z5084 u14 14) u78 78),(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1426,(R (R Z6792 u64 64) u128 128),Z1426,Z1426⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7574 u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3191⟩,⟨⟨(R Z749 u16 16),(R (R Z5173 u14 14) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1781 u97 97) u106 106),(R (R Z6992 u30 30) u92 92),(R (R Z1781 u97 97) u106 106),(R (R Z1781 u97 97) u106 106)⟩,⟨(R u113 Z2614 113),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3505⟩,⟨⟨Z1000,(R (R Z5522 u23 23) u87 87),Z1000,Z1000⟩,⟨Z1990,(R (R (R Z7237 u64 64) u88 88) u128 128),Z1990,Z1990⟩,Z2772,Z3733⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4962,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1322,(R Z6312 u92 92),Z1322,Z1322⟩,⟨(R u43 (R u42 Z2244 42) 43),(R (R Z7424 u88 88) u92 92),(R u43 (R u42 Z2244 42) 43),(R u43 (R u42 Z2244 42) 43)⟩,Z2999⟩,⟨⟨(R Z480 u14 14),(R (R (R (R Z5106 u14 14) u23 23) u78 78) u87 87),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1558,Z6884,Z1558,Z1558⟩,⟨Z2483,(R Z7603 u30 30),Z2483,Z2483⟩,(R Z3236 u64 64)⟩,⟨⟨(R u72 Z812 72),Z5207,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1853,(R (R Z7036 u64 64) u128 128),Z1853,Z1853⟩,⟨Z2663,(R (R (R Z7765 u64 64) u92 92) u128 128),Z2663,Z2663⟩,Z3574⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R (R Z5563 u23 23) u87 87),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2046,Z7288,Z2046,Z2046⟩,Z2789,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3811,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R Z1089 u81 81) u87 87) u93 93),(R (R Z5579 u23 23) u87 87),(R (R (R Z1089 u81 81) u87 87) u93 93),(R (R (R Z1089 u81 81) u87 87) u93 93)⟩,⟨Z2052,(R Z7296 u16 16),Z2052,Z2052⟩,Z2816⟩,⟨⟨(R u1 Z200 1),(R (R Z4971 u23 23) u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1339,Z6342,Z1339,Z1339⟩,⟨(R u43 Z2249 43),(R Z7432 u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u43 Z3018 43)⟩,⟨⟨(R (R Z508 u78 78) u106 106),(R (R (R (R Z5112 u14 14) u23 23) u78 78) u87 87),(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨(R (R Z1569 u78 78) u93 93),(R Z6905 u88 88),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u49 Z2491 49),Z7625,(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u72 Z823 72),(R (R Z5230 u23 23) u87 87),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1862,(R Z7085 u92 92),Z1862,Z1862⟩,⟨Z2671,(R (R (R Z7781 u30 30) u64 64) u128 128),Z2671,Z2671⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3864,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1126,Z5669,Z1126,Z1126⟩,⟨Z2083,(R (R (R Z7333 u16 16) u88 88) u92 92),Z2083,Z2083⟩,Z2847⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z5032,(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨Z1381,(R Z6554 u92 92),Z1381,Z1381⟩,⟨(R u45 (R Z2312 u41 41) 45),(R Z7459 u30 30),(R u45 (R Z2312 u41 41) 45),(R u45 (R Z2312 u41 41) 45)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u107 Z558 107),(R (R Z5131 u14 14) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1617,(R Z6937 u30 30),Z1617,Z1617⟩,⟨(R u49 Z2526 49),(R (R Z7648 u88 88) u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3375⟩,⟨⟨(R Z931 u81 81),Z5303,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1890,(R Z7186 u16 16),Z1890,Z1890⟩,⟨(R u113 Z2712 113),(R (R Z7839 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4904 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1216,Z5807,Z1216,Z1216⟩,⟨(R u42 Z2175 42),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u42 Z2175 42),(R u42 Z2175 42)⟩,(R (R Z2891 u88 88) u128 128)⟩,⟨⟨(R u72 Z335 72),(R (R Z5070 u14 14) u78 78),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1415,(R Z6736 u88 88),Z1415,Z1415⟩,⟨Z2329,(R Z7525 u92 92),Z2329,Z2329⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z617 u92 92),(R (R Z5160 u14 14) u78 78),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R Z6973 u30 30) u88 88),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2558 113),(R (R (R Z7681 u64 64) u88 88) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3465⟩,⟨⟨Z989,(R (R Z5418 u23 23) u87 87),Z989,Z989⟩,⟨Z1965,(R Z7217 u92 92),Z1965,Z1965⟩,Z2756,Z3707⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4934,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R (R Z1302 u81 81) u93 93),(R Z6186 u88 88),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨(R u107 Z2232 107),Z7405,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2976⟩,⟨⟨(R (R u72 Z404 72) u88 88),(R (R Z5089 u14 14) u78 78),(R (R u72 Z404 72) u88 88),(R (R u72 Z404 72) u88 88)⟩,⟨Z1431,(R (R Z6819 u88 88) u92 92),Z1431,Z1431⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7580,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3204⟩,⟨⟨Z758,(R (R Z5183 u14 14) u78 78),Z758,Z758⟩,⟨(R u107 Z1815 107),(R Z7002 u30 30),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2646,(R (R Z7732 u64 64) u128 128),Z2646,Z2646⟩,Z3524⟩,⟨⟨Z1005,(R (R Z5528 u23 23) u87 87),Z1005,Z1005⟩,⟨Z1995,(R (R Z7248 u30 30) u92 92),Z1995,Z1995⟩,Z2777,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1094 u81 81) u87 87) u93 93),(R (R Z5584 u23 23) u87 87),(R (R (R Z1094 u81 81) u87 87) u93 93),(R (R (R Z1094 u81 81) u87 87) u93 93)⟩,⟨Z2060,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2060,Z2060⟩,Z2827⟩,⟨⟨(R u65 Z226 65),Z4979,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1343,(R (R Z6448 u64 64) u128 128),Z1343,Z1343⟩,⟨(R u107 Z2273 107),Z7437,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u43 Z519 43),(R (R Z5117 u14 14) u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u29 Z1575 29),Z6915,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7631 u64 64) u128 128),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3318⟩,⟨⟨(R Z904 u17 17),Z5235,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1875,(R Z7134 u92 92),Z1875,Z1875⟩,⟨Z2675,(R (R (R Z7795 u30 30) u64 64) u128 128),Z2675,Z2675⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1130,Z5754,Z1130,Z1130⟩,⟨Z2087,(R (R Z7340 u16 16) u88 88),Z2087,Z2087⟩,Z2856⟩,⟨⟨(R u72 Z277 72),Z5052,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1397,(R (R (R Z6600 u30 30) u64 64) u128 128),Z1397,Z1397⟩,⟨(R u109 Z2316 109),(R (R Z7473 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3099 u128 128)⟩,⟨⟨(R Z588 u16 16),(R (R Z5136 u14 14) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1622 u87 87) u93 93),(R Z6947 u88 88),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u49 Z2530 49),(R (R Z7653 u30 30) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3388⟩,⟨⟨Z936,(R (R Z5327 u23 23) u87 87),Z936,Z936⟩,⟨(R u109 Z1924 109),Z7191,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2719 113),(R (R Z7848 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4908 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1224 u8 8) u23 23),Z5869,(R (R Z1224 u8 8) u23 23),(R (R Z1224 u8 8) u23 23)⟩,⟨(R u43 Z2212 43),(R Z7379 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u72 Z383 72),(R (R Z5075 u14 14) u78 78),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1419,Z6761,Z1419,Z1419⟩,⟨(R u45 (R u42 Z2334 42) 45),(R (R Z7551 u64 64) u128 128),(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,Z3158⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z5164 u14 14) u78 78),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1731,(R Z6980 u88 88),Z1731,Z1731⟩,⟨(R u49 Z2588 49),(R (R (R Z7687 u64 64) u88 88) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3491⟩,⟨⟨Z993,(R (R Z5430 u23 23) u87 87),Z993,Z993⟩,⟨Z1979,(R (R Z7226 u64 64) u128 128),Z1979,Z1979⟩,Z2760,Z3713⟩⟩,⟨⟨⟨Z177,Z4940,Z177,Z177⟩,⟨Z1309,(R (R Z6248 u16 16) u88 88),Z1309,Z1309⟩,⟨(R u107 Z2237 107),Z7412,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z2987⟩,⟨⟨(R u65 Z437 65),(R (R Z5097 u14 14) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1438,(R Z6830 u30 30),Z1438,Z1438⟩,⟨(R Z2456 u64 64),(R (R Z7588 u30 30) u92 92),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R Z3208 u128 128)⟩,⟨⟨Z774,(R (R Z5187 u14 14) u78 78),Z774,Z774⟩,⟨(R u107 Z1828 107),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2651,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z2651,Z2651⟩,Z3547⟩,⟨⟨Z1009,(R (R Z5550 u23 23) u87 87),Z1009,Z1009⟩,⟨Z2018,(R (R (R Z7256 u64 64) u92 92) u128 128),Z2018,Z2018⟩,Z2781,Z3763⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3830,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1099,Z5593,Z1099,Z1099⟩,⟨(R Z2072 u8 8),(R Z7321 u16 16),(R Z2072 u8 8),(R Z2072 u8 8)⟩,(R Z2836 u87 87)⟩,⟨⟨(R u65 Z233 65),Z4988,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1353,(R (R Z6460 u30 30) u88 88),Z1353,Z1353⟩,⟨(R u107 Z2277 107),(R (R Z7444 u30 30) u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u107 Z542 107),(R (R Z5122 u14 14) u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1582,(R (R Z6920 u16 16) u88 88),Z1582,Z1582⟩,⟨(R u113 Z2511 113),(R Z7635 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3339⟩,⟨⟨(R Z908 u17 17),Z5250,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1879,(R Z7173 u16 16),Z1879,Z1879⟩,⟨Z2679,Z7818,Z2679,Z2679⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3879,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1140,Z5759,Z1140,Z1140⟩,⟨(R u72 Z2091 72),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u72 Z2091 72),(R u72 Z2091 72)⟩,Z2867⟩,⟨⟨(R Z298 u78 78),(R (R Z5060 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1404,(R (R Z6672 u64 64) u128 128),Z1404,Z1404⟩,⟨(R u109 Z2321 109),(R (R Z7488 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨Z602,(R (R Z5150 u14 14) u78 78),Z602,Z602⟩,⟨Z1630,Z6960,Z1630,Z1630⟩,⟨(R u113 Z2550 113),(R (R Z7658 u30 30) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3433⟩,⟨⟨(R Z960 u17 17),(R (R Z5339 u23 23) u87 87),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u109 Z1936 109),Z7200,(R u109 Z1936 109),(R u109 Z1936 109)⟩,Z2731,Z3675⟩⟩,⟨⟨⟨Z139,(R (R Z4913 u14 14) u78 78),Z139,Z139⟩,⟨(R u29 Z1255 29),Z6044,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u43 Z2222 43),(R Z7389 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2946⟩,⟨⟨(R u72 Z390 72),(R (R Z5080 u14 14) u78 78),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1423,Z6779,Z1423,Z1423⟩,⟨(R u109 Z2358 109),(R Z7567 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3183 u30 30)⟩,⟨⟨Z724,(R (R Z5169 u14 14) u78 78),Z724,Z724⟩,⟨(R (R Z1778 u97 97) u106 106),Z6984,(R (R Z1778 u97 97) u106 106),(R (R Z1778 u97 97) u106 106)⟩,⟨(R u113 Z2605 113),(R Z7695 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3498⟩,⟨⟨Z997,(R (R Z5509 u23 23) u87 87),Z997,Z997⟩,⟨Z1985,(R Z7230 u88 88),Z1985,Z1985⟩,Z2769,Z3719⟩⟩,⟨⟨⟨Z181,(R (R Z4952 u23 23) u87 87),Z181,Z181⟩,⟨Z1316,(R Z6304 u88 88),Z1316,Z1316⟩,⟨(R u107 Z2241 107),Z7421,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z2996 u106 106)⟩,⟨⟨Z455,(R (R (R (R Z5102 u14 14) u23 23) u78 78) u87 87),Z455,Z455⟩,⟨(R (R u29 Z1490 29) u30 30),(R (R (R Z6855 u30 30) u64 64) u128 128),(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7597 u30 30),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3232 u64 64)⟩,⟨⟨Z809,(R (R Z5191 u14 14) u78 78),Z809,Z809⟩,⟨Z1849,(R (R Z7030 u64 64) u128 128),Z1849,Z1849⟩,⟨Z2660,(R Z7755 u92 92),Z2660,Z2660⟩,Z3563⟩,⟨⟨Z1031,(R (R Z5556 u23 23) u87 87),Z1031,Z1031⟩,⟨Z2038,(R (R Z7271 u64 64) u128 128),Z2038,Z2038⟩,Z2785,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3860,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1107,Z5644,Z1107,Z1107⟩,⟨(R u72 Z2079 72),(R Z7327 u16 16),(R u72 Z2079 72),(R u72 Z2079 72)⟩,Z2840⟩,⟨⟨Z247,Z5019,Z247,Z247⟩,⟨(R Z1359 u92 92),(R (R (R Z6492 u64 64) u88 88) u128 128),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2301 45),(R Z7451 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u107 Z551 107),(R (R Z5126 u14 14) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1591,Z6933,Z1591,Z1591⟩,⟨Z2522,(R (R (R Z7643 u30 30) u88 88) u92 92),Z2522,Z2522⟩,Z3357⟩,⟨⟨Z923,Z5280,Z923,Z923⟩,⟨Z1886,(R Z7180 u16 16),Z1886,Z1886⟩,⟨(R u49 Z2687 49),(R (R Z7829 u64 64) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3883,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1145 u88 88),Z5770,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u72 Z2095 72),(R (R Z7360 u16 16) u92 92),(R u72 Z2095 72),(R u72 Z2095 72)⟩,(R Z2887 u128 128)⟩,⟨⟨(R u72 Z328 72),(R (R Z5065 u14 14) u78 78),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R Z1410 u92 92),(R Z6719 u88 88),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2325 109),(R Z7506 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z613,(R (R Z5155 u14 14) u78 78),Z613,Z613⟩,⟨(R (R Z1650 u16 16) u64 64),Z6969,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2554 113),(R Z7667 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3460⟩,⟨⟨(R (R Z984 u81 81) u87 87),Z5353,(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨Z1956,Z7211,Z1956,Z1956⟩,Z2749,Z3683⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4918 u14 14) u78 78),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1284,(R (R Z6098 u64 64) u128 128),Z1284,Z1284⟩,⟨(R u107 Z2227 107),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2959⟩,⟨⟨(R (R u72 Z400 72) u88 88),(R (R Z5085 u14 14) u78 78),(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨Z1427,(R Z6794 u88 88),Z1427,Z1427⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7576 u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3193⟩,⟨⟨Z751,(R (R Z5174 u14 14) u78 78),Z751,Z751⟩,⟨(R (R Z1782 u97 97) u106 106),(R Z6997 u92 92),(R (R Z1782 u97 97) u106 106),(R (R Z1782 u97 97) u106 106)⟩,⟨(R u113 Z2616 113),Z7708,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3506⟩,⟨⟨Z1001,(R (R Z5523 u23 23) u87 87),Z1001,Z1001⟩,⟨Z1991,(R Z7238 u92 92),Z1991,Z1991⟩,Z2773,Z3735⟩⟩,⟨⟨⟨Z187,Z4963,Z187,Z187⟩,⟨Z1323,(R Z6316 u30 30),Z1323,Z1323⟩,⟨(R u43 (R u42 Z2245 42) 43),(R (R Z7425 u30 30) u88 88),(R u43 (R u42 Z2245 42) 43),(R u43 (R u42 Z2245 42) 43)⟩,(R u43 Z3005 43)⟩,⟨⟨Z488,(R (R (R (R Z5107 u14 14) u23 23) u78 78) u87 87),Z488,Z488⟩,⟨Z1560,(R Z6901 u16 16),Z1560,Z1560⟩,⟨(R Z2484 u128 128),(R (R (R Z7604 u30 30) u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3237⟩,⟨⟨Z813,Z5219,Z813,Z813⟩,⟨Z1856,(R Z7043 u92 92),Z1856,Z1856⟩,⟨Z2665,(R (R (R Z7767 u64 64) u92 92) u128 128),Z2665,Z2665⟩,Z3575⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R (R Z5565 u23 23) u87 87),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2047,(R (R Z7289 u64 64) u128 128),Z2047,Z2047⟩,Z2795,Z3795⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26089 ok26089)
