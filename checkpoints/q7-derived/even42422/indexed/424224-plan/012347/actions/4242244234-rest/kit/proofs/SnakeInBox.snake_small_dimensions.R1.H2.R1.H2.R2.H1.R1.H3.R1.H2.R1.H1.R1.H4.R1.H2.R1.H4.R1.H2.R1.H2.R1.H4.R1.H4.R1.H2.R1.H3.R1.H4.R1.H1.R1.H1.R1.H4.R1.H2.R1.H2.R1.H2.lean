import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s32510 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 198961) (lf 34423767088) (lf 3589)) (node (lf 31050257063) (lf 7470651104317456) (lf 31050257063) (lf 31050257063)) (node (lf 8740697655) (lf 7473268081597498) (lf 8740697655) (lf 8740697655)) (node (lf 17209452237978) (lf 16792822511630) (lf 17209452237978) (lf 17209452237978))) (node (node (lf 52761223) (lf 211297) (lf 8177093236006972) (lf 52761223)) (node (lf 8245948290253962) (lf 11566109970462) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 11428729413) (lf 32804538436) (lf 11428729413) (lf 11428729413)) (node (lf 118375) (lf 6485628801799204) (lf 118375) (lf 118375))) (node (node (lf 6581132813) (lf 13424767036446) (lf 6581132813) (lf 6581132813)) (node (lf 16380782791822) (lf 11979769011240) (lf 16380782791822) (lf 16380782791822)) (node (lf 105037) (lf 7331836686534664) (lf 105037) (lf 105037)) (node (lf 62758575) (lf 16377544466470) (lf 62758575) (lf 62758575))) (node (node (lf 29039339656) (lf 13768902611002) (lf 29039339656) (lf 29039339656)) (node (lf 8668436978558118) (lf 7895341231806508) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 7895689420968080) (lf 31703719948) (lf 7895689420968080) (lf 7895689420968080)) (node (lf 67497711) (lf 8316453919946794) (lf 67497711) (lf 67497711)))) (node (node (node (lf 83595) (lf 217399) (lf 8389847395389490) (lf 83595)) (node (lf 7663276583) (lf 7189588442373136) (lf 7663276583) (lf 7663276583)) (node (lf 25954184879) (lf 7895893671979072) (lf 25954184879) (lf 25954184879)) (node (lf 48671) (lf 7329639273875476) (lf 48671) (lf 48671))) (node (node (lf 40705675) (lf 200045) (lf 17624985043006) (lf 40705675)) (node (lf 14645748269) (lf 7893277768440862) (lf 14645748269) (lf 14645748269)) (node (lf 101959) (lf 6624438387743752) (lf 101959) (lf 101959)) (node (lf 12674634408839240) (lf 16377276031012) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 10884489737) (lf 26213937182) (lf 10884489737) (lf 10884489737)) (node (lf 10700453749739536) (lf 7472303592996904) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 31867640517) (lf 14312731057164) (lf 31867640517) (lf 31867640517)) (node (lf 124531) (lf 7331290957248550) (lf 124531) (lf 124531))) (node (node (lf 57750676) (lf 14594751899712) (lf 57750676) (lf 57750676)) (node (lf 50688695) (lf 7261198164197422) (lf 50688695) (lf 50688695)) (node (lf 8600134121530516) (lf 13081949796364) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 131777) (lf 16799272327210) (lf 131777) (lf 131777)))) (node (node (node (lf 39129733) (lf 202053) (lf 9020280684969016) (lf 39129733)) (node (lf 5335924988247821320) (lf 7894100523119632) (lf 5335924988247821320) (lf 5335924988247821320)) (node (lf 8740698673) (lf 15420843147342) (lf 8740698673) (lf 8740698673)) (node (lf 124645) (lf 7330601346556948) (lf 124645) (lf 124645))) (node (node (lf 10611335695) (lf 221561) (lf 9023448223373416) (lf 10611335695)) (node (lf 6589011495) (lf 7050089782607902) (lf 6589011495) (lf 6589011495)) (node (lf 14114132489) (lf 7329775102217224) (lf 14114132489) (lf 14114132489)) (node (lf 62773995) (lf 7331290688813092) (lf 62773995) (lf 62773995))) (node (node (lf 22293011) (lf 13217267744812) (lf 22293011) (lf 22293011)) (node (lf 14968341) (lf 6415536008748076) (lf 14968341) (lf 14968341)) (node (lf 32132404879) (lf 13491046991884) (lf 32132404879) (lf 32132404879)) (node (lf 31780407) (lf 8389845784776742) (lf 31780407) (lf 31780407))) (node (node (lf 25443857) (lf 15420585984076) (lf 25443857) (lf 25443857)) (node (lf 25416263339) (lf 12806281786422) (lf 25416263339) (lf 25416263339)) (node (lf 102039) (lf 16386402865164) (lf 102039) (lf 102039)) (node (lf 206089) (lf 16379960389680) (lf 206089) (lf 206089)))) (node (node (node (lf 39657095) (lf 218447) (lf 16799544433720) (lf 39657095)) (node (lf 87595) (lf 14038132103184) (lf 87595) (lf 87595)) (node (lf 25954187961) (lf 32804522020) (lf 25954187961) (lf 25954187961)) (node (lf 27576901) (lf 16795508449300) (lf 27576901) (lf 27576901))) (node (node (lf 23529856651) (lf 13425300239376) (lf 23529856651) (lf 23529856651)) (node (lf 8468057615) (lf 14177450105886) (lf 8468057615) (lf 8468057615)) (node (lf 7614145052117128) (lf 16791478756360) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 62248621) (lf 16799270754340) (lf 62248621) (lf 62248621))) (node (node (lf 48049811) (lf 13425310200886) (lf 48049811) (lf 48049811)) (node (lf 5588619561984091174) (lf 7260785578898476) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 13040392721) (lf 12667215434764) (lf 13040392721) (lf 13040392721)) (node (lf 63083) (lf 17615036637226) (lf 63083) (lf 63083))) (node (node (lf 5263725831013024772) (lf 6414432739015696) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 96829) (lf 15417621921846) (lf 96829) (lf 96829)) (node (lf 63069) (lf 12663457341454) (lf 63069) (lf 63069)) (node (lf 202021) (lf 14319978842160) (lf 202021) (lf 202021))))) (node (node (node (node (lf 34315) (lf 207153) (lf 16792295075890) (lf 34315)) (node (lf 31052357287) (lf 6415394811697168) (lf 31052357287) (lf 31052357287)) (node (lf 8740695583) (lf 7191381591232576) (lf 8740695583) (lf 8740695583)) (node (lf 49757) (lf 7331837491841038) (lf 49757) (lf 49757))) (node (node (lf 44372613) (lf 218465) (lf 8319479992864828) (lf 44372613)) (node (lf 6588487181) (lf 6767240414255134) (lf 6588487181) (lf 6588487181)) (node (lf 28642218693) (lf 34423809664) (lf 28642218693) (lf 28642218693)) (node (lf 27037223) (lf 8174478674646052) (lf 27037223) (lf 27037223))) (node (node (lf 10876100105) (lf 13426109218846) (lf 10876100105) (lf 10876100105)) (node (lf 8737021481) (lf 7471616398224424) (lf 8737021481) (lf 8737021481)) (node (lf 14649955853) (lf 8317823746088968) (lf 14649955853) (lf 14649955853)) (node (lf 67493609) (lf 8175028698899494) (lf 67493609) (lf 67493609))) (node (node (lf 81563) (lf 14181219474490) (lf 81563) (lf 81563)) (node (lf 8668436843023510) (lf 14179329154092) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 124627) (lf 15966836646924) (lf 124627) (lf 124627)) (node (lf 64872127) (lf 8175853869497386) (lf 64872127) (lf 64872127)))) (node (node (node (lf 6836920372497540) (lf 215355) (lf 9023440975616050) (lf 6836920372497540)) (node (lf 14107824679) (lf 11976547785744) (lf 14107824679) (lf 14107824679)) (node (lf 50691759) (lf 14045648296008) (lf 50691759) (lf 50691759)) (node (lf 30256771280) (lf 16789871283220) (lf 30256771280) (lf 30256771280))) (node (node (lf 53302923) (lf 197999) (lf 9023168513626180) (lf 53302923)) (node (lf 14641547789) (lf 7049402587835422) (lf 14641547789) (lf 14641547789)) (node (lf 54366919) (lf 16787452209160) (lf 54366919) (lf 54366919)) (node (lf 12674634408300584) (lf 6626916047021092) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 27955371144) (lf 13425306530856) (lf 27955371144) (lf 27955371144)) (node (lf 15492627) (lf 7472853348814888) (lf 15492627) (lf 15492627)) (node (lf 16247379040970) (lf 13488899500044) (lf 16247379040970) (lf 16247379040970)) (node (lf 64874163) (lf 16792828803110) (lf 64874163) (lf 64874163))) (node (node (lf 57768084) (lf 25812594752) (lf 57768084) (lf 57768084)) (node (lf 95803) (lf 7262022797924398) (lf 95803) (lf 95803)) (node (lf 45591) (lf 16243057784844) (lf 45591) (lf 45591)) (node (lf 199939) (lf 12668289180720) (lf 199939) (lf 199939)))) (node (node (node (lf 51718789) (lf 213321) (lf 8387374299514936) (lf 51718789)) (node (lf 24874667657) (lf 7261194137665552) (lf 24874667657) (lf 24874667657)) (node (lf 17071673) (lf 28355616776) (lf 17071673) (lf 17071673)) (node (lf 124647) (lf 6627326216400916) (lf 124647) (lf 124647))) (node (node (lf 10615537167) (lf 212349) (lf 9023586199198828) (lf 10615537167)) (node (lf 8468586023) (lf 7894514719031326) (lf 8468586023) (lf 8468586023)) (node (lf 5912387943877871624) (lf 11700577260552) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 65920747) (lf 9020140561659940) (lf 65920747) (lf 65920747))) (node (node (lf 55913107) (lf 14041878648867) (lf 55913107) (lf 55913107)) (node (lf 16020005) (lf 7471067179277356) (lf 16020005) (lf 16020005)) (node (lf 16383207117966) (lf 32792135692) (lf 16383207117966) (lf 16383207117966)) (node (lf 126695) (lf 9023439365003302) (lf 126695) (lf 126695))) (node (node (lf 38679904272) (lf 15420862808142) (lf 38679904272) (lf 38679904272)) (node (lf 33738290859) (lf 7894517940256822) (lf 33738290859) (lf 33738290859)) (node (lf 25473621) (lf 17623895037964) (lf 25473621) (lf 25473621)) (node (lf 203021) (lf 13494268229680) (lf 203021) (lf 203021)))) (node (node (node (lf 52252295) (lf 217429) (lf 7331431348993084) (lf 52252295)) (node (lf 5372023466279846922) (lf 7895887229528080) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 25953925304) (lf 32804525098) (lf 25953925304) (lf 25953925304)) (node (lf 26511909) (lf 9023436949084180) (lf 26511909) (lf 26511909))) (node (node (lf 27824823943) (lf 14044983498768) (lf 27824823943) (lf 27824823943)) (node (lf 25681548967) (lf 6415398032922664) (lf 25681548967) (lf 25681548967)) (node (lf 8177645701662856) (lf 8175436989231112) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 16317982808236) (lf 17624978227236) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 39660169) (lf 13770115551286) (lf 39660169) (lf 39660169)) (node (lf 24878343847) (lf 7050091661656108) (lf 24878343847) (lf 24878343847)) (node (lf 54894281) (lf 14316489167884) (lf 54894281) (lf 54894281)) (node (lf 128699) (lf 16791487669290) (lf 128699) (lf 128699))) (node (node (lf 11842341913732) (lf 7188488930737168) (lf 11842341913732) (lf 11842341913732)) (node (lf 31291) (lf 7472306008916026) (lf 31291) (lf 31291)) (node (lf 63003) (lf 17611278540814) (lf 63003) (lf 63003)) (node (lf 200999) (lf 15970863194160) (lf 200999) (lf 200999))))) (node (node (node (node (lf 75397) (lf 211253) (lf 9020142440708146) (lf 75397)) (node (lf 8104385361822854) (lf 7189451003418640) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 8471207455) (lf 13769696645184) (lf 8471207455) (lf 8471207455)) (node (lf 59095765) (lf 16799533423630) (lf 59095765) (lf 59095765))) (node (node (lf 27022140041) (lf 207203) (lf 16799277045820) (lf 27022140041)) (node (lf 14641550885) (lf 7470927861274654) (lf 14641550885) (lf 14641550885)) (node (lf 28641168005) (lf 12662652016648) (lf 28641168005) (lf 28641168005)) (node (lf 61197991) (lf 12254091698212) (lf 61197991) (lf 61197991))) (node (node (lf 4463113) (lf 14182426123294) (lf 4463113) (lf 4463113)) (node (lf 6588486161) (lf 7049678807921704) (lf 6588486161) (lf 6588486161)) (node (lf 14649952781) (lf 16798726541320) (lf 14649952781) (lf 14649952781)) (node (lf 62247633) (lf 6908803611127846) (lf 62247633) (lf 62247633))) (node (node (lf 41760403) (lf 15418170064954) (lf 41760403) (lf 41760403)) (node (lf 31748663) (lf 6556823522405422) (lf 31748663) (lf 31748663)) (node (lf 6128138514200037396) (lf 12943973445644) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 34424347838) (lf 16793903597610) (lf 34424347838) (lf 34424347838)))) (node (node (node (lf 9703941) (lf 209815) (lf 6697974670850104) (lf 9703941)) (node (lf 14105727525) (lf 7190138198191120) (lf 14105727525) (lf 14105727525)) (node (lf 25684696735) (lf 7895894745720904) (lf 25684696735) (lf 25684696735)) (node (lf 52837) (lf 9018901463585812) (lf 52837) (lf 52837))) (node (node (lf 9434636550935556) (lf 218023) (lf 17624986615876) (lf 9434636550935556)) (node (lf 31859235499) (lf 12528182651934) (lf 31859235499) (lf 31859235499)) (node (lf 54365831) (lf 6625950216243208) (lf 54365831) (lf 54365831)) (node (lf 61196969) (lf 9019453366887460) (lf 61196969) (lf 61196969))) (node (node (lf 54600328) (lf 15415754145832) (lf 54600328) (lf 54600328)) (node (lf 32662972051) (lf 7895340694935592) (lf 32662972051) (lf 32662972051)) (node (lf 14919441935) (lf 17612083832844) (lf 14919441935) (lf 14919441935)) (node (lf 64349412) (lf 9020278269049894) (lf 64349412) (lf 64349412))) (node (node (lf 25677346447) (lf 14183106911304) (lf 25677346447) (lf 25677346447)) (node (lf 7932237339) (lf 7895891256059950) (lf 7932237339) (lf 7932237339)) (node (lf 6165082517612825622) (lf 17617720998924) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 205711) (lf 32795812912) (lf 205711) (lf 205711)))) (node (node (node (lf 3936775) (lf 211277) (lf 16795517886520) (lf 3936775)) (node (lf 31321313957) (lf 7191375148781584) (lf 31321313957) (lf 31321313957)) (node (lf 17070641) (lf 28362950668) (lf 17070641) (lf 17070641)) (node (lf 120515) (lf 9019863536267284) (lf 120515) (lf 120515))) (node (node (lf 23526186635) (lf 221565) (lf 23526186635) (lf 23526186635)) (node (lf 14914708015) (lf 7472852006637598) (lf 14914708015) (lf 14914708015)) (node (lf 28104298121) (lf 9018899852973064) (lf 28104298121) (lf 28104298121)) (node (lf 61707947) (lf 9020690317477924) (lf 61707947) (lf 61707947))) (node (node (lf 55913093) (lf 15416291016748) (lf 55913093) (lf 55913093)) (node (lf 21173666604068) (lf 6767929488075820) (lf 21173666604068) (lf 21173666604068)) (node (lf 10892384841) (lf 12941557517324) (lf 10892384841) (lf 10892384841)) (node (lf 17345860153) (lf 12667215437866) (lf 17345860153) (lf 17345860153))) (node (node (lf 26147) (lf 15421668114516) (lf 26147) (lf 26147)) (node (lf 25145726619) (lf 7472855227863094) (lf 25145726619) (lf 25145726619)) (node (lf 31769177) (lf 16789601273870) (lf 31769177) (lf 31769177)) (node (lf 210207) (lf 16380497262640) (lf 210207) (lf 210207)))) (node (node (node (lf 9291425160367108) (lf 214359) (lf 16793103006780) (lf 9291425160367108)) (node (lf 31587130027) (lf 6133646834028574) (lf 31587130027) (lf 31587130027)) (node (lf 34410429624) (lf 28374507568) (lf 34410429624) (lf 34410429624)) (node (lf 61196965) (lf 6485353923890212) (lf 61196965) (lf 61196965))) (node (node (lf 7258857692533894) (lf 21915299856) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 32128196267) (lf 7189454224644136) (lf 32128196267) (lf 32128196267)) (node (lf 5948486421909898250) (lf 6909074462504968) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 62772943) (lf 7330054006658086) (lf 62772943) (lf 62772943))) (node (node (lf 56961673) (lf 14592999467062) (lf 56961673) (lf 56961673)) (node (lf 33201943223) (lf 7894516598079532) (lf 33201943223) (lf 33201943223)) (node (lf 54893257) (lf 17615036634124) (lf 54893257) (lf 54893257)) (node (lf 26130613065820) (lf 8175441552633898) (lf 26130613065820) (lf 26130613065820))) (node (node (lf 15691169481860) (lf 10877036149776) (lf 15691169481860) (lf 15691169481860)) (node (lf 17070637) (lf 7261749530628154) (lf 17070637) (lf 17070637)) (node (lf 128733) (lf 16792285638670) (lf 128733) (lf 128733)) (node (lf 208167) (lf 17620136927280) (lf 208167) (lf 208167))))) (node (node (node (node (lf 75399) (lf 220469) (lf 9020692196526130) (lf 75399)) (node (lf 6587436581) (lf 11839108831248) (lf 6587436581) (lf 6587436581)) (node (lf 25954186935) (lf 14044574554176) (lf 25954186935) (lf 25954186935)) (node (lf 113365) (lf 6274108103346196) (lf 113365) (lf 113365))) (node (node (lf 3938827) (lf 202089) (lf 17624984518716) (lf 3938827)) (node (lf 8200149541) (lf 6556271619103774) (lf 8200149541) (lf 8200149541)) (node (lf 7473132551373956) (lf 5217063493704712) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 60657319) (lf 13491046998052) (lf 60657319) (lf 60657319))) (node (node (lf 21242381) (lf 15415081746462) (lf 21242381) (lf 21242381)) (node (lf 10700453750265896) (lf 12804402738216) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 5984586550283113484) (lf 17624970887176) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 32005804240) (lf 8386547249868838) (lf 32005804240) (lf 32005804240))) (node (node (lf 49100427) (lf 13769707917376) (lf 49100427) (lf 49100427)) (node (lf 31752761) (lf 6768204634420270) (lf 31752761) (lf 31752761)) (node (lf 32941386389) (lf 16242520911884) (lf 32941386389) (lf 32941386389)) (node (lf 33878593) (lf 9021515756511274) (lf 33878593) (lf 33878593)))) (node (node (node (lf 18094597) (lf 220481) (lf 8386824543696952) (lf 18094597)) (node (lf 7663276553) (lf 6768200607888400) (lf 7663276553) (lf 7663276553)) (node (lf 50163359) (lf 14595940984908) (lf 50163359) (lf 50163359)) (node (lf 54851) (lf 32787947540) (lf 54851) (lf 54851))) (node (node (lf 9434640309819908) (lf 214393) (lf 9023445002147920) (lf 9434640309819908)) (node (lf 31724755626) (lf 7260783699850270) (lf 31724755626) (lf 31724755626)) (node (lf 10890808901) (lf 9018487536109576) (lf 10890808901) (lf 10890808901)) (node (lf 29153899) (lf 8316178236731428) (lf 29153899) (lf 29153899))) (node (node (lf 47001235) (lf 12530072972332) (lf 47001235) (lf 47001235)) (node (lf 16655124874386) (lf 14178792283176) (lf 16655124874386) (lf 16655124874386)) (node (lf 6020685853485730830) (lf 12254091692044) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 64342228) (lf 9020690585913382) (lf 64342228) (lf 64342228))) (node (node (lf 25543128206) (lf 26886336584) (lf 25543128206) (lf 25543128206)) (node (lf 5660817894048293914) (lf 7049680686969910) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 108231) (lf 15970863194124) (lf 108231) (lf 108231)) (node (lf 220075) (lf 13493731356720) (lf 220075) (lf 220075)))) (node (node (node (lf 18632199) (lf 210255) (lf 9023166903013432) (lf 18632199)) (node (lf 15967659052196) (lf 13763254194192) (lf 15967659052196) (lf 15967659052196)) (node (lf 17331155505) (lf 32804510734) (lf 17331155505) (lf 17331155505)) (node (lf 100003) (lf 9020275853130772) (lf 100003) (lf 100003))) (node (node (lf 27821153927) (lf 13423689620496) (lf 27821153927) (lf 27821153927)) (node (lf 14910510631) (lf 7473126884546590) (lf 14910510631) (lf 14910510631)) (node (lf 31329718981) (lf 15961199501320) (lf 31329718981) (lf 31329718981)) (node (lf 28625453) (lf 9021514951204900) (lf 28625453) (lf 28625453))) (node (node (lf 81559) (lf 13426113413166) (lf 81559) (lf 81559)) (node (lf 93751) (lf 12530061700140) (lf 93751) (lf 93751)) (node (lf 10892382737) (lf 32792661004) (lf 10892382737) (lf 10892382737)) (node (lf 6777925770114281528) (lf 14316489170986) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 91811) (lf 30115950688) (lf 91811) (lf 91811)) (node (lf 8809175004832922) (lf 14043232376886) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 111317) (lf 11701382566926) (lf 111317) (lf 111317)) (node (lf 203041) (lf 14319173532720) (lf 203041) (lf 203041)))) (node (node (node (lf 9293627406684676) (lf 212315) (lf 8317006091683900) (lf 9293627406684676)) (node (lf 6556273527833738) (lf 7048440515153950) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 101059) (lf 17616915703352) (lf 101059) (lf 101059)) (node (lf 64342725) (lf 16789875477540) (lf 64342725) (lf 64342725))) (node (node (lf 7259959083209862) (lf 13423424854046) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 32123997839) (lf 11842330056744) (lf 32123997839) (lf 32123997839)) (node (lf 61710027) (lf 8386818101245960) (lf 61710027) (lf 61710027)) (node (lf 122543) (lf 12666678566950) (lf 122543) (lf 122543))) (node (node (lf 29030426760) (lf 24470417462) (lf 29030426760) (lf 29030426760)) (node (lf 25683650199) (lf 7472853885685804) (lf 25683650199) (lf 25683650199)) (node (lf 54893201) (lf 25517645836) (lf 54893201) (lf 54893201)) (node (lf 26129804081212) (lf 6697972791801898) (lf 26129804081212) (lf 26129804081212))) (node (node (lf 5299825134215644166) (lf 6555857423192080) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 49641133) (lf 7262024408537146) (lf 49641133) (lf 49641133)) (node (lf 108187) (lf 7331287736023054) (lf 108187) (lf 108187)) (node (lf 203051) (lf 32811046960) (lf 203051) (lf 203051)))))) (node (node (node (node (node (lf 5637) (lf 201009) (lf 6627330242932786) (lf 5637)) (node (lf 24606232199) (lf 7892863572529168) (lf 24606232199) (lf 24606232199)) (node (lf 8740697647) (lf 7895892866672698) (lf 8740697647) (lf 8740697647)) (node (lf 113245) (lf 9020137608869902) (lf 113245) (lf 113245))) (node (node (lf 27022135943) (lf 213345) (lf 8317830725410876) (lf 27022135943)) (node (lf 88621) (lf 6133921711937566) (lf 88621) (lf 88621)) (node (lf 5840188786643076100) (lf 32804544592) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 29151847) (lf 6626366291203108) (lf 29151847) (lf 29151847))) (node (node (lf 10876100109) (lf 12803741611038) (lf 10876100109) (lf 10876100109)) (node (lf 6589012521) (lf 6556822717099048) (lf 6589012521) (lf 6589012521)) (node (lf 10891859525) (lf 16793894684680) (lf 10891859525) (lf 10891859525)) (node (lf 62773993) (lf 32792666150) (lf 62773993) (lf 62773993))) (node (node (lf 79387) (lf 13770116599866) (lf 79387) (lf 79387)) (node (lf 8668436978558102) (lf 14041890199596) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 43603) (lf 63987724) (lf 43603) (lf 43603)) (node (lf 67497663) (lf 8386822664648746) (lf 67497663) (lf 67497663)))) (node (node (node (lf 99979) (lf 219447) (lf 16798737551410) (lf 99979)) (node (lf 6587436553) (lf 7259957187075088) (lf 6587436553) (lf 6587436553)) (node (lf 25954184863) (lf 14594330372160) (lf 25954184863) (lf 25954184863)) (node (lf 115297) (lf 8314801699702804) (lf 115297) (lf 115297))) (node (node (lf 44899979) (lf 203117) (lf 16795521032260) (lf 44899979)) (node (lf 14642600461) (lf 11978426833950) (lf 14642600461) (lf 14642600461)) (node (lf 20746823) (lf 7328125834763272) (lf 20746823) (lf 20746823)) (node (lf 12674634408839208) (lf 32792141860) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 21258769) (lf 11842341328936) (lf 21258769) (lf 21258769)) (node (lf 91699) (lf 7894516061208616) (lf 91699) (lf 91699)) (node (lf 8318658068976836) (lf 17611278523404) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 64875251) (lf 8175715893671974) (lf 64875251) (lf 64875251))) (node (node (lf 29577262228) (lf 15418957791267) (lf 29577262228) (lf 29577262228)) (node (lf 48590505) (lf 7894516866514990) (lf 48590505) (lf 48590505)) (node (lf 8599858840176788) (lf 13494268229644) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 67486401) (lf 9023439901874218) (lf 67486401) (lf 67486401)))) (node (node (node (lf 43324037) (lf 206149) (lf 7331843128985656) (lf 43324037)) (node (lf 24874667685) (lf 12801181512720) (lf 24874667685) (lf 24874667685)) (node (lf 17071677) (lf 15421648453716) (lf 17071677) (lf 17071677)) (node (lf 117443) (lf 8315763772384276) (lf 117443) (lf 117443))) (node (node (lf 10615529999) (lf 199555) (lf 16799557016680) (lf 10615529999)) (node (lf 8468586027) (lf 7190827272011806) (lf 8468586027) (lf 8468586027)) (node (lf 5912387943877872708) (lf 8174200038640648) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 65919723) (lf 8175715625236516) (lf 65919723) (lf 65919723))) (node (node (lf 22292997) (lf 13426112888876) (lf 22292997) (lf 22292997)) (node (lf 16016933) (lf 6556273498151980) (lf 16016933) (lf 16016933)) (node (lf 32132402831) (lf 14315683858444) (lf 32132402831) (lf 32132402831)) (node (lf 31247927) (lf 16798734405670) (lf 31247927) (lf 31247927))) (node (node (lf 25461279) (lf 15420594372684) (lf 25461279) (lf 25461279)) (node (lf 25416263323) (lf 7050093003833398) (lf 25416263323) (lf 25416263323)) (node (lf 126615) (lf 32809996300) (lf 126615) (lf 126615)) (node (lf 208137) (lf 32797388848) (lf 208137) (lf 208137)))) (node (node (node (lf 43851399) (lf 211285) (lf 9023579219876920) (lf 43851399)) (node (lf 7931189803) (lf 7473262444452880) (lf 7931189803) (lf 7931189803)) (node (lf 34544647869) (lf 32804523046) (lf 34544647869) (lf 34544647869)) (node (lf 27576869) (lf 9021512803721236) (lf 27576869) (lf 27576869))) (node (node (lf 27824823947) (lf 13216054804496) (lf 27824823947) (lf 27824823947)) (node (lf 14914706983) (lf 7895889108576286) (lf 14914706983) (lf 14914706983)) (node (lf 8177095005538440) (lf 9019449608791048) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62245581) (lf 9023439096567844) (lf 62245581) (lf 62245581))) (node (node (lf 41758343) (lf 13218609922102) (lf 41758343) (lf 41758343)) (node (lf 5588619561984091158) (lf 7471891813004332) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 13040390673) (lf 12942094390284) (lf 13040390673) (lf 13040390673)) (node (lf 63035) (lf 7330604299346986) (lf 63035) (lf 63035))) (node (node (lf 23264053893) (lf 6555170228419600) (lf 23264053893) (lf 23264053893)) (node (lf 17070651) (lf 7050093540704314) (lf 17070651) (lf 17070651)) (node (lf 47643) (lf 12938336296974) (lf 47643) (lf 47643)) (node (lf 207141) (lf 15969252575280) (lf 207141) (lf 207141))))) (node (node (node (node (lf 4650039322884967428) (lf 208177) (lf 9019867562799154) (lf 4650039322884967428)) (node (lf 31052353159) (lf 6556132301101072) (lf 31052353159) (lf 31052353159)) (node (lf 8740691487) (lf 7261750335934528) (lf 8740691487) (lf 8740691487)) (node (lf 24422989) (lf 16795506876430) (lf 24422989) (lf 24422989))) (node (node (lf 52761221) (lf 220075) (lf 16798740172860) (lf 52761221)) (node (lf 14642600491) (lf 7048715393062942) (lf 14642600491) (lf 14642600491)) (node (lf 30789702341) (lf 34423767135) (lf 30789702341) (lf 30789702341)) (node (lf 62771943) (lf 8315216164049956) (lf 62771943) (lf 62771943))) (node (node (lf 12853775) (lf 13765814292510) (lf 12853775) (lf 12853775)) (node (lf 6589010449) (lf 7893828866436136) (lf 6589010449) (lf 6589010449)) (node (lf 14651005509) (lf 8388192490790920) (lf 14651005509) (lf 14651005509)) (node (lf 62771921) (lf 16791486620710) (lf 62771921) (lf 62771921))) (node (node (lf 79507) (lf 14182433463354) (lf 79507) (lf 79507)) (node (lf 94777) (lf 7895890987624492) (lf 94777) (lf 94777)) (node (lf 108179) (lf 16241715602444) (lf 108179) (lf 108179)) (node (lf 34425400558) (lf 16793098288170) (lf 34425400558) (lf 34425400558)))) (node (node (node (lf 68101) (lf 219451) (lf 16799542860850) (lf 68101)) (node (lf 14103629321) (lf 6556819495873552) (lf 14103629321) (lf 14103629321)) (node (lf 50691743) (lf 7473269960645704) (lf 50691743) (lf 50691743)) (node (lf 34418833624) (lf 9018626585676820) (lf 34418833624) (lf 34418833624))) (node (node (lf 13904191757451) (lf 201071) (lf 9023443391535172) (lf 13904191757451)) (node (lf 14645746189) (lf 7190140077239326) (lf 14645746189) (lf 14645746189)) (node (lf 60658375) (lf 9017388024473608) (lf 60658375) (lf 60658375)) (node (lf 61198025) (lf 7330603494040612) (lf 61198025) (lf 61198025))) (node (node (lf 27955371144) (lf 13426111840296) (lf 27955371144) (lf 27955371144)) (node (lf 5516420955310408722) (lf 7895065817026600) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 16247378252996) (lf 14313536366604) (lf 16247378252996) (lf 16247378252996)) (node (lf 65922739) (lf 9020140830095398) (lf 65922739) (lf 65922739))) (node (node (lf 81439) (lf 26222850112) (lf 81439) (lf 81439)) (node (lf 8471737907) (lf 7895341500241966) (lf 8471737907) (lf 8471737907)) (node (lf 61011) (lf 16380497262604) (lf 61011) (lf 61011)) (node (lf 201607) (lf 14317562913840) (lf 201607) (lf 201607)))) (node (node (node (lf 51726981) (lf 214345) (lf 16793907267640) (lf 51726981)) (node (lf 31321313959) (lf 7472300371771408) (lf 31321313959) (lf 31321313959)) (node (lf 17071665) (lf 14526151952392) (lf 17071665) (lf 17071665)) (node (lf 118467) (lf 7331013663420436) (lf 118467) (lf 118467))) (node (node (lf 4865508142411944966) (lf 213919) (lf 17624997101676) (lf 4865508142411944966)) (node (lf 6589009423) (lf 13215377424414) (lf 6589009423) (lf 6589009423)) (node (lf 28104298181) (lf 6626362533106696) (lf 28104298181) (lf 28104298181)) (node (lf 62772939) (lf 16793096715300) (lf 62772939) (lf 62772939))) (node (node (lf 76421) (lf 14041901471788) (lf 76421) (lf 76421)) (node (lf 16019989) (lf 7893279647489068) (lf 16019989) (lf 16019989)) (node (lf 16383207115918) (lf 17614231324684) (lf 16383207115918) (lf 16383207115918)) (node (lf 126647) (lf 16799539715110) (lf 126647) (lf 126647))) (node (node (lf 18979) (lf 27691642958) (lf 18979) (lf 18979)) (node (lf 25684698795) (lf 13218598649910) (lf 25684698795) (lf 25684698795)) (node (lf 23374409) (lf 34423767052) (lf 23374409) (lf 23374409)) (node (lf 206093) (lf 14318905096240) (lf 206093) (lf 206093)))) (node (node (node (lf 6977933276680327) (lf 218453) (lf 8175856285416508) (lf 6977933276680327)) (node (lf 5372024290913567754) (lf 14587887921168) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 17618139969720) (lf 17615036655146) (lf 17618139969720) (lf 17618139969720)) (node (lf 62247653) (lf 17624974032916) (lf 62247653) (lf 62247653))) (node (node (lf 27829018247) (lf 15412515325456) (lf 27829018247) (lf 27829018247)) (node (lf 23533014671) (lf 6556135522326568) (lf 23533014671) (lf 23533014671)) (node (lf 104011) (lf 16792284065800) (lf 104011) (lf 104011)) (node (lf 122479) (lf 11704603792422) (lf 122479) (lf 122479))) (node (node (lf 48574101) (lf 14044993460278) (lf 48574101) (lf 48574101)) (node (lf 24878343831) (lf 7190829151060012) (lf 24878343831) (lf 24878343831)) (node (lf 28105872017) (lf 15965762901004) (lf 28105872017) (lf 28105872017)) (node (lf 65922747) (lf 9019454172193834) (lf 65922747) (lf 65922747))) (node (node (lf 15691170269858) (lf 7258857675439120) (lf 15691170269858) (lf 15691170269858)) (node (lf 16021037) (lf 7894518477127738) (lf 16021037) (lf 16021037)) (node (lf 6237280849675981850) (lf 9019450414097422) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 202023) (lf 16245742149680) (lf 202023) (lf 202023))))) (node (node (node (node (lf 83589) (lf 212277) (lf 16793100385330) (lf 83589)) (node (lf 8104935117636742) (lf 7259819748120592) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 8470158879) (lf 7262025213843520) (lf 8470158879) (lf 8470158879)) (node (lf 59095757) (lf 17624972460046) (lf 59095757) (lf 59095757))) (node (node (lf 52777609) (lf 209251) (lf 9023442317793340) (lf 52777609)) (node (lf 8199099917) (lf 7893140329486366) (lf 8199099917) (lf 8199099917)) (node (lf 30791801541) (lf 12937530972168) (lf 30791801541) (lf 30791801541)) (node (lf 62770887) (lf 12666410131492) (lf 62770887) (lf 62770887))) (node (node (lf 6581131785) (lf 14590448019486) (lf 6581131785) (lf 6581131785)) (node (lf 8737020433) (lf 7190416297325608) (lf 8737020433) (lf 8737020433)) (node (lf 14654151181) (lf 9023160460562440) (lf 14654151181) (lf 14654151181)) (node (lf 67492561) (lf 7331016079339558) (lf 67492561) (lf 67492561))) (node (node (lf 41760395) (lf 15419384053818) (lf 41760395) (lf 41760395)) (node (lf 16257413687) (lf 6767929756511278) (lf 16257413687) (lf 16257413687)) (node (lf 11969020535546900) (lf 13493731356684) (lf 11969020535546900) (lf 11969020535546900)) (node (lf 33619041470) (lf 9020691122784298) (lf 33619041470) (lf 33619041470)))) (node (node (node (lf 18092549) (lf 211265) (lf 7331293373167672) (lf 18092549)) (node (lf 7661177353) (lf 7471613176998928) (lf 7661177353) (lf 7661177353)) (node (lf 50165423) (lf 14595404113992) (lf 50165423) (lf 50165423)) (node (lf 54885) (lf 12251944214548) (lf 54885) (lf 54885))) (node (node (lf 4830535838627795972) (lf 203659) (lf 8389851421921360) (lf 4830535838627795972)) (node (lf 31859235493) (lf 6768202486936606) (lf 31859235493) (lf 31859235493)) (node (lf 60657287) (lf 7329637663262728) (lf 60657287) (lf 60657287)) (node (lf 61182633) (lf 6627328363884580) (lf 61182633) (lf 61182633))) (node (node (lf 13380115) (lf 15419379335208) (lf 13380115) (lf 13380115)) (node (lf 12806297306258) (lf 14041353328680) (lf 12806297306258) (lf 12806297306258)) (node (lf 6020685853485732934) (lf 11429454825484) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 64349396) (lf 8176265649489958) (lf 64349396) (lf 64349396))) (node (node (lf 25677344399) (lf 14595423774792) (lf 25677344399) (lf 25677344399)) (node (lf 16524273195) (lf 14591914453038) (lf 16524273195) (lf 16524273195)) (node (lf 111303) (lf 15969252575244) (lf 111303) (lf 111303)) (node (lf 206083) (lf 17616110380080) (lf 206083) (lf 206083)))) (node (node (node (lf 10228231) (lf 212301) (lf 9021517635559480) (lf 10228231)) (node (lf 31317117577) (lf 7261743893483536) (lf 31317117577) (lf 31317117577)) (node (lf 17331157553) (lf 55336972) (lf 17331157553) (lf 17331157553)) (node (lf 120483) (lf 7331288541329428) (lf 120483) (lf 120483))) (node (node (lf 27821153931) (lf 211867) (lf 27821153931) (lf 27821153931)) (node (lf 14911036943) (lf 7895064474849310) (lf 14911036943) (lf 14911036943)) (node (lf 31325523593) (lf 12662652035080) (lf 31325523593) (lf 31325523593)) (node (lf 8812479994762410) (lf 8177090014781476) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 77335) (lf 15419380383788) (lf 77335) (lf 77335)) (node (lf 21173666604052) (lf 7190141956287532) (lf 21173666604052) (lf 21173666604052)) (node (lf 13040393805) (lf 13491315428364) (lf 13040393805) (lf 13040393805)) (node (lf 16267915833) (lf 12942094393386) (lf 16267915833) (lf 16267915833))) (node (node (lf 84643) (lf 28496949332) (lf 84643) (lf 84643)) (node (lf 33737762475) (lf 7895067696074806) (lf 33737762475) (lf 33737762475)) (node (lf 31765065) (lf 11426504657934) (lf 31765065) (lf 31765065)) (node (lf 213279) (lf 32798439472) (lf 213279) (lf 213279)))) (node (node (node (lf 4758337232222555140) (lf 217431) (lf 9020281221839932) (lf 4758337232222555140)) (node (lf 25144153739) (lf 6415121812836382) (lf 25144153739) (lf 25144153739)) (node (lf 34410428600) (lf 64071216) (lf 34410428600) (lf 34410428600)) (node (lf 64346853) (lf 6626091413294116) (lf 64346853) (lf 64346853))) (node (node (lf 7259957204161670) (lf 26210267152) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 32123999887) (lf 7259822969346088) (lf 32123999887) (lf 32123999887)) (node (lf 54368971) (lf 7331286930716680) (lf 54368971) (lf 54368971)) (node (lf 122599) (lf 8174478943081510) (lf 122599) (lf 122599))) (node (node (lf 56980117) (lf 14594749278262) (lf 56980117) (lf 56980117)) (node (lf 24878337687) (lf 13217256472620) (lf 24878337687) (lf 24878337687)) (node (lf 28105347729) (lf 23903887372) (lf 28105347729) (lf 28105347729)) (node (lf 26130613065788) (lf 8316179042037802) (lf 26130613065788) (lf 26130613065788))) (node (node (lf 7394316839) (lf 6063276210278416) (lf 7394316839) (lf 7394316839)) (node (lf 31277) (lf 7472855764734010) (lf 31277) (lf 31277)) (node (lf 113307) (lf 9019862730960910) (lf 113307) (lf 113307)) (node (lf 216361) (lf 16386402865200) (lf 216361) (lf 216361))))) (node (node (node (node (lf 83591) (lf 210231) (lf 8177091893829682) (lf 83591)) (node (lf 7661178405) (lf 6415532250651664) (lf 7661178405) (lf 7661178405)) (node (lf 25954186927) (lf 7473268886903872) (lf 25954186927) (lf 25954186927)) (node (lf 113357) (lf 6485214337452052) (lf 113357) (lf 113357))) (node (node (lf 11278859) (lf 207209) (lf 16793908840510) (lf 11278859)) (node (lf 6588484109) (lf 6767377853209630) (lf 6588484109) (lf 6588484109)) (node (lf 8036082504795268) (lf 5780013451320328) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 8671741968485542) (lf 14315683864612) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 10884489741) (lf 15414394390046) (lf 10884489741) (lf 10884489741)) (node (lf 10699422554935312) (lf 7050091124785192) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 5984586550283110412) (lf 19071507468) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 34422249680) (lf 16792291930150) (lf 34422249680) (lf 34422249680))) (node (node (lf 49624725) (lf 13770118172736) (lf 49624725) (lf 49624725)) (node (lf 31748649) (lf 7894104549651502) (lf 31748649) (lf 31748649)) (node (lf 32939281045) (lf 16379960389644) (lf 32939281045) (lf 32939281045)) (node (lf 33866305) (lf 8389846321647658) (lf 33866305) (lf 33866305)))) (node (node (node (lf 9710085) (lf 222127) (lf 16792833521720) (lf 9710085)) (node (lf 14107828777) (lf 7049675586696208) (lf 14107828777) (lf 14107828777)) (node (lf 50159263) (lf 15420574711884) (lf 50159263) (lf 50159263)) (node (lf 6381115388755739682) (lf 17612083847188) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 73231) (lf 215971) (lf 16799550725200) (lf 73231)) (node (lf 16243074880676) (lf 7471889933956126) (lf 16243074880676) (lf 16243074880676)) (node (lf 14114132549) (lf 11425699351560) (lf 14114132549) (lf 14114132549)) (node (lf 28628523) (lf 8386546981433380) (lf 28628523) (lf 28628523))) (node (node (lf 47003283) (lf 13424770706476) (lf 47003283) (lf 47003283)) (node (lf 8527424342803602) (lf 7895890450753576) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 28105870991) (lf 12666410125324) (lf 28105870991) (lf 28105870991)) (node (lf 126583) (lf 8177090283216934) (lf 126583) (lf 126583))) (node (node (lf 25543126158) (lf 26894725192) (lf 25543126158) (lf 25543126158)) (node (lf 5660817894048289818) (lf 7190418176373814) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 126675) (lf 16245742149644) (lf 126675) (lf 126675)) (node (lf 198921) (lf 14318368223280) (lf 198921) (lf 198921)))) (node (node (node (lf 37556871) (lf 213327) (lf 8390123078604856) (lf 37556871)) (node (lf 15965644998792) (lf 7262018771392528) (lf 15965644998792) (lf 15965644998792)) (node (lf 33849913) (lf 28362956836) (lf 33849913) (lf 33849913)) (node (lf 8530729332999330) (lf 9020688169994260) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 23529857679) (lf 12528860032016) (lf 23529857679) (lf 23529857679)) (node (lf 8468059663) (lf 7895339352758302) (lf 8468059663) (lf 8468059663)) (node (lf 31325522569) (lf 32784801800) (lf 31325522569) (lf 31325522569)) (node (lf 28613165) (lf 8389845516341284) (lf 28613165) (lf 28613165))) (node (node (lf 77447) (lf 15419380908078) (lf 77447) (lf 77447)) (node (lf 8470687271) (lf 6768204365984812) (lf 8470687271) (lf 8470687271)) (node (lf 13040393745) (lf 17614499761164) (lf 13040393745) (lf 13040393745)) (node (lf 13238136266076216) (lf 15965762904106) (lf 13238136266076216) (lf 13238136266076216))) (node (node (lf 84517) (lf 5921851526102032) (lf 84517) (lf 84517)) (node (lf 8809175004828826) (lf 7895480012938294) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 59093705) (lf 6626363338413070) (lf 59093705) (lf 59093705)) (node (lf 205089) (lf 16243326221360) (lf 205089) (lf 205089)))) (node (node (node (lf 38081159) (lf 215387) (lf 8387374836385852) (lf 38081159)) (node (lf 8245948290520738) (lf 7189178004557854) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 102083) (lf 17616915709496) (lf 102083) (lf 102083)) (node (lf 64342693) (lf 9018628733160484) (lf 64342693) (lf 64342693))) (node (node (lf 74257) (lf 11979107884062) (lf 74257) (lf 74257)) (node (lf 16380782793894) (lf 6767379195386920) (lf 16380782793894) (lf 16380782793894)) (node (lf 54367883) (lf 9020136803563528) (lf 54367883) (lf 54367883)) (node (lf 62758575) (lf 12941557522470) (lf 62758575) (lf 62758575))) (node (node (lf 29039340692) (lf 26220228662) (lf 29039340692) (lf 29039340692)) (node (lf 25683644055) (lf 7895066353897516) (lf 25683644055) (lf 25683644055)) (node (lf 59089609) (lf 26324525068) (lf 59089609) (lf 59089609)) (node (lf 26130609387580) (lf 6909079025907754) (lf 26130609387580) (lf 26130609387580))) (node (node (lf 5299825683971458054) (lf 6766963657297936) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 50690733) (lf 7473130642643002) (lf 50690733) (lf 50690733)) (node (lf 128715) (lf 8175712672446478) (lf 128715) (lf 128715)) (node (lf 207147) (lf 17623895038000) (lf 207147) (lf 207147)))))) (node (node (node (node (node (lf 5639) (lf 203057) (lf 7331017689952306) (lf 5639)) (node (lf 31052354215) (lf 11564230922256) (lf 31052354215) (lf 31052354215)) (node (lf 8740697631) (lf 14593525065786) (lf 8740697631) (lf 8740697631)) (node (lf 25475669) (lf 8175850111400974) (lf 25475669) (lf 25475669))) (node (node (lf 38081157) (lf 215393) (lf 16795518935100) (lf 38081157)) (node (lf 6588487205) (lf 6415396690745374) (lf 6588487205) (lf 6588487205)) (node (lf 5840189336398889988) (lf 32810051176) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 27577895) (lf 6696735035905060) (lf 27577895) (lf 27577895))) (node (node (lf 4464137) (lf 13425303909406) (lf 4464137) (lf 4464137)) (node (lf 8737021485) (lf 6767928951204904) (lf 8737021485) (lf 8737021485)) (node (lf 14649955909) (lf 9020686559381512) (lf 14649955909) (lf 14649955909)) (node (lf 67493613) (lf 17614499766310) (lf 67493613) (lf 67493613))) (node (node (lf 15482395) (lf 14043780519994) (lf 15482395) (lf 15482395)) (node (lf 8668024526163094) (lf 7473266202549292) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 109267) (lf 34393317388) (lf 109267) (lf 109267)) (node (lf 67493567) (lf 16792829851690) (lf 67493567) (lf 67493567)))) (node (node (node (lf 83603) (lf 210235) (lf 9023166097707058) (lf 83603)) (node (lf 14105727527) (lf 7471063421180944) (lf 14105727527) (lf 14105727527)) (node (lf 50691767) (lf 15418964099136) (lf 50691767) (lf 50691767)) (node (lf 33866321) (lf 16789602846740) (lf 33866321) (lf 33866321))) (node (node (lf 53288587) (lf 207213) (lf 9021519246172228) (lf 53288587)) (node (lf 8199096845) (lf 6556821374921758) (lf 8199096845) (lf 8199096845)) (node (lf 19172871) (lf 9016975707610120) (lf 19172871) (lf 19172871)) (node (lf 12673603213496360) (lf 17614231330852) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 28089589385) (lf 13423427475496) (lf 28089589385) (lf 28089589385)) (node (lf 15494707) (lf 13216719601704) (lf 15494707) (lf 15494707)) (node (lf 15146256012484) (lf 11289867855884) (lf 15146256012484) (lf 15146256012484)) (node (lf 65923827) (lf 8316453383075878) (lf 65923827) (lf 65923827))) (node (node (lf 57768090) (lf 15418975371328) (lf 57768090) (lf 57768090)) (node (lf 50688681) (lf 13217524908078) (lf 50688681) (lf 50688681)) (node (lf 8600133718083732) (lf 14318905096204) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 67486401) (lf 16799540763690) (lf 67486401) (lf 67486401)))) (node (node (node (lf 51712645) (lf 209221) (lf 8176268065409080) (lf 51712645)) (node (lf 22726658697) (lf 7050087903559696) (lf 22726658697) (lf 22726658697)) (node (lf 17331158589) (lf 28355598344) (lf 17331158589) (lf 17331158589)) (node (lf 117411) (lf 16791481902100) (lf 117411) (lf 117411))) (node (node (lf 10611334667) (lf 201607) (lf 9023585662327912) (lf 10611334667)) (node (lf 6589011471) (lf 7261196016713758) (lf 6589011471) (lf 6589011471)) (node (lf 5911824443228325896) (lf 16789868137480) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 62248651) (lf 8316453114640420) (lf 62248651) (lf 62248651))) (node (node (lf 76435) (lf 13767023562796) (lf 76435) (lf 76435)) (node (lf 16016917) (lf 7189592200469548) (lf 16016917) (lf 16016917)) (node (lf 16383207118022) (lf 15964957591564) (lf 16383207118022) (lf 16383207118022)) (node (lf 126707) (lf 9023164487094310) (lf 126707) (lf 126707))) (node (node (lf 25461265) (lf 27431596108) (lf 25461265) (lf 25461265)) (node (lf 33738290867) (lf 7190830493237302) (lf 33738290867) (lf 33738290867)) (node (lf 16934037458070) (lf 17623358165004) (lf 16934037458070) (lf 16934037458070)) (node (lf 198925) (lf 17616915689520) (lf 198925) (lf 198925)))) (node (node (node (lf 52240007) (lf 212309) (lf 17624983470136) (lf 52240007)) (node (lf 5370334616419582986) (lf 7895474912664592) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 34544647865) (lf 17614499784230) (lf 34544647865) (lf 34544647865)) (node (lf 28625477) (lf 9023162071175188) (lf 28625477) (lf 28625477))) (node (node (lf 27829018251) (lf 13426105548816) (lf 27829018251) (lf 27829018251)) (node (lf 14910508559) (lf 14589766969374) (lf 14910508559) (lf 14910508559)) (node (lf 8177644761352328) (lf 6627324605788168) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 62245549) (lf 16799539190820) (lf 62245549) (lf 62245549))) (node (node (lf 48053911) (lf 13426115510326) (lf 48053911) (lf 48053911)) (node (lf 5588619561984085014) (lf 7894104281216044) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 54894285) (lf 13079533868044) (lf 54894285) (lf 54894285)) (node (lf 128755) (lf 8175029235770410) (lf 128755) (lf 128755))) (node (node (lf 30781297317) (lf 6766276462525456) (lf 30781297317) (lf 30781297317)) (node (lf 8740173357) (lf 7190831030108218) (lf 8740173357) (lf 8740173357)) (node (lf 63051) (lf 14312731074574) (lf 63051) (lf 63051)) (node (lf 208165) (lf 32800540720) (lf 208165) (lf 208165))))) (node (node (node (node (lf 69253) (lf 199987) (lf 6697973865543730) (lf 69253)) (node (lf 6415535501558918) (lf 6767238535206928) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 8471211567) (lf 7472856570040384) (lf 8471211567) (lf 8471211567)) (node (lf 47701) (lf 16799264987150) (lf 47701) (lf 47701))) (node (node (lf 44376713) (lf 197987) (lf 9023167439884348) (lf 44376713)) (node (lf 8199099941) (lf 7189452882466846) (lf 8199099941) (lf 8199099941)) (node (lf 27567426181) (lf 9776422983688) (lf 27567426181) (lf 27567426181)) (node (lf 64869095) (lf 16790412350500) (lf 64869095) (lf 64869095))) (node (node (lf 21242383) (lf 13770109259806) (lf 21242383) (lf 21242383)) (node (lf 8737021457) (lf 12529524829224) (lf 8737021457) (lf 8737021457)) (node (lf 10891856397) (lf 16795505303560) (lf 10891856397) (lf 10891856397)) (node (lf 67493585) (lf 9019453635322918) (lf 67493585) (lf 67493585))) (node (node (lf 79499) (lf 14593536337978) (lf 79499) (lf 79499)) (node (lf 17068599) (lf 14591646017580) (lf 17068599) (lf 17068599)) (node (lf 109141) (lf 32795812876) (lf 109141) (lf 109141)) (node (lf 34425400510) (lf 9020278805920810) (lf 34425400510) (lf 34425400510)))) (node (node (node (lf 3412485) (lf 220475) (lf 9023578414570546) (lf 3412485)) (node (lf 7663276581) (lf 6767925729979408) (lf 7663276581) (lf 7663276581)) (node (lf 25684700831) (lf 7895482428857416) (lf 25684700831) (lf 25684700831)) (node (lf 34418833616) (lf 7330051590738964) (lf 34418833616) (lf 34418833616))) (node (node (lf 10346570253) (lf 205711) (lf 16799547579460) (lf 10346570253)) (node (lf 25412589221) (lf 7471615056047134) (lf 25412589221) (lf 25412589221)) (node (lf 52792967) (lf 5851894024521736) (lf 52792967) (lf 52792967)) (node (lf 61197993) (lf 8315765919867940) (lf 61197993) (lf 61197993))) (node (node (lf 54600334) (lf 14044989790248) (lf 54600334) (lf 54600334)) (node (lf 25146779283) (lf 13766475419688) (lf 25146779283) (lf 25146779283)) (node (lf 16247379040964) (lf 16237689055244) (lf 16247379040964) (lf 16247379040964)) (node (lf 8813030826419378) (lf 8316590822030374) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 16530959) (lf 14045667956808) (lf 16530959) (lf 16530959)) (node (lf 8202774059) (lf 7895478939196462) (lf 8202774059) (lf 8202774059)) (node (lf 60999) (lf 32798439436) (lf 60999) (lf 60999)) (node (lf 201987) (lf 15966836646960) (lf 201987) (lf 201987)))) (node (node (node (lf 13491068014725) (lf 216393) (lf 9020693001832504) (lf 13491068014725)) (node (lf 31317118601) (lf 7894512839983120) (lf 31317118601) (lf 31317118601)) (node (lf 8740172337) (lf 14527762571272) (lf 8740172337) (lf 8740172337)) (node (lf 118435) (lf 8316176089247764) (lf 118435) (lf 118435))) (node (node (lf 4866635141830415366) (lf 215421) (lf 17624997625966) (lf 4866635141830415366)) (node (lf 14911036967) (lf 7191377027829790) (lf 14911036967) (lf 14911036967)) (node (lf 31325523653) (lf 7330049980126216) (lf 31325523653) (lf 31325523653)) (node (lf 62772907) (lf 9020278000614436) (lf 62772907) (lf 62772907))) (node (node (lf 109205) (lf 14591657289772) (lf 109205) (lf 109205)) (node (lf 14961173) (lf 11980305882156) (lf 14961173) (lf 14961173)) (node (lf 16383071587470) (lf 22292745228) (lf 16383071587470) (lf 16383071587470)) (node (lf 64868023) (lf 17624978751526) (lf 64868023) (lf 64868023))) (node (node (lf 20003) (lf 27700031566) (lf 20003) (lf 20003)) (node (lf 25684694683) (lf 7191380249055286) (lf 25684694683) (lf 25684694683)) (node (lf 31765077) (lf 9017388829779982) (lf 31765077) (lf 31765077)) (node (lf 208141) (lf 15968178829360) (lf 208141) (lf 208141)))) (node (node (node (lf 70153) (lf 221525) (lf 8316593774820412) (lf 70153)) (node (lf 25144679083) (lf 15412521648144) (lf 25144679083) (lf 25144679083)) (node (lf 17618139969720) (lf 17615036661290) (lf 17618139969720) (lf 17618139969720)) (node (lf 64344805) (lf 5992772710976548) (lf 64344805) (lf 64344805))) (node (node (lf 27829026447) (lf 15412515341840) (lf 27829026447) (lf 27829026447)) (node (lf 32123999911) (lf 6767241756432424) (lf 32123999911) (lf 32123999911)) (node (lf 20748875) (lf 9019861925654536) (lf 20748875) (lf 20748875)) (node (lf 25166254492718) (lf 6274522836128806) (lf 25166254492718) (lf 25166254492718))) (node (node (lf 48574089) (lf 14180682603574) (lf 48574089) (lf 48574089)) (node (lf 33200369331) (lf 7261197895761964) (lf 33200369331) (lf 33200369331)) (node (lf 59089615) (lf 16240641856524) (lf 59089615) (lf 59089615)) (node (lf 65918651) (lf 6627329169190954) (lf 65918651) (lf 65918651))) (node (node (lf 8033879178167428) (lf 7469963909544976) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 17070637) (lf 13219135520826) (lf 17070637) (lf 17070637)) (node (lf 113363) (lf 6627325411094542) (lf 113363) (lf 113363)) (node (lf 204071) (lf 16383181627440) (lf 204071) (lf 204071))))) (node (node (node (node (lf 99973) (lf 214325) (lf 9020279879662642) (lf 99973)) (node (lf 8104935922943110) (lf 7470925982226448) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 11193036841704478) (lf 7473131447949376) (lf 11193036841704478) (lf 11193036841704478)) (node (lf 115421) (lf 5992633124538388) (lf 115421) (lf 115421))) (node (node (lf 7048438653193348) (lf 199017) (lf 16799545482300) (lf 7048438653193348)) (node (lf 14645746219) (lf 11840987879454) (lf 14645746219) (lf 14645746219)) (node (lf 28642216581) (lf 14311925749768) (lf 28642216581) (lf 28642216581)) (node (lf 62770855) (lf 12941289087012) (lf 62770855) (lf 62770855))) (node (node (lf 10876099081) (lf 14594742986782) (lf 10876099081) (lf 10876099081)) (node (lf 8737018385) (lf 7471891276133416) (lf 8737018385) (lf 8737018385)) (node (lf 5984586550283113540) (lf 9023435338471432) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 67490513) (lf 8175441015762982) (lf 67490513) (lf 67490513))) (node (node (lf 49102491) (lf 25007288378) (lf 49102491) (lf 49102491)) (node (lf 16255315497) (lf 7471617203530798) (lf 16255315497) (lf 16255315497)) (node (lf 32940337861) (lf 14318368223244) (lf 32940337861) (lf 32940337861)) (node (lf 131713) (lf 8177090820087850) (lf 131713) (lf 131713)))) (node (node (node (lf 5511685) (lf 213313) (lf 8175718309591096) (lf 5511685)) (node (lf 14107824677) (lf 7893825645210640) (lf 14107824677) (lf 14107824677)) (node (lf 50165407) (lf 15420037840968) (lf 50165407) (lf 50165407)) (node (lf 51779) (lf 12664262647828) (lf 51779) (lf 51779))) (node (node (lf 9434640309819914) (lf 211321) (lf 16798745415760) (lf 9434640309819914)) (node (lf 25278370980) (lf 7049677465744414) (lf 25278370980) (lf 25278370980)) (node (lf 8106588688450694) (lf 8174062599686152) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 16042568028328) (lf 7331015810904100) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 40708755) (lf 22591369256) (lf 40708755) (lf 40708755)) (node (lf 16655125669538) (lf 7473265665678376) (lf 16655125669538) (lf 16655125669538)) (node (lf 6020121941324106766) (lf 11704333781004) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 32946899156) (lf 8387371883595814) (lf 32946899156) (lf 32946899156))) (node (node (lf 21381065870) (lf 15420049113160) (lf 21381065870) (lf 21381065870)) (node (lf 5658706694147429402) (lf 15416548180014) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 126681) (lf 32800540684) (lf 126681) (lf 126681)) (node (lf 207763) (lf 12943973445680) (lf 207763) (lf 207763)))) (node (node (node (lf 10231303) (lf 216397) (lf 8389848200695864) (lf 10231303)) (node (lf 31321313929) (lf 7472850127589392) (lf 31321313929) (lf 31321313929)) (node (lf 33849917) (lf 34393335308) (lf 33849917) (lf 33849917)) (node (lf 124611) (lf 16792824084500) (lf 124611) (lf 124611))) (node (node (lf 21378702983) (lf 11222518873104) (lf 21378702983) (lf 21378702983)) (node (lf 8468059687) (lf 13765133242398) (lf 8468059687) (lf 8468059687)) (node (lf 31327621829) (lf 12937530990600) (lf 31327621829) (lf 31327621829)) (node (lf 121453) (lf 8388196248887332) (lf 121453) (lf 121453))) (node (node (lf 14433815) (lf 23128240172) (lf 14433815) (lf 14433815)) (node (lf 21173665024020) (lf 7471616935095340) (lf 21173665024020) (lf 21173665024020)) (node (lf 10892384785) (lf 15965226028044) (lf 10892384785) (lf 10892384785)) (node (lf 13238136269754424) (lf 13079533871146) (lf 13238136269754424) (lf 13238136269754424))) (node (node (lf 85667) (lf 28505337940) (lf 85667) (lf 85667)) (node (lf 6697975103968410) (lf 7473130105772086) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 59093717) (lf 6626088460504078) (lf 59093717) (lf 59093717)) (node (lf 215327) (lf 17617452562480) (lf 215327) (lf 215327)))) (node (node (node (lf 9293627404848132) (lf 218455) (lf 7331843665856572) (lf 9293627404848132)) (node (lf 31590275755) (lf 6555859302240286) (lf 31590275755) (lf 31590275755)) (node (lf 35395) (lf 32804529202) (lf 35395) (lf 35395)) (node (lf 62245573) (lf 7329778860313636) (lf 62245573) (lf 62245573))) (node (node (lf 7259959083474570) (lf 13422887981086) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 25681546895) (lf 7470929203451944) (lf 25681546895) (lf 25681546895)) (node (lf 61709003) (lf 8175711867140104) (lf 61709003) (lf 61709003)) (node (lf 62770895) (lf 16790412874790) (lf 62770895) (lf 62770895))) (node (node (lf 56980105) (lf 15417633194038) (lf 56980105) (lf 56980105)) (node (lf 33200369319) (lf 7191378906877996) (lf 33200369319) (lf 33200369319)) (node (lf 59089613) (lf 24710766604) (lf 59089613) (lf 59089613)) (node (lf 26130613057596) (lf 16792292978730) (lf 26130613057596) (lf 26130613057596))) (node (node (lf 5298136284355380230) (lf 6133644954980368) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 25953662637) (lf 7895068232945722) (lf 25953662637) (lf 25953662637)) (node (lf 108235) (lf 6697969033705486) (lf 108235) (lf 108235)) (node (lf 197931) (lf 32809996336) (lf 197931) (lf 197931))))) (node (node (node (node (lf 99975) (lf 213303) (lf 16795516313650) (lf 99975)) (node (lf 5513169417) (lf 6556269740055568) (lf 5513169417) (lf 5513169417)) (node (lf 25954186911) (lf 7895481355115584) (lf 25954186911) (lf 25954186911)) (node (lf 49759) (lf 6625951826855956) (lf 49759) (lf 49759))) (node (node (lf 11279883) (lf 209257) (lf 16795519459390) (lf 11279883)) (node (lf 14642600485) (lf 7048852832017438) (lf 14642600485) (lf 14642600485)) (node (lf 8036632260609156) (lf 9776431897608) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 119401) (lf 15964957597732) (lf 119401) (lf 119401))) (node (node (lf 12853769) (lf 15419376713758) (lf 12853769) (lf 12853769)) (node (lf 10700453750265872) (lf 7190828614189096) (lf 10700453750265872) (lf 10700453750265872)) (node (lf 31863445189) (lf 12663457324044) (lf 31863445189) (lf 31863445189)) (node (lf 34422247632) (lf 9019865952186406) (lf 34422247632) (lf 34422247632))) (node (node (lf 58030741) (lf 14044996081728) (lf 58030741) (lf 58030741)) (node (lf 16257413673) (lf 7050091930091566) (lf 16257413673) (lf 16257413673)) (node (lf 8600134121530564) (lf 32797388812) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 17345856065) (lf 16798735454250) (lf 17345856065) (lf 17345856065)))) (node (node (node (lf 18098693) (lf 198981) (lf 9020143246014520) (lf 18098693)) (node (lf 14105727497) (lf 7190413076100112) (lf 14105727497) (lf 14105727497)) (node (lf 6768549873409182) (lf 7895895551027278) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 118501) (lf 6486176410133524) (lf 118501) (lf 118501))) (node (node (lf 10607664647) (lf 217465) (lf 9023582441102416) (lf 10607664647)) (node (lf 31724755620) (lf 7894102402167838) (lf 31724755620) (lf 31724755620)) (node (lf 10890807817) (lf 6485350165793800) (lf 10890807817) (lf 10890807817)) (node (lf 29152811) (lf 16792291405860) (lf 29152811) (lf 29152811))) (node (node (lf 7400970914441363) (lf 12804950881324) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 16020019) (lf 14591109146664) (lf 16020019) (lf 16020019)) (node (lf 32132931215) (lf 12941289080844) (lf 32132931215) (lf 32132931215)) (node (lf 31780467) (lf 8388196517322790) (lf 31780467) (lf 31780467))) (node (node (lf 13078081645710) (lf 14183643782220) (lf 13078081645710) (lf 13078081645710)) (node (lf 25685227187) (lf 7471893155181622) (lf 25685227187) (lf 25685227187)) (node (lf 108183) (lf 32803692556) (lf 108183) (lf 108183)) (node (lf 200969) (lf 15967641956400) (lf 200969) (lf 200969)))) (node (node (node (lf 43848327) (lf 215375) (lf 16799275997240) (lf 43848327)) (node (lf 15967659052168) (lf 7473125005498384) (lf 15967659052168) (lf 15967659052168)) (node (lf 33849905) (lf 15971281588260) (lf 33849905) (lf 33849905)) (node (lf 117349) (lf 8177087867297812) (lf 117349) (lf 117349))) (node (node (lf 27824824975) (lf 13424763366416) (lf 27824824975) (lf 27824824975)) (node (lf 14914706987) (lf 14040011151390) (lf 14914706987) (lf 14914706987)) (node (lf 31327621769) (lf 17610473234440) (lf 31327621769) (lf 31327621769)) (node (lf 12814616116631596) (lf 16798733881380) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 93847) (lf 26218131502) (lf 93847) (lf 93847)) (node (lf 8470160935) (lf 7049679344792620) (lf 8470160935) (lf 8470160935)) (node (lf 13040392777) (lf 22829618188) (lf 13040392777) (lf 13040392777)) (node (lf 128635) (lf 16240641859626) (lf 128635) (lf 128635))) (node (node (lf 11817509) (lf 6062589015505936) (lf 11817509) (lf 11817509)) (node (lf 8809037429298330) (lf 7895892329801782) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 115417) (lf 8174475721856014) (lf 115417) (lf 115417)) (node (lf 198949) (lf 32798964784) (lf 198949) (lf 198949)))) (node (node (node (lf 22720877191) (lf 218459) (lf 16793908316220) (lf 22720877191)) (node (lf 8245123388097674) (lf 7470652983365662) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 104131) (lf 16246165788732) (lf 104131) (lf 104131)) (node (lf 60132005) (lf 11704335356964) (lf 60132005) (lf 60132005))) (node (node (lf 2285640201) (lf 13423693290526) (lf 2285640201) (lf 2285640201)) (node (lf 16378768215182) (lf 7189591663598632) (lf 16378768215182) (lf 16378768215182)) (node (lf 61707915) (lf 7331424369671176) (lf 61707915) (lf 61707915)) (node (lf 62772911) (lf 14315952300070) (lf 62772911) (lf 62772911))) (node (node (lf 14868142434440) (lf 13219146793018) (lf 14868142434440) (lf 14868142434440)) (node (lf 33201942183) (lf 13767012290604) (lf 33201942183) (lf 33201942183)) (node (lf 54891153) (lf 27938283532) (lf 54891153) (lf 54891153)) (node (lf 67499759) (lf 7331291494119466) (lf 67499759) (lf 67499759))) (node (node (lf 24607806119) (lf 7189176125509648) (lf 24607806119) (lf 24607806119)) (node (lf 25819444396) (lf 7895343110854714) (lf 25819444396) (lf 25819444396)) (node (lf 104091) (lf 8316450161850382) (lf 104091) (lf 104091)) (node (lf 208171) (lf 32811572272) (lf 208171) (lf 208171)))))) (node (node (node (node (node (lf 34311) (lf 204081) (lf 8316180115779634) (lf 34311)) (node (lf 31048683143) (lf 6133919832889360) (lf 31048683143) (lf 31048683143)) (node (lf 8740695599) (lf 15418158792762) (lf 8740695599) (lf 8740695599)) (node (lf 25475661) (lf 16793090948110) (lf 25475661) (lf 25475661))) (node (node (lf 22720877189) (lf 217441) (lf 9021518172430396) (lf 22720877189)) (node (lf 8200149547) (lf 6556134180149278) (lf 8200149547) (lf 8200149547)) (node (lf 5840189336935760900) (lf 34423767123) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 29150759) (lf 7330053738222628) (lf 29150759) (lf 29150759))) (node (node (lf 6581132809) (lf 13216058474526) (lf 6581132809) (lf 6581132809)) (node (lf 6589012497) (lf 7190141419416616) (lf 6589012497) (lf 6589012497)) (node (lf 10354461197) (lf 8177086256685064) (lf 10354461197) (lf 10354461197)) (node (lf 62773969) (lf 6486178826052646) (lf 62773969) (lf 62773969))) (node (node (lf 15480331) (lf 14044994508858) (lf 15480331) (lf 15480331)) (node (lf 8668436978551958) (lf 7895478670761004) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 108227) (lf 14317562913804) (lf 108227) (lf 108227)) (node (lf 65920703) (lf 9020141366966314) (lf 65920703) (lf 65920703)))) (node (node (node (lf 99987) (lf 212283) (lf 16799274424370) (lf 99987)) (node (lf 7661178377) (lf 7893275889392656) (lf 7661178377) (lf 7661178377)) (node (lf 25954180767) (lf 7895344989902920) (lf 25954180767) (lf 25954180767)) (node (lf 6345578553394901072) (lf 9018489146722324) (lf 6345578553394901072) (lf 6345578553394901072))) (node (node (lf 44906123) (lf 209261) (lf 16798742270020) (lf 44906123)) (node (lf 14645746213) (lf 6767927609027614) (lf 14645746213) (lf 14645746213)) (node (lf 27041351) (lf 7328538151626760) (lf 27041351) (lf 27041351)) (node (lf 12674634408824872) (lf 6486178557617188) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 38083720) (lf 13424769657896) (lf 38083720) (lf 38083720)) (node (lf 30174771) (lf 7191378370007080) (lf 30174771) (lf 30174771)) (node (lf 16245767640260) (lf 19876816908) (lf 16245767640260) (lf 16245767640260)) (node (lf 64349875) (lf 8386822127777830) (lf 64349875) (lf 64349875))) (node (node (lf 29577262228) (lf 15419385626688) (lf 29577262228) (lf 29577262228)) (node (lf 25818393768) (lf 7895066622332974) (lf 25818393768) (lf 25818393768)) (node (lf 61017) (lf 15968178829324) (lf 61017) (lf 61017)) (node (lf 199555) (lf 17624979800106) (lf 199555) (lf 199555)))) (node (node (node (lf 43330181) (lf 211273) (lf 8317005554812984) (lf 43330181)) (node (lf 31317118629) (lf 7190825392963600) (lf 31317118629) (lf 31317118629)) (node (lf 8740696625) (lf 14521856968712) (lf 8740696625) (lf 8740696625)) (node (lf 120551) (lf 9019451219403796) (lf 120551) (lf 120551))) (node (node (lf 10611334663) (lf 211325) (lf 17624996053096) (lf 10611334663)) (node (lf 14911036971) (lf 7472302250819614) (lf 14911036971) (lf 14911036971)) (node (lf 5912387943877872648) (lf 9018624975064072) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 62248619) (lf 16792828278820) (lf 62248619) (lf 62248619))) (node (node (lf 55913107) (lf 13770112929836) (lf 55913107) (lf 55913107)) (node (lf 13388309) (lf 7259960945171500) (lf 13388309) (lf 13388309)) (node (lf 14321487285390) (lf 16239836547084) (lf 14321487285390) (lf 14321487285390)) (node (lf 64874167) (lf 16799271278630) (lf 64874167) (lf 64874167))) (node (node (lf 38679886864) (lf 14596229081166) (lf 38679886864) (lf 38679886864)) (node (lf 25416259227) (lf 7472305472045110) (lf 25416259227) (lf 25416259227)) (node (lf 111193) (lf 32811046924) (lf 111193) (lf 111193)) (node (lf 199949) (lf 13081949796400) (lf 199949) (lf 199949)))) (node (node (node (lf 43855495) (lf 214357) (lf 6909218880781372) (lf 43855495)) (node (lf 5372024291182269986) (lf 14175571057680) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 34544646841) (lf 17614499790374) (lf 34544646841) (lf 34544646841)) (node (lf 28625445) (lf 16799266560020) (lf 28625445) (lf 28625445))) (node (node (lf 23529856647) (lf 13770105589776) (lf 23529856647) (lf 23529856647)) (node (lf 5444222897855679502) (lf 15414400696350) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 8177645701663880) (lf 7331012052807688) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62233261) (lf 9023576535522340) (lf 62233261) (lf 62233261))) (node (node (lf 48049799) (lf 13768365740086) (lf 48049799) (lf 48049799)) (node (lf 25684176563) (lf 12804939609132) (lf 25684176563) (lf 25684176563)) (node (lf 28105874065) (lf 13491852301324) (lf 28105874065) (lf 28105874065)) (node (lf 128747) (lf 8315766725174314) (lf 128747) (lf 128747))) (node (node (lf 30780246661) (lf 7047751441333264) (lf 30780246661) (lf 30780246661)) (node (lf 17070651) (lf 7261199774810170) (lf 17070651) (lf 17070651)) (node (lf 38427) (lf 32786374670) (lf 38427) (lf 38427)) (node (lf 197927) (lf 17618526308400) (lf 197927) (lf 197927))))) (node (node (node (node (lf 71301) (lf 205107) (lf 16792831948850) (lf 71301)) (node (lf 8104935923207842) (lf 7048713514014736) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 8471211551) (lf 7895069038252096) (lf 8471211551) (lf 8471211551)) (node (lf 47693) (lf 9023436143777806) (lf 47693) (lf 47693))) (node (node (lf 52765321) (lf 202083) (lf 8390123615475772) (lf 52765321)) (node (lf 6051088909) (lf 7259821627168798) (lf 6051088909) (lf 6051088909)) (node (lf 30791799493) (lf 18266200072) (lf 30791799493) (lf 30791799493)) (node (lf 61198023) (lf 9018903611069476) (lf 61198023) (lf 61198023))) (node (node (lf 10884489743) (lf 14044987168798) (lf 10884489743) (lf 10884489743)) (node (lf 8737020457) (lf 6768203829113896) (lf 8737020457) (lf 8737020457)) (node (lf 14651005453) (lf 9021511193108488) (lf 14651005453) (lf 14651005453)) (node (lf 67492585) (lf 6697697377021990) (lf 67492585) (lf 67492585))) (node (node (lf 95899) (lf 14594750326842) (lf 95899) (lf 95899)) (node (lf 14970409) (lf 15416279744556) (lf 14970409) (lf 14970409)) (node (lf 11969020535546948) (lf 17616110380044) (lf 11969020535546948) (lf 11969020535546948)) (node (lf 34425396414) (lf 8176266186360874) (lf 34425396414) (lf 34425396414)))) (node (node (node (lf 5509637) (lf 197951) (lf 17624981897266) (lf 5509637)) (node (lf 6587435529) (lf 7049400708787216) (lf 6587435529) (lf 6587435529)) (node (lf 50165431) (lf 14183087250504) (lf 50165431) (lf 50165431)) (node (lf 34418831568) (lf 16790408156180) (lf 34418831568) (lf 34418831568))) (node (node (lf 9432437527680004) (lf 209263) (lf 9023580830489668) (lf 9432437527680004)) (node (lf 31855040165) (lf 7893827524258846) (lf 31855040165) (lf 31855040165)) (node (lf 60661447) (lf 11288260397064) (lf 60661447) (lf 60661447)) (node (lf 61197001) (lf 16791486096420) (lf 61197001) (lf 61197001))) (node (node (lf 27955371144) (lf 14182428744744) (lf 27955371144) (lf 27955371144)) (node (lf 32664022707) (lf 7262021992618024) (lf 32664022707) (lf 32664022707)) (node (lf 106063) (lf 32787933196) (lf 106063) (lf 106063)) (node (lf 32946899156) (lf 16793097239590) (lf 32946899156) (lf 32946899156))) (node (node (lf 5155429569463331854) (lf 14183098522696) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8471209515) (lf 14179597589550) (lf 8471209515) (lf 8471209515)) (node (lf 60951) (lf 17617452562444) (lf 60951) (lf 60951)) (node (lf 203659) (lf 16241715602480) (lf 203659) (lf 203659)))) (node (node (node (lf 69127) (lf 206155) (lf 8177092699136056) (lf 69127)) (node (lf 24874666633) (lf 13213498376208) (lf 24874666633) (lf 24874666633)) (node (lf 17070649) (lf 15971274248200) (lf 17070649) (lf 17070649)) (node (lf 124651) (lf 16792287211540) (lf 124651) (lf 124651))) (node (node (lf 21378702987) (lf 219517) (lf 21378702987) (lf 21378702987)) (node (lf 8468585999) (lf 7261745772531742) (lf 8468585999) (lf 8468585999)) (node (lf 27030030985) (lf 16790405010440) (lf 27030030985) (lf 27030030985)) (node (lf 65918635) (lf 16793902024740) (lf 65918635) (lf 65918635))) (node (node (lf 55913093) (lf 14594746656812) (lf 55913093) (lf 55913093)) (node (lf 16009749) (lf 6556823253969964) (lf 16009749) (lf 16009749)) (node (lf 107089) (lf 12666678561804) (lf 107089) (lf 107089)) (node (lf 16271594041) (lf 12254897004586) (lf 16271594041) (lf 16271594041))) (node (node (lf 22051) (lf 15421659725908) (lf 22051) (lf 22051)) (node (lf 33738815147) (lf 7261748993757238) (lf 33738815147) (lf 33738815147)) (node (lf 25473609) (lf 6625951021549582) (lf 25473609) (lf 25473609)) (node (lf 206095) (lf 16243057784880) (lf 206095) (lf 206095)))) (node (node (node (lf 9808650761) (lf 210263) (lf 8386962519522364) (lf 9808650761)) (node (lf 23533541003) (lf 6063278089326622) (lf 23533541003) (lf 23533541003)) (node (lf 34410429628) (lf 28369254448) (lf 34410429628) (lf 34410429628)) (node (lf 61196997) (lf 11429457447972) (lf 61196997) (lf 61196997))) (node (node (lf 6132957785691270) (lf 15419373043728) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 25681548943) (lf 7048716735240232) (lf 25681548943) (lf 25681548943)) (node (lf 20223499) (lf 6697968228399112) (lf 20223499) (lf 20223499)) (node (lf 122603) (lf 6626366559638566) (lf 122603) (lf 122603))) (node (node (lf 48573065) (lf 14182432414774) (lf 48573065) (lf 48573065)) (node (lf 25684176551) (lf 7472304129867820) (lf 25684176551) (lf 25684176551)) (node (lf 54894225) (lf 32793711628) (lf 54894225) (lf 54894225)) (node (lf 33872445) (lf 6908804147998762) (lf 33872445) (lf 33872445))) (node (node (lf 15690632610948) (lf 7892176377756688) (lf 15690632610948) (lf 15690632610948)) (node (lf 33341) (lf 7191380785926202) (lf 33341) (lf 33341)) (node (lf 113355) (lf 7331012858114062) (lf 113355) (lf 113355)) (node (lf 207143) (lf 32803692592) (lf 207143) (lf 207143))))) (node (node (node (node (lf 71303) (lf 219445) (lf 8176267260102706) (lf 71303)) (node (lf 86569) (lf 7893138450438160) (lf 86569) (lf 86569)) (node (lf 11193036840655902) (lf 7895343916161088) (lf 11193036840655902) (lf 11193036840655902)) (node (lf 58043085) (lf 11289871009812) (lf 58043085) (lf 58043085))) (node (node (lf 71179) (lf 201065) (lf 9023579756747836) (lf 71179)) (node (lf 14641550861) (lf 6415534129699870) (lf 14641550861) (lf 14641550861)) (node (lf 8036632798268098) (lf 17610473216008) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 64868007) (lf 13078728564772) (lf 64868007) (lf 64868007))) (node (node (lf 12853773) (lf 15414394373662) (lf 12853773) (lf 12853773)) (node (lf 5478632320136138768) (lf 7894103744345128) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 5984022775292528652) (lf 9023572777425928) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 34422249704) (lf 8316178505166886) (lf 34422249704) (lf 34422249704))) (node (node (lf 49100435) (lf 26221277242) (lf 49100435) (lf 49100435)) (node (lf 17068585) (lf 7893829671742510) (lf 17068585) (lf 17068585)) (node (lf 32940337813) (lf 15967641956364) (lf 32940337813) (lf 32940337813)) (node (lf 33878625) (lf 16795514216490) (lf 33878625) (lf 33878625)))) (node (node (node (lf 9705989) (lf 215361) (lf 8316455798995000) (lf 9705989)) (node (lf 14103628297) (lf 12526303603728) (lf 14103628297) (lf 14103628297)) (node (lf 50163375) (lf 7895895282591820) (lf 50163375) (lf 50163375)) (node (lf 54887) (lf 14313536380948) (lf 54887) (lf 54887))) (node (node (lf 9434640309031940) (lf 213369) (lf 9023170124238928) (lf 9434640309031940)) (node (lf 31720821924) (lf 7190414955148318) (lf 31720821924) (lf 31720821924)) (node (lf 102985) (lf 16789599701000) (lf 102985) (lf 102985)) (node (lf 120427) (lf 8175440747327524) (lf 120427) (lf 120427))) (node (node (lf 47000211) (lf 26216558632) (lf 47000211) (lf 47000211)) (node (lf 16654588003474) (lf 7895478133890088) (lf 16654588003474) (lf 16654588003474)) (node (lf 6020685853485732878) (lf 22024308748) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 32946899156) (lf 16793902549030) (lf 32946899156) (lf 32946899156))) (node (node (lf 25543128214) (lf 15420057501768) (lf 25543128214) (lf 25543128214)) (node (lf 5660817894048293930) (lf 6768205708162102) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 111255) (lf 17618526308364) (lf 111255) (lf 111255)) (node (lf 209815) (lf 13081412923440) (lf 209815) (lf 209815)))) (node (node (node (lf 10235399) (lf 218445) (lf 16798739124280) (lf 10235399)) (node (lf 12667110115464) (lf 7895062595801104) (lf 12667110115464) (lf 12667110115464)) (node (lf 17068593) (lf 34393341452) (lf 17068593) (lf 17068593)) (node (lf 124579) (lf 16793092520980) (lf 124579) (lf 124579))) (node (node (lf 23526186631) (lf 13421542128656) (lf 23526186631) (lf 23526186631)) (node (lf 6319525391) (lf 7262020650440734) (lf 6319525391) (lf 6319525391)) (node (lf 28104297097) (lf 14311925768200) (lf 28104297097) (lf 28104297097)) (node (lf 28628525) (lf 16795512643620) (lf 28628525) (lf 28628525))) (node (node (lf 77459) (lf 26217607212) (lf 77459) (lf 77459)) (node (lf 21173666596884) (lf 7893829403307052) (lf 21173666596884) (lf 21173666596884)) (node (lf 13040393801) (lf 16377544461324) (lf 13040393801) (lf 13040393801)) (node (lf 13238136269746232) (lf 13491852304426) (lf 13238136269746232) (lf 13238136269746232))) (node (node (lf 87715) (lf 30107562080) (lf 87715) (lf 87715)) (node (lf 8809175004832938) (lf 7895342573983798) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 56994505) (lf 16789869710350) (lf 56994505) (lf 56994505)) (node (lf 218399) (lf 13494536666160) (lf 218399) (lf 218399)))) (node (node (node (lf 9293627406684678) (lf 210267) (lf 8176268602279996) (lf 9293627406684678)) (node (lf 31590276779) (lf 6766965536346142) (lf 31590276779) (lf 31590276779)) (node (lf 38467) (lf 32804532280) (lf 38467) (lf 38467)) (node (lf 62245541) (lf 8174203796737060) (lf 62245541) (lf 62245541))) (node (node (lf 7259959083474566) (lf 11841668929566) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 32128196263) (lf 7893141671663656) (lf 32128196263) (lf 32128196263)) (node (lf 53843595) (lf 8316449356544008) (lf 53843595) (lf 53843595)) (node (lf 122575) (lf 9018903879504934) (lf 122575) (lf 122575))) (node (node (lf 24735459464) (lf 15419383005238) (lf 24735459464) (lf 24735459464)) (node (lf 25683650215) (lf 7261747651579948) (lf 25683650215) (lf 25683650215)) (node (lf 30253882001) (lf 25248686092) (lf 30253882001) (lf 30253882001)) (node (lf 13378873889699900) (lf 9019866489057322) (lf 13378873889699900) (lf 13378873889699900))) (node (node (lf 5299825684777029154) (lf 6415119933788176) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 50690747) (lf 13768891338810) (lf 50690747) (lf 50690747)) (node (lf 128723) (lf 6909075267811342) (lf 128723) (lf 128723)) (node (lf 199979) (lf 17623358165040) (lf 199979) (lf 199979))))) (node (node (node (node (lf 75403) (lf 214327) (lf 9021516830253106) (lf 75403)) (node (lf 14103629349) (lf 6767375974161424) (lf 14103629349) (lf 14103629349)) (node (lf 50691771) (lf 14182013508672) (lf 50691771) (lf 50691771)) (node (lf 48719) (lf 6907426805663764) (lf 48719) (lf 48719))) (node (node (lf 19668491) (lf 199021) (lf 9023167708319806) (lf 19668491)) (node (lf 8200149517) (lf 7189590321421342) (lf 8200149517) (lf 8200149517)) (node (lf 8036632797480068) (lf 6272594664233992) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 16267907625) (lf 16239836553252) (lf 16267907625) (lf 16267907625))) (node (node (lf 21242377) (lf 21918969886) (lf 21242377) (lf 21242377)) (node (lf 10700453750263824) (lf 7261197358891048) (lf 10700453750263824) (lf 10700453750263824)) (node (lf 31864494789) (lf 12938336279564) (lf 31864494789) (lf 31864494789)) (node (lf 34421723344) (lf 6697972254930982) (lf 34421723344) (lf 34421723344))) (node (node (lf 49362068) (lf 14182435036224) (lf 49362068) (lf 49362068)) (node (lf 25952612009) (lf 7190829419495470) (lf 25952612009) (lf 25952612009)) (node (lf 7755433910044820) (lf 17616915689484) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 131809) (lf 9023165023965226) (lf 131809) (lf 131809)))) (node (node (node (lf 18106885) (lf 200005) (lf 16793101958200) (lf 18106885)) (node (lf 14107824649) (lf 7471888054907920) (lf 14107824649) (lf 14107824649)) (node (lf 98881) (lf 14596209420366) (lf 98881) (lf 98881)) (node (lf 120549) (lf 6626913899537428) (lf 120549) (lf 120549))) (node (node (lf 6316368399) (lf 219513) (lf 17624989761616) (lf 6316368399)) (node (lf 89647) (lf 12803060560926) (lf 89647) (lf 89647)) (node (lf 14112033289) (lf 6626087655197704) (lf 14112033289) (lf 14112033289)) (node (lf 28087851) (lf 9019865683750948) (lf 28087851) (lf 28087851))) (node (node (lf 76309) (lf 13425307579436) (lf 76309) (lf 76309)) (node (lf 14968357) (lf 15415742873640) (lf 14968357) (lf 14968357)) (node (lf 27836386959) (lf 13078728558604) (lf 27836386959) (lf 27836386959)) (node (lf 31780455) (lf 9021515219640358) (lf 31780455) (lf 31780455))) (node (node (lf 17055249) (lf 14595960645708) (lf 17055249) (lf 17055249)) (node (lf 25685227179) (lf 7894105623393334) (lf 25685227179) (lf 25685227179)) (node (lf 126663) (lf 17620136927244) (lf 126663) (lf 126663)) (node (lf 201993) (lf 16242520911920) (lf 201993) (lf 201993)))) (node (node (node (lf 52236935) (lf 216399) (lf 9023441780922424) (lf 52236935)) (node (lf 15967659051144) (lf 7895337473710096) (lf 15967659051144) (lf 15967659051144)) (node (lf 5769115597764849712) (lf 16383598451748) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 28627557) (lf 8388194101403668) (lf 28627557) (lf 28627557))) (node (node (lf 27829019279) (lf 12803737941008) (lf 27829019279) (lf 27829019279)) (node (lf 14910510607) (lf 7895476791712798) (lf 14910510607) (lf 14910510607)) (node (lf 8177645701663940) (lf 7330599735944200) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 62248653) (lf 9023164218658852) (lf 62248653) (lf 62248653))) (node (node (lf 41758355) (lf 12806293058614) (lf 41758355) (lf 41758355)) (node (lf 5586648824694721558) (lf 7190416834196524) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 10891858449) (lf 12254897001484) (lf 10891858449) (lf 10891858449)) (node (lf 63091) (lf 32793714730) (lf 63091) (lf 63091))) (node (node (lf 26497573) (lf 6132957760207888) (lf 26497573) (lf 26497573)) (node (lf 8809174868251802) (lf 14592988194870) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 111305) (lf 16790406583310) (lf 111305) (lf 111305)) (node (lf 199973) (lf 17617720998960) (lf 199973) (lf 199973)))) (node (node (node (lf 44372615) (lf 207763) (lf 9020693538703420) (lf 44372615)) (node (lf 8245948021818506) (lf 7892865451577374) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 100933) (lf 32804534332) (lf 100933) (lf 100933)) (node (lf 8601235784829092) (lf 6274522567693348) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 4464141) (lf 12528863702046) (lf 4464141) (lf 4464141)) (node (lf 16380782793870) (lf 7893279110618152) (lf 16380782793870) (lf 16380782793870)) (node (lf 8247326714725514) (lf 9020274242518024) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 62770863) (lf 15965226033190) (lf 62770863) (lf 62770863))) (node (node (lf 29039340680) (lf 13426116558906) (lf 29039340680) (lf 29039340680)) (node (lf 6697699689188502) (lf 7262022529488940) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 59089553) (lf 31165800460) (lf 59089553) (lf 59089553)) (node (lf 67499711) (lf 8175716430542890) (lf 67499711) (lf 67499711))) (node (node (lf 23532490375) (lf 7259544870211600) (lf 23532490375) (lf 23532490375)) (node (lf 97855) (lf 14043769247802) (lf 97855) (lf 97855)) (node (lf 128667) (lf 8386818906552334) (lf 128667) (lf 128667)) (node (lf 216367) (lf 17624163474480) (lf 216367) (lf 216367)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f6465712199821289a0e342842e68783ce666a31a3fb8f563f483f2003800a0008ff23d7911e3fa8f4e3e2889a66fa2d619383c63d899ae15999e664a868a6539a1a1959a028828a0205b46574008cc231d8d7a1959a15229c22e059465738288a618c43cf3d884a268384866608d0a687889a66f842e66b83a6895801e008805602583ce023992a680994e23a8cc21a299e66868656666a2da8b3a25a1938ff22808a223d79a124478c7635b8dd1195c2666808cc223a8d0a4a48d8e13f8dd21df8a0267e86ba0fb8fce3f48f4e3d5907a406890e1958b1a3908e694a4da0264a9a122938a224a462570e9a30d449cf5e3f54fdb8c08d763fe8c763db91253d8d9ae3d8a2566664f6314183a68c3a32a14184a268384866608d0a687889a66f842e66b83a60f3808e64a994e151853e0999a126799a1a36384fe1df99fa1ae8e620fb8e423f68f62195632b14199ae0e9801e0f8a25364a8cee1519a11687c89a66f99ae0e9857e68785068c999ce121a25266063270e98682349d94e3499a19687c89a66f83a6687999a885848612399ce683867a1a099e66539a1a0238cf60f8856664a9a1204d8cbe35d84d63fa8f4e44f8dba8c8ca02288a20a6805a1f15f99ae0e99a1e67ea31e6738486128998216685966859946366814613e855e456cf0a38f4fb74568fb58c7c3a619e8682679994e686855a349c08e33d83e12a1ce722cb8b362e289c623d80ca2a18d2625a5a1f15f99ae0e985a2164859e68599826518d9a121814667384fa19e855a679489b0e99a1e653808e226a30f8bc83e1891e246666630335d84cd226da1e65383a68c0889a673a2d61aca30d8c5c8a218c489b687994e0e9889a8c3e30a8684d8b3618d8a300489b8c0999a8c5a31a3fa8f4e400a30e22687f2679489b141842e66b889a18c631b8b499ad8c5d99a8c599ad8c3da1e653826e0e9a30d8c5e21616186ee67e63130ce8c018b5e2d66666303687994e09b83a68c0a30f89c9a198c0c3ca1e587a61e884e613aa3028c2ce4e68663073f391864006303686a2e70e9a1a209b808e626a2e68bf88fa3008b3239b62ff32d80521058cb60148e9a8bec2ce1c362e70e987468685a1f687999a8b9a2ed8bdc03e13986718bbe2ee8bcccf668662ef0e983e200780228bb867232784fd8bbc27e1e087a2686a23a30c834d8aad92a00799ae0e9853e15199e668487828aa62571449929687e2561aca2e66879a198bad00218d5a1f0e98cf639383e2008866d229c8a66876257895a2e70f2a2e3686a2df3938e61895e2da6738696679a25668662db130a2d710b99ae12184a2660a2166838d0a0fb8fd23d58fee8b4d92a8b3c13614484c9895c42e66b83a633d8e4e0f8802200a8056025a27264a9a021de813614499fa16184ca3fa8fee3d38f564008fd2895998212199ce8b2c88e18c62570fb8d02343a25632d9a162888d8268462c73f4a2c34628fed407c3a600783e13d8cf6240762bf0c787b18aec3a60f862b78a88f89892c3a689262b323c809633e89358abc8f20258cfa24e62ab36384fd8a9c3a633883d58a8d1863fa629f2ec82fd296c02e13e4a4f2968bde293629b23c893e0148c368a5c9ee29462932568bbe273628f05ba28b452a28743f8f958a0cbae89fcc322d0627b3e4a277459908189cce4e19c626f04d852e05b626b0e983d1899c3a60258cfa0f652974598fc14a4d2961a0868e67399660f883d666b84a212192926836263368815213f62471e099e55a2ccf6393867200883e14a4d68a6608d3a11295e2342857e4a4929600880560f3992a891a25a66685e638ca25f3638dd1896c1368958f4e3f38fea0fb84ca1ac864a1d4866666f62573e2816d5a2d9824a5968a894e216165859a6519a160518d9a13e624f36e8fea461913d892c77a199866a0088c820f8624764a9946095820250862433088baa314623f28898313e8d1a63e841ef2fe8a4907ac1ea00b81ed88ece4e39a623765999e61a7994d88cc3b20c5831e19c622f0298d0a0fc622b0d693b9889c31a888c152300621f0518d8e140621b45c917641b509b4589099885d98266b8582666596f06aa21165ac44a10c9969654d9521a3996d884c3120da49b326c899a2e2620f3b68ed632d49d30c98051271c9d22d989c5882c8f22cd8cf224f4d970e98cfa0f84d933658d9230062073918e61880cbbe0be61ff0c5831a01461fb2ef82fd430d106354d1964324d4f3548c623534a2f2768a2d3dccf7243061f72548a9587cced23c761ef2798a4587aced23958671879d976669845266c61e33668501877c4f213e831e36783033688c010bbc3022db82ed1ebc78e05384fd1eac7ae2ff87a9876c2be0c88379875c5f210a61d30ca836d873c71a200a1cb19286c5871c12627261c319287c61a961bf0bc82f6046874d86ce1b286ee1ba573837e53661bb0e1a1b70e293e186cd596612838252761af0c4836d86acca631fa1a702383e1868c26e19b619f0e583c1) (ReplayFast.packedGroup 6 0x4d816d004d9ae00399660048432660842e1b483b21189a0e348842603380d200c989a19b8c823948b8a2ef8d69004d9ae0ec800e65983963d386d239a87528c0857e220999a142a2ee8c28426125a2da68384ca390a2363ee91863fa911a8c3801204e9a1617c994588dc00e659839688d44cb0039966142857e0ec8396868a2f26539a1601d85f20f099463ee813a4618fea132630b00399663248d2a3489a166838cc68bc62ef8c2a2ed220d9ae3d38e6a8c0857e0039966174878267e99e614c88818c0c7521b483b200399668c2a2ee106842a1258d2a6839a16331a2f266687821e599e667e853216888818bcc3b200399660e5850a1638d7a1338ff24598fc20f08076868994d8bbc6d2885c3b200c866d004cd7a341801139acf4e1b4a301220ce6a2208fbe19586313d3d9ae0ec99823d3857e165a21616685926519a1667e814636687961404f4f66b800e65983963d391863eea3168b6a2378bc83c139ac00e65983961f085326868e4e8bb9a1233383c288d807e6808cf22cd8e698bbc3b2393a2ee00399660e5989a339a31e0f0a2363348cc68689a0268386da23c80922cd89b224e631f00399668bcc06e64a4f4f66099ae8bc8f4d8c6c132080815d8bccfea3f383b200399660e586b28bc86ce0fa8c6231b8d0e67e800200280aa68599468c583c21348fbe666918a36685e605190061408782679888218c63170039966891c53664a4f4f0ec8f4e8c2866d3d3cfea66b83b209ba31a3d3800e659a31614c850a89163171d4800e6598396133a3158c6c00e659826e3fa8fce66099ae0e58c6e0fc800a8c087528c3a317666878288d630f0e5850a13263030ec8f4d8bcc00e65983961ac86d266084320fb62ef1b5827219b62e7336a2dd8b8cbae2e262db32ea2e18b5da028aacb3639c625b8969a018a3c0d2109625b00399661a3994e686a257024a209894c3aa0039966679a2361a199be68686d2393a1a1004c4d20048c75893c6ee89261a7402913345991310cbc3320cb8051687c96e280a2b15a2c22e64a4f573d5815d4a4d18a3e3515b4699169453c5d603184fa3238429450cfce461900218b43670d981dd447c39a15f83ee0fc86ba02a99fa1779945420cd9e300507b8c1863d290c3a68694a3b2908a3a30043df0e98ce20f74f9701a8f95406ccee3f6c3a60f74f9708b815d24fc8f224f4f6f0348b893dac65645043cf35d839e04d8a220f34f6303184213d7c63a3d5cf8e195d18a40143e3106841e00b8c8e14043d733d83d30e983d50f3e24e134400f0e983d200387520f88656141a2f20f7802268683ce89c855e15999be666875a6794a8701c8136288a28e36e46570f899ae0e983d633b9a123d786550f8c3d200387522a183e2673a32666f9a1a0e996890f8ca860f4800e1d483a66868cf60f88022023a27265399be1a299e63d5999a1d799fa23087f93d5c3a60f4800e1d48cf60f8802289c99be023994e64a809600799ae13f8d8e68485464a44f4f8c28669349c26e89c4a876868a8666f83ca8b74a87349999a14183d2003864a1d699e6159992a684813635d8f626739a1a1a0994e0f48506349800e192999a1d699e664a81361599a1235d875e67e83c60f299ae0e9989a8c88f561239a0e32f8dba44f8f4e3fa84d2162858e6519a160318d2a87586f61be8a853d5d99a35d842e660a2161348fea3fb8f4e3d5913e3f483ee3188db93d8d99a10b848612899828859a0e34283ee8b184d1349c3d2003855a1f499e531ccf6e45347a34618fcd0f4c3a60e6839e0e8998266699be0f484866738c720f2855a67986966539a1a09ba27239384e613a87961e987a28b94c730e899be0e7999a0e9a2ee34943d30e7999a0e983d21958cee15783d50f4c3a266f839e66683a6141a2aa0f4400f66b83a60038c72141a2520f54f5f151992931cc00e0e98c7233b83d60f7856602399e6653868a686a2de66f4c730038655226c3a60258cfa0f7465768683cf68499ae0e98cf60f583de008802a0158096023992a6808a4e6538a220f38d6e35c8d76685999a15699e61a5868a67399be393a27219b8cb61e584da1b48d1667e9982683844a16495f90f3da123328a2223a8cf636e91464528f5e3da90823e5890e2c6816e04d999a15699e61a2a23a66f400f66b842e22699be687800e673867a1a0a31e8c999e66539a1a66685060f185668c6992a6848fea3fb8d763d38f56400913e3f4a32218c8dba1c68c6232f83ee683848e660400f687889a66f842e66b848612899826838d0a3d883ce0f18656156855e6799a121a28cbe6539a1a3f6901a00388ea31c83f26808fce8828f4e280913e36e4fdb1938fd9406d9ae1289a0e67984866608d0a10b901a3f6c3ee3f38f4e3f6501b66b84a26839a1232f99e61219982342842e1ae99fa3f68f4e4468c7635c9a1612891593f6d0028c546573d884a268384866608d0a687889a66f842e666a2d68c6864e3fb8f563f483f200386566848cbe)) (q (ReplayFast.packedGroup 6 0x40ec77240e904f465904d8e0cc1e574cb062408b1d444d5d257b8c2a4448bba8e1635f2c18b9a3068b25574d5d28e094de0aaa35e44495f23a08ba28e287ee5758722192881e3aba38f45686c540dd1a640d638b8e2a38e0d4638b57c8ba28d795d23a0a38a4328722465916e3ab638f8e094de57482aa4448be22f9a38e46990368e487fe8e5cf42237639344495f25748e821c8a1ca1b195d6191883e1ec638f2f990c60cfa38b3049a118e1cf463156383444a37f0aca2d537ecdfa8dd515b4569035673d9ce0bb637b25190df46990de2d863773a28e9232d635f3caa35e8dccf2e57c636f8b588568dacb863c6627f2c2a27d41cd07641c636709f8345444d5da44494de0df83864f995ee8d8cbba30a8afe314511344495ee3cfa36142fd16242f6363444a35f57ba35b30aa3572ee8c55579cafe4f951138d595d257c95da1c98e82491924a30e8ba20e293e60ac996e884819e06e95e68d68bb22ef95ea5778c0a2ab8c4e444911645f8ead8d6d9821d382f58d5d5f23cc95d98d4cdee254a34f2798a89872ce821c8a1c98d0cafe316633f21aa1d18cec8321fb88d167ec31267e63372c48c018cbc08203da1fe0d263272b78a958c8cb868c7c83a8744aef3098aee314503f45d903d8c6cdee2a263172158f1a2ff836d8b5c85686b62d33b38eca32d62ab2c48eca396628f16f9fa1896ced221a8f252d0cb0a2d0625330d8ace2798a492cecb0a2ce6247445911188ac876685cdf23c85a1309f829a57a8b062e48b2537fcdfa37f8cb5683cec61f38ee9680cdde3798cb567ec8460b2836d673c0f6042a1fd66bc3120d2596f0b1996d0c9c3260678369666cd8e13e59830a5828a01459474659191433d0ce3ba917646650934329196424592b45d90cd216c85a0b2a1d1626c2b20bd568b3458f15447cbd23ba4faf4458fad417d112445917d3fbc2ba3a587053f3c2b287443c301f83c13f0cbae30c8b3d3e3c0e63d4cfce4618f75329cd3234b8b8931aced226cce963c6482b0ea8d328a346530ea874e1ba8b8a34ca32118ecc9e329827619c43bf003996666ba2460ef968a66b43bf66b8fc267e889619499ae3f099fa15f801266f800e659839620a99460ef998217c85d6685999a35e84ce3fb918a40186390efc6ba10c862e40291660ef911d20bccf28aa482b1948fc267e857e0d6882e4009186417882920bd9ae15f8639194d9ae3f099fa15f801266f800e659875e6668652175994664a853608089b221f863a400835a461864a417882d26ccfc267e801266f875e666865217599ae003996664a8536651820201b857e26c863a401918a3e3a31926cc00e6598fc219499fa00499be1d7999a175825666b992a14d99460808c6a10b845a67384626838d223d485da202874e6848d2264a989a1b986ea26c9a022938a2288a93d126cccde26c8d6988acf263f5cbfe0de4f5365199fa00499be1d7999a0eb8756679875236385621eb84fe00b84261b9837a88a4c6b66b8fc267e801266f875e6668652175994664a8202003996601b85360958756679839631a83c23338cc619f9a1268399ce15884964f94c6b66b8fc267e801266f875e6668652175994664a8202003996614d857e3ef918a4018635194cfc267e801266f875e66699ae15f800e659839666086ba10c865265185e66858d0e0fb8fce4618fba64a800e659843200499be0e5853601b83c21a38cba334994e8b59a19194d9ae0039966660843200499be3f099fa1ae857e0e580aa0fa8fce3f491864628fba3d4a316194992a01b81320f08c6a00543bf31883963f583be0fb62373248e613facc9e3984fc33f0842e003996666b845a10c99ce66086de89488c21d34fc300499be00399660e58fea66085d217b85ea66b999a6859946142a3363fc91663f0868e6539a1a88d8cba334a2d5447c3963f08fd60f080020fa4feb447999a15f800e659839689699ae8c7992a04d822e0578f923e291664618fc23fa83c231984d1896d11e666800e659850a66b511f00499be003996617899ae6858d0e4478fce461913e3eea246685801266f800e65983961a1867e67999ce1df88c21e29a123338d7236e83c2280807e896478b15887f9004c0128ce46571958fbd004c012673800e659878a8d09999882cd228cf478b8cba32667e99ae16187521e2878666b800e659850a00499ce11683961a6994e686a31e88283c23ee91863faa2d18d2cce6374620b0039966626a2098c9c012673800e659877a8c963470538c01882ccd23339a02684809228ea2098d0c7828c94a5b34a8d9a29684298cfc0c610a633b00499ce00399661a6994e6868d270ec8d258cdcd7a16f813a134633337b81e98cbc012673800e8c999658cac26e199c3b219963271a499e58c8c0d2108630f30c83498c2cc6e36e490f23a8a2224363030ec8e4e19b508743f90858bcc1f605762ef1e88fb98b6cc82446cc9e3744f4f3398e6139accda3984e433468cb5220c95a01444cb) (ReplayFast.packedGroup 6 0x54464c30e0941992fcc3692764bb0ada42192dcc0a2e48c4e8fa910a09f90f60bc82ee2de8b821c5a3723ab64b309f8b2592bcb7e2a664ab57a8b25929e3e63b864a337c8f25927c3420d4a49b0c787f9925cc2a0d264932e1836d923c2ca3a588721c1648b2fd8a55921ce9621c8f25920c86a91fced23c6647b2d78ead91dc08a293647332da46f27c8de22a2646b0ca8379424d0922c764673dc919d364e3763c54a833648a8227f646327b8a49917c94629a645b0228931462c8fe2c742cf0b39189430d0c22c7645730d95d528ac9022c88a2a914d0aa434644f40da1c98f6cc0a8f662f78bda211912cb22354910631363e330589028f88b21911c3120d064430af805190fccf224d4e734448b1d399ce723208e65195e19e195864190ec9da29a6437331a19d8facc0a3cba3db31390c22c963cf0c4a3c330c83418edc2be09e62fb34a84298bdc17629a62cf3548b213d9cf6631d629b0fe870d88bc4068be4d970258d95877c9da29961d70248935870cdaa29440170058f91775c95226f596b020808a2cf51a702f8b89465c08e2d1518b0b08051428ca2a29990b24285187024a29945dcbb28fa5173304a3cd459e3b68f051630eba1dd457cbbe8f643cf14b83cd454c71a870514f2b49dd50f0ccd20f043e30eb83e144ec3ae453490f332890d296c3ae29651231119969445c0428bd50ff115a22d43ec39e8b343eb0e683e941dc3aa87543f30e683f10fbc39a0fb44d30e784d1135c39e13544cf0e784cd241c8ea241490b23a890929acc3e29a4b1f2c18b1d313cc3a313435f310835d29ccc3e29c4a6730f8a6529bcc3e29b505b41d905940cd07640c50eb44590e93d6d1163d6401745980153dfd1663df507f462907d3efd18a3ef50ab45890a93f9d1623f9509f45d909d43dd17645c502b45d9029438d19643850a746590a5409d19640950e746990e5412d1a64125063418915d43cd06244e508b4189089278d0fe2784f9f43f8f9d3e0d0fe3e050ef461915131dd12231d4bd743d8bd543ad0fa2f550e743b8bd5438d0f22f54b634398b61427d0e22d84f5b43a8b61278d09e27840173d6801590ccd0a0fdc39a0fd642f1e584f632784f290ac03e19c46d739382721b5866d909c3128f2c2b20db63af2efa3c989ccad28eb4fc32c28fc1882c3aa8824f630ea8f61887c3ae88761eb0eca271878c3b287a59bf0eba1e124bc8f224b493b23c8939396cb1239647af0eb87ad09ecb1609e43db0e983d9109c3aa109442b0ea842913cc3ae13c44230ea8421107c3aa107441b0ea84192d2cb0a2d24b3f2c28b3d2d1cb0a2d149ff23e89fd24cc8f224c493723c893525ac8f625a45030eb850113dc3ae13d44ff0eb84fd13ec3ae13e59670039965004c01266f46730ec867119dc3b219d466f0ec866d19ac3b219a61a30eca1a18aace8a8aa62630eba261908c052660a41f0ab82f18d0cc2a8d04bb730a8bb62bd8c5107bc1ee901641b0228a49905c7c20d2641309f8341903cbe20d1640b09fa40730d8341900c9522b589cd5a2ce925a263ff38a82618fecd1a35a63f72e182f58fcc9522e263ef6499aa21159b4d8fac2f60bf828e57850af467911642b63e7435919d8f8d09226163df06781aa01463db2be811e0bc8b8227363cf2e88f2e8f363d71ca8e823ab63d334f8eb58f3d1923ba621b88688bd425d17642563cb0ac811e0bc63af37da3ad8f1caa25c063c337b8f163c78b7e3a5887a06fa3258efc72a3a08eb18eec87226c63b737b81ba3c58b7e8c963b342c908d8ebc1da87d4b232c18b213d9c01643f8f658eac9ee30063a70478afa09763a311f99718d4ca9e2ad8ac25b6a3525b5637339d8e822e282ba5a861e70bb9e030bc82ba1d35dd7254a3196e9cb820bc50d744590d542cd1a642c599b0eb9999263cd3e2e980de2518ab226345bf7759ba616f9e013f3c86a3f35a1377f847e87955f30f986c93ffd1623ff51933ab87031c0919157bd94641a55eb4448ead579c5926ea4703465916d1bfc6fe2e18701577cec61f48ee9236cf4223655db0a682ba2ec82f52c9cb062c954df258812931ac85e31a53e729e81e9492c11e87e52473d2a341432d5de43295ee2ee8c564918f4a576524743295ee5778bba314a3a2537837e5795113354916d432d112577a3a2537924649283860e095da4f9874243282ee04280f6575e1fe0d050cb57c95d62ec95ea302a3a2537a3720e093e62e88c420b89a1243291964418c4e2a78261578c10a03d8051575e3a25378386576a37244487420e093e60ae95de491924a0bd82fe0a6a32e57a87c21fb8c0a5759a123b190cd577e3a25378c4257c8c0630a8c3230d95ee57a95e22e88b063cba3a62ef95de2408aba2c790c231363a78e894de30a95ee0e195da44487420ae83824f995f23cb8ba230d95e23018c420bd82fe684811e43295de4658aba4418c4d8e8d1128e7c3128e6c2ca21c836d8e4c7323ab638b207830a8e162832c2a2818e1c6c6))) (q (q (ReplayFast.packedGroup 6 0x7a7e6125585cff73f9e9e7d7850a7565e9f14585227485cff7b39e9e14e9cfd9a9c38255f66a38049d5e1a69c899a7e05e8118ea28045ae79a79a721429ae59a7c51e1449d216afdabe7a7853673f669b33b83d141dcd2a41d66973c78f223a4a2d19a4cc0e313668f322a68b32b8e619a1cc8632a8e610b1c8560b166832ae8c4d99fc1d2071805199ece3e29e8e2d99dc08e0258b3d99cc42a3a48d2a3c9666f30c8b3999acdee2b78e39970cc3297066670c78349264c8fe26466633938f4d997c66a3958e523c6665b3988cf22cf665737c8f223c78b6a3a48be22cf8b4233ca2d1994cca610a664f27d80518f7ca962a48b822fe83790d4cc320a8835166bcc3266b42c70af82c5274e1fe8c342c78f782be0dd83720b189d1992e3763c8664706881ae01466430c6831698fc10e03e80510cfc33e2f9835198ec82670366373b18ee998ccae60984dfb3c68dfa3c7662f2b48dee38e4bcb3b8815a2f2662b048a609989cc8219a66232b7a621959ced220fa565988c1ba096434730d8345987c83a237661b2db8b8227262ef867a2ee0fc661794c8f19967c12296742bf0c882be0db6613192957d983cdb697c660b2be8261981c83e23763b70c8a3b5980ce6680965ff0c287d23b18f4597ece667ee65bf20782aa96f830a4118fae0d765f70c787ee0cf65f33ab87023bd65ef0c4834597accc6195513735280e63e0cf8244d63233b4a3223c665e7031842929bc9da29b65e30f2a3752b6cada37b8a8a977cbf63c764430b1a441976c83a1fa88dd974c1b60dc4f47192881e40ea5bd315cf463154f5b21381b60dd4c579748c562da8b6e8c54eb33d68eb1975c57a8878569974cbe62f8885692488563c665cf42389898decc3e8de653b37c8e2d309cc2694e65cb076837196fc2aa96f65c70c58665806c64a20787d280665c30c787ee0d14a37305890228d65bf207a1c996ecf2e304919196dd0ea46765b33a0a5418dbe36e2f899ad96bc4f213f85e63b38f251a9cb2694f86a596adb061479ebd969c53677465a34a58f91491cc2a491659f3598afa271659b966a5a29679ea61529ab9968c50a14d85326b1659f146851e6bb659b9669d2a69b852673e659b9669a6a14f9d05966c5121439a79965c50a14d9add964dfa66c185267af658f023a58b33da2b9961c09224f65833058b25346cd1e3468b8995fcc0a2c9657b0e7850a0f064ab302a4a995de0020859c2595ccb9a305a4a92c8c9022c8505f3ab905e313656f2e6a4a995ac83e3b4a52a8688e52959cf423c66563394a1a1957c01e13e655b2b68c59955c31e1fb8349954c3b615e654f13687b5952cc360d265472338c55950cb9a306a4a994fd0d640b653b2ba8c59903cbfe903519346495dd94de2c240165332ff8be20d0652f04987460aea1f994ac31e1ec652724882a23f0652331c8db9947cdf23c7651b2bc825528acb9628a6517051805144ec14644e483320c88d5944c1da2a6650f36685da13e650b2b08ac65ba650723e8c01940c83e93fcdf287c64fb23f8a4993de2d23c5508731d908624147b33b487b193ce27a24144ef13b87b593bcc3630064eb212a2d23c664e733a8935937c96a2e241170458bba937a4e330a8c55937cf3e04564534638ee128dcb1e9148a35936cec643964d73098aea3144f5b3d6917d934c772416d05a46864cf27b8a55932ce4a398649f0ad8129045c1160a68c3292764c71c88ead930ced23c964bf2548a8992dc2b60bc4bcb2f28a31912c11e0bb63ab37b8f15877c9da43956e72bc8a515b8cb6a5b7cb860bc56db2fe8a515b5ccf224e411704596e23cb96e5506c946877411704596e2506a3a95b4cc0a2e48aba240a449506c27e5b496de3028b922c98d524418c4e2a78ac62ab8aba50696da5b5a4b30a5a44730da25227981cf24e8cea29441c307081ce014507703190758efcd3e8ef63ab04596d25b896de3028b9292f96d6430caba24090c231363533548b1d87bcc3691156b72b2a1ed5a8c11a0bb55130ac832665b99814a1ccfa24f52830aca211045d6e2544811e50696de2e4811609f96e68d4a3e9045d6e25448126432811e50696de3028b9204596d62b096e63cb8c4e441910a65190f68f596a257796b6216a4c5045d2824a18116040a4558dccb860bf510f42f910d544e3723598bbe5b795128ea8a9e92d96e5905c2b20bf63ab5b596de2ef89ce25496e65b68aa692d55135b78b92302951292c992a46682968dc8d664a0928630d8ae28eaa2925b98daa87f8f2e9058ef58dce37243263ab0a289c68a4891646163735b78c0a2e4a3aa5b5951292c8d5245b96e62ef8b923cba4b61cd8ac22a98eb650696da34ea401544cbbe0bc82b2544a3722bea4c18dccc0a2e496e63cba3718ead6de2ef8c0a2e492824a18c362b896e63cba37292c8d5264a873645b919a3ad95de34e96b6273a2920c78ed22dca3aa66063732ef82ee0bc87162de8b828dc89c23ab88fe39c64b73cba4b5931c382) (ReplayFast.packedGroup 6 0x1fb867e14284fe19c9ecd3bdcc8600aa2ba1cd86c12bbcc96321995a35a4a3723c8c2232a8c8639b87565a8995a3258d6a0138672328804613f92523748aee9a7a35a23c8c2232a8c8639ba6ae28d8f2e4a94aef321802a8ae88f23088caa39b92ae49b83ba28da6b11d5cca2011875614184fe32a804e19c8a3609f88f230887e62bb931e47a8c1a2c9992a4668ef636a8db69fc930d28dcc8600a85068ae8ca23caa35a28d9252374a7de9ae4a3723c8c223caa35a49385063288c863cb995a4949376374938a9ae8db62ae8a3614d9ff1494c8f223e8c362bc8a49493d3aa3cb93a12bbc27e23c8c2249393aa4948c1e304937e2bb93a1494c8f230895de467a24649492464e8525323c8c222e88c4e2a7a7d24d9826a2ae938e92c937d493cc1a3b18f4647acb922e68b964ec8bb64dd50cf2e48c1a3cb8f474338b251d5c27e23c8c223d187564a7927e3b187d247a47573d18ca20118756140802a32187f69e4856a3f6811aa044f4732880461d5850200a8c863d187f6239856a1d28fd93d1e35a09f88f2308929e49f92a63028b922c9992a46695de213cf2e4ab475709f88f230887561f087f60cd929e49f884e3b18c1a47c830a47aa35a4a98b923d18b2623890c61ff8842412a6c61dc4f470c2874249d8f464ab51eb3068f2a3ba919e4358b262e692ad1d5cca20118c9600ea8161d584fe9e4a81a23488de90987421d282de1098e1e448926e493925297f91e9a06c5de096824e0b78e26239681700a8c868ae8fda9e4874a04688e6a04ce26098475732a804e19c856a49f87d2807864a1d5884249d680f83ea1222889b599e4c02a328804632187f615c857a1408fda1d2811a9e488d1a02cc1e3bd87c20cf67f330da7f1a01c7ee0c7883e1ec595f32a8c8639b4c2330c995d2eacbaa3088b39a00c8f232a8c862eca7ff3988b399fee6e69fdd10665195dd9fcc8f223e8a559fbcae629267c39a89c9e19f9c49656cafa9f45123656a7c24489cee11799859fac8f223d8bbe27267e7986a1f99f8c3b6694854e146479b1e68c019f7c3ba499874a73f867e9f79ee614e9ea19f7c50a1489f7d871cbbe23c88f6359a1c59f6cb0e23da7bf3a5a7bd9f5df926fb858a7bd537b4de8aa62ae93614ded37a2ab9359657cbb265767d323c88f60478bbe27067cf2b7a7c590dcbbe90d67cb6ba9b321459ac19f1c8fa23da3199f0d95a66c9d3a10e9dfd9efc2ba2e264a70e091c9775d33a24093415a3cb923135427306a4a62c94ee72b49dd51dbcdd634e8e2d1dac76e2f487692f0cee62f08ef5503d40e5a3817e509540f064818250363eb2e8a3e99bbc146366a6ed9eed49a60ba7b72af981d9ecc5de03567af0e094559eac01a00781f15d6c1825d667a724e8a499e8c3b20eb87b99e7ce5a32d630b02aa30943fc39a43f679b32384f99e5c3ae13f8ca20146793177824d9e3c6de9e2cd221076783338a7819e1d292059678312980860f66773126a7719c0c5129c0677f34884259dec0ba02d85f99ddd58e24095810f3ccca0f36773348a76f02e84259dacd76134676734a841d9d8c0c610657435d0818250f675f35c8db99d6c08204a675702e84219d4c0ba106674f34884219d2c1fa02880e19d1e5a205767438a1815d9cfc0a69c9673b34a84211adc6b60fb67372608d499cccd7a134672f3418d492cdcb36961672b02a85ca9c9cd0e0fc672305199bd58fd64658f8aa658e671f352a6f343c8fe118bc13a162a6f218b671b34a8f619c5c22e9c0671303181f19c3c6961a69d8d1b0dd7a82b84627e146bf1b08b5e1af670b05185d613e670701c890689e81619c0c1369bd66ff01ba19d9bec9ae8ac66f735e858e18da6f394d84d1974c0aa97466ef17984f9974cd0a8c2c59618da3060fc600b318a309753d08a3e15c7b04d85821345c3770d9c7a1a79d4d70dc68a1a19c35213c84e9744aef2ee8aed725c9462ab8a69720dc827259d6a1a3a009755c69a1a09d21720e6ee720869a75566ef19f8682710600f803869a1a09d59803dd721a3a00d9bacdea2578a8926dc9b6337808a24e6437047915e0bc8d5e2e0893e2704a372e58a35729c50671b9ca672e85667109a5601b846290d426b2e78aae313414309a814201466e72e7a6e33048c4d9b7cade38c66db0b288460dd66d72ec810a0a782f19b4c29a8f066136bb9d2a1549f9d65dc08a33789b624d595f0a68b3d656d95e118844a11e9959657d95e11b843e65d595f984995d9b3dd4a1529b097c5dd461529b05741cdee2c08e3d694da527419ac61489a79741c52e7415a536d49d8a1479f01146c51a149854a745451b6b6851a6a3475b10f844a74a407f01d807e01b9a511d5c7567c5875a83847571d787567c266cb176841d9b1c64a49d5d837609b4a14d9f95741c55274166c319296cd9afd0da40c86ad9aedd1a770851675166b76a49dc21519d459acdd4a6a5854677166af83286827355b637c69fbe1449b619aacd9a13d66131159cdd)) (q (ReplayFast.packedGroup 6 0x3088bb28748cf20a68c32a0095d73988cae57569470a68c2286fa85a02288ce0bb69430a68c221d282ee049808a86f52870259285a4fcd8e140693b24c892e8ac808a33784bda4dce0e3c563538d490b5a4cc08e3f6692f177a21da4ac08ea38692709b8671a48c5366d4691f106841e0338ca5a46c9ae65a8935a45c15214069132569ecda2bcd8e13f62ff0e983ae15a465b0ec865a8bf4b4b2d2a8ada43cbfe0d2655730aa555a42cb9a2c9654743d8eb5803cec63d1540f0d581ea82f9be636d940d3facc7e3fa5c9b0608a69721e5460cf5c478039c9a711867e72169073a58f21914cec6936a451a40ce4e3b84b4b3398cea2d268fb94c8f25936cc429366617a3ea615a3fcb9a2e99861a3ee8faa21833e3998e8230787c2a3f871623388c2850881e5b2980636d8b9a97c68ff3998f421c8a0c9a3ecc222eca1d233c8c32a0086b23988c9232ba6d20c5831a57882f20bb82620ada13e1d28afa99d842635a9122995e5fe58b6617995a616a25cc1e310977e5ee830a3b195de2c18b9a463919e43990d6a258b1e24097a5a3dc3ba1cd9d79995cc222eca1d233c8c32a00a85a3988cae9b483160c695e20bc82ee098824e0ad88ce2308ade99581f1a3cce821c89191a3bcd8e13d68eb2a9a691a39cf42364656b1fba569a38ccee8ae65033d0a501a37cf4223968d31f9a8d2a325b639aa9b61a36c1be09668d7212a8cda34c3ba466902a1ab68cf3d088e1a32cdb61f98bc1a31cc7a3f668c333d8fd9a2fce26096505b1ff884a5df96ae5cb830a3b1905a57768bb1fba6073d0a605a2dcade2a468b3399a0c9364cdee36468af8a089362d268ab30c8c01a29d7ea34f962da28c9527b36397212a395a27cc32996e65a89f689b34f8c162408e71a25c9d6276914e5ed68930518601a23c1d60144d93453a62e2fd89f23578d91a22c83e87c68871fd833da20cba230390c1985c84a3d08e969855b632089b61a1fc7e676363ab3d0a3a9416c4c6416687b3708cb5741dd0638b68772ae8ac2517505b4168775236c84a23666af36da6ada1cc83e91f686f3d0883e235686b544a3ada19e52e766686344290f642964c73a08ba2931685f33aa585429ce829314a0b02e8129261d9463548c1e2e68b1e28289853b8ccf63984a0b2828ee12f2d9464298c1e36d8bc9a16c29a0cf685709f833da14cbb2874684f1318775a12c29a86fa84765a82f1a10c31e1fc8349a0fc7023aa683b1f78ee9a0dc8be57b8bc10a8c2920a88051a0ccd5a358a2d19afcdf221b8601953c8663b4831e1fca54d9aec31a0d264bb13f8c7e8ae641f23d8b0e2e263f72ec828e9074e732e68e7186fcc222eca43e874613f2dba4b9833e09a82f8a226cf608f2da8b863a5a1bd821da0e5fa60639aea06214e850a7d060637fc85227af5fb79afa5817ebdb268219fae8228a1e387a08d7eccc7e3238d6909ec2ae09e5e032daa3f5766cbbe0479e0291259ff67fa13e11b9d997ebe09a6cf8a1a8295f6f0c689f60555a4f6969a4a14e9a4d28dc2ba28d82fd221df6e22588867e49f962859f9d7dbdf6e2289fb27ed8a167eb5f6f836a0ce285a0d16e9cb666e948937db889e22488ae7e35f6fa0c9f6e228a061a0cc8962219f692bbc11e2bba7e9a0bc9ce270a82b337893da09c86637ca4c1a08cbbe0bc82f6049874da06e81a0e1a81f0e293c1a06d46a0df955d424d0927b36817a05837e0e295c5a05d3da0e194d1a02cb9a3ab50932ef8c220a6899e0bc49872c18c1643840f3424898503bc0ee00080f13aaceaa2d38eb59ffd7a297f97e539cce723ad64db0c2a4d99fccc22874a6d690f67df0ae811a8a6c7460bf54272e69425480c86e3a582ba1d1a29947fd1fe48080519e4c2b604082f19b2c29a0d066c72e9a64d874c29a89f4863218a1d19abcc1e2e88c4e44199468fa827ea02669f3a58e8a19b664f307890257a65d33078902683a3e78f98b1d96bc6261f288bd2c8cc162c86463112a5d18f8c14696b63db2e8a3d98c8cb968f85c7b1449c792b6cf3e2b656e721aa321278cc365b948ef23b89e15a3cc0a5a3631f34aa6c90f0cc3691843970e583c1243c0722434a5b1768a598b8c2b28c74a972a58a92258a64d819ce923a2a2d26808f1d7b3cb0a8b855eb57a8b1d2a0cc020528a814d9c0be2678969428c9da42852af0ca836949dc2b20bf8326578525b23c8caa3218c329ff524f2769c9547acf363cb93553bde0d2223a06520ecbe20d247571d588e61fb883928dcb6a1c2483b1d58a361fd88e51d5c8f23088caa3218e6e00a88fa23d8046325803a3bd87f6234833e1d5a33a20e883610a91ea3f6857a3828e262a281f209651eb046a3fe12e4ef723c8c2232a8c8639b802a325803a8ae8ef604696a212b87568ce87ee10a88362344ef7321802a8ae92523288dd223c8c2232a8e6e2bb8ef64ab938a49b83ba36d9dc13bdcc864948caa39b8c8600aa2ba3288dd232a804e0118ef6432925a1f98db6848a0ba7fc9dc2) (ReplayFast.packedGroup 6 0x42689910beca0e0e4981e2af8a021d1974e5f582fa6108e66240a93a858a1468f4ce1a801ce96640c85e93042fb30c8bb20a6a1be65a82f95d3c7463078a0e577919e43595da8e098410e4ca0e0e4949a307a0065348b9a92894061ce974e51a8e8220482aa8f5a3d245a948240d86ca0f9944e953942e1f8a60d5d3ca0e0e4a4a2501a0066408e96534949a399a546520885ea09974e51365472c18c1e683918e93689d6276914e53264a30e4a0065348b9a2c18c1e6408bbe283949a310812694b946a3a087260aa8eae57a916a23f90de2508d6627263d33a0873a1f39a0e463919a468903643d90721b28eaa11288bd801c392640829a30ca0068f49469801c29a80163d397f9482821c31e0d05a0733a892d640c39252b8a0e5269902501873a34f9a06a2694d1681d4ae2e98c320a68eb645b9946a6a94820c7834e1f087f22f08db650b59030e494ae2e98a0e5269902534a5d25209a06a639469681d2021d1885e5138e66205873281f59030e494ae2e98a0e5268a0230c8bb20a6a1be65a82fa51a8e821c98eae45b9946a6aa9a652042fb0ae87460be587b2ef829a949a79230888f2a6c48871cd96450e4c8860e4574f2058fb71849fb92d5ce8297c48875758fb60a68e660a5827e1cc8a02a3f89322d5974e3058b2695c992a39d8e82466a82661e8c6a21797629308e1a38299021fc8885640e6c6a3296f561ee5465e987f21f7890283e5763217874681f88967e1574f2d58fb60a68e6609f87321f7974e59da8d25c5a54e1fc97621849fa55d3cfb60a687de3078b56a3f827e1cc974e5ee8e823aba5f245b8daa36d90265c586ae1fca5515d3c7de1d19202a5ca4a12d5ca023ed82960a68932a3f8e6609f87322838b563058b26354992a45b919a3aaa086240a162640a0960b79a06260a1462b79fca22588a284d9fb683e8efe0ed83360ce87faa04824e3008da205189fd2d5e8fe1cc9806a568c1ea6a91920c2918e2d78b563e8a4da0d789d62768176a2d98793edca0e7668a0e82387322808faaa3f8fb6a09a8f2928a546a6da6c65d3a3d25bd66c730589022c78e7264a8d3e466a8ca43265471cca96aa0b8e829b1974e95196f5a0bd6ae5cba5471f8a96d928d7625c5a3d31f78816a5b4fb7a3f87323ed8c168f497ea9b189023a08e72a25a9b6a2963d33058b061cc8c420c2880a974a0863b19192261918e4398b5e3e989d6276835e616900f05da8b53ede8fe1cc98629149806a6da9aa59d919a34fa5453eae08e1cc8c2230c8bb2874a7f286fa6d28aca2360a982ba0ad996a0c18bfe0c782eea57874e09381760d78faa43d8eaa34e84b610a85ea92843932838c1ea0b827e0a68296610a90a354992a45b919aa3295d66108b9a3998a02607893224083923ed900e7f2a3d2190682f7668c1e6078ba6a0b97d60c7a6d261089022c7992a466a8ca045a8f31fc833da0bcba6577a8f2466979243da9b6591a3d31cda3d12b5c9522b5a82da6ec2ba04987468805d9b7668d6645769b71d196a1a6ce1fe9b469af1c5872249282ba5e469ab3079a0d503cc2230c8bb20a6a1d2a008cf250369a70c7a6d1a68cc322eca8498e0cba68e0699f2768182a60699b4498f91a65c60a22f699336889fd28bcaaa28b698f3a08726993698b43da479a61cc2a95663e78f98bc1a60caaa29a64ff219a4fd220c8f622064970c7a495a5fce9621b8f25a5ece9621b9a15956cf3e95666bf0fea6bd888ce963c551638889161a5dce821c98eada57c80aa5740d70358051a5cc7f2a10a07630c8e65a5bcdb6182a835a5ac816204972d447c68a44744073a5a825035c2ce10180fa06c8962035696766fa9160c68c01a58d0be434695f204977da2dcdeea2d695b610880a601695733da4c98a0ddd2735868e817623388c834188dcc7a88d60072eb8fc28a0891e4968e6232b8e46949a3c20c6a1fe0b3a911724e0761a79d7970ddc36759a0061a39c91a54cec6934e4d25776813a04856d283d05a283694f98682f1a52dff20859c19a50c42a2578d2a2a66617329842595bc6c276e84367a1656b23e89f6660624f12ba20a12f505b3d2a359283d05a3998f422838c1e893827e98587161d0a56aa25a4523a0a56d985e0caa1b88da1c8a895982c2ba1c34987310830a3b18985914d80697f97b9893ca0e0cf562f02d81dd283d05a3998f42893874a1d088c2800a1421fd87ee283a89620794825b2862258b624f3d0905a39987f61fb8a0e893827e6e58c1e1f0a00208b94d25208b9a803624f0bb9cd683287221a0869aa25a05e7748086238a002a388842893a42e8659e9a7d38db61609695283d90e30787ee1f08356280a61609f82965759b96a3f89328588a0e2888bc2914919e60190d62c963ab1c386fe3a38671575c11e982540f949a79230c95d5416e85a0a6a5c20d5a616280a94a307a9423088bb28748cf21f087f63988fea9328e463748f1a8ea885241688c2503a5fe1ca962da52c29a2eca946949a792)))) (q (q (q (ReplayFast.packedGroup 6 0xa00813e249a689264c0b2264827e0a6828a45ea3ea8d78a9e354916e4cc990304782614ccca9e4cc981223b963a503c11a09853332a78c122e890c22a993324cd9816096826245fc1a6578517b60a917a575981945ecc122e88aba313910244290b243d88ee590811a098824e2b78176493983523bc73623b499376680b22e889925038b063048c4245e981245f978a25cce821c882aa429905e57a916a25c90dd45fcc12a6d963a1cd8d3e3aa917e3b4a08e217a2463c9826a37b982545ee8f204587e63048ba2a3290c29ab8db64668aa643d98164299786a6d917a97c8e7637b9901503c31e9b4a8f20458c1260aa8ca766a41a467499302c940e914a68276689925f2a5fe5e26683304a9b6a1989925f2981258ea64f577a4b734f8736a0f49932c18c122e890c25f189875778986463919e441a4da4358c4e2818991914cc122e897d260aa5fe577978e467a866906e2469a09819503cc122e88c22a148bb2503a43e9fc963604282ba1c582622a78c4e41791063a09946577976d8f9cc362bc89e22928daa23fa3e5902ce8241763bf1fba549870cc1a3d15bd330d8bfa906a1fd6d8cbfa278584f2fe83495d8c89a295572336aa7ca14b85467a854275fea5fe5eb8e9621297fa8e58f421fd9a163c897026d8975535fcaf230d8d7d506e3ea5098a9e87053832a997cd476d6da95251d72e9a3bd460caf209850931368569073c1ce29250278a28db93edcc860144ec32059721344caf20964c772798ace294492303181dd026c92265aa6760264b5f2df8f15244caa250648ef34f8ea91b2c912308464f047a631062cc1a3aa8e7245b88fe3548a4aa428bfa902413f9b48bb20a68c220c6831624a8052578a4b502cc7320e1837e6f48c420d587de04f8a0e23b8b5ea06a81652f91d64768e8220482aa2c18b9a3068c36950a80a57aa5f20a1828245a916e23f8daa3328fa240d90de65196b61b286c634480b2a0e94ca1938bd23b0835e0628f652d7c8ee3998a0e04f87de1cc83866f4887e2d7a4522c18b9a3068c763a0a5fe57aa5f25fe88fe36a8eb32bc8a4d31dd7ae5df8af230da89a577a55246389d69364b5f23b8a0e04f87de1cc83863b48b5e2bc8c36494831ea10834209f829631d8e82204a5424e797163aca9763aa8b8ea3f8d3a047a29290889ce27b8fab2dc8c013acc7de45b9182409994641c86ae2f0853a22f4c775ab97ba306a542a428e76436a82641ca96aa65972d2d7c8ee283813e1f787320e19bd221f97ae61b8e82204a542a02827e460a08ea3c9072a09970222f860a5d548ef283813e0e1837e6f4835623b8b5e6f4837e0e18a0e23b8c2e21f8af231d829a35fe4060cf8bfa9544c776f4837e0e18a0e99388ed2d7e81a97fa64e52048ef21f938252f987a0a68fa9063d5ea25c8eb104fc7de1cc83860df9bd221f8c420d58a0e4248e663ed9762537a81652091d64768b062e68c1a0c2880a3b191925778f462d78e7e39e918e467919a0a182823e8904a43990d643d835e1dd813e35f8b1e3aa8cc23d98c7606388ed537cc362bc984e91ea89a95489e6537689b2bca0760cfa8970b78261537caf230d94de954682f8868ea9613caf230d8bf62ffa55295257631f7873221f97fa52f986e3b18b9a306a83a3d1919a09f90f6a19a9b63aa984e34f96613edce960d5885ea09a4c237b8fb65d8944e07a94ca205a6c70649c0d5d8cc6a3a5885e9308e0a37ba8268f4835627894df098825a27b80f607c4fb73a5a82621797565d888163ed9661424c2ba2838e966f48b0a2ec8b8a537a82e4248c2e2ec82ba21f8af20a6a6c6279a5520cf682f0e19382a0b54df0ae8e962c28bb22e2885e9308dee9b15093576829a30890929b187460bc892a537682f61ea9a19b2cc1a68366c7a14829a308a2364d982f1993c31e974cc2e9b265531fea5473738a51928cc12417cba241763d38f48c6991ecdf2a5f4c273cf8c2590ecb5291e61d32be8e3d73fcb52a625bd30e18391696caa690e574f37ba00558dcc2286f829a02282ed45ec73658d511f1c894593adc9daa6043930e48a0f3cfa3590e4c3920df8159264cb9a3058b1d0bedb0a66e81fa6f4415b28389925e482aa3a082fa307934e4d283921c8a5fe5f5815a610a80a95c916a45b8fa240d9946a328116953974605f88260d7911e1b1415b3b4831e2ef8b0a3088c320a6a1d29498cf23fa8e628dd8e4ea098eb628081168ae8dd2458815a36d9cfe696868e6a349930ae82fa2ef8a0e0e481f60d589925f5917a3998e9631a885ea09a4c25d18e1a37b817e60e81ea2aa9c1545eca0e0e482fa2ef82ba26497d62c28c220a6a1d233ca9ba3988e4e391885ea098fee1948711264cc1e577918e3a590b226498422c1a4da27589da4539839264cb0a7b3a3f2250a99e60e42fb0e48a0e6078abe2e9899259182fa5e48e821c8a5fe3aba64e5f5916e610831e2f28c320a681163adc7f20d349932af8ba61cd80de34fa89a3ad984245e8c22) (ReplayFast.packedGroup 6 0x10a569336884f95a1cba296e5683a29a89a5a0969297f96855a4cf2ea29a89a5a08e820c787ee8c39692a34827ea35c72292a68d397da8a70e18115a26cf42a23c84a1d088e18d3c8528d3657f2e4a57d8dacb928da4b232e58b219e4cbbe9e4684b368a915274c35227464ab2e6a4a993ace9693a64af92b8f21a06c9ea369575f060817e5d74fab37b8fa99ffcdce29567a738a8e1e29366af3738ae2294668b219a4c19a0c5724068569993c54669e651f3048b923d15bcb3388a41196c65e1965a4369082266f2634f3d0a51d3eac9e62b28faa8d3656f2e8a57d92dcd5e92d6507208976d93ecc1257764b73558cb592ccaf2954645327b8155911cb0e94164231499ec1906cc123bb640b87f8c018f9d48a2ad98158f8dd1e771852e6a563bf2b18aae5246373389a9358dacc0a2c7633710485f58cbcbae26f41cb072a88d89dcd4a241907f41f912d242e276242631b33e8a558a4e3e217d5c9742c9c95245caca279a6ea254a46e8838dc624596b5883ccb6883a335819ce962128f21766c9e62b2a319673cade8c6510f4438269606e64609358032fe83415fcc95e2e2526327692615f9c29a0bb57cf4438c4d5cee2aa680566b2daa371594e0663c6564f2ae9739589ccea24f56230c7a7a1458d16205384f93b0c8123b0560f18da3060fa55f34188fe12cfcb3e90f8b41509c392598541b22685794e7c08e89a536b2b3a445026cbbe0a78099498c24e09881762a78a6935fc4469cf47ab0ec83ae1ea4c9b023a8c1264c6de3c6498706f8df68c9497309f82ed249cdce15e491b2518aa226243170aa882657c425333a8ce62ce40d78d880d5063cf1a3c58df221e418b2be89cd056caa60648a6d035c15a19380d6056818a2498e660c5818e306a8fe1d58af2098899235f811a3228c9a0ea83a64da926235a8d3e95b418f0c598621d5939e063828a2bc826204695e259d83c21cd8d3e26da0ad056c18a02c80d6056825250988db1fba86d094c18a02c80d605687425eba5fea2e97f9062c0b2035815a60b8252a6b8ae60478bbe4d3934a04f984230d818a34e89c6273891a2458b722568956908a1fe27ba2d2300425302c80d6056982e4d2934e04f98422e68c1a6078252063827e8d78d5264a916e46690a623b95de5e496465f397d5094c0d602c981e056982e1c5934e4d2813e6108c362bc818a34f940e59140d7035864e09480d62498e6626183161d588da8f6827e2bc8991236c75625c8c363048ba22a7899209f8296236a4464c08d7f35f82614c0d3022ab931135fc28a30d95e28cb89ee1f0a3e50c5caf20c5498709480d625c89263998c122e8898635f8c4e441910a65190f657797e623b962a45fc11a4604d7f1d58a9e2648972304a4b2098811a35f8aae59aa64e6004d7f5948a4b1cd94dd264cc3690182ee0638bfa0428c8a9e9498725c89263998c122e887161d08d7e2a78317a25874a1d0897230da4060cf8bfa0c588ce2928666735a05e226868e77449730c7a3bd236e35e4318b063048ec693689d6506418f673a405035c0d6a2e8251035d5d60948c122e888da2c68e66261818e26480d625c97763b187d245f8f4609f96a125ccb063048ba23108971035cb063048ba20ae80d63b187d25778f46463919e466827e936a24643d96a20bd89d6313826a23b8b662a7a31a59740d73048ba20358c4e8f6910a09f90f65a888ee58940d74c287562a78aae5fc94de1cd962604696a209782960a281a603554df3d0a0c9264d7de2648ec61f495de3d1919a09f902a212a8865a88fee5ba964e19183ba1cd86a1063cc121c587421d2899245f9776063a40945fe5fe577a4b6583418f2c18c122e88c425dd96263a082aa34f818d264d7de97f9799261cc122e890c226193064c08992537a88609f828a8f68a9e2a982625f8917e09654df5aea8ca46790d68d7827e0bb96a2042962289aa8f54ccc3ba75e49931c587422649771261cb063048ba226149933a0a5fe429a57245b827e651a886a3296b9236c252236899258d97f697fa8d65ea49931d089925eaa5fe5fd48db0948c122e8933258d94de3139106442994643d95dea3290a65b1977a1fd88d9537cabaa35a7fd4cccc122e887161d089929ff8aba35fcc4e41791063a099465779779264cc322eca6d2a16a946a128bfe230a369094cba202c83562648c362498d7e09f8296537831e95292521f093328faa35e4338a9e354992a3ae916e46690a62f08daa2948a4e27b89e66068bbe0478252766a42207ca47a4b15d9b0478c360ada2924928d3a1c58189606ca9e0a2829624e8c8a57882614ccc64e2498c122e8981a4cc8c4e44290f642988ee5e396425f3e3d250354df09f892630480b2537a3ea8d7992a46695de5758a9e5f18aae92c97cd537c9263998c122e880b20d597d21f4a5fe577978e46782ba8918c4e4cc924a1c594dd4ccca9e6068aae92c983535fc992901831e35f517b89190d63138b1e2a7a4f9249cc36308a852)) (q (ReplayFast.packedGroup 6 0x292d9fa4f694ba51f8c5a52594d669487420c2884a3fb8e6619187d2304a952208944a4808a4a5005a535348c5a416949567ed4ba31699fa52554bb52e93da0ac8c5a8b5949552ed46651fa5fe53554ab3b187d6a134c5b52a93da31683128e69a523f3947d316cc5a4f694ab02c94d5316dc8a2ed94aa30a8f3e309a55a9388c5a52e94c62db8a9e803c946276a2f5722d4d63cc8bb652a8ba68e794663a090ba43da391721c0d21085a5351994d21c694d65d2ce825a156732c48b89599cec619287d2934565b1f7871a22f56330ad810287e56033718cb52cfd96a2cf52772a9a692a6291011eac7aa3b48e961eda22e0cb508723a908549aced21fe483713e883613f524f1758d223d84c5f33789392eecbba317509f2db86e642744d704d8d7613550e33738a4d427c82a10980ce2e2500f47a8fa74d38f324ec4f5b3d6976a3cc97453d6cf363cb9749314e7b652640b33cc80b11a7c02e00781291a2c2de0cf46871a2869e3148686722468b7129d8e1a29d5d314dcaa1a7c69e1a3a01d146da52146855614a9a692f5cfe23fe88cb0fc800a13448830b28fd6a5a484721d8e02076a3dd1b5cdee8dda4f5193cbbe220805204089c10b1cc1a80341c7232967e07195020e181d359281d2a269619074c8ca59f81c65408386592a8ba232967e07195020e0940a0e1964a0aa86d659e8b922c18c1230e96320c28ec607496720b18f2a312864e59989da4388bd63e9a9c605d81928e996025968852685894639d909d193d6321ac86d649b926a2bc8262399810a03d864a915a32a80e42c71b5967a30482be5a3826a2a9965a19396650afcc129fd41d33b181c654088ca59f8382502838659286d659e8c12074919e577926e49a8f2a37b8ade38d8e3aa398cd68fe8d6a3c58bf69ba41d30c28b0630e8fae43aa9c6275900d071c8ca59f82b2071940a0e2a2d659241c7232967e071964a0ac8f5a580a2e258c926a49b81d2586881a19288560b182be9b5866698041d30ac8f5a8b88845071c1d20719671211c8469b6425f06e8ade09748cb30aa35623295028d8940a0df8f4a59248cb0c48bba3148afe0ac836e8d5924e232964a07196720da81762ee940a1b5967a9358bb6599965a2768946a6090b6354a9c9493c2b20da8bba314926e49a82fe0bd924e02d8af69d6524f0ac82fe49d892b09283220da484721182ca8f287420c881428ea8b6a3d887063248671074d26e49a83121b582b2a1a951259ea212596a4063028b9205d9666240a35249341c74a0926e49a81ba07481c6502838a59f831230a99820d046d71b586ca49a926e04f8c2224a829a2ec9c860bda49e0bb5c8749a926e1b5813e502aa1a0a68c322ec874ea6b95020e09c8659f46d7a148c2233c829a30c8bb28c0967e8d6aa1e890a91a0bc82ba0ac86d65869502879a5c223288ce80696318c0d26e49aa3020aeaa1aa8594098c0c29a30c8bb249aa3021d3a9ae5408382502987a9b4a7f22ff8b860cf88ce2308f198c0cc222269666a148cf20a68c322ec82f60bb96360ab811ea46a3025028ac27206a1fa148c2233c829a30c8bb20bba91a8906a1b8f39502a6c837e5926a172ec987a04fa7f18f3c29a8f365c30a6a5c1a84c6ce1996a0f52393d20e194bd728dca21a6868e8055ca3728867e7236a0b10e845e7826a0767d897e83f49cb25589c9a80c03200f81e5a7fc01e051a681a7ec7d294769f73cba4a1a7cd3264bb93b297f9239a7bcf2e3a0a4a1a7ac14614069e797f9735a78c4be12ca9df02e84290dec86a0caa47e87c8b869bb8379753ccc225f80ee7538905a76d01a15ca269a75d19e891968d050c2fe0bd80b602081413edc3a63ed8fd9a74c0860f7684705184f10a7cbb20a7a845a73ce4e19a69cb9048b21097c2b20c9836a097832257869c70c282aa207835d951cc362798aca951491730d8915a24c0a201681fa039673732f8d0a9cd664f993857aa4b8569993c08e4068fda15c8c7e05185de140454f153a64d5a0c4f6a2484fd1adc4421ad55075a5969a5a09505a70cd9e13f69bfa6f9d5e807869280469bfa6f9d8e19fa075a6fc67a1a19d79902c2ee0bf82962de82b69025e0f1c783e61929e0da6ec2960cf69b31d095d9a6be42697b88c262645cf0f985cda48ca8a2a489620775c3f00b84216a0c4629bf407f02a85960fc407b01f9c3e692807a6a05c3f01a807270f66137499d6e1129ce1153c54e9848532a4866131539b02152a611153c54e154853a6bb664fa6ba64e69b8556984664f150a64da6bdd3e6a3853e762699f329a4dda65c03a00d803200681d69918b01a63cd9e13d698b30f8c0e8776973735a0ca1a69dd1a5bcb0a2c48e6d0c5ce821ca8315a5ace963c9695f31a8e961408d9e3c5695b3358d69a51c742492693b3b48f15a4dccda88d8d69a34c6dea346917008801e1e0855a13f8c9e19c690b25f8905a3fc79666f68f7157a8e1a34c5ea1218419a29c0c203282e62e265bb199866a00c8c92) (ReplayFast.packedGroup 6 0x3d1e5562ead3163d1938e32a8c865a192de398939a23c8baa4e48ba23cba4fa304919e466a24643d8c4e2a793625378736497a8020aea2f630b9379537d39a3cb94dd4d8d39a23c88f61c5873e3aa925e34e8d3e8cb93615a1e6864e687223a088f22ea96864e44f470138caa19c93164e6802a3258c8600e8b1a6578f464b78722192a0121d2925e1098fda7859d5e10c9f613d1d39a2e6804e32a86724c58c1a3b187d21d0a7c209f90ce3d1a3f24e467c32c6995e00a8c869a8a2ba1fda07672a868280766a39a8a7c21a0868e75e67d3129a9d17aaca9e9f493796bccbee2e25acb6b285361479ea96b2daf21429ac9a13cd8e9c267f36ce8ea26e15dbb9fc9dba3a89d7a14d9b3976eddba14d9b859fcdfea3a89f859edcdcaa1e671f127a8c19c1cd7671e66c3304a9d657766272e690a58ecd9aa498c21665050bf6ba9a761429ac1423c94624089da246a3b229a4b632518b0624090de2d8908e42f9261942cdce38d63c79898fd98e9c3129525f133b487bd10dc4367de5c0b3a0a8d5218c2b22184b572e68b55498c91a036926103ccc1e03c41438fc81416eedbba162859e7c45bbb70285866ee638799da5898d1cf6ea67542322d9f6903ccb962408aa225180f1507e50a5088aba50743030c087bd40ec2aa40e4da72f88da55c4c2b60bf57075c19f76789843275a57075c19d361109ce95c1c4361169df95bed03687356b33248e9a19c87055a6ce8a19a52ab019a3452d7cdde369484f212a906379a4e90dbde2a1189df1050cf2a8e1884e51992a20db92a68f1811605095262d7971ea33884a20f96ae96f96c9213e3860db8f2a3cd8f2e045884e4aa969a050952a5ac9432a3388e61ff884a20f87c29fc96ce1928ec60c28772414905664a8faea7181760648d128e997125c196fa58da8b6a138bde2fea9c95accf2e3ca92aa0db8f36045884e05096b18e2cd5295f63870dba3c692b811516bddf66f185ae7a94933024893140ec64a0c287d28e1436f9c7836e40ea3f29c190ca5c7a7b65aba71e3ca94669b095260c590463eba3899b0e37e9c756b30e0952940ecf2e9c7a3f28df836e541952aa2e87169ed96b29c190ca0f988265b3830a5b38ec69b087d240e86bd9c7e7b69c1874d8e2cb5ea71a8ba5b24b5f05d817e064942e5c38deea2da3262fd8b5d3aec2e60b58b890dbe3f2214a7b69fc87163caa34e685a4fe2378eba2ff8b8639d87c20dba90a8e28f2e9c7638b0aa96ce9b0a389a42d52a3cb95254aad2a23cb92a9213c84e4a9684f5c58f2e5c6683b2b4a4bd9fdcc9235a67f35ac8f2e5ab67b79ed874204567b78fca3c59c1c74a9c1671f97f96c99c1e3f2045a3c73cd8f325c756eb5ba8aae8f156eb5bd8aa65ba66f3028897e0398f82353507f1de8669350ccc225d890641f8d419b6e92207a66d757d8f3657f660b59aa60943fcbb22ce508b342897e332a71e43f43f70298d0a11583f503ad08a3e180e988ce92688c66c73278ce61fe8e6e30c831e36266bf286822a528663b3fa8dd1980e1be24c65df0cfa5322338f19244c9122c8655b8e68bfe92164e35a28d69935c7423a5870d498c94649864d3046824d92bc852a334ab32518ab229c51731f38ec63a0872645c50af276a962a60491343190b22444eef42b8eed927e5de92b644f02182ed24ac2b20c9892a57863fb3068b963d1613f84f82fd8fccf2a8d663df30d831254483418f2c13e61ea1bd8e4cc36a10635730d984e29549a72e289a60bf54e34fa95fe0e0a42653863530ec83aa1bf6347330a9098c5c32a3b4886a1ed6303088815d232cd0e35e85b2232615f0fca6f23515a2f68ba18a25fa15d8bdc12687e45cf18585cd8b5c0c617584198a4c3fa9af8df28a4622f8988d8e8d184fd5e0c8122029781806c67e8135cff35d813605ba2b61345c9f2c48671599c81e5995c930ac8369722c27e8705a5302c93c1464cec61f787321928e826948bc6a0e91924638b529135a533a087728e19cfe41459fb0a583415ccd5e2606553321da42551bc7321c6946d54bc14a0794ec33b09532552880654b5533200880e54c572789e816d5a5c20a07f991d535c97e9c151a70ad91a53b0c80a3b054d314b9cf925ac9a202f8969531d93a0889a3552ed73254d881e5c9549751fa21221e547f0ae82b221e54672839695512cc6aa63a6aa3c5542b7249c9d500c84a3a58fee8788f19378cde292f53db03d811e0b6a4dd4abcbea8fc4653a4786e61944c5b1e08671315ccce154a6fd2b6c2b24ab4a4b3169496292947e20f8c6a5198e662b6a14250087e68b8942a4f6a54e20994492b6d4d63169496292883e399947ea1c8b7e31a94663b48f2e534a34e2b68c5651294c607a93da064a639500d4d63169496292947e31a94661c88e663b4a0ca84c874a1fa9402800942a181a34e512547f3168f42525414321582b28f283768c58b6a0504a4b52e947e316949667e93da2928f2a399884aa41a97a37b944a53181ea208a6c5))) (q (q (ReplayFast.packedGroup 6 0x10dc4362639a1211d8472661498f10d997a77c847a78a443710d898e111844a674498f10d99a61159f7910dc442114844e66c436f0db843698484421149d390dbc98e0db845a11a9dfd263dce2737847673b443710c843e10d490b0f4a26a31f801e13f48db179a721218c6328c183ed1d5c97e330890a402418321da5c903cc182a2e80f10dcc3924e1418303c87560608f464d341830dc80b2060475706091ea0dc80d60e1a4a503cc37206080f21d588623ca88f23d293262e88c120e091c26568c2249488da4c148631d58f2a0dc818203580f24bf83720df91c11d5c37203ca35a4c9875603c88626569305218c18203ca35a4c98ba223c88624948c2230488db4c390c24c7486306080f28d68f2e4c947570e091c10dcc8623f3837203c8a0e4c94373218a37e03c88620dc92fe2b681822e888da23c8312308931e30287564c1826a44290f68e6a9764b04757218818226392110dcc32a2b688f223d886a3b48baa301a33e0dc8b6e2e18176920a25a3758e1a38489be1d581822e88a724de97cd29cc8da4de8a6e29c89464d64aef9208b868cf4adb3cb8181218c182218923a3cb88da218923a060804e00a803a0118ada47f8ba223c8c2242e922aa18968d2b6c8da03c920a218923a9a1804600e8ed28f4a47a217a7da07c91fa2ef921a2aba13a705859e7f7486303c8f4648247573b488fa2c3831e93b418303c932e1d5886249081824ec875603c932e3b4a34e0e193551d5c7564ec81838d881811d5c8da03c932e06092ba2b6804600e8fce49081f223c8c224ae8caa3258c8600e83864d587561d28742397926e10892f60f99bad2b6c1760648ada490418347981824908aee0e093b12bbd1e606092420df905a4d5418303c932e011803a2b6886207940f306080f22bb924103cc18243893b203c875223688f232a804e32191ba3ca8c2246b8e5e19d92f620787d21928382807a02647988c21d551bb0c28ec623c8c224ea8b062e492764e292520e091e5438d05a03c42a7441a8e9060c2a603c804e06090e23d091ad438c7520d590e2473a5fe46e51cf2e888f23089252656a5fe4b992d64b48c0a3cb90c1438d05a0138f4246ba9f1060c0f241682a6236804e06090e23d091ae96f92ed46bc74250050e30e082a542ecab62a991ae494921d0a9caee23c8c2248a8b9a03c88da32a8046321803a0a991ae0788e5e2838f4248e8f2e95d42a78d8925248e921e3cb82a5426df821609e31425caa69284bb7128a9312bbe37e03c498f4e38ba23ce88f2308811e7aaa7ea34e8732263910a43d8ea9263e6925a3937d03cc0f22bb898e2ed995a47792124954c2f30b9a0d263c0f22bb804600e995a426898d3e9c2b24924c2f1c0a8092d8cbbe9ef4ab30e291e50afddc66e4851e7d140f32838aee3e980f24dd936e0af921a4dd8c120e2a39e47392d24948e821c99eaa41742bf0e080d647342a70afa8e903cc8da3e982a603c4a6b21b8e968a4498f0e1838a46b42a72ab8c129fe40f33e980f24e192520a9498b21d81b617f45bf2bc90e10a9d3864ec88da2bb91de29a898a419906e42c90f64258ab2263926616f92024bb8e821c982a6a0293a116fcdd647787523288046325803a14092b6079861a0df923a220842a6ec85b216f498b47793b2011803a2d892b6079880626287264bb82ba0dfa21248e4b6354c9255262e5ae2624a6b05d81824a09239262d95e4a942a730ba80103cc8da3e98aee23c8a022a882a64778b0203c898a25f8a6a0839fc129ac8f2011803a70481e254c81e5262c8da4ec91de2a889da251898a7268b6248e498b2e988f242e909629a89892d8c2b22a8a00d03cc8f230880f24e84a6b24092dd0a9caa227693b22e98946035923a0a9a21205d8a6a42e90f68e7a9764bb42a74ec8ba630f8b6e0a982ca4bb8e822d8925a4e852570df9239475c3864904fa72bb8fa647a93b13e9cf3a3e94aef2bb91d6484c04600e909b0ac953242651d72bb91ca4d59212475838269f934d475d2122bb91ca8fc93152bbcaee8d8934d2bbd4de23693562bb921247a80d52bbd1d62bb9335475d2564d58aae47aa6e644290f6475a39e4b254df5a191ca23688f29679336537934e6b292524ce5acb2bf88f232a8c862808aa28909dd6397a145537d2524ce88f296793363038aae537488321c888169fcc460e48c264ce595f30d88f223ea7fd5a1d686283934d5a1c8da2ad8c128719336537d3563cba7f94e6c2ca0dd4fd721ca3ba0b28fd54e4cb92430538f23c88fa30da7ed146e7e214653636b29d2e742851269f533f0cda3114c5c3824d352df30893a1488cc1e2c189022e5a4da4318b1d45cc38a292509b079a211246d09a2464a4723c88fa30d8a453d1ced230a831e91148db2368a0e4e448db4e688da4cf80b2488a426236933e02c922221aa39e4c591724b74bab0caa445236d39a3d193923cb8baa2368716497938e4d8827e9508e76959536397d8ba9497c8f230848db2368ba9) (ReplayFast.packedGroup 6 0x1a15f178009dd21179a317c2e87e7c2853214d9b597c2df167e95d5b1429f094f6c2ea4f65d237489a7214ea019748c67e9ad52cb4b2a05d69cda72748854675664a7320a7f56b9c74a5a852cb4b2a0c96afdae66af64a342f93927755a9b9d8a752093539319f9c4d422e4a26e385166479a9a6bd9afe4e49089928c51214b9ff101fc44a165907a01f51370298d0a44d64477c185a66ed6437019a6f12a3c8fa2a361a7869863d90ad9967c18d7e77764036499b5635f9aa17c6df1a7c3853e6b85f1b144850e6d75e637c69e621619ded7c6c5821649f198fccdfe17d5f033e79011764c8f623e8a8a03c56ff12788e55bbc146096535730593555bad6ea5c396fe2ae96ed2a3c8f62a380f16b7dade9b3853214f9a956b7db5e76485367ea4dff37d80f237f5adb9649ada6d685127c25adb14f850e6b753936479a9a1159afd14ac52a8fc9ada14493916b6e3f27c0853e6b663f315085461459ac58eac59677763633388cee99e632f32b8e8e0148662396631389a80860934a8f2b78a8d534e3aa1c3826e780537f4df94d18c1c51271c5c5f7ba9c5e1a09ed18bddebe6b79f431519f418b1c5166e3501f13d84f231f901d755e8e24e2538f896a9168ae538b4e39389728c50a14d9ae16c0dd4a7b0851e6c254d36c09ca215494d1728da6e1489ab9713da921449d1946edca246e9c4d71acd1a35a5c673298d1a0db5c2f70b9c6671a868e7d45c671a6867e7195c2f7499d5670b62936a59d4a1449d1d263c98e7495d731519d71896cc7e320a42a13f6243021a269871c66a1998c9e00f84fd85cc512698615f2768a29851c2420839a4184ee6b214e85366e4525b2129259807ceca3918f25804cca69d557632fe8be65d8600f023a9263208fd97f0cbe2a435f8304282ed7aacbf63c38a997a8dea2119847274e5ea37de845e75b5e332efa40174fc2b20bc5b034df9d3e7ae851e6c057835e09562200957d4b2c67e7744b0f1548b0d3b0cec24b29e3220688265595e33941954d775df867d8867e7515dc71cb861222f5d633938de11ecc86a1ec5d5f17980b629e824a47ac1460794f530388f529cf41630588f791e7cd7a16c84d110ec13610e851e1e743670eb91ea9e740c303083653bbc48e2ea4bd333b85662904bcf145820e1628b6e94d863528ccbce2f48eee28c5d4f3b28ece37fa64974bc3aa0eb85f5680ceca3b39a0299251bb75f868275841df23d80f246e81de37b8a992cee14281f88ce83842530948e2e3378cda2ce5d172df8f21742c02204a5ceb0aea945738c56a966814172ac0aa34285968575c9f57882f1726cbb29965c4b41d9e55705c08e0f75c1341290656ecd9aa6dfc4567e65b272c59c9d6b2c5dea115a8f175a8456a0c9ae91658bb08085a618d589f62e8462117989d62ed88e11e98b969fc44a01f46b716486b569ac02e66f5a131b785ea9d845ef34a85ee10a5987122a75531bcc6e71e597b35e98d234190633fe9062376595f8ad8165656e7423fd58d3163a731229c58e35e84d23fda28622952c328892c15f3c7a235f514335f859a11191415d2c4a20f7407f342807d5c8c08a5895693331843e3428d495a1c00a0574d7f1668d7d57acb0a39998d1574cbf22f68341537c0a208380e552ee00a351544b336a96d058d292058542b29894039ca8fde3e781994eac97a28693fa35994a14e4c50e6d4452b4e493aa6ae852a6bb53ab155852e7a953936c09eba1499f9d4e3d7229f285127b9538b5c89f7d4dfd37e14d85461449d154dfd37e6a3850a6b6537f145853a69a416f44a912e1e8929290c800205b537b339a96d4ddcb0aa2a535b7a6a18e1159a31077c03a01181dd4d5cb96574532f2af8aba53653273cd98694c5cc36073530f2df8f122a252ff3a48e8a9ed52ef4bb9b6e8528a1e85552f725ea6bd29fcb7229f8c014bbd2ee85c8a1a6e452ef2858a226df52d76ca92d66cc52df88888794add42a4ada70e72a52d72859b254add42a9c3869271252b33a588791e7cd7a16ca73e8b184d11e6c79e1e64e433a38e4147ec6ee17aa5b942fd0be47e9d261449d0147ec5361479ea11ecc32a1ec51b303c92d647092b62b791b247e92b14b5e98603c51fb0e0a37e47e52b30e292b1427cb8642752cb3b094b9464cf3246452c30199d4d3d2cc1a3d252bb016a74949dc55a2424b5f3b38b5d496c2ba93552573a59449490cf2e93e522b1c89749486c5366a0507f30393912dbc5162db4de31b3907d27cc9f23785213125a78d482ce4639a51eb178a8fd479c0869c74153054a991473c1525a451c39f180f146ee7ce03c51af186860e045517b1758f62323a709438cb9245e50c3366a96542ecafa90d4f4b2e695e928acc1628a4f4730695dd325cbfa9744c5710a80ce3db4c0730d8c3224f4bab17ca7192dbc58a04ea7692c3cb0e9688c552c3c06e28782060594adb1e1827687a4a7329c8ada74d844a7694adb10f84327f44a7379d9dfa1189ce9263dd721519a75)) (q (ReplayFast.packedGroup 6 0xe9848e594a8323c5a2222e18b762dfa37627a8a56300879a025831287fa7b221e6a5301680e5a93c4862395b5b6d68e2da92c86ea416a472d98b6aa45cd3693d492305189216d6ea1e6d6a12b705833d6d6ea1e12888e638da9162bfa6bea87848e3389a02a8f83a6a0c8f168dd8e8a3989b5a84a9e52050859a1388f59030c14617780c1a45ea1e338a916a90e9320cf400f64982360036917a87a9166806a3f15c852a05069171288ce23598d5a239a915a8ec2266d469170e9a9156d6db5a151a121a45ce368d6a9163fa88ba81a822e6d66a37112997da8cc47a1119e45a8bce8a3c56a2b3cc8f3659f6a2766599f265f858218c900a4009126232e2a22326a239328f15911cf323cd94d981ad49e3cb9499672d9ca67a847281a59cb11e8476672526308e92616ffe446163858a6ff6a1fa679a01a86c5d22376a07a81996211e9d85a81c46211799e9484c5d248469f3091a105a75c4922396727166a725a74c96e24d4f8325f8f81248c5d62486993018a991a72c2420839bf1a67c54e15e8141a64c23a22e8655a62c20e18d69172c0900e1b5419b028821206644cb132a5a29bf44cb01b84c9a24cc6671e48a704d88a5918c2029186523141a2698c2c0b6a454bd735d85829488bd53dac21e165a30a18d8f6a80241630168132058a891a61c4862ea698316083f1a59c8da31a9075537e2a26344f830198cc25378f829cb69631608d0a35290f22f569471418d9565ec58e65e64f333b8d8e1578dd15c9c07208d8a1a93c8171241c0725c98905a48c08e0cf691b141a8e1a45c24a04a690f04d98d1613cbde613675f05ca28a9d754d732f8a2253550fb43e8f89a42cce235a68d7a35a119a3fc96e2c050fb8a890f9a35da7e79568d33549355a33d82e61089026076847a1193dd8bac7a28ba68b731fa931a2accc29cb5a6b1cc872e59f45ef69a85eda23cb9a886687f37b9eaa3c5687ba81a119a19cd9ea7a41b706d82595d0e8665d0817e0649491a19d3ca562818654d542750981c5a18d44206494b5a11d4da52fc39252f5a03a169a01964d5ba96495c996fe5be55d5c4b160858a1639c49a00e6ba14067ff0e498499fed4c224094b1420e84a42067f75f680d655967779dd95859fbc262389854d9fac44673d5d7314d9d719f8e24289a808e0bb51970f5919689a64730ee87361ab63872ec8d968e190fd265c9967b34b432eca4722d0620f2b4a20ea2867db2a78e31759df6a14d9d659f3c5527fd67cb0b3a8a19f1e756095612f0f2a555712e12e7129c059f0c48e38c418b04781899e7c0f25d7c1ba2a34b535d78b519e3cd7a0298d0e16c95f30fc95f2376674b200880e5cd64e79d09469907e4e615e448323d88fa03ca41e06e8a9a3c48375037cd3e0378481073c01e0734b4f2d391699d0d19252055ff57f944e1868612501673f3868255886c726886a975073c9ee07367373a0872630b67333b1a5b65774c2f3068c2d40ec81e40e511f1cc911d2a5dd922a54b0f04c8b0d9c3cc1a9c3509f1c5a9bd2decb7a4276723115a735944c8f69445c132129c111efced21ef671f031a8d1486ccc648649f32b489f19c6cde63778dee03c8cb5269cbbe26947ab21787a9438cc0a4384c2f3cc8c2d2d5cc1a2d5503b3b1903973adceaa19670f3cc9a0d98ecce698e484f3d0884d9c2ce9a88364733939c99883cb7e3a3a4710ccc33227ba20d652c202652575f200880e50e55c33a2818d551d75e5518186570645f8ed83258a5caf28a557f33a697f1443d10e72752ff37b8adea4e92fe38d5c9f276a45d0c9c2b20c99c9d944cc8632aa511262cdf22625d4f8dda3715fdc8f623e97f537edd4e37e56b35aca755267c99e04a66f31dea3299b3ce2209866bf03c8ade764645f2a8a45d991d02a41b61dba80a1d90a3d0b23ad427b0a38279465cd96465508f2e58aa242361df03ca64530fcc3e87766871df87821c1651337f88fa94480f1787c3e678755ff18a861a57f667b353a6133e080ed97dc02e10a65d37218709972c2b603d82fd96fd56a240956d721cb8a3299c8596bcf9e0654b4f40d904a2d3659f3cd95cd964c90256a656741f97ed955cc7a358a9e18c8c9462a8a32194dc0b647a6507158a8ed937df1a7ea628f6f1a28e7a9646b21aa1f15bee48221a8b8691a47bf21a832a1ef502300c82ae9374d433418d41077c8fa0774b53515880650d4b4f1af85821da46a719291521a990222d48b4e5be58731c6987193ecdce38c4ad72ef811e2b55c131d08fed235c74a2355a03399a131594da02594587320087c619288be704877161bcaf237385be26d8e3d580cdbe580582b04484ad5fdca9a03c57ab3cd8f2e61155b361b95b293e982a5eaa8ba5fd57ab61c986e56ca4fa60a8f4261b95b293e982a97fa88e5ea586f61c8fce5fd8a0e61ba42621c922a5ea5193200919178cc11e78c64fb02c987193bc5ea3d8415305487998d1c6f61bea3451b9c6ea1b9a345935c08640646870ec83a6) (ReplayFast.packedGroup 6 0x6b6a6be6d58e3a0928af293a9ac67e881423749ce61448d6e4985b5710b8cee0e984a66ed9fa235b8dc20509ce66b18512498ddde7c192626655ac76d59aa26b1a78e6495fa37e89df56b6e916a508152738900e81aa80e38e9ada29dccee0e98dce370a376a428f1629da2d22558b016b6c152738900e33b83a66b68dbe8dd8f16a4aa40d6b6c1420548cee3748fea6b6680f10b84a6388800e7e8a80da50c1527388cee0e9900e93aa941a67cc4aa4c6943738a69a05464eb3709fc38dd9fc23c55ce7739a4ea144a941a63c23a64964f72a2930e257a4f5a50ddde1669f05a4cd81e2a89839a45c5ae17e8f59a42e376a455fa37a99fa29e399a9a41c85217d65f750f8f365135bb78dd9bb58c7c64a50e5ce777d9ea616c9fa11d6dce677d875a7e645ef17485ed8a3e5f68d65f6b17f85c50f8df6aa22a0660f85f6b176a31d6ffdbfe8a359cb6729f9a7da847e66a5d2ba819d2a66a846e7e66437019805a6d1612b12588e57e4d9aa6f19f6a7e49f9a3a8a4351e9e12a66a46071e9860666a49bb12389ba0218a09a29c20a81a650f49397f634883aa8b4965288885d29e25c3f34a9c3e94363b338f9d5e38b507b166907a35f5bb7a0c8f15082c20a8ec55f3a2999a9498c0a657c4d1b37c8f59181c6067e5420b498820a6f1462f083862d0b6c2ea0b68d1916bdbb616b68a70889aed9e1d4063cb94096ecdbb2112844667a4f7b9e18f79a1bc0a6a94655f0f4a26a31fa55d922cbe292256db2f996d9a18d82e3cb9831a03daa265f822a79066bb999a6b931dcc3631d65f734ba5f613c631f34aa31e108a80300b8c6a66f66bb9ae99bd83bc0c647a51db30d91d94c9cf324c95d53754a0ee26099e19e6c1362415d5325d897a67a5c3b71f9d521a09c3971fc67e1a69c7d978c41e1068c7a00683d993adb566a885b26b16447106841e00ba7998d6cf16a4ea98d837e1f2a638f1d19de35a3c7803e19d5ef3a50842a2fd8d2e3c55eab2c0812a02f9ea916edef216e9e4e16a9f057bcdef283785b278f45c72fba9063c88b6aa4745bb17185ba777636f2578b018d6e4fea708f1d88fc5b23d657535d494422ad9755113c5e237e434f3428d45054c1520d39a02a67aa4233d9fa5054c44e37c8151181c2126f141531139a0288f8152181aa3d054e99ea8f8dde05483ca13d874aa1b623f0d39a02113a99e978a06aa67aa3e37b8dde9119d876bb81fe6f1400f6d6800d739dce610c844a7615ce7739846279161177be85827905e5320f88d96fbc50613d56e7365a3551e6c79a4304d176d182026fb4aeb910a21113ece5619a4367591838253b434f1139a0213ea99ea8f834e0d986073778df230d88de20fa8010d9caea2bc8df23458606050434f0e98c3638f8a4e2948ce22fd8bfa27b834e20b8365345c3a637b80f23798df230d8aea27a83ca9c6a2d22c4a392430460781a860e3d644fb1139a0218184fa239a8baa8f833e2368c2b0b7824d13ec6061138df2a879a0213eaa3e30a8ce233e8cf638f8d162398dee37ca36e0cf82de498a80e700a8624f44d174f996e62364c2b37c8dee03c8dde0e9a376a1c99be0078fd913ecdde37caa3e0548c820f284fa49584f600f866ea01415337b80f23798dde37c83a68dda4ea054a87230c99be00f8e661999739181c44e3798df2a879a0230aa35a8d08f5a181814215c8d16a96a23e9d5833e3269e52112a11588fc24e8d088da31a874e67288baa95436737b80f23798dde8dd83665944d178d69a02113aa1e30a8d16047a23e11346071828606a95635b680844ea878c2a37ca35a27ac9ea3d64c2b30aa5e3a8f811a3778dee37ca23e09380f20e988da9bb8146a59833e9998aee0f284ba2f681f28dda8a588fce160984c2b3778dee37c8c2a38faa3e911a5e2127a6fa122a35a81a8f5a186a90a6fd9bfa68f9bda6fb8ea288f65e337c8dee377aa3e91192628d6a069054cdee03c8de637ca71a8b496522c48151925d256296415305490c1911c0f20e9a6ee978a3a930acdee03c8dde37c83a63858ce2129a8329c6a3762c4aa3e8ea87a681a8c2a92590c181ae44681a63ab07aa4822365bb78ea9bb61609ba9a42c2021659aa18eac58a8ea612b650858a6655b5b09082266d24d17345a9093f0d37639947a7a7299e6087994119dc7a6395867527ac9ea184aa2927ae06a185aa55113c44ea878e2e84a84a2239444fa878e2e27a9a02113a35a33884a2a4c9a024038fc233884a20e98d568b4a2221d34fc3903a4e1113e35a7da9b5a38b8ce238d900e3f08d6a3489df69f499aa113aa5ba8aaa57591aa2a3cb96493f0cce20e98d5626aa2d23c58e8a7e98c9a3f08e5d6d6ce2e12983a6403a83259a8f1557ccd0e57c41730258a5505ad292001c16a00181712fbcb762fb8f15102ced23b3a2d2992840a100887927aea1e38b8ce227a84a2a9049eb680aa3e38d9b5a2b280f238baa1e23989e99ecd4523cb944d27ae7b212989e99ecc89a8d549eb3388c36))))) (q (q (ReplayFast.packedGroup 6 0xb6c20a077a06a08288d6077810e054a7b217b814292582d917bcdee03c8e0621f8d2a360820a10b83aa1418dca9ed96528dd884e2c4883e31585ee96e9ce21d687a65ce84863998b1a2ca9f929f5a4361d586411d6c75a7e64a77348848e10a9ce200ba93d235c10e0ea81de29da06a235857e08280ba4038d1aa5e8bee1098c7a34b96523c585d22fd8bfe7388156021805228282ae2efa61529dc10e29d88d63a857470809b9d5cfdb4e0809bf529dc8d629d81de04383aa054820a9e18df22149d2a5fd8cee5944ea35cf8ea14cbcdca370932d235c10e29d88d615f8d1a5d1848a38e900e07783aa0549ce236385d2992a49e37181262c05747077a8a54cbc3aa1029d4d235c85223542532da825129dc1de04381523818e2229da06a181aa4a9dc4a770548e0629d8cd6043a50e2149f6929dc1de04381521268a76388860681a526352c932e5304a7784a810d27ac85660b41df27a81de043815229d926238e8af25d199f2738925691159f333ba5e23748d868884a7727a97f6077810e0ea8152a5e974629d96521749ce20f6801a021842694692673238dd129dcc7a33b8426738802e29d52633488e229f14ea3a869ce1353dce673849eb077810e0548d2a38382569d585da9359ce119ddfa67569d8d077c676077810d215e9322ae8aa660546775d18142215810e05489ea122849a9668e3a3638af23748ce619d925695546770fe85d219da9bd27ac1522159746050842e07d82569468e222be84be8ac8cee8979f926ff926627a92623a888b28698cc23538d4625f8d0667c49eb27a9b455d1c8562a3810e0ea8152372a4e9498e0726c8a7027b649eb83da7027bd485779381511d6dbf61629efd16bea4e04342dba93a599077c492093410f04381de37b8df20b685ae738a536077815238185ae1d68e0e1889e52043a06a1d284b116bc10e05481de38391c237b8df20e98cee59485ae07a8856498a06a27a9aee08c9f95498c3a605481de38391c233b965216b8df20438dee07a83623609bb605481de37b810e37c83a638391c233b965216b82da1279262360a37607a88568ea8dce7778d1aa189b5657ccaaa2b0983916bc1de0548cee38382da021810e37c862257c83da15785ae9ec55f305481de383862233b82da021810e37c849e23997468ae42db05481de3838e0616e82da57c84b6794c10e9e155f305481de383810e57c85ba777c3a638391c233b965237c8dee07a885681a55f3077815238385ba0438df257c974697d9dde16b574715785ae97d55f307781520e98d8238391c233ba3760438df2a1ca3ee157a6a9043df060778dee37c9e5202d810e57c9ce1043df06043973f9358151043c1de37b8df20548e06794810e12d9ce203e95f323681462bb81f1043d5f20549f06048810e127a8e205481de4988dee3838dce1578d1aa18a99e6d5564f5cf964e5d15f0705481de7aace0e09855f305481de38395f1794c1520779e4f38382591e6cb123b2879a3c6444f38080f20eb844d6d5e1167e55adb021826157cd5f273888de79482591e6cf0e1e65a7b09c8665679e102679897e83a55f3239849e098542369e83966d1462318894226b6526f1449b49499defe1449b4d188d5f268f41df07781523638622a229e4e1578dca7aa9b568879d922148e221d688d64998f2e49b5eab05481de3638622a229e4e37283ae5fd9fc1793d68221484f5188c1de05486221579ddf29d96ff007a8f5188c1de05486220519b5a3728a75188c62205481de36383ae5fd9bb238e96fe2bc9dde3729fc1777c1426b18dd15bfc15207783ae36397f66ec84b638e9dde3728dce8dd8f165bfa2d1777cd8e0508a760539ac66ede54a3745bb33359bb5188c1521888dca0779b5a5fd83ae3639fc16d6d00e6d5cd8e0eba3769a5a93aa4b462305481de29d8146188aa5a1d68e220964a77666a4fea2b46230508152a96a06a1d6862229d8e226b6dbc60819f956b1cce67c255f36bb821e6d2463f57c863ea63597f00886655bfcd36268a36d508c2360809bf1498c8ba5084a776bb9aa210c9a7916ec5ba29d9f966d699e529dc22a08d99a918fc22e57c45bb6bb9b5a64942db6ec9df66ec82d9077c1527388cee49881de239849ea9041df49881de16e874a12e45bb7c19ce10b6ea3265f41df0548e220988152738926207782da5bf8e3a0218cee0e983da3738dc216ea30a29da62e03c45bb5fd96528dda90a3c589a27aa42db2fb8cee0e98e229e09d92370a3763c5a2d20b688e5077d262a41887e6d59ada6b19fa207782266658512a8941df498a9060549ce26d59ada7e8a3ee38e887e9ec863e16e814221581de29d5adb6ec9ada7939dde77d858e9ec63ef16b820a9ec5b57498a9060549ce233b83a63889d9200396526d5a7b221585ae07aa8e693d8bf69385f070549ce733baa4118fdce618f900a449a402144a4296b6dbb28fb997e0899df5003c00e66a9aee08a9f95498c1527388cee0e9a94210ba916) (ReplayFast.packedGroup 4 0x8281de043815216b85eb738a84e372a9666d645af73880c6a13a21e051a5da07c8ade16b84961cf907638e45af20ca24d0d8ce9626442db0b685ae18fa0690b6c10e123815233b820a07780c616b900e0b68e3a2bc83623748c8e361a22210a43630ea8cee5948dc24cba3760d8883a8dc449b75499e50b6deaa054420b077810e17582da04381de17a85d60ea8152082849a121900e37e8ce63728676050449b077810e17c85ea08283aa054849a12f8cd63889d9237e449b04383aa0548cee0f8d00e594420b043820a07742db1229ce1082c5ea23741df08288d6077810e0b6a7569d48d2a34c83e23d69bfe2fba95e2d8869d0f8c10e08288d60b6a75634aa0669d442db08288d6077810e054849a0f897f638e82da81a8f5a6ff85ee49588824cb45ef054849a38e8492122842e02ea9e27bc8d0234ba35a1418dce2c0896e26b9d865cf8d163308d4a44b8fbe50883965d143e3077815238382da188a0690b6c20aa75810d082c20a07788d617b82da043a06a9ec83e26ff475731e926517bc2da23581de04383aa0548d2a9d9842200e8e0638386069e1a06a74a8cee21342db23581de043815208282da81aa7b2819a88a6ff8a768a3855e1d284bd)) (q (ReplayFast.packedGroup 2 0x4381de054820a16b82da93585e916bc10e077820a2ea80c617ba74e9d885ae17186de672aa5917bc10e077820a05485d635345af04381de08282db2399a12237420b04381de054820a122849223985e9082c10e07781520b685ea16b82da082810e0778152738a21e987892116bc2da) (ReplayFast.packedGroup 0 0x20b287a75d077c0b24f54153680810f))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,18427031855117),(3,7331290837710865),(4,14311925769224),(5,4848197706489269252),(30,26349742085),(31,3698763702738959),(38,29583839877),(44,31752735),(48,13148410945679),(53,19495186975),(55,2732300437442567359505),(58,11439874102266884),(59,18151616028681),(60,105667),(67,17622300164668),(69,25814925356),(79,14664814118033),(80,45154860),(84,34418554940),(86,6020686059509407263),(88,1371630312441518601),(90,27016966447117),(91,1705744125377083522947594),(92,8318657665518213),(96,27829026458),(98,15971962424465),(99,4620499042259528862),(102,4866742897996469257),(109,27963244177),(112,3500961729889246852),(113,44101672),(114,3735818307338051204),(115,7755158359740555),(116,22580068392),(119,3716535135608799760),(122,14179607584911),(123,15146256009364),(130,1025761389537809930756),(148,9024204969457877),(151,14251012472465),(154,12393708111568457),(158,28635116691),(163,14536584864473614),(167,29583813765),(168,7507624615810182),(169,14645507924205133),(175,4620001234596714541),(177,4509658365589012),(179,6838365632402564),(187,48310408),(190,9016975707627537),(192,2310084147881922356378),(197,10915477798539807),(201,3897947000168064145),(203,6838640511356036),(204,1107159247597509179950219),(207,96404),(209,27563996308),(211,12674634408284199),(212,55933061),(215,10066995192540174),(216,17625789066919),(217,4041992231660310545),(219,15967658264617),(220,4042416295539687455),(222,17617329936031),(228,8812358572575),(229,20075359784997),(239,14317174956040),(240,27971127435),(243,7499696068109),(244,30646816933),(245,32928518309),(246,15691170269828),(247,31316855428),(248,4619723474246124673),(250,10347922430381574),(251,10351222040580135),(252,10351220965264902),(253,20217633197577),(257,49114799),(258,620157532906557035048158366),(262,12530342776454),(263,15829952975015),(264,15828877659782),(265,15829951401606),(266,15829952974470),(269,15967658250281),(270,3908425483557385),(275,17624323940011),(288,14869621189777),(294,4186672297880359484),(306,1804116892665793037),(307,10492234943715371),(308,10492233332577802),(309,10492441101620749),(315,4511881036793994906),(316,12805221734026),(317,16105367754923),(318,33737501875),(319,16105367230090),(320,16105367754378),(326,16243074091053),(330,31724753965),(339,31724750893),(366,14318919776273),(367,27566103185),(371,2787442124183145030158),(385,7331287750703121),(392,14318921349137),(395,978832084474884267529),(398,31590016667),(403,1922089187256488760452),(404,3898512015202275495),(405,923491852253352173572),(406,566855775901243746072466564),(409,25012299410),(410,32529542323),(411,32528492178),(412,32529540754),(417,32798492308),(418,49377929),(423,13766481745545),(425,850083742379233275412),(429,10351223251427879),(431,10911423485731878),(432,8600954447360041),(434,55941833),(437,4619934997631829154),(441,3898512979291106983),(447,13081444705446),(448,195449),(469,31870261420),(474,11052161512006698),(475,34421661289),(482,16312335430827),(486,2365623349724108643499),(487,10492576661261834),(488,199463),(490,1792727474216179946116),(491,16105769883291),(492,25282045087),(495,25145463967),(522,26757124263),(523,64326293),(525,8246431608559242),(529,27971640991),(531,15694129622690),(533,4042487016460687936),(534,49114783),(536,941938772593326706727),(545,4041992226702655545),(548,25550745665),(550,51728549),(553,2002275620002470404),(562,7017952859361398823),(566,32126883471),(571,25855734878761),(577,1804118820301838858),(578,12804953034917),(579,22279762250253),(580,3876132708717076),(581,3736207126443148442),(582,7659221030466258952),(584,11773486375055),(585,27564006052),(586,7366887130079881),(587,15696548434117),(588,14595962014357),(589,15695473642116),(590,15696547383940),(591,15696548432516),(602,15833585258121),(604,48304149),(609,27835063953),(610,23532748433),(611,8316178223094308),(613,8670020886694550),(615,3591808188923841668),(617,8671395410440342),(620,34425371831),(621,31328406153),(622,8212343525023881),(625,15970888681608),(626,8178677567555720),(628,14663336150150),(632,31729226897),(634,2069753493730019549760),(636,61710025),(639,16108059989642),(642,7048441742037636),(643,225),(650,1948551218563944980),(651,5984022706571452940),(652,1182540418226576176652),(653,12668992310408),(654,8812407777757850),(656,30646815381),(657,31730014915),(658,28491950096),(659,31730014916),(662,16448427742887),(665,11759150178276422),(666,12806430480553),(667,11759150178277902),(668,8177090298945577),(671,8811239142405263),(672,4512023838823888015),(673,1967305862195205645),(675,51192462),(677,4294759441364491396),(684,13419656823361),(693,7473339247698564),(694,32932980379),(698,6836922118378628),(699,67204767),(707,3840668213714445),(711,23376993233476),(712,23376050819604),(713,23376993233428),(717,16866927020693),(718,4402316894023481400),(719,3970782161138690185),(720,29583828628),(721,16796599290004),(722,4403867079425468548),(723,1780905096051785449628207),(724,3357093655017192976),(725,2310107751364194359),(727,31737091242),(728,28238515383),(731,20493046666767),(734,15830354054807),(746,32122162831),(749,16042288302741),(750,67224272),(752,51036346428),(754,14680690011691537),(755,3838469593898505),(756,31859231381),(757,515680534697786913607719),(763,67230931),(769,30659676804),(776,109252),(777,115405),(778,24869413518),(779,4265429346580024),(783,7444245411029359130),(787,12393708111573072),(788,2069644981265318058560),(790,16655527532178),(791,16040144767620),(794,67204791),(795,10492027576536589),(796,208749),(797,31729752721),(805,55941835),(806,32927468181),(809,15903245291158),(836,53813902),(841,32932193941),(848,2165640512876349956),(852,213845),(863,20218437193225),(866,16318114931866),(868,17620021904546),(869,51730597),(873,8390129952855210),(888,16655798596275),(894,9022893383573154),(895,16662251265698),(912,4457805617201508002),(918,17212950832818),(921,125652),(922,64349417),(924,2310107477432371256),(938,25855734894648),(940,31729223825),(941,11757019469455886),(942,16933228999317),(944,6768205737049151),(952,64349349),(953,15971963998916),(955,16455271533199),(957,1921890746699685853233),(977,51036334651),(978,4511930544064568),(979,64349421),(980,1024624368479409277956),(981,10734259294966788),(982,15418978271790),(983,9469000727156752),(984,15828877659791),(985,276136600307031751799606276),(986,1006809395681887800847),(987,8670227170405511),(988,219983),(990,4776492643099350020),(991,203529),(992,2003297341852884489),(995,5316783586016496644),(997,9432784885258762),(999,207631),(1000,211743),(1001,27026079377),(1002,17209451453082),(1003,219935),(1005,5922332856618116),(1007,201509),(1008,33618760858),(1011,95903),(1013,34407792270),(1014,30645766788),(1017,217897),(1018,125675),(1019,25549696690),(1023,217903),(1027,30115987585),(1030,31853726340),(1031,12805221734053),(1032,4439649310559801491),(1033,9472100768192556),(1034,215861),(1036,222005),(1037,211767),(1038,8116831809055),(1039,215863),(1042,211771),(1043,213819),(1046,115393),(1047,2310108440177975352),(1048,20562049551406),(1052,222017),(1053,32125832847),(1054,2001853406999486473),(1055,8809134463561),(1056,4241138667688122010),(1057,539329297475363698656260),(1058,1154438323868907987294763),(1059,2996110820121608),(1060,12944406305444),(1061,2310108440174565944),(1062,4293912191932849707),(1063,16792832002105),(1064,1016519721563463126084),(1065,25855734886455),(1066,217933),(1067,12003310074077710),(1068,211791),(1070,7473132672721540),(1071,12667243753517),(1072,4512023838819179691),(1074,23129511976),(1075,4300821492955156),(1077,219989),(1079,7444104811786046486),(1080,7735931637065630293),(1081,7444245549811274778),(1082,7732475925962986522),(1083,199535),(1084,208745),(1085,215929),(1086,9468588410295821),(1087,32806906564),(1091,2309262226121593358),(1092,193365),(1093,16654183782027),(1094,16730702321836),(1095,6767925744923152),(1096,15965241806889),(1097,203559),(1100,203625),(1101,970258039749507813892),(1102,12530075127439),(1104,2001853407536357385),(1107,54367433),(1108,21174338481684),(1110,193335),(1111,31191279761),(1112,4511847916955588779),(1113,9024406957421713),(1116,14587881891905),(1117,3843905316871283338),(1118,11842745355919),(1119,53826193),(1120,53813896),(1121,1116585245166032083297414),(1122,23391087145045),(1124,16257414711),(1125,14872040525989),(1129,16934037426823),(1131,13217237851665),(1132,51207214),(1134,9019867572283520),(1136,106691),(1139,27291900075),(1141,13421535871553),(1142,31730014908),(1145,32931924617),(1146,7259960828305030),(1150,13150431563407),(1151,1681505132091699915806),(1152,48062121),(1154,64875241),(1156,16037322249895),(1158,20080192932365),(1160,2995972978538015),(1162,16265803319),(1168,51034505787),(1169,59081361),(1170,27026074769),(1171,16034633436815),(1172,53839505),(1173,17616793589931),(1174,50687654),(1175,109251),(1176,4042416641284284944),(1178,33739078316),(1179,3753615057549023787),(1181,13012990513317),(1184,81550),(1185,28507736741),(1188,201485),(1189,203557),(1194,22279223282185),(1195,8670226777215638),(1196,8703759729908894),(1197,16792833575060),(1198,18147314506249),(1200,1967268543619668489),(1202,9023991549872256),(1205,4258729891365941260),(1207,2365695228162574212254),(1211,9023445019983949),(1213,3681984076846471689),(1215,4618982540172412049),(1216,3718015771096687162),(1219,17001682408639),(1221,7473408101683332),(1225,15420040187969),(1228,8597653199804969),(1231,17208107956885),(1237,45656349257),(1238,4620286970451525673),(1240,13079560617005),(1241,15833180768905),(1242,7473339381654148),(1245,33610372250),(1246,64346835),(1247,31720032301),(1248,1903479955075793977402),(1250,16242537164845),(1251,6662652217611941),(1252,4401505857226695213),(1254,25549422222),(1255,23129574037),(1258,1102195555332212230461961),(1270,4439648897700536969),(1273,8423450695245967),(1280,524902932689793821971462),(1283,54612625),(1286,16244286773928),(1287,3681986009454912044),(1289,4042414440107233311),(1290,524930602805904386298886),(1298,64344787),(1305,11980299590700),(1307,12526289187344),(1311,13219823967383),(1317,6768549873409166),(1322,11052161374640666),(1326,1722263979267965259372584),(1327,2069715348913343446544),(1329,9776431899150),(1332,3429292679002672278),(1333,1967268540397655049),(1335,13694355192698378),(1336,4041922276596145192),(1345,7893279663741996),(1348,13353363516049),(1355,7261954095783558),(1356,89759),(1361,7259959077118479),(1388,28507678796),(1392,4620498836101098654),(1396,108180),(1397,103057),(1398,55931063),(1399,51036338235),(1400,6836920374334601),(1401,1736989333599501442574),(1402,55399466),(1403,195393),(1404,4042486451805650961),(1407,4041358911092064817),(1408,8530935485400226),(1411,498946417027274514438),(1416,33603810979),(1417,16315023723140),(1419,6132957785691273),(1420,52785287),(1421,28641956024),(1423,2069753493177038569512),(1427,2069717323643336556590),(1428,17622838639778),(1430,11267803901881904),(1433,4509929752509978),(1434,64843912),(1436,16937662909590),(1440,4295673070035752614),(1441,9432437527678468),(1442,34425393895),(1443,24206461151824),(1444,24753123380773),(1445,18266202639),(1446,33200630963),(1448,24740440209),(1452,460271872022596196981351561),(1453,16247378778820),(1460,4510276845343252),(1461,16864778488452),(1462,31730014875),(1463,33208477832),(1464,64825480),(1465,16245360515237),(1466,4042487292436193836),(1467,27962188427),(1470,34408840846),(1471,31854512779),(1473,7331016101371945),(1476,29039333511),(1480,16315023723145),(1481,1804294742163609613),(1484,3500961728144151684),(1486,8601441397204130),(1488,3717733470827479055),(1490,31321311876),(1491,54359735),(1492,2069753491936866768942),(1494,2069752431032418443791),(1495,27834269329),(1496,16245355268763),(1504,6556821391180351),(1514,14594332738132),(1523,26746787483145),(1529,55931016),(1532,8142461599575702),(1536,57775764),(1542,3500961728144150660),(1546,12667110115461),(1555,104124),(1563,9021795343868553),(1564,2310139977307807770),(1566,55939746),(1574,29039345300),(1575,8177296181584425),(1582,5480285985354817037),(1588,10492577332614666),(1600,54629009),(1610,215893),(1617,213885),(1618,2363746079900447283720),(1620,8596276683761160),(1622,10523153062433796),(1623,5388982192421737476),(1625,14311925762056),(1626,15147331818117),(1627,41755271),(1629,31326309001),(1630,3912687435142666),(1631,25012299397),(1632,13353360888966),(1633,15828877396617),(1638,16309915047562),(1643,55933087),(1647,16448965138058),(1650,8175718317979689),(1651,27836124305),(1662,57750661),(1663,2365369278208000687145),(1665,16315023724741),(1667,26130605179451),(1669,34424323247),(1671,26484185673),(1675,2365478844541708590153),(1680,7328118302055433),(1683,8314801683179532),(1684,3284189571377818640),(1686,11758256690334734),(1690,15415736566329),(1692,8315765904661028),(1694,25012299415),(1695,20217631886863),(1696,14596634151561),(1699,12804953034383),(1702,12530342776465),(1711,12254926890029),(1713,16317301213229),(1714,13150429730447),(1718,27960615557),(1719,17617462034477),(1721,25948399761),(1724,17281662946454),(1728,9018903611072557),(1737,55407795),(1752,31729202833),(1759,4185959245774343689),(1769,52242568),(1772,2365479023087945601698),(1774,4186037186293948975),(1778,31317904021),(1780,3754221039612924550),(1787,16105367754285),(1794,4511927725485588),(1796,50687666),(1797,31316855445),(1803,12668317542448),(1805,6627330270242872),(1806,6626916070094905),(1807,8421045248544935),(1809,8316180130506860),(1810,2364576360714484342315),(1811,8596691125295652),(1815,8597655108790314),(1817,4168940335890770985),(1818,4205391761190768790),(1822,10492233734966797),(1823,6626913899541029),(1824,7331017712019536),(1825,4439156312191880854),(1826,5251283931933244),(1828,41759886),(1829,14537822084567566),(1830,32538471060),(1831,22962928652814),(1832,9018898758523429),(1833,1381121138841382933264404),(1834,2165429058742013455),(1850,27025811601),(1855,1966246616825076228),(1857,4620005503277306000),(1858,7048439057683078),(1861,34422230718),(1864,4403829002220102189),(1867,31993716387),(1871,29032786056),(1877,3320712742235566125),(1879,16452051345033),(1880,16861957026483),(1881,3393192122308909581),(1884,4257883250225338893),(1888,7331290688813101),(1892,62496963),(1894,54368966),(1902,4403688677067518509),(1905,5769115597764845097),(1909,16792295131184),(1920,64843924),(1923,3320923559342923305),(1927,1755761181202057027113),(1932,31192879761),(1944,4618382753749033519),(1959,6556821391173150),(1960,8175440747319817),(1971,16933632445590),(1984,156431),(1988,13081846043802),(1989,9023988854489129),(1990,9020141366960685),(2000,4403828437026100237),(2011,27827707019),(2016,24734933637),(2027,1921998688508188067896),(2028,31602348200),(2029,1588263039929436180),(2049,62486199),(2050,25028546304044),(2051,12805891771029),(2052,3898510775968148617),(2054,8601228505281061),(2055,32947166398),(2072,16799272355885),(2074,15418970407440),(2081,57767572),(2083,33202186385),(2099,4620003023987448376),(2103,9023580037273771),(2107,7259960834334863),(2123,8069890065390249),(2126,9023439096537645),(2127,3897948512396578948),(2129,14312722932233),(2135,1948551218833166868),(2140,4616902108178044436),(2151,10280714513697284),(2152,32528492181),(2154,31586339477),(2155,49888918),(2156,15418974085240),(2157,5569042526274078),(2158,15414407000129),(2159,28641955972),(2160,4511995237005332),(2161,12806297311403),(2162,10915478741216790),(2163,10915272985439766),(2164,17623922348689),(2165,15695473642133),(2166,7261060746520208),(2167,3717134510257938052),(2168,65889938),(2169,14869220894856),(2170,32932193938),(2171,53821076),(2172,34422226107),(2173,16383207117454),(2174,27026074760),(2175,13353362459780),(2176,13837350283400),(2177,64875236),(2178,16036111404687),(2179,1088251064248307531203734),(2180,41757838),(2181,32528492167),(2182,1182774463636905684528),(2184,34425396407),(2185,17209452222091),(2186,34424315551),(2187,4511953470075001003),(2188,32538457267),(2189,125671),(2190,32943220915),(2191,4041992640097179175),(2192,23129574025),(2193,220001),(2194,6733227524708517),(2196,27836909713),(2197,32936921749),(2198,15761771681963),(2200,27295045803),(2201,26486067365),(2202,23129574020),(2203,9436912354597380),(2204,27835850399),(2205,970295056187289522180),(2206,166669),(2207,32805857940),(2208,9023990740887680),(2209,207629),(2210,187149),(2212,9018903611071012),(2213,16247378223755),(2214,14868013198472),(2215,28636687496),(2216,199467),(2217,31317905573),(2218,64087730),(2219,28506688165),(2220,27432946341),(2221,153357),(2222,30646815364),(2223,17205419931314),(2224,201515),(2225,8601211174671884),(2226,5478597685923043368),(2227,14678217186379796),(2228,17279518606498),(2229,12529940123279),(2230,32677140652),(2231,64342195),(2232,50689695),(2233,64344755),(2234,10382763206135824),(2235,482604548669587120720900),(2236,9439381952926724),(2237,16799272294954),(2238,16448428265094),(2239,49371811),(2240,9432437124239876),(2241,8595163323312141),(2243,55933082),(2244,11842341905038),(2245,25282040991),(2246,8319278154880165),(2247,3356810106507123728),(2248,3665026476184084),(2249,16383070511758),(2250,25012299413),(2251,2310247085608601717892),(2252,16447350317199),(2253,8389780305698474),(2254,25953136823),(2255,49102486),(2256,67224209),(2257,3898512979292679847),(2258,16868142848172),(2259,65634991),(2260,25549696675),(2261,31729223868),(2263,45665790484),(2264,17622976252559),(2265,29577262101),(2266,45659499076),(2268,33619040977),(2269,17005177570466),(2270,7444104398663094806),(2271,98975),(2272,23380884757065),(2273,29583825061),(2274,55994264084),(2275,6795584262119384086),(2276,53835437),(2277,50690231),(2278,48053914),(2279,93855),(2280,2364142396675182580260),(2281,53835935),(2282,2365623206712695398543),(2283,27019520145),(2284,9023448234663561),(2285,23932512403),(2286,34425368223),(2287,3717731401039385152),(2288,55915668),(2289,6556824222386820),(2290,14663329325700),(2291,109215),(2292,54884023),(2293,13238136261865001),(2294,4511927725498388),(2295,14113573518993),(2296,4620001234596682276),(2297,1903624284602066309184),(2298,8328098127892),(2300,4367519556364225698),(2301,55912072),(2302,4511994831206420),(2303,34555110024),(2305,53818516),(2306,2309813790617572033672),(2307,65894548),(2308,57750549),(2309,29039345288),(2310,13378873889702460),(2311,3681987733367376004),(2312,4617676165975398925),(2313,97439),(2315,13149490731179),(2316,10351428197436934),(2318,25855734870039),(2319,16863704746628),(2320,6836922120737924),(2322,27026073745),(2323,24739391621),(2324,14110350187659),(2325,7226149638835332),(2326,14595962014345),(2327,3897948100085229713),(2328,3697732239498765),(2329,195407),(2330,34422224543),(2331,31595798214),(2332,10845109724926484),(2333,16245767606917),(2334,65629871),(2335,34424323259),(2336,34424321695),(2337,33616916127),(2338,33750620868),(2339,24744125599),(2340,33201667738),(2341,9023646608742055),(2342,25819437211),(2344,4401999415704839725),(2345,32676090024),(2346,2310108440176128020),(2347,50688175),(2348,3970394375517992081),(2349,8530729728574626),(2350,6556135953077380),(2351,16383207118025),(2352,33080048827),(2353,25855734891063),(2354,65923812),(2355,16247378249867),(2356,44376718),(2358,14537478889829919),(2359,9020141366966317),(2361,2069392427845823791632),(2363,15831159361167),(2364,31863166629),(2366,16386428607149),(2367,67204783),(2368,50689711),(2369,16311931985067),(2370,17624184494765),(2372,26218415263),(2373,3500820990655270020),(2374,27552717960),(2375,4511996444964884),(2376,22591899693),(2377,55939717),(2378,25550747314),(2379,52784809),(2380,128660),(2382,34421723311),(2383,174901),(2384,4511930544058388),(2385,54368941),(2386,53835930),(2387,49110701),(2388,3970500136135654074),(2390,62484127),(2391,11980319314085),(2392,33199580821),(2393,1848029597352724830778),(2394,14252220426886),(2395,23380887906836),(2396,2310108438563418132),(2397,17624972460049),(2398,10278584881795109),(2399,45659499028),(2400,23376455571988),(2401,15696548432533),(2402,32928516740),(2403,32928516757),(2404,3826243861049543198),(2405,16790382205477),(2406,25277581357),(2407,7892174370800158),(2408,150285),(2409,4620282292403984909),(2410,16790381943333),(2411,7297451941192012806),(2412,4511926107270676),(2413,6867784797507851290),(2414,12806297312423),(2415,1959036858786611754014),(2416,55935675),(2417,25012299419),(2418,29039338119),(2419,7425033918024812552),(2420,1163698192656104410402966),(2421,6627467174693007),(2423,16930945200788),(2425,15829952974479),(2426,969608712437626052612),(2427,29577264788),(2428,1182775522127039723576),(2430,28503997488),(2431,16255839775),(2432,27432946308),(2433,50690235),(2434,13081444699272),(2435,605581066765818030747693),(2436,24817405272073),(2437,3898511325723962502),(2438,15969947823752),(2440,54345361),(2441,25855734884919),(2442,52777617),(2444,27567399560),(2445,26130605176891),(2446,32945576108),(2447,3500750621911618697),(2448,6837403560780425),(2449,164661),(2451,3447377582350215823),(2452,3898511326529268870),(2453,2069391933680700379167),(2454,16659698002580),(2455,17617736264883),(2456,64346803),(2457,57768123),(2458,34420661905),(2459,32805857988),(2460,8809174196113030),(2461,15147331832453),(2462,4229349869887497),(2463,3735817413582200452),(2464,12942525943940),(2465,4438204754943628950),(2466,33080047279),(2467,125603),(2468,12393708110520397),(2470,31854776485),(2471,64841362),(2472,16792295131284),(2473,6555167017432081),(2474,16448965138603),(2475,15145852572333),(2476,9023439096535588),(2477,16799270722084),(2478,16453532212395),(2479,62490257),(2480,8809134465083),(2481,4421882508321323692),(2482,26130603344443),(2483,31870755464),(2484,109210),(2485,4041992645336390696),(2486,2198916658883004014218),(2487,16386971770513),(2488,24206461153360),(2489,24206461149257),(2490,31058927306),(2491,32123213455),(2492,13150835009173),(2493,2001325298223685642),(2494,14389802781321),(2495,10280714513697293),(2496,3908838338076685),(2497,10492439893397005),(2498,4457592790163484322),(2499,26129663820347),(2500,7259960295104138),(2501,3908838473093133),(2502,32543459490),(2503,13150294198927),(2504,12673878489058825),(2505,10351839843208710),(2506,20218434833935),(2507,12674015933009960),(2508,2309156673407186458),(2509,8326482261559),(2510,16447352950406),(2511,17693021641864),(2512,2069391089255772876304),(2513,10312046829900804),(2514,4041781529423412791),(2515,16035036089990),(2517,15828877659785),(2518,7048439326118534),(2521,16448428265639),(2522,10492439491008010),(2523,15829951401609),(2525,1959036859198928617502),(2526,16378768200327),(2527,16036109831814),(2528,31317904009),(2530,16036111405223),(2531,7633643785737),(2532,52766855),(2533,3356741605425482884),(2534,1804118820301854221),(2535,51199633),(2536,17205151221402),(2537,34555140804),(2538,14179607584389),(2539,3357091587122818079),(2541,8530935482505890),(2542,2069717323639313965632),(2543,29046181047),(2544,8390126315327141),(2546,1163670469095689225311364),(2547,4619998332787640845),(2548,61164169),(2550,32005804113),(2551,29039088273),(2552,24741236901),(2553,15969947840648),(2554,2364179410627099641865),(2555,9055324938244141),(2556,8600954438218252),(2557,3465319684201545786),(2558,3681984082085186064),(2559,4041989474563162143),(2560,9023647817225863),(2561,50689714),(2562,13238136269744696),(2564,9054294956384904),(2565,7895889121159233),(2566,8812479994763946),(2567,3284189568156593182),(2568,13838432414868),(2569,64583343),(2570,16040145816196),(2571,1182775026586859106352),(2572,17279912333986),(2573,2309647396502532144),(2574,31998186697),(2575,26199332278328),(2576,57767597),(2577,4042413755068366864),(2578,27295046827),(2580,125141),(2581,96277),(2582,109244),(2583,16315023723157),(2584,7895343924811840),(2585,17273598858895),(2586,13838695612049),(2587,4758337235311401481),(2589,3609293166261606966),(2590,2365369490963500667452),(2591,9024132081090190),(2592,4511927725496905),(2593,50682516),(2594,34422227643),(2595,1182774358083789418032),(2596,10491890137583117),(2597,27965860497),(2598,98999),(2599,32537422484),(2600,16933634019990),(2602,12674015925668392),(2603,16311525660298),(2604,17620688502840),(2605,31585290901),(2606,99003),(2607,34556158606),(2608,32927468164),(2609,31048419972),(2610,51036330541),(2611,2069861580121076435520),(2612,55991114313),(2613,1390741115171651296715279),(2614,27971640977),(2615,50690232),(2616,31854774916),(2617,14251960402594),(2618,12393708110519885),(2619,16311526185131),(2620,49109652),(2622,33080048788),(2623,7895689420939337),(2624,64317093),(2627,10492577332614669),(2628,16933632420999),(2630,31852922925),(2631,7614279934628007),(2632,49367685),(2633,32529540757),(2634,31854774933),(2637,32944525480),(2638,34424347835),(2641,51726893),(2642,16799264987153),(2643,8177644760803464),(2644,2309084240121979930),(2645,65923749),(2646,16317849112744),(2647,9023579097749130),(2648,501541105224551053938727),(2650,33616919735),(2651,64342227),(2652,9023991546194048),(2653,13238136261870135),(2654,67202735),(2655,33616916143),(2656,5299825340776992262),(2657,16448829082255),(2658,5478104348126879241),(2660,2327379218102503945),(2661,4042592845553278599),(2662,151309),(2664,28641955990),(2665,109243),(2666,26130601247291),(2667,15147326586516),(2668,55935671),(2669,24606222481),(2670,96389),(2671,16792833582244),(2673,19661703626254),(2675,32932195507),(2676,15695472822345),(2678,12942122764932),(2679,15829952974473),(2681,2069392144786932915231),(2682,16105367754383),(2683,8328096804919),(2684,4258729331405120017),(2685,8330919845944),(2686,4511996444964372),(2687,12942525406859),(2688,14179604701327),(2690,9018623878515209),(2691,4042416093413808144),(2692,13150433142418),(2693,14663329328273),(2696,17625267952868),(2699,34425399022),(2701,1736989125379486929416),(2702,4258020139959853577),(2705,2365478846751620811938),(2706,34422222511),(2710,15418976698920)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32510,get4 s32510 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32510 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x519cc36438542f52f824d47cd9ae0d491f247ba3c94a9c3528f252a30a69ae630888f2a148bb230c813e61ea3ca58d8b3e0d488ce230a93667f529f5baa6c14a6c142542a62654a4d1b30d81ed245c31e54791ee54591f22459519073cc362bc918207380f66608d1946bd7fa44250b7722a5ed200ca0e200942e4a892a646b83128f7a86a4a0a6d25c096f605d81ba279970e727a8d242d51af549880250b8142035971d200d5224a6880254c946646ba39e5ab81164a796ca05087c61c688be419906e40d90f65c7814290ea1c9200d522045929e5b288025aba39e4a6d5224a68115548d5228df9525548d29e5b2971e97fa89a5ab529f4a7a2e254987ee0c7814295297020e4971d4a7c1163f3929b0df9525443d96e27449e72798a0e5c549e75aa811645c89e6548928205d929e4a68142a1aa3de06e96f256c835e44397095aac9e68df9521279d71a2799bdea2696aa207a8ba5b15bdf2798c12050a8ba5b1830a1f4922aa5496aa1919c11279c3563118116a05814203544532b289e50d3c4520d351ab0e2838646a5b2b74685b273c5a3b3a68c921c3870a1dea92527ac9ea080821e6ca49eb6f7823668e43270c989e95acc2ba5ac94d172ac5567fd4eb33658eb170cc52e7b05bd3a408f4e4df5b5b2bca4f9534c2ba53486fd695de367e18432111844a75e99d69f4a0ad691ca9e5ffd68e8e291055fed0f6989575b02184355c4e91e0db54bf06fa1dd1a5dc36695869619e9c31506c17e5d650ff2ec889a99da8c243f4d175fe97ea4d598050b0e8a20b0a52650681ca345541b949a7c94cbcec6a7e515b0e9a68e9a850839b095b10bec2fa4cb820e0899a45416c34637396d91fde5665ff40df1fd80dea37504342085013ffe9be8ca92b53f9c0fe5c447eb2b1a6e5119ddbe82c846668942ff2d98b820bf435f3038c0a56c430752f93dd037e37e037874a1fd8f42237a8861fd87ea0b79b59037c3061d280de1fa905a0d78bc754094fe539922a53a435f0d79616173e65659f435f0e08bc5037c7f68e580de1fda2fea21842e1faa9ba0a282de9a0824e0989b5aa7fa2d623688de9af8e2a5cc9122a2d8501037c0de1fd905a3d09d090c5c29a9499ce10c1c7f68e540df41687f64568f2a10b87ea23787fe506980e520957a1d088525dfa9e60aa83e60c5817e18590464108fae3f98ffe0d780de17383065fa8dd68c38bbe2fb8e666f4541b3cb9ca9456c74210b87f61fa941a745915a9eb9549745d80e55e83925fe515b1c58f4223788524569d162b08382a7b957d745c38255b515b52193c64569439506cdce506a355742c7d20545ce71b99121738e79287f56670c2966572ae6a652146879a3868565fd97e8f15ca3669a11971fc74a1d09615581c7425815c4f669a02165cd972713aa0a9fa5973713997210c998d713d9baa829d4970fca3e15e5bff8dda47d6f4e91e7815bb7107841a324a215509d42653f47eb1faa605456cba20c5915a8f55b9f3a090a6209a38d5d1c66ea6f4d4f3738af216f9746344940e2268d4d6d8c5467e553f300c9d09037c72a18583e603753ef0dbaa59244caba9b9476f244876e8c843278efa3e50c8c3220c94fb70218fb52f1d3f24fb922a50243230ac83228ed836a19a81ba3248e522f15b5b993824d6d5cb6a3a2a6596c3e2b29075b039d9a78a38b416307e8161229c51222950a32a890a1695c69271f5a37176a4953e0c47a3e0418b2ef818929ac40629a53aba92a95d44dc5da70f5023175a0ed3b6ccb2944433301083311a9c7c61a9422b08a93a92f1cb164084457115913528ccbc628c43033b68301685d37a9b15a1332aa32d680e59671359f31129ca9070c1da03c81c113bceda13b59e7966a8ae153410f0439fa9669cf2a04359672e1947e3c6594f2ae9489652cdce6d8593f2ad982564dc506646a8ee64ce13a9aca7ce6c2591b6c09ca28a458e36b8855274758a74eda44a53c54ef0e094714bec3824714ea30ec83ae1ef92f9279c9e653b4e033a88e0203c57f734f8b295d1caf2942573f2b18ac2604539b21c93995a5c876924a22953bcdee53b930ea4e425337c885274b8f4237ca34e2149a1637e8be209454ef37b9d167664e03380aa49531d93664c868e64f52236c292227fd50a32408c1642854239aaa0dd4cbd94a64b5267682992e2889a29488ca227f350a325190a1421c9da4884ebf3b18b293a8c86e37e4d87306a80a1c0a635360c85e1c44d4f236856d346e4063468bfa0069315346e4062fe9bd20099315345c4de7db4c8f75590bd07bcc1a8d78b1e09f88fe07b4c5759280d653b4b2ba0f82d929dca765a594c529dc23a085822e6464993638989208a98a5247c146175a71117cc5f208b823a64848d7695868e6c348831a3a03520ed966653868e004483343593551e9c91e883475b3af90851cfe49a9b446777f28a226c1463f9199c9d17cd9a60889ae917bc2ba8a645eb39da541171c21e08d991916bc22a68d42db3068ee9) (ReplayFast.packedGroup 6 0x1f088fa1ae932a3b1a51e0a693a5009c8fa1ae850a32b83ae0ec838a009a39e1ef82b21a1a8220108036478932a4e99372988a6c22ab9395010c6ba0ec83ae00987be142a39e0aca82232b86860e288fa46d88f64b892ce988a6c22ab92d900dc6ba0ec83ae00987be142a39e0aca82245687160e2922a3a091bea7da6224c040279a3850a0a986ba0e187c223e83ae012802601083aa0ec803646a923e823a8524898a8e2ac8aca1a39ed278589e6481919294c8ac67d849e70ea83b278583ae7b489e6a098f0a47d85b28154acb012802601083aa0ec8036702a51e47f8ec60ae8d824814ab348f83ae0e9804a00980420ea80367469cf22ac9206464a5327518ac747fa47a16091f52acc3ae0e983aa279a8263c291f66ca9dc92a3c3a60eca281291e53206349e70eb83b20c79f111a1cc3272642a71a1827e22888fa1ae838627983120a6838a291931a46f8b9295fa6229528d524c482a64c24a471ae88fa22886860e189e60a6827e3b1a9fa23c93a648a92e1279d2063b1827e0a6a9fa48949b38e48115245c2b20a68c96a08a9a123ecf361ae48f723c92bd1aec3ae0ec86ba28388f648c87be23c93224ba91924eb48f702c93ad23cce960ea83b221c82ca1c448a33b496211aec50a28393491a5c69670e450b3d080de1208cae0eb83a60ea8c8a0ec850a22893626af88f21ae8e629659e05228c50a22888c20e988a203784820eb80260ec87ee6af8c8e19287224ca48f30eb83a60ea83b24d89abe1ae9cde7368512699450b228850a23080de1208cae0eb83a60098c8a0ec8e627759abe4e48c8d142ca0e037848223c92ea32b8c8a398850a4bc48f31d0a351142c3ae0e98f2e8009f4e1429dd1228c3ae0e987f3037a59a12047b700a842a00b80c62ba460f9538115146c02a0eba5150dce69a14a41bb1fc811503ce8f2045404f00a80de0738755011c4ba6f284ad00ec02a6b9811a0a28296606402b4978a0e03c88fa00a900e00e804601393424ce907e4539335013c04e011803a03c81ba02c921e0e2975e47441bb01380f223e81baa0e802a403803a3048ba27648a9e313910a43d9106651a9aaa5d837241f931e80192e50dcd30680192d106ecdee03c404f00e8ab203c8a8e06e91d5011c51a46c802a03c88f2894a5460458046183860a472404703c8aca0118a4500ec02a00e8c364d380f223ca54614696b604591b2182804500ec02a40393a200e91de4d38caa3218e5e03c88f223e83724e18eda46c861a453936e2409fc9011c02a4038caa3218e5e8008e26470403b494a79e0dc402b0378caa32180f200a8ca20138cb223d804600e9d9a9c68f42374a88a9e587b515dc576937489f1ff89b23b043734ec837248e480320088a222ba06d200df9e2279f7d1edc0de120802a321a2ba4df45777c6a4226c2452b14a857315c8115146c0f22b28df676441ef22a99a5050c576146811720081ee12081160e294322008482045838a07b81429098872504886a48a94151cfc71a19287c69898b4e88644838df814307b8802311814212083860e0811650c8ba21cf9416a0186461ed94121c882aa6e7a50254147b707b880212083820e181161cf941620f831e1fb8ed21eda5c22799432050925a801833e44d827e952a52e507a3d91cfc1ee20084820e094320e1811648aa89a5044483200952a120950a1cf922a543473f54a84825428e821c8880207b93baa7d8ac22b18ab6245448320081ee4ee838aa26811507bc14207b8c320a68c228e188f2120a9b29709ae64328ace2b5813e1cf4ad72008c12050927a59992711cfcc2223c829a61e873ea854acf07b829a1209ae64328bb230ca9ae30888f28e1814247b987aa85813e1cfd2a258d8b861ffa5dd120c1ee20081160e1873e47c41ef2b381ee045811e30e831e98c880230489e612083862e481425468fa609f829695f8ad635482a65474fa7200838630484820478bbe2e481420bc9ba60d082ba2f78fa6313910a43d92993e9c8022a999ce5474c3b20081ee045838630489e62b3848205087fa5438ec6a15a9f9120cbbe0ac8fce8e784828eb8fa6a1a827e1c5927a1a992712b3c9e620081ee045838631181422b3928a545928e4a08fce8f781ba4a796b92b3c142279880241f81ee04583863048ace30d8c3a438831e90199fa09f936a95f951e354910609a50e330d8802045838605087fa543984e3d190e24674c3b0c48fce1fea5492b3c802311814254692823f381ba4a796bd07be89a27988022e48c120509522a2e8c3a599927a49f81ee5af907e5ae8acea3aa8e65b04acf050910a43d946507bc9e6a2e81422008c125488c3a59982aa2e48b0607b8a9e2b38ae631396c25ae91028de8e825b341ef279a8ba0508802304952230e966607b8d5245b946798996cd07bcc3627988022e481ee5b34c3b2c188023048c3a050969e3d1a6c23b1830a463919e43990d6275a36a28194665a955238df9522a2e950d548e37e542880248a9529)) (q (ReplayFast.packedGroup 6 0x45456b15a81151fec5061fe44db1368115139c4e6045485321488e532cd9a67c34caf7018f0a6fa49ef27b80511cfcb9a1cf41531f981512e0cb662e08b7e9744ab32ac9d19147c51e2b248cb1e888c932ad9a68494373957837100ac02a4a942c300a82c1328c02a44341cb00a81c90c5c02a0c54c8f00aa45d316c02a99f4bc700a9bfd0c8c02a0c8425300a82511e9c02a1e94b3b00a9bb1102c02a1024a8f00aaa45290c02a9c249fb00a92fd274c02a5ce492b00a9601242c02a59448e700a8df9237c02a39048d300aa7b5097c02a09748c700aa63d213c02a213484b00aa13d20fc02a24a483700aa3dd20ac02a91047f300aa3c91eac02a1ea47af00aa8691d0c02a902464f00a864d1b5c02a1b5471f00aa4b51a1c02aa85466300aa641196c02a19645cf00a8d91148c02aa0c42a300a82a10b3c02a0b3432f00a832d13dc02a27444f300a9511120c02a45d446f00a95e111ac02a66043b300aa3750afc02a8b442a700aa1fd09dc02a32d405300a8051073c2be8f88522638404f0cfa92a5b9403b013874a00e404f013813f009802a04f8661013c03a1d081ce013a8ba8df827653e961259ea5fe58a42778dfa8ba00e80260738e661d0924601380de12082761f981c63d0a0021c580de120a1322308b3a13fa65e7d3a05e1d785162d5960509dcbc609d8f2e07142771739c7d073c02a2ec80de120802646592a6a14a6d298e8fea1eb937d00ec03a11b827500ec02a00e80f658c802e09d80260a5829a0a2871e01380de120973209384f203180464e7937e073846900ec02a09d80260a2871e037848266087f200ea26227e814a934a3124df8dd28d28c8219c82a500ec2761fc95d60a6871e01380de00e83b22a3a4ae11ac0de0ec84823d0993639981c60629db900ec02a09d80266608296037848200e84f693481464df846a29044f709d829a0a2871e03784824e7937e13d8c7e327867239b850900ec02a09d802666083360a5828a1c780de52f803a8c481560a68e66037848214286869ad47f300a8276009829a198d5d6073427700a833e7e080268f282ee03da4560379ae69f8871e399a6a21fca25a09d8c5a44680de12086629ad4277037803ea2b868609d47f30378042120471f1fb833e1fb846fa6e88d223980de1c7a8e286aa7e214a87f2934446b31ea89a00a96a20a2811a0378046934981a9794467119882a11a846e676482b8e89d7d1fcc14620d404f013874210b80de9f8884a238a9b239984821fc8e2615bc56e9ad47f3013874210b80de9f8884a8ce94d2a6c8e66120825a45e80410f5d5c60e49885062c756a56404f10b80de0f5804ea6ea269013c3d6062804e037848220f88de1a2a7ed062c42e037a7e206243d71fb804f009842e037804e1fc88c223383d613fc02a594942231e8c7e37c968213f802e10943d70f5804e1fc802600a80de120937e23388c25948ce601043d701387f223080de90988ce10b8482365a26a242a69a0f583d28a9a312890801a31ea362109a7aa15f908a8bd47f310b80de1fc890a0dc47f303784821fc88de21488291fcc0de120854e0378e261fc96eea2b482b20aa8ee966482b037854e120418b239871e234404f231842e6a6802601382ee09382960a294bd013c02a10b80de231882a323818a9f88026120810a9dba3ca324a236013866a1424c8f00a842e009a77e9e2801a00b80325cc48c700a80de10ba7e20db88c62ef9fb22ec80261208c8e4df8cd60738dd1323c42e9f8836e2ef9fb22ec8e6687184fe051824e322c2e29a848c7037842e9f8836e009848257588c63228af238896364df8e668718509322c02a7ec80de120825a09881a2042973213f8b160ab937e3359c69231c0de10ba7e20099fb213d88c63358d6a88da85201348c7037937e120471f23180de120a59a1538d8e38996ee20d43331c787365e541434ada9be868826e3ff814200a80260ad80523278c9232083323278c823228dd10ccc02a30d8331322c4e615a414300a80263ff92b6a6f826e0ad805205084e61538115321c42e5c44c3b399a2a92d3dd4a7e2867e7d94aeb63b98c219f98e92b5c1fe6f34acf6a48acb6ce867e6c649e76af9c2e42f867e1a089e52b1e3066974ab37ba867e7b44a8f046940e38884bd279dc2a1449a4923ec52e6c148f782e9cce1a0a04d23ccb764cf47bf734868281446bb69c9f5e14d9b151a1c0de896a2de198c0de15b848109dc0de896a1c6120827609b86628f08e6e9ad45eb399a6a115bc56e14d85527fc456f6e3853a6c1450b7759d2275c9b390eccbd2913a8e10a9e4a26af404b685a349010da0296a9d4500dc56e045402714280264d4850a00986ba00da39e3a8922a4b140371ae8f2e142802648386ba03592f9009c6ba23e82a61f0802600d80421cc827e02c829a48985ea2b2404309f87c20eb83b20a6804a1ef8041012cec646490ce23c92e1010c8f6702931900dc0361ae838648f40370eb83b21ef802609f82a6) (ReplayFast.packedGroup 6 0x37c81b62398d822a78daa3eb81165268aaa60ea2729ff9591045c0de2a78ac22a98c0e524a1f692f817627580de89c93ca00987c206e94723b1a41a4638fa2936a9c62c1945a2928a4204541bf0378a0e06d8d6a60b948e5cf8ab6609a2720e0958506dca0e03781be26281b635a982d06dc1be2628a9e283804606d8d6a56d498b2a799022a780de06f898a01181b628395a62a8a8da2f0498b2a78a0e037898aa368855262c1be37c8a9e15880de3608fae283984a26283925644faf0098f2a38e871e3b2aa2d06fcfae2ae8aa62a78a0e03781bea3695d621541bf06d8046096826206f811e5674faf2a781b635a8fae575825a56681be2ab95ad3ebcd6a037804649c98313bcc3b29a24e8728394fe0119645362c2624fa4bc328395be01198392c5ca0e56d804660b49f728393de011949922de816292958e0e0984121fc78246f481788d8429204c71a1cc9561011c386011480b47291811ddc0262c58bea2fc815611a8fb6279a6a24de803501de34627d933d011c0b222d8a0e01d97c2204830a20280261f082ba2f086866218046205887e3998ec63628776283976a1d495d67ee9f8661a86de78185b27fe8f0a37b8d4e620908661d4d8b283802601d97c20ae8bc21a1988621f8c1a2048ec639980462c188b60c2880a1d48c421f09056413904a43a906a46388be3bc8f2a3539b06284987521fc8121d4887e1fe48170118bc228380765f0881220280260ae8686399886e7ee4047283802601d97c20ae8bc21a1988620487c222e88165da80463b18f4646790d6575986a8fe935609f9876477a405205ca0e00982ba1a19886184967e9f78816a6d4047283861e59f87460114bc3283835686e48b722d8a0e1cb967e01d97c20ae8812009837e53686869f7a9b662188172e3827e0b1c7c20b1481328383863629a6a0e18812362831e06e8bc228387c202c967e0ee8c6a21784063ca8e765da86462059dc699186a139de0063a591367c44d8b20481ba2f082ba1d18c6a8018e96382a68636287324e24d8b2f0881221f8a0e8f48356503a1b12f0c076283838602c97c1204c3862044a470a69c99204ca0e27f47733cc97c1147c3d656c40770e18a0e14781ba27f80763ca851e1c688121ac835621f8a0e1f0864a0c280b23b1903a22e877239d90563eba9c605da1b206e818e3b2866a291824e0b79f511afe4ca06340771c68812362830a192851e1f08ec640e98721dc8e864149056412902a40f8fae46386bea7180aa16591521a88bc201d8432333a2ed362ca0e14781ba27fc0b2603451f0e1887e1fe831e02c871a20486b20d58a0e86ca6d23998d8a5da89fe1828c3697e917e1de877e1d3927e7ba851e75e4d8b0c780269b48e66a098866823a07e0a282960b7942d27fc0b2283987636d887e0d5a1b21fe831e9b48e66621911a1c688121f0976a182a8363caa5fa1df928a62081926f3a7aa27f8d8a0cea08e42e8f164c98dd64284d8b6398c0127fc7fa0c7a6d23998bde2fa814a27f8d8a23e528b0098dee2b7a93a4c38b7e823a32606ca56949fd17a390a946496527b00985628cd88d149ccf2e035526ba518a551dbc9da28a8daa1db51370ae8fee1c4874644d525f8519a4207e9af90dec37a8c543030c09161496d80229548fb8bd88fa7fc41ab2bc81aa09652573388e31491cd3609d41ab49181aa22685bd06ad24606a80224958af23738a4d495ccee0f68d6906ad24606781aa2bc83a6014809616f92533908a4d491d2462bc925238c84a646052534918af23ac83c64948e3e9f49181494c3a6067882a3c2a1ad491cd6a2bc9adaa46523f3c98e0a2424d073308976341a27548eccc225f8455141cf2a94e8f590fec02620d404704696a20fe80450dcc5060dc5233141938d13fc50613f42c3141a2d9013c506013418b1418189012c50601240471418045045c2c2045522714199e5487db5a0454eb31418eb1481e6ae04551ff84b8115416d05a04551f79758115353cd4e04551f370f8115037c0de04551ef6c381151d5c5061d551df652811544dc50644d51d71419a3527ec9fa04551d31419999473c50689051cb61b8115470c5066f2501f141901d458c50645851bf141a1c546dc50688b51b31419ac946ac5066a35197141a8ad234c8d2045517b141939d45dc5068a945bf16f8115456c50698e4a6b1418a6944ec506495511b14192690dec5060de51179518115443e64e04550e314191cd249c92604550cb141a589424d09204550bfa048115422c506a4a500f141a8ed3e9e8420454edb141a4b93a8c5069e04e6f7298115397c5069bb4e43141a69937ec5069634df7141a42d374c50644e4a5b1418a59373c5068994dcb4458115370c5068984d97141a249159c56604543c70f18115364c5068ae45631588115157c55e045455b1568115138c4e204544eb13a8115137c4de04543d314183d10f6c5060f64d83370811535acdce0454cb71418dd115ec57a04543cb0f28115239cdca))) (q (q (ReplayFast.packedGroup 6 0xe59fcd132c79e0678d6a15889a27d69afe7ad867e7fa9f7a8959fc63348a1a13285662ad49a31e7819e35a85662689e126aa867e7a19e2a8959e660728ab70b79121268c79e06788e635a856210c904e08d81ca2ad858218d900a40092968a889a1072c23628681ca0e5504f10c819e35a85626b585826e1a2566d9a57a3ee88ca6e08e0a418479f15890561e79afe6dc9aaa389904e418d0526e25057004856228380de3888e0638790564189de279e908679f50633878e06388819e35a8d8215880de10c8b3685fa17a7cca256232a14a3eea579415ca0e77e9eb27f6a23e7f8479f15890567f49dfe7ad8e0e04d9fe616c8d0e35e90621e750871638f59415c5624159e767798e0e3899e827a2858e414505715884324139052415a16e7cf8e0e04d822e9bda189415ce263829f2a9c5a165414c01228380de3d6504f160859a7ca8e0e7cd503f25d8cc25c94fb757f96452d2c226057483b2d2821220e8f9708782066474213084925d2d2d4c616bda4209085ad2cecb4a4ed419f0678e66239a4ca3d380de06e8d6a00480268f08316a68947e6598e0a80743273818e1e2ce419f06e802603785668aa88d22398d820ec89d29a887163bc8d6a004a5323c9a3723c588463ca8e1e091819e23186de34d8b66257895689f83261d18f5f2838f960118f5e53f86125504f9728387c29fd963e2158ec656c98125fd98313d7c0463d594f6184953d3d5caba2a9959d0c9c0de07589f5067c5663bc80de00988e636083b294ca37221182462748f168aa88d29a88d6a1588a0e8eda55a0c4874e0d082b20678bdea08a6ea0c9926293981d70758aba2a994a5231c87a3b08875067ce2642f825a06788c53bcdd4671c868e7d8487721d9cad39be7468674c531b49bb510ee19a7d39b967a6843a68c4b4b01193f5268e8929bf48d712c836e2af48836c98ae91e1c29611a91a621245ff3918f4d004cd6a004442719fa0a5072e5a2001414b720a9ce17e41171e1a5c5004cdf200481ca15881161b486ce17d4117072814a3948e4e3958012045857e1588566037874e10b8f168dc8e1e3d58fa1100cc526de414b00481ca239856200980de2348de28fc927a100874d004c1ca239a2de072811615984263898e0a17e826e0048672868877a49e401300485621098e0a159811638985fa07281ba05245fb76b9cc21a6a0a1052e77a009826e02080523958b128ca933e05285fe1bb85f9004c1ca1918d82045856603788823888e1e00488d67f7a17e2cd84721179d69235c8e68b748830728646045856612f842638980123828e263ca81ca2398d8254c8116158856600980de3bc8fa28b79fde1178abe13ea47a21b8e5649e44fb30c86668ca80222d2442707288e636084130098df20ec8ef2a5e84fa3c541cb07284123898e0e2398d8200983b2109477700983b2a88442794c8f15072c4123898e2238388e63609532158856600980de10981ca10284b5072c0de159856254c8d8223984120728e26a5e874d072c4263898e220098a0e1dd829a0a2829659a82fea17a7e62c0890a072a87d1ddc0262838afa093a9960688469109ce263888e0e9de88820b784262be8ade09282d217f85fa1dd82e28d1a615109c2de3898e22283a75a0a682d20b889a239992ca2baaa5a2d8836e7198425220c2de00984b2102c3b21028f15104c41204585623ed903e3d788d641388823e58fba3f18e0a8a8a28639b9c5aa439cbd413df561a39c6d3e5cf5e045903e235806e1048fb615888823f1a28639b9cc672e88ba08b846297a4e6f1a39ec604d8f95220c7c2486888239b4f5f159811640f84123ed857e1589a867439d3671081364139db222e8f9608b8f5d413ce0a3e8503f104903b0a68e653edd20a3878e06239aa212f0c22e9c04b373878e060098b3a283aa5929ccfaea4d44131598116360857e15880260378df28aa88d22cd8bc23e88f5610b8a72104874d3e8da867439d367699daa04d99793d5db7a7f78c5308b86364029296486a1692f0ddd62ac9dae2b28bc204d806e08b8f5618d4bc311684628274b3737c80262838e1e2ce8d2285fa97a1d39706a964abf3a18abe01196429b0961d2afd4fa9b094e92addf1e2cd9f391c4ce961c44877765868e809484776ba03a1a39cc106dd6625959676423966d060d906300411703781820458d6a54c8b15045c182045804606d838a54c8d6a4f441d735a81bf52d8aae528418337c8a9e009818206fa1f692f81d62f78bfa076e56a0d041bf06f8aa62b0811601181b654c93d506fc1be2398d8228381b604581ba03789f637c80260ec88765368f269d08eca49e946906fc0de2a78df228381822aa811601181ba06fa4be89c8bf655e95cea5f919255741bf54c8bc1060c11601181b62a78a0e06f81822af8aaa5698846616418306d811628381be03789f652b8aa20c4818253241bf0118ac22a98aba52993ce0769281045c1b628380de06f8116262cc522b0994d045c1be0378a0e) (ReplayFast.packedGroup 6 0x1848616312949a5f5826278382d2090979110eca0e3d6441b3878e062cd9a967479d4a2f09dcd105c182388809a15984163349d35105c42e0608e1e381819e0268d6a360856215980de10684166a5441b3878e063888d1d105dd1e773997208b813663499763fd9da28a1807205741831598182105836d060c09a06085666a29d3a08b9cee1589d1216090529c09dbe3829db5105c5662ad819d0bfc3b2a4e41cb75f9cf66a59d1e7529dce08b84429c0418306086b234e809a06788e6360801215885660098a0e03782fe0b582de1d19122a9684163898e0a1b983b21c4a55a40e8efe072a2aa0cd833a0a282962a58a7e34d88d1105dcf66a59d1e7528d0a160822e8ba83ed0bfc1820ae824306780261c29a3a3a388d1060c19e40e8181075dd0275f9d2669d8e0a04d997a75d418328380de159819e34e841e03484b2a96809a2398d820099dd64b28e263829dae0eca2aa2348d36259895e2558b660bf8a0e0378d6a58faa5a020812a0118d6a239a1d6004802603781ba99b84f22048f5d034c4ca1d3409b15980de0268d3a12f8a7203484b61d38fae0098b32159809a34e8a7203484b628380de44884bea96819e0b9801210e88ca3ed8fae3a68182257a39e072cb3a07a8a75060cd363828e0e37a9b9685f89ce08b81d5034c4be06780120b582e606080d2106a73a10886ea1b78d326bca969034c18212f819e0b982d63eb802603481ca1ba84166bc8e5a23441cb037874d060cfae00981821038b31060c4be06782d61d1801210a8d2e0b98d326bc8d2a10b8a7210e8fae0268d3a35a802628380de06e83360ce829a0a28296a1789ca2d38e2699ca652525887a2fa8c5a06081ca2608b8609089912e1c1d652b41cb622989607298912d3c2d60b99af23c54a7312f82de06748cb3eb809a33185621249ebe6c19ffa781843e2328fba9bf443b12f819e10e86e7158856629c443b124843a12f809a34e819e15980de38e8ade2be8bee10b874e0b782e673944933eb88e600989d110ec09a331843a35a88e606786e62bea1d61248fc68a18fae07d85627af9b0604d806e05746e70268d3a2d38e3910ec09a11884be3eb8d3a06788e6360856215980260378b4e2e182623838ade2be843a1b984f210246e7283aa5a1d399120b986e510eca0e10e84b6a964b872e18b4e0268fae34e88e6009824a2748e392e1c19e30a84bd2d3c566067856242f82de12f4a730b790bd12fcfae0268cc615885667758aca2ac846201ba6fe04d8fc68a1a2f206785660268d3a29c84be12c8fae0b482e21598aea0098ca62cce2aa2344a7315980120268fae7758aca1588ab204d8cc6118a6fe3eea2a26348fca43c8d6a0098a0e037aa5a3ed92ca3898e0a8aa88d23408d4a85d82362ae93f901dc4be04980751e7ce662cba2364de879e10a82d63db407700980baa7780760a848173898e0a79e9aae0729e69194de2677c9e220729a9d132c2de12d4397331912a44b87a23ef83969bfa19e1249aa66b38002342a981124c3969bf9af5107cab60db409b067801215980de132809a107842e124937a19488167a899d211699b1205e2369d546532378651124c81610b990a7fa86c211786520b89a21107c4ca02680121588a0e037841e2059f3a7fa9b8682b8a7285a8e0e389a186863a70216382269b584926884a73132809a1079b867fa85627ce88e600982369c089d2861481719fa045107c4ca026819e35a8562895841e268867e6c4a02e7d69eca20581360e58e0e3ee94de81049a37dea08a6cb9ee20e581360728fba827a2a238398d282a481780d9b1280b81ca7d640cf00980ce02e84be2378ca67218e46234441f4de84ca026819e009841e20580d2033840e2348e462e288df2cb8e65205c012132937a2058b6a2e186ea994481713288e600488161e7c0261b7a4ca48f464f8e78815107d37a00480de193841e88d8421193cb6a194441f2398e6202e80c635aa2560048c92392841e1b7a37235a801215882561939bba29d8d89193c9c67f49afe7f192f666c409b2398d82004856600980de3818e1e34888d2026864e2cd8b4e80084962dea9364828e66a448421193cd22009864d026c02634888d23878e062398d82004809a193c42e10788de8aa8e4a3c5409b0098d222348b12387819e360801215980de2cd809a4b28496109c2e6194409b0378d822cd8d223878e220678d6a004802689584261258e66a4da7561088b32026a3f600b864d109d04e109a03d132c19e360856215980de1e784ca3818e1e2688b363eb8a71413d04e19f9b1e072a031413e09a0729b3d3ebce660a6819d29cd2ca0b78439268c9a23878e062a7819e3608566037842e10c845a29c9e363479e9929cc42e29c99720b79e3929cca9e29c49a32688cd310b8e1e3818a9e0678d8215980de3349dd68008d1f3eba95a1d38bee34782e69ef4cd310b8a9e29c8b4e0b79971268ce1e381819e35a8d8215880de2cd9ec27829ffe80088ca8958fba)) (q (ReplayFast.packedGroup 6 0x9a94890e8cd9a38b420f6519a0d028c58a2db820e028a5ae3fd439f3328a229e642c30b080de0e787ee40383a223088ce0eb80dea5e874a13f43a30b0839e1fb80de92b900d0e7c0de0e782c23639ac632d439f0b08d8e23480dd0b0c2c203784be193439b0e6839e0e89dd9193c33e0b0c0de1fb82c21938cee2f4836a3908d92008874a19c8a4f7178ac628b85127d886827e14a2f28b9b39193c0de193804128bda5e1a09b19152ca2e759854a14f9d2528bdaea6c8853269d49f37e5854a74d49eb4ad826ea6f49cb9699b95268d9a684c49937be926e7e549672608455257d41a550818656f495758c846903ac97e4aa806603a4817438881649a45c730d85c50f6ccee02383d9246e7f26e548d736388d333b8cb5232cad66c148175bf91d11e9c10e72a9b091e7d08a0cf479b38884f91ddcdfe38b473705191d11c4dc96440470b27c8b0a2eba8a25fc8e8e1e9871e3b946ff2178e751bae9da15a403b00ea08d1b9c06648e46d72a8a15d012c04a00446a748c8559194d37e00d464f456801115ae59a15a45ff1b6a561042c10a03d85c70a983490c8c7ae13c989a0aca1ae32386ce0cf877a0c845b3009918516bc5162f5457b112a961159ce8a1e64563179a3a9153c45ea6445431c686a507ed0d224690d242a90c642c89023058a2e07e9c9d13ec54e15e419355194ce4f8819251444cb1f19485040c10291d805112fc52a422a599124c5be8ab8925116cd6a2934443373925110ec43a6c182466de443b08c822e7f7442727a9aea6f082067dd441b02d85190efe1f64fc8a950b2c3c615e421308483be3e582ca64e421308485ad105d196157440f6dd85426be440b364a91a49544030298f8e35f439771886827b5436ba518c2239942d76c7868269842cb85185c508dc49e47341cb07285de17586fd072e84aa19933d06dce5e096419f28782360018f923e6913231c94b901dc7162b3909e0678076806867e7d8822e333845a01b88ae195419f19f87167d885362b2414b80a9cb21a0a081004c01201d88e6360802606e814aa49a32a395890a382a969052c0262428e0a0eca8f9033c2ca69e401301d80de05286ce1d3807605286ce1598d6a1de8de239380de00988e636083b2395a3720048182033856210b84b60678e0a049811a06d81ca0b582f77fe9ebe16c9e050b5ca0e59382d607592610b5c2326c141cb159856203380760528de239380262398d820ec8e568dc842e0678e0a06d8246159856203380de01d877a00481820528de239386ce35a84faa8480262398d820ec8e568dc8022589842e0678e0a12d811a06d8126283926207281d659341cb382824207282d5090ddea1669f49075d43a4649435072c58e160881506dcfa27f7840285d858e7cb419f00480761de80262398d820ec814a3788e568dc80de1b3887a69e8116324aa121b5836a503aa01052c01201d877a06080ce15984b205241831bba5b9052c07699880262398d820ec877a6c980de0338d6a004856628381820db814aa96a972800826e0ce83368caa1e28e6a372888a17e2a082460968b39060c6ee6ed414b0608efe3828f2a03780761de87fe1918d6a28387c2052819e587964a58e964659081b61c88c0e9b0a88209f960aa548ac2956830a629419f1cc871a067a48658641b7587932e590419f0118732540414b35a88e606080761de80de004947e06d8e263ca80ce1588566075814a235819e3a141b79619a065c8a201067cd6a26886520e596922ae897657e9f721609edd052ca0e15985623ca80ce07580761de80de004947e0608efe3828e2635aa4860c492829bc814a05d83420bd82eea088bde2d980da9168a8a268865206d83965a48aae2ae965d060c076998a851033ce1e38180762398d8200983b20bf8f16026cbe2395a23101dc8e6360802606083b201d8e063878d220af8f1501dc5660048182090819e2398492026937a033a2363d38e6693284228078b2e01d409b1598562026824207284920098ab28aa840a34088d1075c1d675b440b772858e35e8dda455a2c263481366a442d71639dc9090c2420728182026819e15885660098b1257a82de62398a2234822634a8d2262f989e9c04243060819e00982d623985fe060819e004879d072c40a1598d6a067809a69b81ca7528e2674d8e1e74e8e0a750824262d818200982d78aa88d20b582e6329440b1598d6a067809a69b81ca7528e2674d8e1e74e8e0a750824206088e600485fe1e742437499dd68959d3201c8a1a341873635041cb026856669b856273e81360678d6a0728e063839d3a74d8242775a25674c8cc225d8a1a2414243072818206788e6360801200983b21e789d1072cf2a0268566060819e2398d82004802603781ca09083b23c5840a0af840e1939d45090d8b610941cb1599dd63ca88e63608775060c09a360856215980de0608e2210684165c18cd203780120608e061598562026819e3878d821068416072843a388970606e8a0e) (ReplayFast.packedGroup 6 0x72871606e8f2a1f08d3a52094da3b18b2aa148a490e7d4723af949d09ac04628387c286c8ebe4f141cb01e81d606f80223ca802634e81ca8aa8e2a384826a0e7853a09d8d023488d5a7059dd62b39e360a5822e00481ba193858e82e8d72830464f0cea1d624e85fb325a551163c58e82d84ae824458f1668dda45590ee4a49002001863637a970514ec1d609a8e1201e80120088d6e3b39fb20c1842e123a7d215685f2a06a1d614e9a9e6489b369e39ac114ec53a12b9f7e82d8bc27b9453b7dc9ede2f0a09112bccca288840b36ea28a001439f008a2aa072807a009840a0e78275102c022075a6a228b855a7178ca600488f63848d2235683de22680568258a220f388a6426439f07580229a8855a38480122d7872e600426b008a2aa0758012009896e1c78d663b3839e9a888f6156889a09a439f075802270583070048aea00d8da24cf426b7178a2e0e7a095072c02206f81ca9f482ee00881be072a7d202383de1238a36082823f38a8439082d46e2b541cb283a6a27758ace08b88ae2b1407b01e8ce20758012009828a0728e2a098825a2f5846d072ccdaa14807a0088ce208f9dd62b3822e2928aea075801200d8cde32e81ba06f8f2a38a8e121168d62072833275ea0ba830a0a201b8209072c28a0a5827e0098a0e92381ca86caa0e0c18a96077826908fc07a0cd827e33681be3ca8a0e34e871638a8d621d3a39aa14a89610e8a4a27d8d0686c407b3378cda3388c7e075801206e81be008a6a238a8e123578d621d3803608fa9ea096807908fe53291e407b01e801200d88463bc81ba140a9ea1a7928220e8d362ce845e35e41d700881d6323836a4708a2e329854638788f5075ce1e06f865215b8cda512a4ca3998fea48287fa30ca82645841bf00880de23387ee38781be194850a14e8dc2336944a932933d06fce1e23380de008836a4708d1d008cf42008409b30d9259008c09a06f87821de8e2a3848e1e930a69e008840a19441bf1fe8099045e2f623e8c2a8b1409b0268e2a8b98439026c09a06e8e121bc8e2a004811606f924a09682627eca4a69f4866aa49803694ca47aa7a41bf045809a06e8e121bc9b2606f81d639489a692941d76c9866a19c8e9626993f106fe1fa0bba4a6a49411738a940e009852238481ba12581be0c4a486724866a0458c9ea7a41bf2838e1206e80261488d2a1258182359809a8b9a85238a8f2a21e89f6075823e1a98da6a1285fa60a93162a4858e06f41d738481ba009852234a8496060809a004811607586a612b449754ca97e2b580464f1864e4f0423f8b9a8522928012191928227d849609f823e0ed8651125c09a004849600d458f0778989125e7d20bb411738481ba009852234a81828b9a8522928d6602680121918f2a34e811627d81d612b83b625c823f1f086aa94fa57d075e7d22f5962d045cd2a060a85229287fe921a32a1998ad687b802251ba60282581d69fe409b8b9a8522838e1238a81ba3ca802634e8716026874e045866a1998d6612a84961488c9e0088c5e34a845a1ff8d327249532098a9ea08f8aca29281d652c94c241f94d9075c7c2075a82e090c24216385827a54d33a148dfe08fcd327f7823e66d4dff09889f62b58a4a01193ce4f4a8824f8409b38481ba1b3809a34a4deb4b58a1a7eb4da76c9826e0cd833a8788c02a5fa8491bcc27269e86f2878a969362c2a60d04d7b6a49dca7709d9e3328209350c5fe5b843032dd830134dd9526704d33091823a6864d2f88980351bcc6f269e4d2b3c9a96a5a640e301680e12d2c05a2d24d1f23d8a2e1518ca73299f85312c36a31288f914ec53a70b4d073aa911295b4cd384e8cd2151836a8654cd30da9b95331cf32967498f5619582563907e56446bb009877e91f890a2da88d2399453b14e9c462639a721518682693453b14d853a6cc867e1ae4ca771c86827d84c4b0da8c2a8b18c49323c4a245d4c4b0daa2f530ac5127d04bf72b5a39e4f24bd70518651113c44e3c5430786ca3da0c143031df87821e383012e1c7fea5a8ec12d9c23a1b94b4f5f5838255949f327c9af92b5ca0e2b54b379c68e2d2b5d49e526945a4478e8209a8f2e2e8922a3ab947245b831e6518ad606ea8ca901948d2ccc77e2424b2f8d9a56d2b5c26a0cf45c7a6e85c52b2e39e516949e51c922a5264ac7527826b09a829a292426b09fa35e64a919a526a3ea81a92427029472516826a26c948e2a9974e524426b702945a8d7992a466924251c8d5244190da40c8c121f9a4724fda52e5d38269077c1de2a9a84503ad35a68ca16203aa18d2ade40e8af49eb27a97452accbf69ba82bd077c1de533410301481024698bb224e4aa30df838a53f472f2f78da50ccc3321cb87321c696190ccc33259287225824a8355383825e44a7f283a1b129cd73e9ee481f4468f1d1c2c70a5e095962079795234cc82a27470b5e097d91a5c69670d464f46493e10b6c2da29244ff2fc84bf46982a50ebc2ba1c2a1bd09ad492)))) (q (q (q (ReplayFast.packedGroup 6 0x7a8782009838a02f93be399860a6f39fba16d9ebd040cc12011802628387fa29f87320e280be4f1a816577826a9b0919e2a790d68da88fe25d845a4f3aa0e2ef8ee6077403b28380463ca803a040a1b20adc38a4f0922a4f14103011a81e0c781ba01188120408a0e9b4a1b230d88123a0a816904a4a9040cc120118a0e1f0a1b62e88e820e2a60ea83403b011881200887c23ca841206e831e9b484260ee803a04095ba41fa8ca0ad95a900ecc122e88e82931a9f697c916e36d8d5256ca36a702827e00e915ea09959a54f8976203860aa0b43bb39987c20bc917e45e874e6ce9d7a0ee85520718b5653e442739980223ca9562556842655582f245f917a1d386c25394427a20a8ca55482b74678bbe04790d60ad4413011881230487fa00495d61098ba2104955255295de467919a89190f69b888ee2a7940e5394427004804620487c21c2957e7a79a0e463919a412902a1da86a213083b600d44133a0922aa7d956a2a78aae38c8dee55c43af1fe80110bccc369018bfa0c7a4b10ade57e8da827e23fa94d091c02602f423f10c802609180be399823e06e831e101a0068f4974e1bf8e0a1e0a0620a7974207a9bbe6f38516706429f0ad826108fc02609180be10c87c23ca87fa004823e310829e2c18c1a0eb82f2035a7f65758ec698d830a9b0982246390e62ae89d627898310ebcc1a0048a0e1f097d661283923b1a6362e68b16870839f467827e435918a02642f31fe8f2a53b8c1a2c18c4228387c23b1a6360c2a6c2463919e0e090e62a790d68da88fe281845aa83429f283984603588b502fc2ba2c2829a30c8c225768bb21a1a7be0a787460bc80be267423f1fe82ba0098a0e56495965598c122e895de467a2469b88a9e0e7958e2c2a8520a68c323088bb208fa7be88d829e0bc83ae4d9439f5658a0e5648ba230495de467a2469b88a9e4358b1a4cba36a09f88fe116898e5619cea2b08bf5091c43228380223ca839e2c68c1a39984421fe841212584263c28df23b09fba0918ad6035a7f6564922a553444328387c206e8442564959655387223a09c0a2d58f4a09f8daa36d88fe0269585110ced20c781ba3068b0628387c231084424d1984a5e483922e687223a090a60aa8b1696c8b563d2916a45b8c363ea828636c8dae437994660e8946253875a3ba444306e8b921138a7e110983241fa8ca608919e78ca246a3a983d110caf245f844231583321d39331113c0d614e439f283839e0c7844e9b4958e611927214ec3822b5444f9b498410e7ca0e0e797d6564984a97f97910e7cc120e784961138a9e08f853a553978a49c8ac22b5453b283922a9fd8b4e2b544975f695965999795113cc121f08ba23139106442994643da636931976d10cca0e0088f2a909a39e3f38efe3c287fa0d08426104839e610441328384125f5984a5e48f461c0a625109c0129f644139b0968e5f691ae5db439f61197d248a978d0d0c31224593750c5c63a1404307891902d0bdc2263de80ed0adc11a47341971e086a5040d5ca011984501ec1320654077040801200881ba0cd803601d8cda881a4ca113a84a3f0407728380de0bd82b604081ba00480220098ace775822e22ea06a01e807677080c235395d624ca8622889d9d01edd7a0378a0e0bd82b67758ace08ba06a22e801200da0ba01b8cce195842e10c9e36348924e01e8d12337a862288a0950bdc2b6040802240e92c90adc1ba040a9263958c826c9a32a0ce83360088026300827a380a84909ec01200d42735ea9841040c022040a97228380de9a881bea5e8f5a3a581ba00981d63b38522878803200f82729d385021c38f0e090c2420bd41d70378a0e008a97a06e80128888e163778036a7a825a072c43a81a41bf06e8012008866a1998c82327803e104850200d4103336801200881baa5ba4ca399920a30c8f1637c90c200d407b8aaa6a200982be0c18275008c1d601e801206e81be0088e2a575940ea258262096874e7eca5329f4a47aa7a8035008c07a0088026030810209e81ca0ce96a20f785e909ec07a040802603080223998e2a50382620f78c89072c07a0408026075801297282a60d0846a072a7d22f58e2a09641cb8ff8079040c2967e040c330c87f22ec996a5f9407b07281d63998bb20a680c238a8c3201ea4ca00480260408bfa0c596da2cf8741040c1ca0758e66308829a03081be39a8e128078e2a30c920a3fa807a932944a00481ba0088026300827a0ad8d2e00d8502177a47a125842620e8332044810265d42b73088c32009a7d243f80968a78d6698082b627b423f30c85f9030c1be07581ca38a8e6630c81ba17e81ca0758e6606f8bb2308829a39a8e128078e2a01ea4ca00481ba00899760bca1e651f84a212580360308839072c1d606e81be0088f2a1f08d3a072871638aa85208f853a2928c0a0e7826a8e7874e12884aa359858e3aa8d0639c916e09f99462118d3625e924251d458f52194b24cb907e09fa1ee530453b0758a0e) (ReplayFast.packedGroup 6 0x9a8c3638f8cfe1659a82531854e6e8424706f8146a12809a15680de007928206388f223141bfa12809a00480de00799be1408e2e4ea8bee367874e4cf8f1612a96e100fc09a03a855a004801e6c983160918be2094830200f99be38b93aa06f4303007a69e0e8425302680ea6c98a0e03783160918be21568012007807638b99be00f86669a78f1a1bb84b24fb423739980ea026855a0078236094833a0c0a971094c2520c5c14e0c543030078be20c08c9e394850200f83a3a848f190c0c01e19a8de21b68f19094c01e0269912091e84a4108c023b28dc908dc01e026855a399991203a8012037a2824b283360ce904205192820b782467c5a1966e59dd270987462c38abd03ac01ea5e80ea02684e200480de009801e1d3a53a1488df23c58d620ec4197399920aa4d874e30882ba2669ecd03ac09a15680760268012007a539026c252026836a03a80260078a0e08d9932065877e31aa47e87c8a5a3a48e8a3668276336841e03484b2a96425303a87fa026801e1ae4237009801e3398b321e2409b03a809a1fe41971fe80eb03a87ee94182c2009801e371885103ac7ee007819603a88c208d8842178887e1428d1e4708e2d08dcdf64078509065c7ee3998fea0949bed03ac01e23887ee15b874a49d409b009801e283809a156a9460658a0208d91c245e8bd230d8816933857e11a809e03f83fe14180e908dc1961e3a405065c09a15688d608d81960ce809a15691c223587921df801e0c04237026855a23587921df801e32382360ce830391fa53a0c04237026855a08d877e00796e291f409b007840631a83a206e801e93f80990f8cd9a2f143bb009801e28383e10e8c1ba0ee87821df801e283881e93f91d63d680d20e8440700781ba272a0010eec77e009801e1d38d6224243a321d8ef216482690e7cb522b5432306e8c32037801e0a68bb274fa8526d588d21af42f3009801e2cd42c70e885290a7ce5e9cf428733487a50a0c75632d82be3778f1509adcf2714868e785425f01c81361358a226574247007887a3b0a141052c01e052423f3718909083c08643241ff7ac85266be41f330d834a999831a10541970da8196347401f3d0801d06dc1b638c41970658c49077e23a2b6a3c105ed9863d8824d040e8c23b8801a3248421026c7921e090e29a88aea4cf403b2dc8b12491402357c982d007c23e00980223ca801e90982b28e795328cf8efe3c287fa0d0801200e809a040922a2e8a4261ff87c205e972a30495de46791a20e2a24641c8a4a3139dc62a7940e584417b0048179040c1025de838a51588361eb9776a209771040c7323a0a7daa7d409b009809a602838a52188361eb87f5026cc12004a4261ff809a04097be05ee7da9b04103596820e41a409b38c8a9e4a08176009a6c25d9861a292832209788361eb8b8e61f9082619a6e2276871100ee4261ff8026283803a026861a040980e62194da3d188361eb919e61d883261a41034a0817604097ba5df946a306825e20d87ae57797b65eb863e5e941031cca7423a0832220d87ae2e38eae45b8d524648d15026ca0e5da9736464972d00eca0e00e97c2603988659695ee9b2403b28387c21cc88be419906a41b903665190f690e803a5eea6ca5df403b2838e82989a1ce601401f283823e01180223ca801e573873200e89f604087fa189817a55781de2039542a098b6a3a2809a09f829a96c95c5026ca0e01195ce3a087321f0a89e5718b563d28daa36d88fe0268b15077c7320118a0e1f0a21aa0d8b9a2e98db657195a61b28b1505ec7fa0c789f628384065d386fe07a895e1e0865e6f49bcd040ca0e01195ce00481ba55e9192557810209195c62e68c1a9b2839e0b1410328380465739192557802656d810202f83d5040ca0e01195ce1cc95b6a6a919a43d8eaa46790d646390b23078ec648d922e1f08b062e682c63618b1e8e082820a18b5a39f8e7a23f8cc25698bbe3b995be30f8eb62aa89da0c3817a07f8a663d98d7228c403b2838046573873200987c23ca803a06e95d655e95a63b191922e9955e02f95c60b18b2a09f8d3e0bca9b6509403b283804657387323ca87fa040803a801410328387fa0c7a6d257195ce1f0955e0ee8b5636d95b500ec7fa0c7a6d23998a0e01195ce1cc8e1a3c08df237b8de6550860a7e198e64f68261007c23e009803a0ae81021a18e6600787fa0c7a3d280186fe0a78e0a1e0a061007c23e00e81020ae80261a180460088f2a00481ba575826a00d81f2487801e0778e66008841285341f338688da096401f575921e9b78932980a45a94c801a007824e91e81f1104c01239981f608f80460088f2a7679fca6da921a11888ae2258fc6825a1368a187463c280062afa6de3d5426b0048e6601180223caa2ae15685be0779fca6daa14e7c8889604d997a84d8f0a85641df304a59296f87322e895de467919a89190f69b88eaa2a7897638c959a37b8f55040c03a01180223ca810206e831e101885e5d386fe)) (q (ReplayFast.packedGroup 6 0x866406f03487fa059801201b803e007810207382d609b827a0b78226028814a1a09ed604d83023e2a2a29c198d27868eee816414b0b7801200f801e7189c8e0c8813a1238d221d7a4ee05240a311c801209b803e00781d61a09c620289b99075c03e0079ed66f580a335d80a2011862d073c06e04081ce33881dd073c012002803e0079f4e68ca0026e5a19604d830211c8f923e28f7e8a892ba9c198d27099e9a3bba199040c012034800a00f801e0409cd66459f4e68c990e8009b96863a1961a081360c0847e8178f8a0738bce8a89e9a709a76a47e85868504103a40803e00782d6075827a11d82de0898102052888e19090064a483020e541030b781d6004826e09e847600f801e0c386827188bce0409b990c3c2de075801209b827a11d803e0079ed62f381026f542df002801e0b79955040c1d609e8476004826e32f8226040427b0079c761a09f6509bc01e1ef410300f801e09b8682718810271d426f00f801e7b59f66040cd76040830d075c01e09b9cc9040c136016815e3e2a2a29da857e3e48f7e004801e2808a2228781d60408e2d075c012002801e0c884ba2268279040c01e04090760f186f61be81d609e80ee25ba43d075dcb6731a43e265928501bc0d2002803e007a0ca6769eee63c98f6053801282f8d766cf813601b9f8a075830204e8f8a3e6a2868a88c72404a7062db98d29da9e3a6f9a0c615f85862ea8eee820842e82c818232fa0161908dba1d88766a6a8c1e284a5b501bc01e004a0be75f8cce46e803e7bb9b3e04d800a67681de0888cda119806d0c8dc767349c560c5cd760c0a2b671e430f409830304d8b490badb0a7fd9fbe04d85aa9da426b02983ea0fd85827fb42470c88a021ac8246001414f1fe80d306e81660348bd205340d303481ba00f801e718a17271d40d309a8e6603442df002801e6768682671427b007a09a1a0a03109bc01e82c8682812426b30c827e82140d300f801e7d380d206e4247a6683f504ec136016995a13540a304e80a1075db3e67682267e2416f002803e00799a214b9a29036d6fa41da469002c0da002803e00798aa62b9ae26cf816e021a7d26c282526e284760049b920739ab6122a8c224681c5073ccbe35d84761608d0a0ce85ae9da84ce277830e307a73105bc00a036801e6cf803e6a5869a19f9b966989b1e09ba1ea99881ce06e40db00282de00780da6e5416700f801e6468279036c02639982ea2c2a89e30c996a8f08e4612f40af02d952d00dc03e00d400b002803e09e800a00f801e646400b021800aa308252004801e865800a021a8c2007a00202b8086094800a3f68cba08b80da288801e002889a021a8c285840db35d840902bc086002a8c200f801e7d3400b0218252004a7d2036803e007842e127848a075816e7cf98d66369f467b09dee32f8d0a08b88ae190900a401913244992923518d4a1c88ea63a7a432000800a02b894a05990de2878a22973416f12781d6122842e0218252004a7d2007816e7fb9e0a7fd8d0a35d824632f826a36e913e451914a1e891328a18d461c8a432000a26d094e91a053416f0948582144801204d849e075842e9f4801e2838302860a4623429c1e0ce84d26348c66864816e28083164bb824a29e8b0225b8d4a44a90f21e890160cd433b3fca2a244990020cdc3ee1c6863105bcd0a05b8632218900a1c891320d3416f1cc871a05b834d0c5c0129f4801e280a6fa38f43030948582144849e075848a10ba7d200782469c18ff23fea2a24498c7240086321c683ee318826a8024253144801212781d6122842e9f4801e7a29e9232f8d76091826a36e8c72405825109acd7614b8a02287a2b29be896e85b9e7e15e9fe1094c22e22b8641091e7d214b801e10b848a0919fce8549e7232fa7061608ff28a89132400834e1cc8631091c52e08dcd763328a85075c03e0079f8a7bb8512004803682f80869f4a0b20758fda2268c7a82683ce160857e9d59e39075e0be32f8d7610b848a78e8d0a15e85ae25b8a028aca0cd06fc01200f801e8659f4e6e5a16235d822e12b414f00f801e03accd27fd9c326c240d36e5809b144a00100fc09a06e803d01dc072243a27a057403f03a803e01d81be053a6d101bc06e39b40770268012007855a01d8e2e00f8c3203aa84a15982f20348cf230840d3a14803f03aa84a026855a00480de0078a0e39982363d6803e034a6a22209dd601d83360ce933e38b9042a198f0e379802e3fb842a09140d308d803e02680de39980ea1568012009801e06f802e05181d6094874e148928238b88c68be80d1094c1d603a8a0e02680de08d81be051802e399803e3d6801e3a5825209186de3c887469ce42470919bae16685927088f0e7034253399809a15680de2838ef20b788ca093a069091c5a616785967978f0e7a541d703a8a0e02680de08d81be051803e3d68e66a12801e091836207598e662c859663141d73998026026801e88889d232e814615680124cf8d2e0758ef2) (ReplayFast.packedGroup 6 0x450859a029871a583409b002808f2838f4232a407700287de842406f0029d8200289f214c853e6a1403b2dd803901ad7d64e097c9015c00a1f999a5012c98e0359846612a1b2575982241f813e60c404700299a63b7a1b24d4802a6118f2a1f987d220295d65f6a8620cf982227e827e1b5983d00fc00a13e4037002a9bd007c00a07b4017002a921004c33e002c0160028012a4680860da8e4233b908a00f8026007890a00d87fa1de8a4e2748c8e121a93a2a396dd00dc0160028cee007802624280120da908a00f88c22138d96293400b00d80de007800a01a8e2d002c036011804a015806e0378a0e002831200796963d6a39e06e801600f802602381f68f3826265b9286385a2fa01d89d265f842e02680a27ad9eba6649aba4b09ead028dfca7fc82366c1409b005928602685827a39ab279b9e864b09989026c03e7c89dea6678b667ce4077283800a00d80de011831200796968e7808e65ba2fa01580160988e1632083ca01d8436a96408f283800a00d80de37b8046015806e8e78312007969606e8016009a06a29daa02199a2aa27480760f2833217c406f8f38e65015c03603780460c4801e5a5a39e06e80169f48e3e38b8dee01b805633da4ca0d08e6501bc0ce199a212092aa01015c01600d8046007a7d20098a0e00280de8e780860c4969638b8de61ed8f5a8aa89d201d83ca0cc8055012c036011a39e0c4801e5a581ba0058c36445a1ee0fea32a0128e664a0a2aa01ba7d202ba31a0bc406f283800a00d80de00581ba011a39e87ba32a0128e668aa80760fe82b281aa1fa01ba2ae922407700d80de011a39e005874e12883ca0bc406f00580de009801e59a85f23c583320f289d1012c0460a6a1ed011c0360118c3206e80de009801e0a680be94c9b56063404700d8046283800a03781ba005801e399806e31e83ca33e8ce2a968e3e38b850694e807681aa1d2353a862023804a05ea14e1129e6d012ca0e002a862012a8ce2408f2e608408f19d9ff101dc1f618593e6232406f00d80de399801601ba7d201d8e1601ac06a00580261489c1694c4077037800a2838262072406f002803603783ba3998a0e06e8016009801e38ba53a0bc89d23c3887a1b3818201baa5a5d68fd901bca0e00d801e94e8e2e38f801600f80260f1a52e12e811a03f93e674182a69149a1101ac0169f4801e3c5a22259a84a21d340470028a0e0118cc5015c03e78d9f861609ee9012c00a283827100dc0160da803e045401700d801601287f9005c03e1948016230801e0b0802608f404382b843e78d401700580370048035005c04240e8015010c03e010404b01587ee00f86520128041015c05600f8026007865236f8dc624a8de60bf405700f8b123b587ee0c7865228e8c8200283ba308877a30e401700f8652279a662010400b059800a037836a005800a037803e007809a7d34017005801e6e54017059800a0da80dd002c016007800a40e9b95002c166015806a005827e034800a00f801e1f0806e6689a3205b8136349882e6719a0a49999ba332822e241825e01d87668fe406f088814e01b80160078c9a22681be800406f053842e01b903a005406f00f801e7d3a0020288302832a28622b9012190405701a800a0079a2a0159ff501ac0d20eb4057005803e0078226059808e2f482527d1a19620b8302326a1563e48f8a10b91263dfa2a20159e92123a18225f80ed015c0a61608055005c00a00f801e053801207381d60059a2a7d19ff67a4830216084460298f923e291268a8805731b83f1005c1d6073806e0538166028801200f801e04e889aa308ee201a80563938016089810277b9e7206581365359e89040c14e004816607381d601b813a226806a028a8c20158ee239380160658101005c03e0e6801e7b09c764889fce7829f6604da26e23a80a6099801504ec0a2004803e007842e128813a01a805a0919ec24889e0a077a26d091c03e00782260409dee7a29e7204d94d5040c01200f801e0409f262d99f3d040c05a160810101ac012002803e00799a265599ba6639266160806a73f413b12883c60288cf6002803e007813a668995666e998e6898d76160806a32f9cfe15e8a02a74413b02884a210b803e007805a04e9ec278281368c081df007803e7b080123e48f8a449a2a209a82ea135864a7589f6504ec4a200f801e04e9e8a0c59f3d04ec22610b80a200f801e32f81de77b98ca633813635d830204e8f8a3e6a2868a88c72404a76a36e86427988a122898ec6a6a9d624639e1a1d890e5077c05a0f1800a115896e8ac82465b541d7073814e059801201b800a00f801e64b9ae26e49b0a6ad8d7611181d61289b8a32f8d0a2d9857a16b9a1e6db41d705381660079b0a002992e0739ab601b80a222681966db8b666e241cf01b8166121874e05380a2007a9560d8414b25f9f3d040c1369da9cfe3fd92228a18301028c012002803e0079f4e68c9b96800a19604d83023e2a2a22dba7066349c267a6a986))) (q (q (ReplayFast.packedGroup 6 0x1ec00a18893f650280b24a093b501cc2164fa40670b38705018c00aa16400700281ea0649c05000ca0e0028caa3d0800a000a11e32a80060188f0a836406300288967e740070028caa001800284780623c2a0da90993ca0d69bfa3c2a4263be8ad691ea331017d3ca18293bd001c00a7e7805e00280067e78002847808e757aa3a67b405f0859bf9001c00a6d482328414003002805e0008006841807e00f8dd60188e3238d8ea212399ee3739b529e9822a83c405f002807e7929f9e017806667b907a02880720018002375806201e808f002852901ec14617791b2438886a9b640730029e4a0178006841807e6fe80ce04c9b51019c006000803e3758ea238c405f0029f9e001a9f1000c00a001a1066d4823200280020179e49000c00a6d4807e7e7859a18d900a40191264a4a7260009685017df9e002805e001807e00f8dd6018852a1758066168a0da03b8e31019e7c24fa405f0029b52001a10601f803e37580626fe813229882060359e4a01799ee7e785a6a629f02066405f0e9808612280e5001c00a026800667b9f9e2a7807e00f806208e8a0e669808e01c93f650188960e1a0da4ed928266ba71e2929e4a2e48c0a5a3807a441805e019a2cd01cc00a01f8a9e001809a283808e67b9f9e08e8071023c00a66999ee7e7823a018880252682ee5f9827e292a3da527407300f84a2121a112792859a35f86e61e8a0f2400809633e8d9218d4007002808e002852a002803e01c80ae7928006002810102bc00a00f9b520219f9e01f806263e848a02e8a0a26e8bbe25b89ae844a0f2330a72e43c901662e9bfa14682ae03e400700280726d49f9e0458fd24a480ae6fe820204c800502bc00a01c9b5204587a24009f9e166a06e01f80ae8b2a0d902bc00a7e7806202b41170029f9e1668d0e81b807e01886b69caa0da6fe80af177880208b943d01cc00a848820e00f4007002803e057800601c8a029bea0f101fc00a7e7803e02b99ee045a06e11d807d045c00a00f80ae67b8103479a12102bc00a7e7852a10b803e11c847a111a06e8449e4a3388d224848bb60f4800a836842e2de80ae00f83a637580de04084da138827604586d265f4117807a2a9040c00a3148ab690383762e140af002842e04099ee7e780ae14a410300f800a018842e02180b604a8bbe63e9f9e14a851a0ab80fa792844a01f40fb175a01103bc5d6018892221ca209039c3be4ff40d702a85ca50040cf02a85ca50a40a7002a85501fe7d2844407b11180a61668f51018c07a0358256035807a018807e2ea80ce38c40d700280d683c807a67b81f62bf80fa32aa112386897e3309f9e847847a984a72d035c00a03540cf002852a493825501ec00a01f84fa021a522002806201f80ba13e808601ea8c6108407b00280620ea80e62be80ba13e883e02180ce01ea0f20929bfa2bf8caa3d0852a7e785d2137a0da01488960d682ae9dd84822ec82a24798b45039c00a0398e329f484f9039c00a01880ba01fa73a1768529018c00a018a0f2035c07e22684f901ec00a9be84f9018c00a79280e6002a11201899ee7e7807a6fe824a6d4852a06d903e841407b002844a3308d0a07d80aa1659a7e67c8fde3f88f9e43c8d4a25da1062bf99a66d480d601e40e700284fa0029e4a018a7d267b406300280621119f9d018c00a01f80ce01880e625b80ee83ca2b213e40ef00281f61b9897a84480fa841406300280660188101039c00a029807e07d80e63e190f203ba1121b99692040e0f22269d8903bc00a07d81360028e1284784027e7407f002807e13e40a3225a0d901fc00a07d80a201f99ee040a11203b848604e9e49040c00a01f99ee028852a6d49f9e10b80ce07d8d66123a2b2792a0f203ea106095897a397a86e84797ce3dd40fb0028afe38a8ca903bc00a01f99ee028852a7e780ce34e84ba03b9bfa0958afe2be8caa8ac829e04040ef3978dd246a8e322168ade247407f00280a214a9f9e07d848a129849e792a11203b807e6fe8e5e0928e3103bc00a20040a3002852a6d49f9e03780a267b848a129849e792a1129189bfa8ec880203e40a300283ca0b29b527e7842e03381f604f86424028f7e03ba112359848e028a2b27928caa83ca86e2bf897a84140ef04580ed04fc00a0b29f9e03381f604fa06e12884868449e4a1b9a0f298aa2b104fc00a0f2842e22c873284980a2844811699e413b002a1121b9a94683c41378d08ca9045c00a25b897e24da0f1040e0f23e0a11d03ec00a7e781f610b864240291320b280ce98a91ee83c80fa38a8e1a092a11284799ee25fa8a903ec00a6d4a1060988a1a129981225da111033c00a03384f9034c00a8e940cf00283a63ac85be477809633e8fda30d83468a580ce04880fa0a88491033c00a28081f63ac9b5206a8c267e780063e48f7e31d85be0258cfa3f6842e14a8af28418caa67ba51a028891e8449e4a260a86d02bc00a111847a792924e84440a3002842e38484a2123a11e81b9e4a) (ReplayFast.packedGroup 6 0x35981e8e797a6464986901dcf32283823e5698c122e88336568807655487263a0a976417916e2a78f56354833901dc23e28395a60cd95a22e88f3201d956a9c3a6c24678a9e3d590d60cecd1a56640770cd8e6608f8a0e569831e8f480aa01d8f56566433708f8a0e569921600a83170e293cd08fca0e3cc816e8f3a39e3f3823e03483165e897725e683232a9a6c10c5c0d23cc87263a0919242597dd0c4c3120e2945d0c4c30e0e294750c3ce821c98c2e45c423f5fa97a69cd986105bc16e283985905bc0d60c397e26058f3605b959e4d7985e0c4823e21698565e78726029a5b10c4c0d60c498150c3c0d66058f3605b959e6178ba20c383130e294a50c3c0d64d7981608f98569c3919a43da39ea5d979d05bc0d60e19815037ce1e38880dd054c97e05b40e713780ad037c152037897a03942f7075801602b42f300583dd008c0d60088ac264f42ef03587d25f442c736082c508ac7e203c404301081ab00984f20044143035874d010c0d6004829a0a582ea399874e0cc82f26ce8042226901a82581be82e8a220bb404303583321d39d7a00d822a05081aa868924a6eda4a601042f345e93310bbc0d6555978a02c97b10bac2ea28396150bac0d658282ea0e194e50bac0d6582874e1f783328f38e6604c40cf151855600f801237e813502dc0ce02d8001011c0d601141cb91a886a0f881c90b7cbe22ff8139035ca0e035400b002849907cc00a07c42c700282c50b5c00a0d442cf00289a10b2c00a27a42c300286950afc00a15242af00289910a7c00a2cb4287002879909ec00a0b242730028689042c00a042426f002879d013c00a013426b002a879099c00a0de425f0028371094c00a249424b00288a1050c00a050424700290b500ac00a00a423f0028ca108dc00a6134233002922508bc00a700422b0028ffd089c00a416421f00291f5086c00a47c420f00284ed082c00a6694207002a6b9080c00a16e41ef0028575077c00a99941d700286e9073c00a1ec41cb002a31506fc00a8d541bb00287a906dc00a44341ab0029091067c00a9e8419b0028571065c00a224419300284f5060c00a94a416f0029b4d05ac00a63f4167002a0e1058c00a83e415f0029b45054c00a83f414f00299e104fc00a658413b002834904dc00a7e94133002a07504ac00a64941170029aed043c00a66a410300287b903ec00a7a940ef0029995039c00a84340df00299f5035cf42002815203740cf00280ce6d89b49033c55610340b77f5853e6dd40af002856902ac00a95240a386c911e1cc87222a0409b00285c501fc00a6b740733638cb5016ceca570400f002833e0d28bda3ae400700f83a637c8dde37b8072023800607a8e5e051a9ea0f1882a8cf40070028a0e00f8df23778de637b807210b80063d08e123868efa3c2808e0038002188805a6fca1028349b4a167854650fa4623bd8486790405b0028df200f8002016807e6a89a3e6d3809a69f849e3f8992643ca72101fc00a37c842e37b8a0e66980021518a1e01f80a25798cad028c00a3da859e78f405b0028df200f8dee2838002121809a287805a8359bf6167807d026c00a68f9b220269b41016c00a0008cbe00f848637c8de6661842e37b8a0e1518a1e067807e0169bda700911ea408fed016c00a04c859e677805a26082f501fc00a4769751003c00a00098de7e69f967e39aee287800e6f1862201f9df666199aa260816101fc5c202a8d0a5d483f230d8fd24588169003c00a0008cbe6bb9f96408807e77d99aa003805a259409b167888e50f4007002807237b8de63778df200f83a628399a6000810e01e83ca0ec82be0018cb20269c0607aaa0201fa3ba92099f6712866608e94368c79c4d026c00a10b8b6e2f38ff267d912612284a6a3540070028dde0e983ca0ec80de37b8df21589b5e7018202001a07a1288486846a46279540070029c060828fd600187325d0407b002828501cc00a28399a601c80de3d0828501cc00a37b8df228399a601c807a2ea807e026800a028847aa8d40a300280a21119e563849e45028c00a67d8e1267a409b0029faa77d99aa3849b7d01ec00a01c8dee3798df200f807a3848e1a3be8f0a0269bc67e59f8e02b9df6170821a02840af0028df23798dee0269f8e6f199869ce8606672802e0288c5216d9ea68af99bd026c09a11e844a02b80a21848ad602d939a5d040b70029baa661994102bc00a112860608599866ea40a3514943e02c92824ef409b0029bf6840a0d6087859e225943d01ec00a01c8dee3798df200f8a0e669810e70180a201e9ca23388e16843821e514943e5139446187873a2a9a07a5108bb6416407b002847a11299f66619e5501cc00a37c8a0e669807a043809a7018072028c00a37c85961629e567c39b02a00a739026c00a283810e37b8df26698baa07a807e79599f60268f1221c856232c823a71293e9026c00a37c99a68398592538407b37b8df23868f0a01ea42607a407f00280b647a8529)) (q (ReplayFast.packedGroup 6 0x3d810a0a282e211a81562f684de10f844a5ac8c85041c132283820a00b8012005808200980060bd88aa04182d20b887d23b7847e07784da13989b22f6a012255848205b803e0db8e225c1416f326901aa524133283805500bc272005c01605982de004828a0a582e60bd851a032802e17785e63c98b769ef814100dc0120c7818217f800d00bc166004828a0a582f614680ca05b802e0c7800e3508132060402f087a8b6a7a4017005816600482f600b803505bc25e1cd803d00dd1b206d402f0bd8016077879630c8e6600b82f200d402f0778c3630c80160bd87960598a0e004827e00b81ce217a2d610d844a50982ea071838670294f900bc27e00b8436217a2d500bc44a10483720749c0a21782e9005c016059802e031a60a0cc402f05982f6051802611a8011005c02e06581660098012064801611a8146075401717c80060988a9e283801209f801639999d67e19d7a11784120dc844a8f681d100bc5f2001816606b80c600b801a0658026004884a2379e367e19a5681f85920d441670938a76001415b01f83da01e41331b88141041caa20d940df037816d002c9c6002807503ecafa01d40bf0418075001c006283815a02f80fa10383e211e8d6a02a80125b6827e2a7a3ea05940bf03e815a30d81320f3840e11e8a0e11181de0fa8ec60c287d6083834e20894aa412918e02f82d9083ca6a0a7415b05683d20838c462a984720e8847a254914e2fa8b61056c3d2056820f28383e1056c0fa30781320f38f2e2e8a69211e91024418e9642c994657783eaa09a0065d3834e375815a0e8416702f8a4904cc1321ac800611e41338e783ee001c00603e405f2548075001ca0e001a39e04c805d001ca0e00187de082a4e6018820e399839e1f7816610a8336292873208994563a0a5b22d5a9f63d2827e285a1ee51e42272e891923b1932e9b0824609f8c36107a876518413300183861cc820e0098a0e1f7820a8e780be4f193be39992422018132468874641c9dc64ed405f02c93dd001c31e9b48a4a2e68a0e1118fce1cc80b21f793de08393be0019a523a08b5696c880ea7d8f4a09fa21a2a78a1601782264f4420f08387de0fc420f1cc80263ce8ba254c9a520e182c23a0a9f6304829e0ad8a9e97c831e219820ea098daa0ec8d6237c8e310b0c3861f187da54c860e4f1429f0a787320fc814204c8e6630c90fe0a68b420b043f30a7886e91e8be23b28a46399816622581350a7c40e283820a0f88c1211e800691e83ea2f88bfe98d919e02f90d60a78a4903eca0e08a80fa0fc8fce13240fb3f394863b194da08280fa478a3ce0ac80d229294c22e4848a000a41a2398d8246783b2891968ea3a92625338bbe4ab914d122d4da03494c28f3820a36a803e4a18a4a399a6c2285816103ec3f2122948608aa4264a0953246c80fa514448b3f38229001cc6a001a005121c4ea139865903ec7ca131860a03e430343e8301035ce32397808d012c0d6012406b0358069120c0d629c405f035805d0e7c0d60e7405b0358059028c0d6028433303583310d9c0d60d9447f0358b4d11ec0d62b54477035850511cc0d62624467035889d118c0d622144570358855113c0d6a18444b035aa59111c0d681a444303597a910fc0d64b7443303592b110ac0d651f44270358f59108c0d6525418f035818d107c0d6a0844170359165104c0d6591440f03591c5102c0d648344070359349100c0d656143fb03598310fdc0d660b43f3035949d0fbc0d651643eb03594710f8c0d652643d3035948d0f3c0d64f243bf035983d0eec0d660d43af03595890e8c0d6524439b03598390e5c0d65f4437b03598410ddc0d6611437303596410dac0d65f6436303597c90d6c0d65f5435303595f50d3c0d650f434b03595950d1c0d65644343035954d0cfc0d6563433b03595350cdc0d621e432f03598490c8c0d65e4431730d83162fe80a90c5c31235a8a510c4c0aa2f98bf22ff830ea5180ae0c791b50c3e94600f426b0828269055c0520cb84e6055424b047807508fc9c601d422b035a1b1086cbfa2f992062fe8be62958a528ab8219076c12601d41b3a2f803d05bc26a3898009001ce0a001407709281da283833601d816e0e2822905bca0e0cd824a01d95aa06c956a07687ce3b180a64334077283833606c81da8f3a39e01d97ee08fa6220c440778f381da283801e0cd824a0c380d2988816e01d98660c898510c3e39e8f381da28383360e281da52c830e517424b0768a0e0cf41b328381da0cd8fce06c833908ad3ce485802a56841db0358a0e0cd982207695820e0927252241db0358a0e0cd8fce5f198228e7922a5e141b33f3824a0cf801e0cd80765d38dee55481b254ea8262df89860c541b301d838a4f38ade06c861250394f106cc38a4f3880e01d831e2e881da06981b211a822a886433f0e183350cec38656a41db2b7a3262a489622f781d90cdc3365fa833a3f395a50cec0d60ce43370358336569833b60780b261a4337) (ReplayFast.packedGroup 6 0x46c076a0a8119068c1f6a3f419f07d81e1066c1f607940070988005065c25a001410b042800503ec0fa00140f303c8005064c24a001418f2b78005062cafe001418306b800503dc0f6001417b069800505bc1a2001415f06a8005056c7961214157007851d054c81a1cf414f2e581f9050c5120c0413f30c8a4504ec01e509413325b892d049c96e24e40772738075048c9be01d411b2708075045cad201d411326a8075043c9ae01d410b2b98075040c99a01d40ff359807503cc12201d40ef3558075038cd5e01d40db2eb8075035c95a01d409f00783d500ac02a001404b0d187de0f283c60ed8062012809e02a8d6a086409f57183461f795b624f809e01d8126359a52e986822a204841e2e6827e7ed409f57183461f789023998161012c06257183c6007842e07d804a98a811a0e395b6980801201d8fb20a280de2408f7e01e814e057809e03840cf2bd8075030c11a00140a30958005021d2868ac83a661e407b023851a059405b0ab81fe14f850e6b44057007807d011c0fe02640432c995de0e5401f0098042011801e08287e61388199010c0423ca801e93fa97a035805a015807a09d82de5a2407b08287e63604057010801e3ca820a01187e602140470078f2a010a4fea5e80d60ec82de06340433ca801e93fa97a035805a15f804601082ca3398cda11d4043007857e3388cee11d401f010801e035807a0118f2a009801209f80a201580ce045a62a03b8aa601d876e0308441028c01e02880d73ca8aee03540cf0428c6a04340a3033813201ec0d601e80a23318345028cf2a0998ed20ca819e21a890a2398c6a03680f2028844a011820a3b7813a7969e2e222872a0cb40f3028844a3caa4fe1098c6a0f98139028c01e01e8f2a31aa4fe0118406033826647f81c901ec0423ca8c6a082835693f84263b4804622a840603c800605f831e028807a37b80822da8b7e3a2966a7808fe6868811295a828a040841a2a640a33ca8c6a93f804629781ea00b80a26f840f33ca8c6a08288aa0d58406010a4fe3b7810e01e805603b89da1f98fa603ca62a30c827e01d845628a837904ec7720c8407b01e839904cc3820014047011800604c8f360e0813904cc132007813b3ca80d693f8046033a46a073886a9208dee876a69d04cc20a3b781323ca80d693f842631a8ed2011800609c835605f813a3cc84060c88e820aa8826a69831e39987e626c80ee050810204f88e60f28d62a52892212d41433ca8c6a0c887161918d421b1a93a4118dd637b8f720088a6e0e6413f3b4810227484ea0bf413b0d5804608a41333ca80d631a814104ae39e050411f2ef8075035c01e08287d20d68f2e0da40cf0358349011c01e3ca80460828c6a0338f2e1f48369033cf2a011820a31a80cd011c20a011801e033801e3ca820a00980460428272050826245f802a57580122a780ee0bb807609f84f21db8115011c01e011407b3cc9881015caf201e40473ca8aee0158f2e01141170eb92720ef40573ca80262bb810e0158399043e4fe27e8dee99a8ade17384520208e360628b7e91b8325015c20a3b7831e09c80aa03b80563e9826203c8c322be827e0de86d601d410b37ba66a1058ade38d8cd62ac40ef1138f363cc9875035cf2e0d140cf1f4835901ec04a01e80ae00f82520f091d1021cc9e3608775020e93a0cd8f2101ec312094404b2bc804901cc1f207b404b09883a602180aa198901a0e980aa1989761002c00a0008072035808201d804a283820a01e80ce38a8152057408302082622be8081035c30e002c00a09b80ad012c262020400b03b8082002804a2be80d62bf8076082807e8ac80dd012c2563978e39002c0ee0208e26002831201240ef9b3808300180ee08e808200140ef080810e04a807214d8512000813e03b88d6035ca3e3888e2603541072b88075035cae2309826a01d4083088811501cc10e1518129012c2560358cea01c402f0188e65005c2f600b8012005808200982e2041804a0658f063c284fe04e8bda1e1810a219a006139825e0cc82bd042c01600482d2041802e01281963c182e2009808213f813a2f68b8a1e1829a0bd828a106810a45ea00e1378b82108410b399803e06c8e2610e8005012ca0e041801200580820a682f60a2841a4a08e660b8802e009804a001843a2328e26386803e45e8fda320810a11f82161f4822d042c0120a281de80184e62f6866e1e18f06060404b0048016020829a0bd828a10692820108a0e0478d120124107004829a399801602082f60a2841a010802e2838026056a8b295d82ce0cc869219e8006774a05e11ba00e1978dc9010c042004801602082f60419281010c012005808201082f6041c28a106404300480160418a0e09682d22b781323ca802e02082de00982360bd810a0f7901a3f68e2e11d8c7a1128df2081817a25a8bda03d828a0b881562e2a7be11984320cc9e1e010410b0bd8106283825a04c8f2a00b801200580820b7802608d803e0a18e0e))))) (q (q (ReplayFast.packedGroup 6 0x10183f64a08002240801209f82960a28b22316814e0e6401f1c58012006c04e8f38a0e0de8b9a0fd8c16101928205d8006000827e0a5828a316a5720e68b262d690ad002c01a000838a0138a0e006802a00295ce55795b600180021f7919200b9542186880e8868b9a007402f000809618980aa00b402b000801a0df804e0068a0e00087de00aa47a4808eca04e813e18a802f399813500aca0e550802e000801a18687de04d401f018809d006ca0e01b80020e08062013802a44290f64418d5210080060cf8b920d2a3828d7a36a09f88fe00690a60d0401b013811e00a910242c8002100801a0ce840a0ae801e0eb80766968942574a7bd007c122045805e03880ee91b8a42007402b01380021008ac2001968e018833d006c04e00a801a00084022b08c0e001834a2e88c4e2f29105006c04e00a801a308833e00180021008ac25a391066518f46025401b37c801900ac382000401f59c8275003c38a000400b0df8001001ca0e00740030008f2a026801d000ca0e013800a004827e005800e009815e000802a03080063998a9e03e80861f780320559876240816100cc3865ff95c9003c00a00580c20008732001808603e8a9e004827e005815e02c87de037803e0ed804a1ab83069b9400300280260578002005801203082960018166015800e38582865d28e2a59a8081003c04e00580c20018a9e0578a0e0048026011806e007802a0d780fa2e78c4e44199463548166031827e0358052003804200580c20018e1a059804603180d60f284ba032801200980320ec803a3ae400f0238016030816601180c612e80ca00980560b18e2e029807e00d8f120034053013a4f23898e0e39980420908069011c01628380c2001808603e8166004828a0a5842e007802611a807a146812e3898e22383805268ba6f60114057004811a05b8469000c0020b7a479000c002002c0160308009000c002013801209f8016009815e015808e00f819209e83fa016818a02887d201b8ec6433802a56c4003009815e0008016004827e015808e00f819209e805a06380fa062801e01b96d2244910242c80c20598176727802a0ee405b0018196034849e051808a01940570b780163a5a3720308005000c15e0158f3e01b805a36d8001016ce2601c8aba01640570138e96009809a015913a00780ea33b8281000c7e6000407303c801501bc06e0d140673a5806500cc032360808d01bc04e00783f60e4832d01ada328009f4e0509b95016c04e016806e93c80b5013c04e01c83161164067019806900dc03601a40431d4804102ae9a601a40a71d4a9e9028e3d201a40971838069024e33e01a408b1d499bd01fc31e01a4077061817e0eb407301c809635a81bd01cc07200f808e30d80aa2fe831a0c781723b640733098e26007807201f40537c9814a668404f02a831a30d81de0138231011dfce66e897e7fb403313a8069006c0ba006801601184b209c84b5006c04602580be02e803217d9d2e18084de006818200f801202482a2a1789b604980d9006c05202e803217d84de18080760188102011803e0068d6aa17401b02580be011803e0298a8a067801a35a893d01dc04600f809602f806235a8131014e42600cc032028809602f808a26d893e35a8e3100cc0a20228c3201180e602580be009803201480ae65da9d201d801502bc04609440a301180ae02585de02840bb011809602e808a02b85d602840bb0ea809602f804630180ae17580ce36280ba028c21202840cf01180e60ea80160ff846902fccea3378e31025c09603380870218096045809604380f602f8e26044804603f80ae051819a03180d503fc01e0be40bf0258112043804603f80be17580d502fc04602580f6007810e02f803d03fc04602b40f702580f9035c4b600540bf38982f9025c08633a8a3ea7482d604c4087011803d019c1ba139815a217806501dc0d602f83fe01d403300c829236240470258cfa0e98c060218d6a01182a6362a6d20a2812604185b1011c3a622680860118cfa025817a03d806204940f704180fe03d41930f2803d05ec11e2ec8125042cfce01a40db042800501dc07608f84b6036928503cc0f200140f70358075034c55e1298e31029cbde600409b0628bb901ac06a28381a501acc4601a838a11f809a0348361026cc46007806a0e2847e8f383962b0968e4418d52029a57d01aca0e069801e057802600a806a55d809a55f801209fa3da2a78005026c06a0578a0e009802a55d81a600780f6064809a55ba88255f406b28381a60e18069046c182059406b004829609f802600a8a0e069801e0e581aa002817a0d8806a5b4846a04780d6691811905ec01209f802a0e58a0e069801e02a9a4635a96d901ac01209f81a600797fe2a7806a05e80a1002c7e600241ab00a839628381a600780f6064809a5b48361069d80e069977e06a835a00787de02c957a54ca3ce5cda74a601861aa2341a78e781a5048c116017812106ac15e069d57a27f8359) (ReplayFast.packedGroup 3 0x5a82ce98d8f06467a2461fa811e2e2805e008a6e29b08ba20dd401700287d2042400f0038013002801a00580120b982e200a873217c8001005c00a004804e8f3928228380020a5828a0098c5a00a801e00581a2399843900ac27e006a3ce0ac8a0e621802a8e797c100ac04e28398763058542024401f9058716006a3ce0ac8a0e04a85ee00797ba4648091007c04e4a08296009828a0708c5a09f8176283800600797ae5d58152042401f2e68a0e001800295ca5822d68e82431828e5ed40170768015006ca0e0cb801e00a811e905989a0768462006402b013a3ce283837a)) (ReplayFast.packedGroup 1 0x3804e004800a8f3835e90982b22838006000810a0058e66)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z479:=zu 9 0 [1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z542:=zu 10 1 [11,8,42] (by decide)
  have Z545:=zu 10 1 [11,14,42] (by decide)
  have Z547:=zu 10 1 [11,2,42] (by decide)
  have Z548:=zu 10 1 [11,26,42] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z716:=zu 13 1 [9,29,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z799:=zl 15 0 [14,13,11,7,47] (by decide)
  have Z803:=zl 15 0 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1332:=zl 25 0 [24,29,17,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1483:=zu 28 0 [24,20,12] (by decide)
  have Z1484:=zu 28 0 [24,20,60] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1559:=zu 29 1 [31,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1597:=zl 30 0 [31,26,22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1664:=zu 31 1 [29,27,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1963:=zu 37 0 [45,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2272:=zu 43 1 [42,41,11] (by decide)
  have Z2275:=zu 43 1 [42,47,11] (by decide)
  have Z2277:=zu 43 1 [42,35,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2743:=zu 53 0 [52,61,21] (by decide)
  have Z2752:=zu 53 0 [49,61,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3061:=zu 59 0 [58,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3072:=zu 59 0 [51,43,27] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3298:=zu 63 1 [62,55,47] (by decide)
  have Z3299:=zu 63 1 [62,55,31] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3310:=zu 63 1 [55,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3471:=zb 15 2 (by decide)
  have Z3472:=zb 15 3 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3512:=zb 19 3 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3540:=zb 22 3 (by decide)
  intro h16 h26 h58 h62 h70 h76 h78 h88 h90 h120 h124 h126 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u12 := (R u76 (m.sepC 11 (by decide)) 76)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u127 (R u109 (R u107 (zu 46 1 [44,42,62] (by decide)) 107) 109) 127)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u63 := (R u127 (m.sepC 62 (by decide)) 127)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s32510 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 23 0 (by decide)),(R (R (zp false [23,57,63] [] 0 0 (by decide)) u58 58) u88 88),bk1.1.1.1.1.2.1⟩,⟨Z969,(zp true [7,19,41] [] 0 0 (by decide)),Z969,Z969⟩,⟨Z1573,(zp true [28,38,41] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨(R (R u109 Z2328 109) u111 111),(R (zp false [6,29,57] [] 0 0 (by decide)) u58 58),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨(R u76 Z176 76),(zb 47 0 (by decide)),(zp false [29,39,51] [] 0 0 (by decide)),(R u76 Z176 76)⟩,⟨Z1094,(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),Z1094,Z1094⟩,⟨Z1742,(R (zp false [33,57] [40] 1 0 (by decide)) u58 58),Z1742,Z1742⟩,⟨Z2575,(zp false [17,20,27] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨Z356,(zp true [14,26] [32] 0 1 (by decide)),Z356,Z356⟩,⟨(R Z1199 u88 88),(R (zp true [19,22,59] [] 0 0 (by decide)) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1943,(zp false [3,33,39] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨(R u127 Z2833 127),(R (zp false [18,23,54] [] 0 0 (by decide)) u88 88),(R u127 Z2833 127),(R u127 Z2833 127)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),(zp true [28,35] [16] 1 0 (by decide)),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨Z1408,(zp true [21,37,47] [] 0 0 (by decide)),Z1408,Z1408⟩,⟨Z2097,(R (R (zp false [5,23,53] [] 0 0 (by decide)) u70 70) u88 88),Z2097,Z2097⟩,⟨(R u127 Z3242 127),(zp false [20,29,53] [] 0 0 (by decide)),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 26 3 (by decide)),(zp false [24,51,54] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z994,(zp true [7,22,37] [] 0 0 (by decide)),Z994,Z994⟩,⟨Z1603,(zp true [31,41,47] [] 0 0 (by decide)),Z1603,Z1603⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [9,17,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 53 1 (by decide)),(R (zp false [30,57,63] [] 0 0 (by decide)) u58 58),bk65.2.2.1.2.2.1⟩,⟨Z1110,(zp true [14,22,47] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z1784,(zp false [3,6,29] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨(R Z2649 u56 56),(R (zp false [17,23,54] [] 0 0 (by decide)) u88 88),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z372,(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),Z372,Z372⟩,⟨(R Z1227 u56 56),(zp true [19,31,41] [] 0 0 (by decide)),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1986,(R (zp false [5,6,39] [] 0 0 (by decide)) u70 70),Z1986,Z1986⟩,⟨Z2893,(zp false [18,29,39] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(zp true [31,41] [32] 0 1 (by decide)),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R u76 Z1445 76),(zp true [22,31,38] [] 0 0 (by decide)),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2204,(R (zp false [5,29,30] [] 0 0 (by decide)) u70 70),Z2204,Z2204⟩,⟨(R u127 (R u120 Z3299 120) 127),(R (zp false [20,53,57] [] 0 0 (by decide)) u58 58),(R u127 (R u120 Z3299 120) 127),(R u127 (R u120 Z3299 120) 127)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 33 2 (by decide)),(zp false [27,30,63] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z1014,(zp true [7,28,47] [] 0 0 (by decide)),Z1014,Z1014⟩,⟨Z1627,(R (zp true [38,47,59] [] 0 0 (by decide)) u124 124),Z1627,Z1627⟩,⟨bk113.1.1.1.2.2.2,(zp false [9,24,39] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z309,(zb 59 5 (by decide)),(zp false [51,53,63] [] 0 0 (by decide)),Z309⟩,⟨Z1149,(zp true [14,31,35] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1856,(zp false [3,18,39] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨bk113.2.2.1.2.1,(zp false [17,29,39] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R u26 Z469 26),(zp true [21,31] [16] 1 0 (by decide)),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u26 Z1310 26),(zp true [21,22,26] [] 0 0 (by decide)),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2038,(R (zp false [5,17,33] [] 0 0 (by decide)) u70 70),Z2038,Z2038⟩,⟨bk43.2.2.2.1.2.1,(zp false [18,51,54] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z786 16),(zp true [37,47] [16] 1 0 (by decide)),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1497,(R (zp true [26,28,59] [] 0 0 (by decide)) u124 124),Z1497,Z1497⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [5,51,54] [] 0 0 (by decide)) u70 70),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3357,(R (zp false [23,27,54] [] 0 0 (by decide)) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 38 4 (by decide)),(R (zp false [27,54,57] [] 0 0 (by decide)) u58 58),bk65.2.1.1.2.1.1⟩,⟨Z1042,(R (zp true [7,37,59] [] 0 0 (by decide)) u124 124),Z1042,Z1042⟩,⟨Z1652,(R (zp false [17,57] [40] 1 0 (by decide)) u58 58),Z1652,Z1652⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [9,39,57] [] 0 0 (by decide)) u58 58),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z340,(zp true [7,28] [32] 0 1 (by decide)),Z340,Z340⟩,⟨Z1165,(R (zp true [14,38,59] [] 0 0 (by decide)) u124 124),Z1165,Z1165⟩,⟨Z1885,(R (zp false [3,24,57] [] 0 0 (by decide)) u58 58),Z1885,Z1885⟩,⟨(R u120 Z2764 120),(R (zp false [17,53,57] [] 0 0 (by decide)) u58 58),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [26,28] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1382,(zp true [21,28,38] [] 0 0 (by decide)),Z1382,Z1382⟩,⟨Z2064,(R (zp false [5,20,27] [] 0 0 (by decide)) u70 70),Z2064,Z2064⟩,⟨(R u62 bk45.2.2.2.1.2.1 62),(R (zp false [20,23,63] [] 0 0 (by decide)) u88 88),(R u62 bk45.2.2.2.1.2.1 62),(R u62 bk45.2.2.2.1.2.1 62)⟩⟩,⟨⟨Z906,(zp true [7,14,26] [] 0 0 (by decide)),Z906,Z906⟩,⟨Z1519,(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),Z1519,Z1519⟩,⟨bk45.2.1.1.1.1,(R (zp false [6,23,27] [] 0 0 (by decide)) u88 88),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3491,(R (zp false [23,33,39] [] 0 0 (by decide)) u88 88),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 23 4 (by decide)),(R (zp false [24,27,57] [] 0 0 (by decide)) u58 58),bk1.1.1.2.2.1.2⟩,⟨Z980,(zp true [7,21,26] [] 0 0 (by decide)),Z980,Z980⟩,⟨Z1578,(zp true [31,35,37] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨(R u62 bk45.2.2.1.1.2.2 62),(zp false [6,33,39] [] 0 0 (by decide)),(R u62 bk45.2.2.1.1.2.2 62),(R u62 bk45.2.2.1.1.2.2 62)⟩⟩,⟨⟨(R u76 Z181 76),(zb 47 4 (by decide)),(zp false [29,51,53] [] 0 0 (by decide)),(R u76 Z181 76)⟩,⟨Z1098,(zp true [14,21,31] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1768,(R (zp false [57,63] [40] 1 0 (by decide)) u58 58),Z1768,Z1768⟩,⟨bk49.2.1.1.1.1,(zp false [17,20,51] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨Z360,(zp true [14,31] [32] 0 1 (by decide)),Z360,Z360⟩,⟨Z1206,(zp true [19,26,41] [] 0 0 (by decide)),Z1206,Z1206⟩,⟨Z1953,(zp false [3,39,53] [] 0 0 (by decide)),Z1953,Z1953⟩,⟨(R u120 Z2871 120),(zp false [18,24,51] [] 0 0 (by decide)),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [28,38] [16] 1 0 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1412,(R (zp true [21,38,59] [] 0 0 (by decide)) u124 124),Z1412,Z1412⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [5,24,51] [] 0 0 (by decide)) u70 70),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R u127 Z3255 127),(zp false [20,30,51] [] 0 0 (by decide)),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 28 2 (by decide)),(zp false [24,53,63] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨Z998,(R (zp true [7,22,59] [] 0 0 (by decide)) u124 124),Z998,Z998⟩,⟨(R u127 Z1607 127),(R (zp true [35,37,59] [] 0 0 (by decide)) u124 124),(R u127 Z1607 127),(R u127 Z1607 127)⟩,⟨(R (R Z2483 u80 80) u111 111),(R (zp false [9,18,57] [] 0 0 (by decide)) u58 58),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 54 0 (by decide)),(zp false [33,51,63] [] 0 0 (by decide)),bk65.2.2.1.1.1⟩,⟨Z1114,(zp true [14,26,35] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨bk107.1.1.2.1.2.2,(R (zp false [3,9,57] [] 0 0 (by decide)) u58 58),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R Z2654 u56 56),(zp false [17,24,29] [] 0 0 (by decide)),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(zp true [19,28] [32] 0 1 (by decide)),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨(R u26 Z1260 26),(zp true [19,35,41] [] 0 0 (by decide)),(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨(R Z1993 u70 70),(R (zp false [5,9,33] [] 0 0 (by decide)) u70 70),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [18,29,57] [] 0 0 (by decide)) u58 58),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R (zp true [31,59] [16] 1 0 (by decide)) u124 124),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1466,(zp true [22,37,38] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [5,29,53] [] 0 0 (by decide)) u70 70),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3319,(R (zp false [23,24,27] [] 0 0 (by decide)) u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 35 1 (by decide)),(zp false [27,33,54] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨Z1023,(zp true [7,31,38] [] 0 0 (by decide)),Z1023,Z1023⟩,⟨(R u16 Z1631 16),(R (zp false [3,23] [40] 1 0 (by decide)) u88 88),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.1.1.2.2.1,(zp false [9,27,29] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z320,(zb 61 1 (by decide)),(zp false [53,54,63] [] 0 0 (by decide)),Z320⟩,⟨Z1153,(zp true [14,31,47] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨Z1863,(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),Z1863,Z1863⟩,⟨bk113.2.2.2.1.1,(zp false [17,29,63] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R u78 Z492 78),(zp true [21,37] [16] 0 0 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u26 Z1318 26),(zp true [21,22,41] [] 0 0 (by decide)),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R Z2046 u111 111),(R (R (zp false [5,17,57] [] 0 0 (by decide)) u58 58) u70 70),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u127 bk107.2.2.2.2.2.2 127),(zp false [18,53,63] [] 0 0 (by decide)),(R u127 bk107.2.2.2.2.2.2 127),(R u127 bk107.2.2.2.2.2.2 127)⟩⟩,⟨⟨(R u16 (R (R Z803 u12 12) u14 14) 16),(zp true [38,47] [32] 0 1 (by decide)),(R u16 (R (R Z803 u12 12) u14 14) 16),(R u16 (R (R Z803 u12 12) u14 14) 16)⟩,⟨Z1501,(zp true [26,31,47] [] 0 0 (by decide)),Z1501,Z1501⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [5,53,63] [] 0 0 (by decide)) u70 70),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3375,(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 41 3 (by decide)),(zp false [29,30,39] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨Z1065,(zp true [7,41,47] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨(R (R Z1672 u80 80) u88 88),(R (zp false [20,57] [40] 1 0 (by decide)) u58 58),(R (R Z1672 u80 80) u88 88),(R (R Z1672 u80 80) u88 88)⟩,⟨bk49.1.2.1.1.2.2,(zp false [9,53,63] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z344,(zp true [7,37] [32] 0 1 (by decide)),Z344,Z344⟩,⟨Z1185,(zp true [19,21,26] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨Z1889,(zp false [3,27,51] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨(R Z2785 u126 126),(R (zp false [17,57,63] [] 0 0 (by decide)) u58 58),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u76 Z593 76),(zp true [26,35] [32] 0 1 (by decide)),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1388,(zp true [21,31,35] [] 0 0 (by decide)),Z1388,Z1388⟩,⟨(R u120 Z2081 120),(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u127 bk109.2.2.2.2.1 127),(R (zp false [20,24,57] [] 0 0 (by decide)) u58 58),(R u127 bk109.2.2.2.2.1 127),(R u127 bk109.2.2.2.2.1 127)⟩⟩,⟨⟨(R Z930 u90 90),(zp true [7,14,37] [] 0 0 (by decide)),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u62 (R u26 Z1526 26) 62),(zp true [28,31,41] [] 0 0 (by decide)),(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [6,23,63] [] 0 0 (by decide)) u88 88),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3500,(R (zp false [23,39,51] [] 0 0 (by decide)) u88 88),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 25 0 (by decide)),(zp false [24,29,63] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z985,(zp true [7,21,37] [] 0 0 (by decide)),Z985,Z985⟩,⟨Z1586,(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),Z1586,Z1586⟩,⟨bk109.2.2.1.1.1,(R (zp false [6,54,57] [] 0 0 (by decide)) u58 58),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩⟩,⟨⟨Z186,(zb 48 4 (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u58 58),Z186⟩,⟨Z1102,(zp true [14,21,41] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1772,(R (zp false [3,5,27] [] 0 0 (by decide)) u70 70),Z1772,Z1772⟩,⟨bk113.2.1.2.1.1,(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R u16 Z364 16),(zp true [14,38] [32] 0 1 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1213,(zp true [19,28,35] [] 0 0 (by decide)),Z1213,Z1213⟩,⟨Z1962,(R (zp false [3,51,57] [] 0 0 (by decide)) u58 58),Z1962,Z1962⟩,⟨(R u120 Z2878 120),(zp false [18,27,33] [] 0 0 (by decide)),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [28,47] [16] 1 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u26 Z1417 26),(zp true [22,26,28] [] 0 0 (by decide)),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨Z2177,(R (zp false [5,27,29] [] 0 0 (by decide)) u70 70),Z2177,Z2177⟩,⟨(R u127 (R Z3262 u111 111) 127),(R (zp false [20,33,57] [] 0 0 (by decide)) u58 58),(R u127 (R Z3262 u111 111) 127),(R u127 (R Z3262 u111 111) 127)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(m.conC 5 (by decide)),(zp false [27,29,30] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Z1002,(zp true [7,26,37] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1612,(zp true [35,41,47] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨bk49.1.1.1.1.2.2,(zp false [9,20,63] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨(R Z269 u14 14),(m.conC 9 (by decide)),(R (zp false [33,57,63] [] 0 0 (by decide)) u58 58),(R Z269 u14 14)⟩,⟨Z1130,(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),Z1130,Z1130⟩,⟨bk107.1.1.2.2.2.1,(zp false [3,17,29] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u120 Z2667 120),(zp false [17,24,63] [] 0 0 (by decide)),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),(zp true [19,47] [16] 1 0 (by decide)),(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z1296,(zp true [19,37,47] [] 0 0 (by decide)),Z1296,Z1296⟩,⟨Z2006,(R (zp false [5,9,63] [] 0 0 (by decide)) u70 70),Z2006,Z2006⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(zp false [18,30,63] [] 0 0 (by decide)),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z764,(zp true [35,38] [32] 0 1 (by decide)),Z764,Z764⟩,⟨Z1483,(zp true [22,41,47] [] 0 0 (by decide)),Z1483,Z1483⟩,⟨(R u43 Z2225 43),(R (zp false [5,30,63] [] 0 0 (by decide)) u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3324,(R (R (zp false [23,24,57] [] 0 0 (by decide)) u58 58) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 37 0 (by decide)),(R (zp false [27,39,57] [] 0 0 (by decide)) u58 58),bk1.2.1.2.1.2.2⟩,⟨Z1030,(zp true [7,35,37] [] 0 0 (by decide)),Z1030,Z1030⟩,⟨(R u16 Z1639 16),(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk113.1.1.2.2.2.2,(zp false [9,27,63] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z329,(zb 61 5 (by decide)),Z329,Z329⟩,⟨Z1157,(zp true [14,35,41] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨Z1870,(zp false [3,20,63] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨bk113.2.1.2.2.2.1,(zp false [17,33,63] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u78 Z503 78),(zp true [21,47] [16] 1 0 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R u26 Z1329 26) u58 58),(zp true [21,26,31] [] 0 0 (by decide)),(R (R u26 Z1329 26) u58 58),(R (R u26 Z1329 26) u58 58)⟩,⟨Z2050,(R (zp false [5,18,29] [] 0 0 (by decide)) u70 70),Z2050,Z2050⟩,⟨Z3070,(R (zp false [20,23,27] [] 0 0 (by decide)) u88 88),Z3070,Z3070⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [41,47] [32] 0 1 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1509,(zp true [26,35,41] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [6,17,57] [] 0 0 (by decide)) u58 58),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3460,(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(zb 42 2 (by decide)),(R (zp false [29,30,57] [] 0 0 (by decide)) u58 58),(R Z162 u12 12)⟩,⟨Z1072,(zp true [14,19,22] [] 0 0 (by decide)),Z1072,Z1072⟩,⟨(R (R Z1676 u80 80) u88 88),(R (zp false [23,39] [40] 1 0 (by decide)) u88 88),(R (R Z1676 u80 80) u88 88),(R (R Z1676 u80 80) u88 88)⟩,⟨bk113.1.2.1.2.2.1,(zp false [17,18,27] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z348,(R (zp true [7,59] [16] 1 0 (by decide)) u124 124),Z348,Z348⟩,⟨Z1189,(zp true [19,21,37] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨Z1913,(zp false [3,29,33] [] 0 0 (by decide)),Z1913,Z1913⟩,⟨(R u120 Z2816 120),(zp false [18,20,39] [] 0 0 (by decide)),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u76 Z606 76),(zp true [26,41] [16] 1 0 (by decide)),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1393,(zp true [21,31,47] [] 0 0 (by decide)),Z1393,Z1393⟩,⟨(R u120 Z2087 120),(R (zp false [5,20,63] [] 0 0 (by decide)) u70 70),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u62 (R Z3179 u58 58) 62),(zp false [20,27,51] [] 0 0 (by decide)),(R u62 (R Z3179 u58 58) 62),(R u62 (R Z3179 u58 58) 62)⟩⟩,⟨⟨(R Z934 u90 90),(R (zp true [7,14,59] [] 0 0 (by decide)) u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u62 Z1534 62),(zp true [28,35,38] [] 0 0 (by decide)),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨bk109.2.1.1.1.1,(R (zp false [6,27,57] [] 0 0 (by decide)) u58 58),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3506,(R (zp false [23,39,63] [] 0 0 (by decide)) u88 88),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 25 5 (by decide)),(zp false [24,33,63] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z990,(R (zp true [7,21,59] [] 0 0 (by decide)) u124 124),Z990,Z990⟩,⟨Z1599,(R (zp true [31,37,59] [] 0 0 (by decide)) u124 124),Z1599,Z1599⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [9,17,24] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 51 2 (by decide)),(R (zp false [29,57,63] [] 0 0 (by decide)) u58 58),bk1.2.2.1.2.1.2⟩,⟨Z1106,(zp true [14,22,28] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1779,(zp false [3,6,9] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [17,23,33] [] 0 0 (by decide)) u88 88),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R u16 Z368 16),(zp true [14,47] [16] 1 0 (by decide)),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R Z1223 u56 56),(R (zp true [19,28,59] [] 0 0 (by decide)) u124 124),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z1967,(R (zp false [3,57,63] [] 0 0 (by decide)) u58 58),Z1967,Z1967⟩,⟨(R u120 (R Z2889 u88 88) 120),(zp false [18,27,54] [] 0 0 (by decide)),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [31,35] [16] 1 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R u26 Z1426 26),(zp true [22,28,31] [] 0 0 (by decide)),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨Z2200,(R (zp false [5,27,53] [] 0 0 (by decide)) u70 70),Z2200,Z2200⟩,⟨(R u62 Z3277 62),(zp false [20,39,63] [] 0 0 (by decide)),(R u62 Z3277 62),(R u62 Z3277 62)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 31 5 (by decide)),(zp false [27,29,54] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨Z1006,(zp true [7,28,31] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨(R u127 Z1617 127),(R (zp true [37,41,59] [] 0 0 (by decide)) u124 124),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨bk49.1.1.2.2.2.1,(R (R (zp false [9,23,57] [] 0 0 (by decide)) u58 58) u88 88),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩⟩,⟨⟨(R Z273 u14 14),(zb 59 2 (by decide)),(zp false [39,53,63] [] 0 0 (by decide)),(R Z273 u14 14)⟩,⟨(R (R Z1145 u70 70) u88 88),(zp true [14,28,38] [] 0 0 (by decide)),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z1838,(zp false [3,17,63] [] 0 0 (by decide)),Z1838,Z1838⟩,⟨bk49.2.2.1.1.2.2,(zp false [17,27,53] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [21,26] [16] 1 0 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R Z1305 u90 90),(R (zp true [19,38,59] [] 0 0 (by decide)) u124 124),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2021,(R (zp false [5,17,24] [] 0 0 (by decide)) u70 70),Z2021,Z2021⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(zp false [18,33,63] [] 0 0 (by decide)),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (zp true [35,59] [16] 1 0 (by decide)) u124 124),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1489,(zp true [26,28,35] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [5,39,51] [] 0 0 (by decide)) u70 70),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3337,(R (zp false [23,27,33] [] 0 0 (by decide)) u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 38 0 (by decide)),(zp false [27,51,63] [] 0 0 (by decide)),bk1.2.1.1.1.2.2⟩,⟨(R Z1037 u88 88),(R (zp true [7,35,59] [] 0 0 (by decide)) u124 124),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1643,(R (zp false [6,57] [40] 1 0 (by decide)) u58 58),Z1643,Z1643⟩,⟨bk113.1.1.1.1.1,(zp false [9,30,63] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨Z333,(zp true [7,22] [32] 0 1 (by decide)),Z333,Z333⟩,⟨Z1161,(zp true [14,37,41] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z1877,(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),Z1877,Z1877⟩,⟨(R u62 Z2752 62),(zp false [17,39,63] [] 0 0 (by decide)),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(zp true [22,31] [32] 0 1 (by decide)),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1360,(R (zp true [21,26,59] [] 0 0 (by decide)) u124 124),Z1360,Z1360⟩,⟨Z2056,(R (R (zp false [5,18,57] [] 0 0 (by decide)) u58 58) u70 70),Z2056,Z2056⟩,⟨Z3077,(R (zp false [20,23,39] [] 0 0 (by decide)) u88 88),Z3077,Z3077⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1515,(R (zp true [26,37,59] [] 0 0 (by decide)) u124 124),Z1515,Z1515⟩,⟨(R u107 (R u76 Z2272 76) 107),(R (zp false [6,20,23] [] 0 0 (by decide)) u88 88),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z3471,(R (zp false [23,30,39] [] 0 0 (by decide)) u88 88),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),(zb 44 1 (by decide)),(zp false [29,33,53] [] 0 0 (by decide)),(R Z167 u12 12)⟩,⟨Z1089,(zp true [14,19,35] [] 0 0 (by decide)),Z1089,Z1089⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [27,63] [40] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.1.1.1.1,(R (zp false [17,18,57] [] 0 0 (by decide)) u58 58),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z352,(zp true [14,21] [32] 0 1 (by decide)),Z352,Z352⟩,⟨Z1193,(R (zp true [19,21,59] [] 0 0 (by decide)) u124 124),Z1193,Z1193⟩,⟨bk109.1.1.2.2.2.2,(zp false [3,29,54] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u127 (R u120 Z2822 120) 127),(R (zp false [18,23,27] [] 0 0 (by decide)) u88 88),(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R (zp true [26,59] [16] 1 0 (by decide)) u124 124),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1398,(zp true [21,35,41] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨(R u120 Z2091 120),(R (R (zp false [5,23,30] [] 0 0 (by decide)) u70 70) u88 88),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u62 (R Z3183 u58 58) 62),(zp false [20,29,30] [] 0 0 (by decide)),(R u62 (R Z3183 u58 58) 62),(R u62 (R Z3183 u58 58) 62)⟩⟩,⟨⟨Z959,(zp true [7,19,28] [] 0 0 (by decide)),Z959,Z959⟩,⟨(R u78 Z1553 78),(zp true [28,37,38] [] 0 0 (by decide)),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨bk109.1.2.1.2.2.1,(zp false [6,29,39] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3521,(R (R (zp false [23,53,57] [] 0 0 (by decide)) u58 58) u88 88),Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 23 1 (by decide)),(zp false [24,27,29] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨Z970,(zp true [7,19,47] [] 0 0 (by decide)),Z970,Z970⟩,⟨Z1574,(zp true [28,41,47] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨Z2329,(zp false [6,29,63] [] 0 0 (by decide)),Z2329,Z2329⟩⟩,⟨⟨Z177,(zb 47 1 (by decide)),(zp false [29,39,53] [] 0 0 (by decide)),Z177⟩,⟨Z1095,(zp true [14,21,22] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1754,(R (zp false [39,57] [40] 1 0 (by decide)) u58 58),Z1754,Z1754⟩,⟨bk49.2.1.2.1.2.1,(zp false [17,20,29] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z357,(zp true [14,28] [16] 1 0 (by decide)),Z357,Z357⟩,⟨Z1202,(zp true [19,26,28] [] 0 0 (by decide)),Z1202,Z1202⟩,⟨Z1944,(R (zp false [3,33,57] [] 0 0 (by decide)) u58 58),Z1944,Z1944⟩,⟨(R u120 Z2867 120),(R (R (zp false [18,23,57] [] 0 0 (by decide)) u58 58) u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z618,(zp true [28,35] [32] 0 1 (by decide)),Z618,Z618⟩,⟨Z1409,(R (zp true [21,37,59] [] 0 0 (by decide)) u124 124),Z1409,Z1409⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (R (R (zp false [5,23,57] [] 0 0 (by decide)) u58 58) u70 70) u88 88),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u127 Z3244 127),(zp false [20,29,54] [] 0 0 (by decide)),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 26 4 (by decide)),(R (zp false [24,51,57] [] 0 0 (by decide)) u58 58),bk65.1.1.2.2.1.2⟩,⟨Z995,(zp true [7,22,38] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1604,(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),Z1604,Z1604⟩,⟨Z2435,(zp false [9,17,53] [] 0 0 (by decide)),Z2435,Z2435⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 53 2 (by decide)),(R (zp false [33,39,57] [] 0 0 (by decide)) u58 58),bk65.2.2.1.2.2.2⟩,⟨Z1111,(R (zp true [14,22,59] [] 0 0 (by decide)) u124 124),Z1111,Z1111⟩,⟨bk43.1.1.2.1.2.2,(zp false [3,6,39] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R Z2650 u56 56),(R (R (zp false [17,23,57] [] 0 0 (by decide)) u58 58) u88 88),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u16 Z373 16),(zp true [19,21] [16] 1 0 (by decide)),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1254,(zp true [19,31,47] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z1990,(R (zp false [5,6,63] [] 0 0 (by decide)) u70 70),Z1990,Z1990⟩,⟨bk113.2.2.2.1.2.2,(zp false [18,29,51] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(zp true [31,47] [16] 0 0 (by decide)),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u76 Z1447 76),(zp true [22,31,47] [] 0 0 (by decide)),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨Z2205,(R (zp false [5,29,33] [] 0 0 (by decide)) u70 70),Z2205,Z2205⟩,⟨(R u127 Z3300 127),(zp false [20,53,63] [] 0 0 (by decide)),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 33 4 (by decide)),(zp false [27,33,39] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z1017,(R (zp true [7,28,59] [] 0 0 (by decide)) u124 124),Z1017,Z1017⟩,⟨(R u16 Z1628 16),(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.1.1.1.1.2.2,(zp false [9,24,53] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z310,(m.conC 0 (by decide)),(R (zp false [51,54,57] [] 0 0 (by decide)) u58 58),Z310⟩,⟨Z1150,(zp true [14,31,37] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z1858,(zp false [3,18,51] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨bk113.2.2.1.1.2.2,(zp false [17,29,51] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R u26 Z479 26),(zp true [21,31] [32] 0 1 (by decide)),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨(R u26 Z1312 26),(zp true [21,22,28] [] 0 0 (by decide)),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2041,(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),Z2041,Z2041⟩,⟨bk43.2.2.1.2.2.1,(R (zp false [18,51,57] [] 0 0 (by decide)) u58 58),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z787 16),(zp true [37,47] [32] 0 1 (by decide)),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1498,(zp true [26,31,35] [] 0 0 (by decide)),Z1498,Z1498⟩,⟨bk107.2.1.1.2.1.2,(R (R (zp false [5,51,57] [] 0 0 (by decide)) u58 58) u70 70),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3359,(R (R (zp false [23,27,57] [] 0 0 (by decide)) u58 58) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 41 0 (by decide)),(zp false [27,54,63] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨Z1044,(zp true [7,38,41] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨Z1655,(R (zp false [18,57] [40] 1 0 (by decide)) u58 58),Z1655,Z1655⟩,⟨bk49.1.2.1.2.1,(zp false [9,39,63] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z341,(zp true [7,31] [16] 1 0 (by decide)),Z341,Z341⟩,⟨Z1166,(zp true [14,41,47] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨Z1886,(zp false [3,24,63] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨(R u120 Z2772 120),(zp false [17,53,63] [] 0 0 (by decide)),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [26,31] [16] 1 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1383,(zp true [21,28,41] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨Z2067,(R (zp false [5,20,29] [] 0 0 (by decide)) u70 70),Z2067,Z2067⟩,⟨(R u62 bk45.2.2.2.1.1 62),(zp false [20,24,39] [] 0 0 (by decide)),(R u62 bk45.2.2.2.1.1 62),(R u62 bk45.2.2.2.1.1 62)⟩⟩,⟨⟨Z921,(zp true [7,14,28] [] 0 0 (by decide)),Z921,Z921⟩,⟨(R u26 Z1520 26),(zp true [28,31,35] [] 0 0 (by decide)),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3495,(R (zp false [23,33,51] [] 0 0 (by decide)) u88 88),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 23 5 (by decide)),(zp false [24,27,63] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z982,(zp true [7,21,28] [] 0 0 (by decide)),Z982,Z982⟩,⟨Z1580,(zp true [31,35,38] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨bk45.2.1.2.2.1,(R (zp false [6,39,57] [] 0 0 (by decide)) u58 58),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨(R u76 Z182 76),(m.conC 10 (by decide)),(R (zp false [29,51,57] [] 0 0 (by decide)) u58 58),(R u76 Z182 76)⟩,⟨Z1099,(zp true [14,21,35] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1769,(R (zp false [57,63] [46] 0 0 (by decide)) u58 58),Z1769,Z1769⟩,⟨bk113.2.1.2.1.2.2,(zp false [17,20,53] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R u16 Z361 16),(zp true [14,35] [16] 1 0 (by decide)),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1207,(zp true [19,26,47] [] 0 0 (by decide)),Z1207,Z1207⟩,⟨Z1955,(zp false [3,39,54] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨(R u120 Z2872 120),(R (zp false [18,24,57] [] 0 0 (by decide)) u58 58),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [28,38] [32] 0 1 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1413,(zp true [21,41,47] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [5,24,53] [] 0 0 (by decide)) u70 70),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R u127 (R Z3258 u111 111) 127),(R (zp false [20,30,57] [] 0 0 (by decide)) u58 58),(R u127 (R Z3258 u111 111) 127),(R u127 (R Z3258 u111 111) 127)⟩⟩⟩,⟨⟨⟨Z35,(zb 28 4 (by decide)),(R (zp false [24,54,57] [] 0 0 (by decide)) u58 58),Z35⟩,⟨Z999,(zp true [7,26,28] [] 0 0 (by decide)),Z999,Z999⟩,⟨(R u127 Z1608 127),(zp true [35,38,41] [] 0 0 (by decide)),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R (R Z2484 u80 80) u111 111),(zp false [9,18,63] [] 0 0 (by decide)),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨(R Z244 u70 70),(zb 54 1 (by decide)),(zp false [33,53,63] [] 0 0 (by decide)),(R Z244 u70 70)⟩,⟨Z1115,(zp true [14,26,37] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨bk107.1.1.2.2.1.2,(zp false [3,9,63] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u120 Z2660 120),(zp false [17,24,39] [] 0 0 (by decide)),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(zp true [19,31] [32] 0 1 (by decide)),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1280,(zp true [19,35,47] [] 0 0 (by decide)),Z1280,Z1280⟩,⟨(R Z1994 u70 70),(R (zp false [5,9,39] [] 0 0 (by decide)) u70 70),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨bk113.2.2.2.2.2.2,(zp false [18,29,63] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z724,(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),Z724,Z724⟩,⟨Z1467,(zp true [22,37,47] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk43.1.2.2.1.2.2,(R (zp false [5,29,54] [] 0 0 (by decide)) u70 70),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨Z3320,(R (zp false [23,24,39] [] 0 0 (by decide)) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 35 2 (by decide)),(R (zp false [27,33,57] [] 0 0 (by decide)) u58 58),bk65.1.2.1.1.2.1⟩,⟨Z1024,(zp true [7,31,41] [] 0 0 (by decide)),Z1024,Z1024⟩,⟨(R u16 Z1633 16),(zp false [3,33] [40] 1 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.1.1.2.1.2.1,(zp false [9,27,39] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z321,(m.conC 7 (by decide)),(R (zp false [53,57,63] [] 0 0 (by decide)) u58 58),Z321⟩,⟨Z1154,(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),Z1154,Z1154⟩,⟨Z1864,(zp false [3,20,29] [] 0 0 (by decide)),Z1864,Z1864⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [17,30,57] [] 0 0 (by decide)) u58 58),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),(zp true [21,37] [16] 1 0 (by decide)),(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨(R u26 Z1319 26),(zp true [21,22,47] [] 0 0 (by decide)),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R Z2047 u111 111),(R (zp false [5,17,63] [] 0 0 (by decide)) u70 70),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u127 bk107.2.2.2.2.2.1 127),(R (zp false [18,54,57] [] 0 0 (by decide)) u58 58),(R u127 bk107.2.2.2.2.2.1 127),(R u127 bk107.2.2.2.2.2.1 127)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [38,59] [16] 1 0 (by decide)) u124 124),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1503,(R (zp true [26,31,59] [] 0 0 (by decide)) u124 124),Z1503,Z1503⟩,⟨bk43.2.1.2.1.2.1,(R (R (zp false [5,57,63] [] 0 0 (by decide)) u58 58) u70 70),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3378,(R (zp false [23,29,39] [] 0 0 (by decide)) u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z139,(zb 41 4 (by decide)),(zp false [29,30,51] [] 0 0 (by decide)),Z139⟩,⟨Z1067,(R (zp true [7,41,59] [] 0 0 (by decide)) u124 124),Z1067,Z1067⟩,⟨(R Z1673 u88 88),(zp false [20,63] [40] 0 0 (by decide)),(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨bk113.1.2.2.1.1,(R (zp false [9,57,63] [] 0 0 (by decide)) u58 58),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z345,(zp true [7,47] [16] 0 0 (by decide)),Z345,Z345⟩,⟨Z1186,(zp true [19,21,28] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z1890,(R (zp false [3,27,57] [] 0 0 (by decide)) u58 58),Z1890,Z1890⟩,⟨Z2787,(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u76 Z594 76),(zp true [26,37] [32] 0 1 (by decide)),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1389,(zp true [21,31,37] [] 0 0 (by decide)),Z1389,Z1389⟩,⟨Z2082,(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),Z2082,Z2082⟩,⟨bk109.2.2.1.2.2.1,(zp false [20,24,63] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R Z931 u90 90),(zp true [7,14,38] [] 0 0 (by decide)),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u62 Z1528 62),(zp true [28,31,47] [] 0 0 (by decide)),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u45 Z2312 45),(zp false [6,24,63] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3501,(R (zp false [23,39,53] [] 0 0 (by decide)) u88 88),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 25 1 (by decide)),(R (zp false [24,30,57] [] 0 0 (by decide)) u58 58),bk65.1.1.1.1.1⟩,⟨Z986,(zp true [7,21,38] [] 0 0 (by decide)),Z986,Z986⟩,⟨Z1589,(zp true [31,37,38] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [6,57,63] [] 0 0 (by decide)) u58 58),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩⟩,⟨⟨(R u76 Z187 76),(zb 48 5 (by decide)),(zp false [29,53,63] [] 0 0 (by decide)),(R u76 Z187 76)⟩,⟨Z1103,(zp true [14,21,47] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z1774,(R (zp false [3,5,29] [] 0 0 (by decide)) u70 70),Z1774,Z1774⟩,⟨bk113.2.1.1.2.1,(R (zp false [17,23,27] [] 0 0 (by decide)) u88 88),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z365,(zp true [14,41] [16] 1 0 (by decide)),Z365,Z365⟩,⟨Z1215,(zp true [19,28,37] [] 0 0 (by decide)),Z1215,Z1215⟩,⟨Z1963,(zp false [3,51,63] [] 0 0 (by decide)),Z1963,Z1963⟩,⟨(R u120 Z2880 120),(zp false [18,27,39] [] 0 0 (by decide)),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [28,47] [32] 0 1 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1420,(zp true [22,26,31] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨(R Z2178 u58 58),(R (zp false [5,27,33] [] 0 0 (by decide)) u70 70),(R Z2178 u58 58),(R Z2178 u58 58)⟩,⟨(R u127 (R Z3263 u111 111) 127),(zp false [20,33,63] [] 0 0 (by decide)),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 31 0 (by decide)),(zp false [27,29,39] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z1003,(zp true [7,26,41] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨(R u127 Z1613 127),(R (zp true [35,41,59] [] 0 0 (by decide)) u124 124),(R u127 Z1613 127),(R u127 Z1613 127)⟩,⟨bk49.1.1.1.2.1,(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z270,(m.conC 2 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),Z270⟩,⟨Z1139,(zp true [14,28,31] [] 0 0 (by decide)),Z1139,Z1139⟩,⟨bk107.1.2.1.1.1,(zp false [3,17,39] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨(R u120 Z2673 120),(zp false [17,27,29] [] 0 0 (by decide)),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [19,47] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R Z1301 u90 90),(R (zp true [19,37,59] [] 0 0 (by decide)) u124 124),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2017,(R (zp false [5,17,18] [] 0 0 (by decide)) u70 70),Z2017,Z2017⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(zp false [18,33,51] [] 0 0 (by decide)),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z767,(zp true [35,41] [32] 0 1 (by decide)),Z767,Z767⟩,⟨Z1484,(R (zp true [22,41,59] [] 0 0 (by decide)) u124 124),Z1484,Z1484⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [5,33,51] [] 0 0 (by decide)) u70 70),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3325,(R (zp false [23,24,63] [] 0 0 (by decide)) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 37 1 (by decide)),(zp false [27,39,63] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨Z1031,(zp true [7,35,38] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z1640,(R (R (zp false [5,23] [40] 1 0 (by decide)) u70 70) u88 88),Z1640,Z1640⟩,⟨bk113.1.1.2.2.2.1,(zp false [9,29,39] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z330,(m.conC 6 (by decide)),Z330,Z330⟩,⟨Z1158,(zp true [14,35,47] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z1873,(R (zp false [3,23,27] [] 0 0 (by decide)) u88 88),Z1873,Z1873⟩,⟨Z2731,(zp false [17,39,51] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨Z512,(zp true [21,47] [32] 0 1 (by decide)),Z512,Z512⟩,⟨(R (R u26 Z1330 26) u58 58),(zp true [21,26,37] [] 0 0 (by decide)),(R (R u26 Z1330 26) u58 58),(R (R u26 Z1330 26) u58 58)⟩,⟨Z2051,(R (zp false [5,18,33] [] 0 0 (by decide)) u70 70),Z2051,Z2051⟩,⟨Z3072,(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),Z3072,Z3072⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [41,59] [16] 1 0 (by decide)) u124 124),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1510,(zp true [26,35,47] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [6,18,23] [] 0 0 (by decide)) u88 88),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3462,(R (R (zp false [23,29,57] [] 0 0 (by decide)) u58 58) u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z164,(zb 42 3 (by decide)),(zp false [29,30,63] [] 0 0 (by decide)),Z164⟩,⟨Z1076,(zp true [14,19,26] [] 0 0 (by decide)),Z1076,Z1076⟩,⟨(R (R Z1677 u80 80) u88 88),(R (R (zp false [23,57] [40] 1 0 (by decide)) u58 58) u88 88),(R (R Z1677 u80 80) u88 88),(R (R Z1677 u80 80) u88 88)⟩,⟨bk113.1.2.2.2.2.1,(zp false [17,18,29] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z349,(R (zp true [7,59] [32] 0 1 (by decide)) u124 124),Z349,Z349⟩,⟨Z1190,(zp true [19,21,38] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨bk109.1.1.2.1.1,(zp false [3,29,39] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u127 (R u120 Z2818 120) 127),(zp false [18,20,51] [] 0 0 (by decide)),(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨(R u76 Z607 76),(zp true [26,41] [32] 0 1 (by decide)),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1394,(R (zp true [21,31,59] [] 0 0 (by decide)) u124 124),Z1394,Z1394⟩,⟨Z2088,(R (R (zp false [5,23,24] [] 0 0 (by decide)) u70 70) u88 88),Z2088,Z2088⟩,⟨(R u62 (R Z3180 u58 58) 62),(zp false [20,27,53] [] 0 0 (by decide)),(R u62 (R Z3180 u58 58) 62),(R u62 (R Z3180 u58 58) 62)⟩⟩,⟨⟨Z941,(zp true [7,19,21] [] 0 0 (by decide)),Z941,Z941⟩,⟨(R u62 (R u26 Z1537 26) 62),(zp true [28,35,41] [] 0 0 (by decide)),(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨bk109.1.2.2.1.2,(zp false [6,27,63] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3512,(R (zp false [23,51,54] [] 0 0 (by decide)) u88 88),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 26 0 (by decide)),(zp false [24,39,51] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z991,(zp true [7,22,26] [] 0 0 (by decide)),Z991,Z991⟩,⟨Z1600,(zp true [31,38,41] [] 0 0 (by decide)),Z1600,Z1600⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [9,17,27] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 51 4 (by decide)),(R (zp false [30,33,57] [] 0 0 (by decide)) u58 58),bk1.2.2.1.1.2.2⟩,⟨Z1107,(zp true [14,22,31] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨Z1780,(zp false [3,6,17] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨Z2626,(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),Z2626,Z2626⟩⟩,⟨⟨Z369,(zp true [14,47] [32] 0 0 (by decide)),Z369,Z369⟩,⟨(R Z1224 u56 56),(zp true [19,31,35] [] 0 0 (by decide)),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z1969,(R (R (zp false [5,6,23] [] 0 0 (by decide)) u70 70) u88 88),Z1969,Z1969⟩,⟨(R u120 (R Z2890 u88 88) 120),(R (zp false [18,27,57] [] 0 0 (by decide)) u58 58),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R u78 Z703 78),(zp true [31,35] [32] 0 1 (by decide)),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u26 Z1428 26),(zp true [22,28,47] [] 0 0 (by decide)),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨Z2201,(R (zp false [5,27,54] [] 0 0 (by decide)) u70 70),Z2201,Z2201⟩,⟨(R u62 Z3280 62),(zp false [20,51,54] [] 0 0 (by decide)),(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(m.conC 11 (by decide)),(R (zp false [27,29,57] [] 0 0 (by decide)) u58 58),bk1.1.2.2.1.2.2⟩,⟨Z1007,(zp true [7,28,35] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨(R u127 Z1618 127),(R (zp true [37,47,59] [] 0 0 (by decide)) u124 124),(R u127 Z1618 127),(R u127 Z1618 127)⟩,⟨(R u49 Z2505 49),(R (zp false [9,23,63] [] 0 0 (by decide)) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z300,(m.conC 8 (by decide)),(R (zp false [39,54,57] [] 0 0 (by decide)) u58 58),Z300⟩,⟨(R Z1146 u70 70),(zp true [14,28,41] [] 0 0 (by decide)),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1849,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),Z1849,Z1849⟩,⟨bk49.2.1.2.2.2.2,(zp false [17,27,54] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [21,26] [32] 0 1 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1306,(zp true [19,41,47] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2029,(R (zp false [5,17,27] [] 0 0 (by decide)) u70 70),Z2029,Z2029⟩,⟨Z2999,(zp false [18,39,51] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1490,(zp true [26,28,37] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3351,(R (zp false [23,27,39] [] 0 0 (by decide)) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 38 1 (by decide)),(zp false [27,53,54] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨(R Z1038 u88 88),(zp true [7,37,38] [] 0 0 (by decide)),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u16 Z1644 16),(R (zp false [17,23] [40] 1 0 (by decide)) u88 88),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u113 Z2521 113),(zp false [9,33,63] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z334,(zp true [7,26] [16] 1 0 (by decide)),Z334,Z334⟩,⟨Z1162,(zp true [14,37,47] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨Z1879,(R (R (zp false [3,23,57] [] 0 0 (by decide)) u58 58) u88 88),Z1879,Z1879⟩,⟨(R u62 Z2754 62),(zp false [17,51,54] [] 0 0 (by decide)),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(zp true [22,47] [32] 0 1 (by decide)),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1365,(zp true [21,28,31] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨Z2058,(R (zp false [5,18,63] [] 0 0 (by decide)) u70 70),Z2058,Z2058⟩,⟨(R Z3078 u58 58),(R (zp false [20,23,51] [] 0 0 (by decide)) u88 88),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z883,(zp true [7,14,19] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z1516,(zp true [26,38,47] [] 0 0 (by decide)),Z1516,Z1516⟩,⟨bk107.2.1.2.2.2.1,(zp false [6,20,29] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3472,(R (zp false [23,30,53] [] 0 0 (by decide)) u88 88),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),(zb 44 2 (by decide)),(zp false [29,33,54] [] 0 0 (by decide)),(R u76 Z172 76)⟩,⟨Z1090,(zp true [14,19,37] [] 0 0 (by decide)),Z1090,Z1090⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [27,63] [46] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.2.2.2.2,(zp false [17,18,63] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z353,(zp true [14,22] [16] 1 0 (by decide)),Z353,Z353⟩,⟨(R Z1196 u88 88),(zp true [19,22,31] [] 0 0 (by decide)),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨bk109.1.1.2.2.2.1,(zp false [3,29,63] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u120 Z2823 120),(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R (zp true [26,59] [32] 0 1 (by decide)) u124 124),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨Z1403,(zp true [21,35,47] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨(R u120 Z2092 120),(R (R (zp false [5,23,33] [] 0 0 (by decide)) u70 70) u88 88),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u62 (R Z3184 u58 58) 62),(zp false [20,29,33] [] 0 0 (by decide)),(R u62 (R Z3184 u58 58) 62),(R u62 (R Z3184 u58 58) 62)⟩⟩,⟨⟨Z960,(zp true [7,19,31] [] 0 0 (by decide)),Z960,Z960⟩,⟨(R u78 Z1559 78),(zp true [28,37,41] [] 0 0 (by decide)),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨bk109.1.2.1.2.1,(zp false [6,29,51] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3524,(R (zp false [23,53,63] [] 0 0 (by decide)) u88 88),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 23 2 (by decide)),(zp false [24,27,39] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z971,(R (zp true [7,19,59] [] 0 0 (by decide)) u124 124),Z971,Z971⟩,⟨Z1575,(R (zp true [28,41,59] [] 0 0 (by decide)) u124 124),Z1575,Z1575⟩,⟨bk45.2.2.1.1.2.1,(zp false [6,30,51] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩⟩,⟨⟨(R u76 Z178 76),(zb 47 2 (by decide)),(R (zp false [29,39,57] [] 0 0 (by decide)) u58 58),(R u76 Z178 76)⟩,⟨Z1096,(zp true [14,21,26] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1755,(R (zp false [51,57] [40] 1 0 (by decide)) u58 58),Z1755,Z1755⟩,⟨bk49.2.1.1.2.2.2,(zp false [17,20,30] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R u16 Z358 16),(zp true [14,28] [32] 0 1 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1203,(zp true [19,26,31] [] 0 0 (by decide)),Z1203,Z1203⟩,⟨Z1949,(zp false [3,33,63] [] 0 0 (by decide)),Z1949,Z1949⟩,⟨(R u120 Z2868 120),(R (zp false [18,23,63] [] 0 0 (by decide)) u88 88),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [28,37] [16] 1 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1410,(zp true [21,38,41] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (R (zp false [5,23,63] [] 0 0 (by decide)) u70 70) u88 88),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R u127 Z3246 127),(R (zp false [20,29,57] [] 0 0 (by decide)) u58 58),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 28 0 (by decide)),(zp false [24,51,63] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨Z996,(zp true [7,22,41] [] 0 0 (by decide)),Z996,Z996⟩,⟨(R u127 Z1605 127),(R (zp true [31,47,59] [] 0 0 (by decide)) u124 124),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u16 Z2455 16),(R (zp false [9,17,57] [] 0 0 (by decide)) u58 58),(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 53 4 (by decide)),(zp false [33,39,63] [] 0 0 (by decide)),bk65.2.2.2.1.1⟩,⟨Z1112,(zp true [14,26,28] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨bk43.1.1.2.2.1.1,(zp false [3,6,63] [] 0 0 (by decide)),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨(R Z2651 u56 56),(R (zp false [17,23,63] [] 0 0 (by decide)) u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z386,(zp true [19,21] [32] 0 1 (by decide)),Z386,Z386⟩,⟨(R u26 Z1255 26),(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R Z1991 u70 70),(R (zp false [5,9,17] [] 0 0 (by decide)) u70 70),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨bk113.2.2.2.2.1.1,(zp false [18,29,53] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(zp true [31,47] [16] 1 0 (by decide)),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨(R u76 Z1456 76),(R (zp true [22,31,59] [] 0 0 (by decide)) u124 124),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨Z2206,(R (zp false [5,29,39] [] 0 0 (by decide)) u70 70),Z2206,Z2206⟩,⟨(R u120 Z3310 120),(R (zp false [20,54,57] [] 0 0 (by decide)) u58 58),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 33 5 (by decide)),(zp false [27,33,51] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z1018,(zp true [7,31,35] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨Z1629,(R (zp false [3,5] [40] 1 0 (by decide)) u70 70),Z1629,Z1629⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [9,24,57] [] 0 0 (by decide)) u58 58),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z315,(m.conC 1 (by decide)),(zp false [51,54,63] [] 0 0 (by decide)),Z315⟩,⟨Z1151,(zp true [14,31,38] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z1859,(R (zp false [3,18,57] [] 0 0 (by decide)) u58 58),Z1859,Z1859⟩,⟨bk113.2.2.1.1.2.1,(zp false [17,29,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),(zp true [21,35] [16] 1 0 (by decide)),(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨(R u26 Z1313 26),(zp true [21,22,37] [] 0 0 (by decide)),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R Z2043 u111 111),(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u127 bk107.2.2.2.1.1 127),(zp false [18,51,63] [] 0 0 (by decide)),(R u127 bk107.2.2.2.1.1 127),(R u127 bk107.2.2.2.1.1 127)⟩⟩,⟨⟨(R u16 Z797 16),(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1499,(zp true [26,31,37] [] 0 0 (by decide)),Z1499,Z1499⟩,⟨(R (R u107 Z2241 107) u111 111),(R (zp false [5,51,63] [] 0 0 (by decide)) u70 70),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3372,(R (zp false [23,27,63] [] 0 0 (by decide)) u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 41 1 (by decide)),(R (zp false [27,57,63] [] 0 0 (by decide)) u58 58),bk65.2.1.1.2.2.1⟩,⟨Z1063,(zp true [7,38,47] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨Z1658,(zp false [18,63] [40] 0 0 (by decide)),Z1658,Z1658⟩,⟨bk49.1.2.2.1.2.2,(zp false [9,51,63] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z342,(zp true [7,31] [32] 0 1 (by decide)),Z342,Z342⟩,⟨Z1167,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),Z1167,Z1167⟩,⟨Z1887,(zp false [3,27,29] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨(R u120 Z2773 120),(R (zp false [17,54,57] [] 0 0 (by decide)) u58 58),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [26,31] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1385,(zp true [21,28,47] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨(R u120 Z2078 120),(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u127 bk109.2.2.2.2.2.2 127),(zp false [20,24,51] [] 0 0 (by decide)),(R u127 bk109.2.2.2.2.2.2 127),(R u127 bk109.2.2.2.2.2.2 127)⟩⟩,⟨⟨Z922,(zp true [7,14,31] [] 0 0 (by decide)),Z922,Z922⟩,⟨Z1521,(zp true [28,31,37] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [6,23,39] [] 0 0 (by decide)) u88 88),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3496,(R (R (zp false [23,33,57] [] 0 0 (by decide)) u58 58) u88 88),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 24 1 (by decide)),(zp false [24,29,30] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z983,(zp true [7,21,31] [] 0 0 (by decide)),Z983,Z983⟩,⟨Z1583,(zp true [31,35,41] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨(R u62 bk45.2.1.2.2.2.1 62),(R (zp false [6,53,57] [] 0 0 (by decide)) u58 58),(R u62 bk45.2.1.2.2.2.1 62),(R u62 bk45.2.1.2.2.2.1 62)⟩⟩,⟨⟨(R u76 Z184 76),(zb 48 0 (by decide)),(zp false [29,51,63] [] 0 0 (by decide)),(R u76 Z184 76)⟩,⟨Z1100,(zp true [14,21,37] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z1770,(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),Z1770,Z1770⟩,⟨bk113.2.1.2.2.1,(R (zp false [17,20,57] [] 0 0 (by decide)) u58 58),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z362 16),(zp true [14,35] [32] 0 1 (by decide)),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1209,(R (zp true [19,26,59] [] 0 0 (by decide)) u124 124),Z1209,Z1209⟩,⟨Z1956,(R (zp false [3,39,57] [] 0 0 (by decide)) u58 58),Z1956,Z1956⟩,⟨(R u120 Z2874 120),(zp false [18,24,63] [] 0 0 (by decide)),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [28,41] [16] 1 0 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u26 Z1414 26),(R (zp true [21,41,59] [] 0 0 (by decide)) u124 124),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨Z2155,(R (R (zp false [5,24,57] [] 0 0 (by decide)) u58 58) u70 70),Z2155,Z2155⟩,⟨(R u127 (R Z3260 u111 111) 127),(zp false [20,30,63] [] 0 0 (by decide)),(R u127 (R Z3260 u111 111) 127),(R u127 (R Z3260 u111 111) 127)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 28 5 (by decide)),(zp false [24,54,63] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨Z1000,(zp true [7,26,31] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨Z1610,(zp true [35,38,47] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨(R (R Z2485 u80 80) u111 111),(zp false [9,20,39] [] 0 0 (by decide)),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨Z263,(m.conC 3 (by decide)),(R (zp false [33,54,57] [] 0 0 (by decide)) u58 58),Z263⟩,⟨Z1126,(zp true [14,26,41] [] 0 0 (by decide)),Z1126,Z1126⟩,⟨bk107.1.1.2.2.1.1,(zp false [3,17,18] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R u120 Z2661 120),(zp false [17,24,53] [] 0 0 (by decide)),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(zp true [19,37] [32] 0 1 (by decide)),(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1292,(R (zp true [19,35,59] [] 0 0 (by decide)) u124 124),Z1292,Z1292⟩,⟨(R Z1995 u70 70),(R (zp false [5,9,53] [] 0 0 (by decide)) u70 70),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2942,(zp false [18,30,53] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R u16 Z732 16),(zp true [35,37] [32] 0 1 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1471,(zp true [22,38,47] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk43.1.2.1.2.2.2,(R (R (zp false [5,29,57] [] 0 0 (by decide)) u58 58) u70 70),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3321,(R (zp false [23,24,51] [] 0 0 (by decide)) u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(zb 35 3 (by decide)),(zp false [27,33,63] [] 0 0 (by decide)),(R Z87 u70 70)⟩,⟨Z1025,(zp true [7,31,47] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z1636,(zp false [3,39] [40] 1 0 (by decide)),Z1636,Z1636⟩,⟨bk113.1.1.2.1.1,(zp false [9,27,53] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z323,(zb 61 2 (by decide)),(R (zp false [54,57,63] [] 0 0 (by decide)) u58 58),Z323⟩,⟨Z1155,(zp true [14,35,37] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z1866,(zp false [3,20,39] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨bk113.2.2.1.2.2.1,(zp false [17,30,63] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R u78 (R u76 Z498 76) 78),(zp true [21,41] [16] 1 0 (by decide)),(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,⟨(R u26 Z1321 26),(R (zp true [21,22,59] [] 0 0 (by decide)) u124 124),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R Z2048 u111 111),(R (R (zp false [5,18,23] [] 0 0 (by decide)) u70 70) u88 88),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [18,57,63] [] 0 0 (by decide)) u58 58),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [38,59] [32] 0 1 (by decide)) u124 124),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1506,(zp true [26,35,37] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk43.2.1.2.2.1.1,(zp false [6,9,63] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3380,(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z141,(zb 41 5 (by decide)),(zp false [29,30,53] [] 0 0 (by decide)),Z141⟩,⟨Z1070,(R (zp true [7,47,59] [] 0 0 (by decide)) u124 124),Z1070,Z1070⟩,⟨(R Z1674 u80 80),(zp false [20,63] [46] 0 0 (by decide)),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨bk113.1.2.2.1.2.1,(zp false [17,18,20] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z346,(zp true [7,47] [32] 0 0 (by decide)),Z346,Z346⟩,⟨Z1187,(zp true [19,21,31] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨bk45.1.1.2.2.1,(zp false [3,27,63] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R (R Z2809 u56 56) u63 63),(zp false [18,20,24] [] 0 0 (by decide)),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨(R u76 Z599 76),(zp true [26,38] [16] 1 0 (by decide)),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1390,(zp true [21,31,38] [] 0 0 (by decide)),Z1390,Z1390⟩,⟨(R u120 Z2083 120),(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨bk109.2.2.1.2.1,(zp false [20,27,29] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z932,(zp true [7,14,41] [] 0 0 (by decide)),Z932,Z932⟩,⟨(R u26 Z1530 26),(R (zp true [28,31,59] [] 0 0 (by decide)) u124 124),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨bk109.1.2.2.2.2.1,(zp false [6,27,29] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3503,(R (zp false [23,39,54] [] 0 0 (by decide)) u88 88),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 25 2 (by decide)),(zp false [24,30,63] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z988,(zp true [7,21,41] [] 0 0 (by decide)),Z988,Z988⟩,⟨(R Z1596 u63 63),(zp true [31,37,41] [] 0 0 (by decide)),(R Z1596 u63 63),(R Z1596 u63 63)⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [9,17,20] [] 0 0 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z190,(zb 51 0 (by decide)),(R (zp false [29,54,57] [] 0 0 (by decide)) u58 58),Z190⟩,⟨Z1104,(R (zp true [14,21,59] [] 0 0 (by decide)) u124 124),Z1104,Z1104⟩,⟨Z1775,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),Z1775,Z1775⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z366,(zp true [14,41] [32] 0 1 (by decide)),Z366,Z366⟩,⟨Z1218,(zp true [19,28,41] [] 0 0 (by decide)),Z1218,Z1218⟩,⟨Z1964,(zp false [3,53,63] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨(R u120 Z2883 120),(zp false [18,27,51] [] 0 0 (by decide)),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [28,59] [16] 1 0 (by decide)) u124 124),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1422,(zp true [22,26,41] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨Z2195,(R (zp false [5,27,39] [] 0 0 (by decide)) u70 70),Z2195,Z2195⟩,⟨Z3264,(zp false [20,39,51] [] 0 0 (by decide)),Z3264,Z3264⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 31 1 (by decide)),(zp false [27,29,51] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨Z1004,(zp true [7,26,47] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨(R u127 Z1614 127),(R (zp true [35,47,59] [] 0 0 (by decide)) u124 124),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨bk49.1.1.1.1.2.1,(R (zp false [9,23,27] [] 0 0 (by decide)) u88 88),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩⟩,⟨⟨(R Z271 u14 14),(zb 59 0 (by decide)),(R (zp false [39,51,57] [] 0 0 (by decide)) u58 58),(R Z271 u14 14)⟩,⟨(R (R Z1142 u70 70) u88 88),(zp true [14,28,35] [] 0 0 (by decide)),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z1833,(zp false [3,17,51] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨(R Z2678 u124 124),(zp false [17,27,39] [] 0 0 (by decide)),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [19,59] [16] 1 0 (by decide)) u124 124),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R Z1302 u90 90),(zp true [19,38,41] [] 0 0 (by decide)),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2018,(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),Z2018,Z2018⟩,⟨(R (R Z2996 u90 90) u124 124),(zp false [18,33,54] [] 0 0 (by decide)),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(zp true [35,47] [16] 1 0 (by decide)),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1487,(R (zp true [22,47,59] [] 0 0 (by decide)) u124 124),Z1487,Z1487⟩,⟨bk107.2.1.1.1.1,(R (R (zp false [5,33,57] [] 0 0 (by decide)) u58 58) u70 70),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3326,(R (zp false [23,27,29] [] 0 0 (by decide)) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 37 3 (by decide)),(zp false [27,51,54] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z1035,(zp true [7,35,41] [] 0 0 (by decide)),Z1035,Z1035⟩,⟨(R u16 Z1641 16),(R (zp false [5,63] [40] 0 0 (by decide)) u70 70),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [9,29,57] [] 0 0 (by decide)) u58 58),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z331,(zp true [7,14] [16] 1 0 (by decide)),Z331,Z331⟩,⟨Z1159,(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),Z1159,Z1159⟩,⟨Z1875,(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),Z1875,Z1875⟩,⟨Z2734,(zp false [17,39,54] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [21,59] [16] 1 0 (by decide)) u124 124),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R (R u26 Z1332 26) u58 58),(zp true [21,26,41] [] 0 0 (by decide)),(R (R u26 Z1332 26) u58 58),(R (R u26 Z1332 26) u58 58)⟩,⟨Z2053,(R (zp false [5,18,51] [] 0 0 (by decide)) u70 70),Z2053,Z2053⟩,⟨(R Z3074 u58 58),(R (zp false [20,23,30] [] 0 0 (by decide)) u88 88),(R Z3074 u58 58),(R Z3074 u58 58)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1513,(zp true [26,37,41] [] 0 0 (by decide)),Z1513,Z1513⟩,⟨bk107.2.1.2.1.2.2,(zp false [6,18,29] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3463,(R (zp false [23,29,63] [] 0 0 (by decide)) u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(zb 42 4 (by decide)),(zp false [29,33,39] [] 0 0 (by decide)),(R Z165 u12 12)⟩,⟨Z1077,(zp true [14,19,28] [] 0 0 (by decide)),Z1077,Z1077⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [24,57] [40] 1 0 (by decide)) u58 58),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.2.2.1,(zp false [17,18,39] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z350,(zp true [14,19] [32] 0 1 (by decide)),Z350,Z350⟩,⟨Z1191,(zp true [19,21,41] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨bk109.1.1.2.2.1,(zp false [3,29,51] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R u120 Z2819 120),(R (zp false [18,20,57] [] 0 0 (by decide)) u58 58),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u76 Z611 76),(zp true [26,47] [16] 1 0 (by decide)),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1395,(zp true [21,35,37] [] 0 0 (by decide)),Z1395,Z1395⟩,⟨(R u120 Z2089 120),(R (R (zp false [5,23,27] [] 0 0 (by decide)) u70 70) u88 88),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u62 (R Z3181 u58 58) 62),(R (zp false [20,27,57] [] 0 0 (by decide)) u58 58),(R u62 (R Z3181 u58 58) 62),(R u62 (R Z3181 u58 58) 62)⟩⟩,⟨⟨Z957,(zp true [7,19,22] [] 0 0 (by decide)),Z957,Z957⟩,⟨Z1547,(zp true [28,35,47] [] 0 0 (by decide)),Z1547,Z1547⟩,⟨bk109.1.2.1.2.2.2,(zp false [6,29,30] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3517,(R (R (zp false [23,51,57] [] 0 0 (by decide)) u58 58) u88 88),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 26 1 (by decide)),(R (zp false [24,39,57] [] 0 0 (by decide)) u58 58),bk65.1.1.2.1.1⟩,⟨Z992,(zp true [7,22,28] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1601,(zp true [31,38,47] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [9,17,29] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 51 5 (by decide)),(R (zp false [30,39,57] [] 0 0 (by decide)) u58 58),bk1.2.2.1.2.2.2⟩,⟨Z1108,(zp true [14,22,35] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z1781,(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),Z1781,Z1781⟩,⟨Z2628,(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u16 Z370 16),(zp true [14,47] [32] 0 1 (by decide)),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R Z1225 u56 56),(zp true [19,31,37] [] 0 0 (by decide)),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z1975,(R (zp false [5,6,27] [] 0 0 (by decide)) u70 70),Z1975,Z1975⟩,⟨(R u120 (R Z2891 u88 88) 120),(zp false [18,27,63] [] 0 0 (by decide)),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R u78 Z716 78),(zp true [31,37] [32] 0 1 (by decide)),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1431,(zp true [22,31,35] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨Z2202,(R (R (zp false [5,27,57] [] 0 0 (by decide)) u58 58) u70 70),Z2202,Z2202⟩,⟨Z3283,(R (zp false [20,51,57] [] 0 0 (by decide)) u58 58),Z3283,Z3283⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 33 0 (by decide)),(zp false [27,29,63] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z1008,(zp true [7,28,37] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1619,(zp true [38,41,47] [] 0 0 (by decide)),Z1619,Z1619⟩,⟨bk113.1.1.1.2.1,(zp false [9,24,27] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z307,(zb 59 3 (by decide)),(zp false [39,54,63] [] 0 0 (by decide)),Z307⟩,⟨(R (R Z1147 u70 70) u88 88),(zp true [14,28,47] [] 0 0 (by decide)),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z1850,(zp false [3,18,27] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨bk49.2.2.1.2.1,(R (zp false [17,27,57] [] 0 0 (by decide)) u58 58),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z455,(zp true [21,28] [16] 1 0 (by decide)),Z455,Z455⟩,⟨(R u26 Z1308 26),(R (zp true [19,41,59] [] 0 0 (by decide)) u124 124),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2032,(R (zp false [5,17,29] [] 0 0 (by decide)) u70 70),Z2032,Z2032⟩,⟨bk43.2.2.2.2.1.1,(zp false [18,39,54] [] 0 0 (by decide)),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩,⟨⟨(R Z776 u111 111),(zp true [37,38] [32] 0 1 (by decide)),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1493,(zp true [26,28,41] [] 0 0 (by decide)),Z1493,Z1493⟩,⟨bk107.1.2.2.1.1,(R (R (zp false [5,39,57] [] 0 0 (by decide)) u58 58) u70 70),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3352,(R (zp false [23,27,51] [] 0 0 (by decide)) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 38 2 (by decide)),(R (zp false [27,53,57] [] 0 0 (by decide)) u58 58),bk65.2.1.2.1.1⟩,⟨(R Z1040 u88 88),(zp true [7,37,41] [] 0 0 (by decide)),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u16 Z1645 16),(zp false [17,51] [40] 1 0 (by decide)),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨Z2522,(zp false [9,39,51] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨Z335,(zp true [7,26] [32] 0 1 (by decide)),Z335,Z335⟩,⟨Z1163,(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),Z1163,Z1163⟩,⟨Z1882,(R (zp false [3,23,63] [] 0 0 (by decide)) u88 88),Z1882,Z1882⟩,⟨(R Z2757 u56 56),(R (zp false [17,51,57] [] 0 0 (by decide)) u58 58),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R (zp true [22,59] [32] 0 1 (by decide)) u124 124),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1371,(zp true [21,28,35] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨Z2060,(R (R (zp false [5,20,23] [] 0 0 (by decide)) u70 70) u88 88),Z2060,Z2060⟩,⟨Z3105,(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u26 Z894 26),(zp true [7,14,21] [] 0 0 (by decide)),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1517,(zp true [26,41,47] [] 0 0 (by decide)),Z1517,Z1517⟩,⟨(R u107 (R u76 Z2275 76) 107),(zp false [6,20,51] [] 0 0 (by decide)),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z3488,(R (R (zp false [23,30,57] [] 0 0 (by decide)) u58 58) u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z173,(zb 44 4 (by decide)),(R (zp false [29,33,57] [] 0 0 (by decide)) u58 58),Z173⟩,⟨Z1091,(zp true [14,19,41] [] 0 0 (by decide)),Z1091,Z1091⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [29,53] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.1.2.1,(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z354,(zp true [14,22] [32] 0 1 (by decide)),Z354,Z354⟩,⟨(R Z1197 u88 88),(zp true [19,22,37] [] 0 0 (by decide)),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨bk109.1.2.1.1.1,(zp false [3,30,39] [] 0 0 (by decide)),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨(R u127 Z2828 127),(R (zp false [18,23,39] [] 0 0 (by decide)) u88 88),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u76 Z615 76),(zp true [28,31] [16] 1 0 (by decide)),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1404,(R (zp true [21,35,59] [] 0 0 (by decide)) u124 124),Z1404,Z1404⟩,⟨(R u120 Z2094 120),(R (R (zp false [5,23,39] [] 0 0 (by decide)) u70 70) u88 88),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u127 Z3239 127),(zp false [20,29,39] [] 0 0 (by decide)),(R u127 Z3239 127),(R u127 Z3239 127)⟩⟩,⟨⟨Z967,(zp true [7,19,37] [] 0 0 (by decide)),Z967,Z967⟩,⟨(R (R Z1567 u90 90) u126 126),(zp true [28,37,47] [] 0 0 (by decide)),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨bk109.1.2.1.1.2,(zp false [6,29,53] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3525,(R (R (zp false [23,54,57] [] 0 0 (by decide)) u58 58) u88 88),Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 23 3 (by decide)),(zp false [24,27,53] [] 0 0 (by decide)),bk1.1.1.2.1.1⟩,⟨Z972,(zp true [7,21,22] [] 0 0 (by decide)),Z972,Z972⟩,⟨Z1577,(R (zp true [28,47,59] [] 0 0 (by decide)) u124 124),Z1577,Z1577⟩,⟨bk45.2.2.1.1.1,(R (zp false [6,30,57] [] 0 0 (by decide)) u58 58),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩⟩,⟨⟨Z179,(zb 47 3 (by decide)),(zp false [29,39,63] [] 0 0 (by decide)),Z179⟩,⟨Z1097,(zp true [14,21,28] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z1756,(R (zp false [57,63] [40] 0 0 (by decide)) u58 58),Z1756,Z1756⟩,⟨bk49.2.1.1.1.2.1,(zp false [17,20,39] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z359,(zp true [14,31] [16] 1 0 (by decide)),Z359,Z359⟩,⟨Z1204,(zp true [19,26,37] [] 0 0 (by decide)),Z1204,Z1204⟩,⟨Z1950,(zp false [3,39,51] [] 0 0 (by decide)),Z1950,Z1950⟩,⟨(R u120 Z2869 120),(zp false [18,24,27] [] 0 0 (by decide)),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨bk45.1.1.2.1.2.1,(zp true [28,37] [32] 0 1 (by decide)),bk45.1.1.2.1.2.1,bk45.1.1.2.1.2.1⟩,⟨Z1411,(zp true [21,38,47] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [5,24,39] [] 0 0 (by decide)) u70 70),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u127 Z3252 127),(zp false [20,29,63] [] 0 0 (by decide)),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 28 1 (by decide)),(R (zp false [24,53,57] [] 0 0 (by decide)) u58 58),bk65.1.2.1.1.1⟩,⟨Z997,(zp true [7,22,47] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z1606,(zp true [35,37,47] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨Z2456,(zp false [9,17,63] [] 0 0 (by decide)),Z2456,Z2456⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 53 5 (by decide)),(R (zp false [33,51,57] [] 0 0 (by decide)) u58 58),bk65.2.1.2.2.2.2⟩,⟨Z1113,(zp true [14,26,31] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨bk43.1.1.2.2.2.2,(zp false [3,9,39] [] 0 0 (by decide)),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨(R Z2653 u56 56),(zp false [17,24,27] [] 0 0 (by decide)),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(zp true [19,26] [32] 0 1 (by decide)),(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R u26 Z1258 26),(zp true [19,35,37] [] 0 0 (by decide)),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R Z1992 u70 70),(R (R (zp false [5,9,23] [] 0 0 (by decide)) u70 70) u88 88),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨bk113.2.2.2.1.2.1,(zp false [18,29,54] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(zp true [31,47] [32] 0 1 (by decide)),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨(R (R Z1461 u90 90) u124 124),(zp true [22,35,47] [] 0 0 (by decide)),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨bk43.2.1.1.1.1,(R (zp false [5,29,51] [] 0 0 (by decide)) u70 70),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3318,(R (zp false [20,57,63] [] 0 0 (by decide)) u58 58),Z3318,Z3318⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 35 0 (by decide)),(zp false [27,33,53] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z1019,(zp true [7,31,37] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨Z1630,(zp false [3,17] [40] 1 0 (by decide)),Z1630,Z1630⟩,⟨bk113.1.1.2.1.2.2,(zp false [9,24,63] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z318,(zb 61 0 (by decide)),(R (zp false [51,57,63] [] 0 0 (by decide)) u58 58),Z318⟩,⟨Z1152,(zp true [14,31,41] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z1862,(zp false [3,18,63] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨bk113.2.2.1.1.1,(R (zp false [17,29,57] [] 0 0 (by decide)) u58 58),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R u76 Z489 76),(zp true [21,35] [32] 0 1 (by decide)),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u26 Z1315 26),(zp true [21,22,38] [] 0 0 (by decide)),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R Z2044 u111 111),(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [18,53,57] [] 0 0 (by decide)) u58 58),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R u16 (R (R Z799 u12 12) u14 14) 16),(zp true [38,41] [32] 0 1 (by decide)),(R u16 (R (R Z799 u12 12) u14 14) 16),(R u16 (R (R Z799 u12 12) u14 14) 16)⟩,⟨Z1500,(zp true [26,31,41] [] 0 0 (by decide)),Z1500,Z1500⟩,⟨Z2242,(R (R (zp false [5,53,57] [] 0 0 (by decide)) u58 58) u70 70),Z2242,Z2242⟩,⟨Z3373,(R (zp false [23,29,30] [] 0 0 (by decide)) u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 41 2 (by decide)),(zp false [29,30,33] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z1064,(R (zp true [7,38,59] [] 0 0 (by decide)) u124 124),Z1064,Z1064⟩,⟨Z1664,(zp false [18,63] [46] 0 0 (by decide)),Z1664,Z1664⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [9,53,57] [] 0 0 (by decide)) u58 58),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z343,(zp true [7,35] [32] 0 1 (by decide)),Z343,Z343⟩,⟨Z1173,(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),Z1173,Z1173⟩,⟨Z1888,(zp false [3,27,39] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨(R u120 Z2776 120),(zp false [17,54,63] [] 0 0 (by decide)),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [26,35] [16] 1 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1387,(R (zp true [21,28,59] [] 0 0 (by decide)) u124 124),Z1387,Z1387⟩,⟨Z2079,(R (zp false [5,20,33] [] 0 0 (by decide)) u70 70),Z2079,Z2079⟩,⟨(R u127 bk109.2.2.2.2.2.1 127),(zp false [20,24,53] [] 0 0 (by decide)),(R u127 bk109.2.2.2.2.2.1 127),(R u127 bk109.2.2.2.2.2.1 127)⟩⟩,⟨⟨Z925,(zp true [7,14,35] [] 0 0 (by decide)),Z925,Z925⟩,⟨(R u62 Z1523 62),(zp true [28,31,38] [] 0 0 (by decide)),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨bk45.1.2.1.2.1,(R (R (zp false [6,23,57] [] 0 0 (by decide)) u58 58) u88 88),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3498,(R (zp false [23,33,63] [] 0 0 (by decide)) u88 88),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 24 3 (by decide)),(R (zp false [24,29,57] [] 0 0 (by decide)) u58 58),bk65.1.1.1.2.1⟩,⟨Z984,(zp true [7,21,35] [] 0 0 (by decide)),Z984,Z984⟩,⟨Z1584,(zp true [31,35,47] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨(R u62 bk45.2.1.2.1.2.1 62),(zp false [6,53,63] [] 0 0 (by decide)),(R u62 bk45.2.1.2.1.2.1 62),(R u62 bk45.2.1.2.1.2.1 62)⟩⟩,⟨⟨(R u76 Z185 76),(zb 48 2 (by decide)),(zp false [29,53,54] [] 0 0 (by decide)),(R u76 Z185 76)⟩,⟨Z1101,(zp true [14,21,38] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z1771,(R (R (zp false [3,5,23] [] 0 0 (by decide)) u70 70) u88 88),Z1771,Z1771⟩,⟨bk113.2.1.2.1.2.1,(zp false [17,20,63] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z363,(zp true [14,37] [32] 0 1 (by decide)),Z363,Z363⟩,⟨Z1212,(zp true [19,28,31] [] 0 0 (by decide)),Z1212,Z1212⟩,⟨Z1959,(zp false [3,39,63] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨(R u120 Z2877 120),(zp false [18,27,30] [] 0 0 (by decide)),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [28,41] [32] 0 1 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u26 Z1415 26),(R (zp true [21,47,59] [] 0 0 (by decide)) u124 124),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R Z2176 u58 58),(R (zp false [5,24,63] [] 0 0 (by decide)) u70 70),(R Z2176 u58 58),(R Z2176 u58 58)⟩,⟨(R u127 (R Z3261 u111 111) 127),(zp false [20,33,51] [] 0 0 (by decide)),(R u127 (R Z3261 u111 111) 127),(R u127 (R Z3261 u111 111) 127)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 30 0 (by decide)),(R (zp false [24,57,63] [] 0 0 (by decide)) u58 58),bk1.1.2.1.2.2.1⟩,⟨Z1001,(zp true [7,26,35] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨(R u127 Z1611 127),(R (zp true [35,38,59] [] 0 0 (by decide)) u124 124),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R (R Z2486 u80 80) u111 111),(R (zp false [9,20,57] [] 0 0 (by decide)) u58 58),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨(R Z268 u14 14),(zb 54 5 (by decide)),(zp false [33,54,63] [] 0 0 (by decide)),(R Z268 u14 14)⟩,⟨Z1128,(zp true [14,26,47] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨bk107.1.1.2.2.2.2,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u120 Z2666 120),(R (zp false [17,24,57] [] 0 0 (by decide)) u58 58),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(zp true [19,38] [32] 0 1 (by decide)),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1293,(zp true [19,37,38] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨Z1996,(R (R (zp false [5,9,57] [] 0 0 (by decide)) u58 58) u70 70),Z1996,Z1996⟩,⟨(R (R Z2993 u124 124) u126 126),(R (zp false [18,30,57] [] 0 0 (by decide)) u58 58),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z750,(zp true [35,38] [16] 1 0 (by decide)),Z750,Z750⟩,⟨Z1477,(R (zp true [22,38,59] [] 0 0 (by decide)) u124 124),Z1477,Z1477⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [5,29,63] [] 0 0 (by decide)) u70 70),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3322,(R (zp false [23,24,53] [] 0 0 (by decide)) u88 88),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z88,(zb 36 4 (by decide)),(zp false [27,39,51] [] 0 0 (by decide)),Z88⟩,⟨Z1029,(R (zp true [7,31,59] [] 0 0 (by decide)) u124 124),Z1029,Z1029⟩,⟨(R u16 Z1637 16),(zp false [3,51] [40] 1 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk113.1.2.1.1.1,(R (zp false [9,27,57] [] 0 0 (by decide)) u58 58),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z328,(zb 61 4 (by decide)),Z328,Z328⟩,⟨Z1156,(zp true [14,35,38] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨Z1867,(R (zp false [3,20,57] [] 0 0 (by decide)) u58 58),Z1867,Z1867⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [17,33,57] [] 0 0 (by decide)) u58 58),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R u76 Z500 76),(zp true [21,41] [32] 0 1 (by decide)),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u26 Z1324 26),(zp true [21,26,28] [] 0 0 (by decide)),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2049,(R (zp false [5,18,27] [] 0 0 (by decide)) u70 70),Z2049,Z2049⟩,⟨Z3061,(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),Z3061,Z3061⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [41,47] [16] 1 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1507,(zp true [26,35,38] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk43.2.1.2.2.2.1,(zp false [6,17,29] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3388,(R (zp false [23,29,53] [] 0 0 (by decide)) u88 88),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z160,(zb 42 0 (by decide)),(zp false [29,30,54] [] 0 0 (by decide)),Z160⟩,⟨Z1071,(zp true [14,19,21] [] 0 0 (by decide)),Z1071,Z1071⟩,⟨(R (R Z1675 u80 80) u88 88),(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z347,(zp true [7,47] [32] 0 1 (by decide)),Z347,Z347⟩,⟨Z1188,(zp true [19,21,35] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨bk45.1.1.2.2.2.1,(zp false [3,29,30] [] 0 0 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨(R u127 (R u120 Z2815 120) 127),(zp false [18,20,29] [] 0 0 (by decide)),(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨(R u76 Z605 76),(zp true [26,38] [32] 0 1 (by decide)),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1391,(zp true [21,31,41] [] 0 0 (by decide)),Z1391,Z1391⟩,⟨(R u120 Z2085 120),(R (R (zp false [5,20,57] [] 0 0 (by decide)) u58 58) u70 70),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u62 Z3173 62),(zp false [20,27,33] [] 0 0 (by decide)),(R u62 Z3173 62),(R u62 Z3173 62)⟩⟩,⟨⟨(R Z933 u90 90),(zp true [7,14,47] [] 0 0 (by decide)),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u62 (R u26 Z1532 26) 62),(zp true [28,35,37] [] 0 0 (by decide)),(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨bk109.1.2.2.2.1,(zp false [6,27,39] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3505,(R (R (zp false [23,39,57] [] 0 0 (by decide)) u58 58) u88 88),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 25 4 (by decide)),(zp false [24,33,51] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z989,(zp true [7,21,47] [] 0 0 (by decide)),Z989,Z989⟩,⟨(R Z1597 u63 63),(zp true [31,37,47] [] 0 0 (by decide)),(R Z1597 u63 63),(R Z1597 u63 63)⟩,⟨bk109.2.1.2.2.1,(R (zp false [9,17,23] [] 0 0 (by decide)) u88 88),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩⟩,⟨⟨Z194,(zb 51 1 (by decide)),(zp false [29,54,63] [] 0 0 (by decide)),Z194⟩,⟨Z1105,(zp true [14,22,26] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z1778,(R (zp false [3,5,63] [] 0 0 (by decide)) u70 70),Z1778,Z1778⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R u16 Z367 16),(zp true [14,47] [16] 0 0 (by decide)),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1222,(zp true [19,28,47] [] 0 0 (by decide)),Z1222,Z1222⟩,⟨Z1965,(zp false [3,54,63] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨(R u120 (R Z2888 u88 88) 120),(zp false [18,27,53] [] 0 0 (by decide)),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [28,59] [32] 0 1 (by decide)) u124 124),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R u26 Z1424 26),(zp true [22,26,47] [] 0 0 (by decide)),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨Z2197,(R (zp false [5,27,51] [] 0 0 (by decide)) u70 70),Z2197,Z2197⟩,⟨(R u62 Z3276 62),(R (zp false [20,39,57] [] 0 0 (by decide)) u58 58),(R u62 Z3276 62),(R u62 Z3276 62)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 31 2 (by decide)),(zp false [27,29,53] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨Z1005,(R (zp true [7,26,59] [] 0 0 (by decide)) u124 124),Z1005,Z1005⟩,⟨(R u127 Z1616 127),(zp true [37,41,47] [] 0 0 (by decide)),(R u127 Z1616 127),(R u127 Z1616 127)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [9,23,39] [] 0 0 (by decide)) u88 88),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨(R Z272 u14 14),(zb 59 1 (by decide)),(zp false [39,51,63] [] 0 0 (by decide)),(R Z272 u14 14)⟩,⟨(R (R Z1144 u70 70) u88 88),(zp true [14,28,37] [] 0 0 (by decide)),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z1837,(R (zp false [3,17,57] [] 0 0 (by decide)) u58 58),Z1837,Z1837⟩,⟨Z2681,(zp false [17,27,51] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [19,59] [32] 0 1 (by decide)) u124 124),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R Z1304 u90 90),(zp true [19,38,47] [] 0 0 (by decide)),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2020,(R (R (zp false [5,17,23] [] 0 0 (by decide)) u70 70) u88 88),Z2020,Z2020⟩,⟨(R (R Z2997 u90 90) u126 126),(R (zp false [18,33,57] [] 0 0 (by decide)) u58 58),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(zp true [35,47] [32] 0 1 (by decide)),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1488,(zp true [26,28,31] [] 0 0 (by decide)),Z1488,Z1488⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [5,33,63] [] 0 0 (by decide)) u70 70),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3328,(R (zp false [23,27,30] [] 0 0 (by decide)) u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zb 37 4 (by decide)),(R (zp false [27,51,57] [] 0 0 (by decide)) u58 58),bk1.2.1.1.1.2.1⟩,⟨(R Z1036 u88 88),(zp true [7,35,47] [] 0 0 (by decide)),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u16 Z1642 16),(R (zp false [5,63] [46] 0 0 (by decide)) u70 70),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [9,30,57] [] 0 0 (by decide)) u58 58),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z332,(zp true [7,14] [32] 0 1 (by decide)),Z332,Z332⟩,⟨Z1160,(zp true [14,37,38] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z1876,(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),Z1876,Z1876⟩,⟨(R u62 Z2743 62),(R (zp false [17,39,57] [] 0 0 (by decide)) u58 58),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (zp true [21,59] [32] 0 1 (by decide)) u124 124),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R (R u26 Z1333 26) u58 58),(zp true [21,26,47] [] 0 0 (by decide)),(R (R u26 Z1333 26) u58 58),(R (R u26 Z1333 26) u58 58)⟩,⟨Z2054,(R (zp false [5,18,54] [] 0 0 (by decide)) u70 70),Z2054,Z2054⟩,⟨(R Z3075 u58 58),(R (zp false [20,23,33] [] 0 0 (by decide)) u88 88),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [47,59] [16] 1 0 (by decide)) u124 124),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1514,(zp true [26,37,47] [] 0 0 (by decide)),Z1514,Z1514⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [6,18,57] [] 0 0 (by decide)) u58 58),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3465,(R (zp false [23,30,33] [] 0 0 (by decide)) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(zb 44 0 (by decide)),(zp false [29,33,51] [] 0 0 (by decide)),(R Z166 u12 12)⟩,⟨Z1083,(zp true [14,19,31] [] 0 0 (by decide)),Z1083,Z1083⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (zp false [27,57] [40] 1 0 (by decide)) u58 58),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk113.1.2.2.1.2.2,(zp false [17,18,51] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z351,(zp true [14,21] [16] 1 0 (by decide)),Z351,Z351⟩,⟨Z1192,(zp true [19,21,47] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨bk109.1.1.2.1.2,(zp false [3,29,53] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R u127 (R u120 Z2821 120) 127),(zp false [18,20,63] [] 0 0 (by decide)),(R u127 (R u120 Z2821 120) 127),(R u127 (R u120 Z2821 120) 127)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(zp true [26,47] [32] 0 1 (by decide)),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1397,(zp true [21,35,38] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨Z2090,(R (R (zp false [5,23,29] [] 0 0 (by decide)) u70 70) u88 88),Z2090,Z2090⟩,⟨(R u62 Z3182 62),(zp false [20,27,63] [] 0 0 (by decide)),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z958,(zp true [7,19,26] [] 0 0 (by decide)),Z958,Z958⟩,⟨(R u78 Z1548 78),(R (zp true [28,35,59] [] 0 0 (by decide)) u124 124),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨bk109.1.2.2.1.1,(zp false [6,29,33] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3519,(R (zp false [23,51,63] [] 0 0 (by decide)) u88 88),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 26 2 (by decide)),(zp false [24,39,63] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z993,(zp true [7,22,31] [] 0 0 (by decide)),Z993,Z993⟩,⟨(R u127 Z1602 127),(R (zp true [31,38,59] [] 0 0 (by decide)) u124 124),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [9,17,33] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨bk1.2.2.2.1.1,(zb 53 0 (by decide)),(zp false [30,51,63] [] 0 0 (by decide)),bk1.2.2.2.1.1⟩,⟨Z1109,(zp true [14,22,37] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨Z1782,(zp false [3,6,24] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨Z2648,(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),Z2648,Z2648⟩⟩,⟨⟨(R u16 Z371 16),(R (zp true [14,59] [16] 1 0 (by decide)) u124 124),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R Z1226 u56 56),(zp true [19,31,38] [] 0 0 (by decide)),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z1981,(R (zp false [5,6,29] [] 0 0 (by decide)) u70 70),Z1981,Z1981⟩,⟨(R u120 (R Z2892 u88 88) 120),(zp false [18,29,30] [] 0 0 (by decide)),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(zp true [31,38] [32] 0 1 (by decide)),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1444,(zp true [22,31,37] [] 0 0 (by decide)),Z1444,Z1444⟩,⟨Z2203,(R (zp false [5,27,63] [] 0 0 (by decide)) u70 70),Z2203,Z2203⟩,⟨(R u127 (R u120 Z3298 120) 127),(zp false [20,51,63] [] 0 0 (by decide)),(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 33 1 (by decide)),(R (zp false [27,30,57] [] 0 0 (by decide)) u58 58),bk1.1.2.1.1.2.1⟩,⟨Z1009,(zp true [7,28,41] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z1625,(R (zp true [38,41,59] [] 0 0 (by decide)) u124 124),Z1625,Z1625⟩,⟨bk113.1.1.1.2.2.1,(zp false [9,24,29] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z308,(zb 59 4 (by decide)),(R (zp false [39,57,63] [] 0 0 (by decide)) u58 58),Z308⟩,⟨Z1148,(R (zp true [14,28,59] [] 0 0 (by decide)) u124 124),Z1148,Z1148⟩,⟨Z1853,(zp false [3,18,29] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨bk49.2.1.2.2.1,(zp false [17,27,63] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨Z459,(zp true [21,28] [32] 0 1 (by decide)),Z459,Z459⟩,⟨(R u26 Z1309 26),(R (zp true [19,47,59] [] 0 0 (by decide)) u124 124),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2035,(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),Z2035,Z2035⟩,⟨bk43.2.2.2.1.2.2,(zp false [18,39,63] [] 0 0 (by decide)),bk43.2.2.2.1.2.2,bk43.2.2.2.1.2.2⟩⟩,⟨⟨(R u16 Z785 16),(zp true [37,41] [32] 0 1 (by decide)),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1494,(zp true [26,28,47] [] 0 0 (by decide)),Z1494,Z1494⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [5,39,63] [] 0 0 (by decide)) u70 70),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3353,(R (zp false [23,27,53] [] 0 0 (by decide)) u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 38 3 (by decide)),(zp false [27,53,63] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨(R Z1041 u88 88),(zp true [7,37,47] [] 0 0 (by decide)),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1647,(zp false [17,54] [40] 1 0 (by decide)),Z1647,Z1647⟩,⟨bk49.1.2.1.2.2.2,(zp false [9,39,54] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z336,(zp true [7,28] [16] 1 0 (by decide)),Z336,Z336⟩,⟨Z1164,(zp true [14,38,47] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z1884,(zp false [3,24,39] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨(R u120 Z2763 120),(zp false [17,51,63] [] 0 0 (by decide)),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [26,28] [16] 1 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1381,(zp true [21,28,37] [] 0 0 (by decide)),Z1381,Z1381⟩,⟨Z2062,(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),Z2062,Z2062⟩,⟨(R u62 bk45.2.2.2.1.2.2 62),(R (R (zp false [20,23,57] [] 0 0 (by decide)) u58 58) u88 88),(R u62 bk45.2.2.2.1.2.2 62),(R u62 bk45.2.2.2.1.2.2 62)⟩⟩,⟨⟨(R u26 Z898 26),(zp true [7,14,22] [] 0 0 (by decide)),(R u26 Z898 26),(R u26 Z898 26)⟩,⟨Z1518,(R (zp true [26,41,59] [] 0 0 (by decide)) u124 124),Z1518,Z1518⟩,⟨(R u107 (R u76 Z2277 76) 107),(R (zp false [6,20,57] [] 0 0 (by decide)) u58 58),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z3489,(R (zp false [23,30,63] [] 0 0 (by decide)) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),(m.conC 4 (by decide)),(zp false [29,33,63] [] 0 0 (by decide)),(R u76 Z175 76)⟩,⟨Z1093,(zp true [14,19,47] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨Z1731,(R (zp false [29,57] [40] 1 0 (by decide)) u58 58),Z1731,Z1731⟩,⟨Z2574,(zp false [17,20,24] [] 0 0 (by decide)),Z2574,Z2574⟩⟩,⟨⟨(R u16 Z355 16),(zp true [14,26] [16] 1 0 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R Z1198 u88 88),(zp true [19,22,47] [] 0 0 (by decide)),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1939,(zp false [3,30,63] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨(R u127 Z2831 127),(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),(zp true [28,31] [32] 0 1 (by decide)),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨Z1407,(zp true [21,37,38] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨(R u120 Z2095 120),(R (R (zp false [5,23,51] [] 0 0 (by decide)) u70 70) u88 88),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R u127 Z3241 127),(zp false [20,29,51] [] 0 0 (by decide)),(R u127 Z3241 127),(R u127 Z3241 127)⟩⟩,⟨⟨Z968,(zp true [7,19,38] [] 0 0 (by decide)),Z968,Z968⟩,⟨Z1572,(R (zp true [28,37,59] [] 0 0 (by decide)) u124 124),Z1572,Z1572⟩,⟨bk109.2.1.2.1.1,(zp false [6,29,54] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3540,(R (zp false [23,54,63] [] 0 0 (by decide)) u88 88),Z3540,Z3540⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
