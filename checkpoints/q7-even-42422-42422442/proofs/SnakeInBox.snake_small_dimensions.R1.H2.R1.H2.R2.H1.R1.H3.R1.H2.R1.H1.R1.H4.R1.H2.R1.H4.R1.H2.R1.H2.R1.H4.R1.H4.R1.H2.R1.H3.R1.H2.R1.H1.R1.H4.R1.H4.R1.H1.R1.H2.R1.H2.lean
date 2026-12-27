import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s24282 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878301993096364056) (lf 57349) (lf 57349)) (node (lf 11611185285) (lf 1116987273641295900) (lf 11611185285) (lf 11611185285)) (node (lf 57729259986953) (lf 127557509644336) (lf 57729259986953) (lf 57729259986953)) (node (lf 8523800631) (lf 104457765879864) (lf 8523800631) (lf 8523800631))) (node (node (lf 684626317392527492) (lf 927848737836482614) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 24741897609229) (lf 7822347315643144585246) (lf 24741897609229) (lf 24741897609229)) (node (lf 679959) (lf 8560054936911655288840) (lf 679959) (lf 679959)) (lf 3547567)) (node (node (lf 10035389073414974177288) (lf 711647910793822224) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16376021140) (lf 7822284278442500816950) (lf 16376021140) (lf 16376021140)) (node (lf 1892581) (lf 936825693676109836) (lf 1892581) (lf 1892581)) (lf 3277107)) (node (node (lf 720660063086346376) (lf 6346436649659320827928) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 69823350956063) (lf 76971384438796) (lf 69823350956063) (lf 69823350956063)) (node (lf 16846266603) (lf 1062939679261065252) (lf 16846266603) (lf 16846266603)) (lf 3244397))) (node (node (node (lf 1597579) (lf 100066497314844) (lf 1597579) (lf 1597579)) (node (lf 1384489) (lf 927847081589604380) (lf 1384489) (lf 1384489)) (node (lf 7315529741) (lf 134154579509304) (lf 7315529741) (lf 7315529741)) (node (lf 8121032761) (lf 1071971067906097212) (lf 8121032761) (lf 8121032761))) (node (node (lf 11476885643) (lf 107215269199936) (lf 11476885643) (lf 11476885643)) (node (lf 130303739125925) (lf 819747495990444072) (lf 130303739125925) (lf 130303739125925)) (node (lf 5973385241) (lf 7231979435594699227144) (lf 5973385241) (lf 5973385241)) (lf 3178773)) (node (node (lf 1543675923) (lf 7600833256674315042832) (lf 1543675923) (lf 1543675923)) (node (lf 1107989974220062870) (lf 1116994970222919738) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 7852564517) (lf 1044912086343712780) (lf 7852564517) (lf 7852564517)) (lf 3375425)) (node (node (lf 12550627467) (lf 6863008534118911098904) (lf 12550627467) (lf 12550627467)) (node (lf 105015911309471) (lf 950349691261059092) (lf 105015911309471) (lf 105015911309471)) (node (lf 69826438291535) (lf 765703200144965670) (lf 69826438291535) (lf 69826438291535)) (lf 3219847))) (node (node (node (lf 10000343173) (lf 878296495940796446) (lf 10000343173) (lf 10000343173)) (node (lf 57727112224777) (lf 6862945487022662680606) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436465225) (lf 6051162634893771505672) (lf 5436465225) (lf 5436465225)) (lf 17114816747)) (node (node (lf 94567664820362) (lf 1144027568137027662) (lf 94567664820362) (lf 94567664820362)) (node (lf 16040583311) (lf 7600878308063751618604) (lf 16040583311) (lf 16040583311)) (node (lf 1007691) (lf 7674512144379207122956) (lf 1007691) (lf 1007691)) (lf 3522845)) (node (node (lf 14295408787) (lf 7600923328666862616592) (lf 14295408787) (lf 14295408787)) (node (lf 34638710399027) (lf 9371900858127027437632) (lf 34638710399027) (lf 34638710399027)) (node (lf 7449927719) (lf 936826793187737614) (lf 7449927719) (lf 7449927719)) (lf 3490125)) (node (node (lf 105014166282383) (lf 1116976278525247512) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738222010417) (lf 950352990869733412) (lf 35738222010417) (lf 35738222010417)) (node (lf 16040960209) (lf 1098971775351783466) (lf 16040960209) (lf 16040960209)) (lf 107212047613968))) (node (node (node (lf 11208302727) (lf 864785697394393132) (lf 11208302727) (lf 11208302727)) (node (lf 10994520700901422022666) (lf 9150404802561591132190) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1744981) (lf 6125057697579801018376) (lf 1744981) (lf 1744981)) (lf 140204511772862)) (node (node (lf 10671480971) (lf 9371630615761105649680) (lf 10671480971) (lf 10671480971)) (node (lf 1466419) (lf 954857684640268332) (lf 1466419) (lf 1466419)) (node (lf 778271) (lf 747674507178983436) (lf 778271) (lf 778271)) (lf 3260711)) (node (node (lf 12282175639) (lf 819738698689249304) (lf 12282175639) (lf 12282175639)) (node (lf 1126004372998078618) (lf 950349690455752712) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13282196222757233557544) (lf 129753110380604) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3359067)) (node (node (lf 319523) (lf 1144001175226662940) (lf 319523) (lf 319523)) (node (lf 1613893) (lf 1044951123167608870) (lf 1613893) (lf 1613893)) (node (lf 1675405039932047444) (lf 107756703416368) (lf 1675405039932047444) (lf 1675405039932047444)) (lf 927848735286345744)))) (node (node (node (node (lf 155659) (lf 927848735823216664) (lf 155659) (lf 155659)) (node (lf 10846928731713944436742) (lf 100060390408220) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 57729796874249) (lf 950363986925699122) (lf 57729796874249) (lf 57729796874249)) (node (lf 16712130743) (lf 129749620326456) (lf 16712130743) (lf 16712130743))) (node (node (lf 756688309946753156) (lf 1144014369366392867) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 59926403964941) (lf 9371900839435329765406) (lf 59926403964941) (lf 59926403964941)) (node (lf 1777863) (lf 936823494652854280) (lf 1777863) (lf 1777863)) (lf 3293449)) (node (node (lf 79724190736521) (lf 9371657637358869921808) (lf 79724190736521) (lf 79724190736521)) (node (lf 34638441930803) (lf 1144014369366540342) (lf 34638441930803) (lf 34638441930803)) (node (lf 1892547) (lf 1098955282677366796) (lf 1892547) (lf 1892547)) (lf 3178809)) (node (node (lf 972865490711134344) (lf 756688305114120216) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 69823216672799) (lf 76972189777932) (lf 69823216672799) (lf 69823216672799)) (node (lf 16846250155) (lf 882795691481989156) (lf 16846250155) (lf 16846250155)) (lf 3285391))) (node (node (node (lf 1089541) (lf 105564055535644) (lf 1089541) (lf 1089541)) (node (lf 57727112241189) (lf 113254932742172) (lf 57727112241189) (lf 57727112241189)) (node (lf 12249124504285802479628) (lf 127557509644348) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 136905708437720) (lf 1099008059235991612) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1946263563) (lf 1116998271643877440) (lf 1946263563) (lf 1946263563)) (node (lf 129753983303844) (lf 864783492264230952) (lf 129753983303844) (lf 129753983303844)) (node (lf 1777877) (lf 8707800026287440527368) (lf 1777877) (lf 1777877)) (lf 3293461)) (node (node (lf 12013707411) (lf 6863008529720864587792) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023607) (lf 9371873833230728282170) (lf 66524816023607) (lf 66524816023607)) (node (lf 15638241477) (lf 7231979437793722482700) (lf 15638241477) (lf 15638241477)) (lf 3506497)) (node (node (lf 10478164980977407000588) (lf 9150404799263056248856) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 140200551866527) (lf 116008409301012) (lf 140200551866527) (lf 140200551866527)) (node (lf 1958123) (lf 1044926379994775590) (lf 1958123) (lf 1958123)) (lf 3506559))) (node (node (node (lf 11074117765) (lf 107212987498526) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999369) (lf 6862963501421172195358) (lf 57728185999369) (lf 57728185999369)) (node (lf 1712335) (lf 630578718649188360) (lf 1712335) (lf 1712335)) (lf 16846332141)) (node (node (lf 17043571204107) (lf 1144030866671910996) (lf 17043571204107) (lf 17043571204107)) (node (lf 130854635782286) (lf 7084387488397454164012) (lf 130854635782286) (lf 130854635782286)) (node (lf 1728715) (lf 87970325921804) (lf 1728715) (lf 1728715)) (lf 3473695)) (node (node (lf 14295408773) (lf 954842291477479440) (lf 14295408773) (lf 14295408773)) (node (lf 32439015923739) (lf 1144027563506122824) (lf 32439015923739) (lf 32439015923739)) (node (lf 15638257863) (lf 765693304540315668) (lf 15638257863) (lf 15638257863)) (lf 3457359)) (node (node (lf 855771900802154638) (lf 9371873814539030609944) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 11806208975238779568176) (lf 950363985986175012) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 130857723298000) (lf 936842186350624810) (lf 130857723298000) (lf 130857723298000)) (lf 878296495001272336))) (node (node (node (lf 1122313) (lf 927836092177694764) (lf 1122313) (lf 1122313)) (node (lf 12550774955) (lf 7600896314765679738910) (lf 12550774955) (lf 12550774955)) (node (lf 102762974726248130400632852) (lf 7231862342004387381256) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 25770836032)) (node (node (lf 1187857) (lf 819734300642738192) (lf 1187857) (lf 1187857)) (node (lf 11289920815357025861650) (lf 9150512896649229615148) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1769632) (lf 765688906225369100) (lf 1769632) (lf 1769632)) (lf 3244331)) (node (node (lf 6715326495144419672198) (lf 927825091356753944) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35738222026781) (lf 74772361183240) (lf 35738222026781) (lf 35738222026781)) (node (lf 16712016101) (lf 747687702123823140) (lf 16712016101) (lf 16712016101)) (lf 3318163)) (node (node (lf 1368227) (lf 864783491727163420) (lf 1368227) (lf 1368227)) (node (lf 5704818693) (lf 116009885630506) (lf 5704818693) (lf 5704818693)) (node (lf 16712114405) (lf 134148203708464) (lf 16712114405) (lf 16712114405)) (lf 1116982327450206224)))) (node (node (node (node (lf 1204357) (lf 1116976278525206552) (lf 1204357) (lf 1204357)) (node (lf 12282306727) (lf 1144014369366392860) (lf 12282306727) (lf 12282306727)) (node (lf 99135754527527676485861384) (lf 1071972721737187378) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 17114783927) (lf 936853181466918972) (lf 17114783927) (lf 17114783927))) (node (node (lf 2885804043) (lf 878307492936286266) (lf 2885804043) (lf 2885804043)) (node (lf 33538393350157) (lf 7084324435803647606824) (lf 33538393350157) (lf 33538393350157)) (node (lf 2023635) (lf 74770817679368) (lf 2023635) (lf 2023635)) (lf 3244301)) (node (node (lf 114908697059465) (lf 7084306408210998558736) (lf 114908697059465) (lf 114908697059465)) (node (lf 93696104730989123407855638) (lf 9150539923744552026166) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7315726437) (lf 882782497342423052) (lf 7315726437) (lf 7315726437)) (lf 3359035)) (node (node (lf 1946378259) (lf 6715389545532692463640) (lf 1946378259) (lf 1946378259)) (node (lf 140200686117051) (lf 1062965519932293132) (lf 140200686117051) (lf 140200686117051)) (node (lf 1639370194860933164) (lf 7674728330355460833316) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3252619))) (node (node (node (lf 4630585349) (lf 113262784528412) (lf 4630585349) (lf 4630585349)) (node (lf 31338833174537) (lf 954876376337989660) (lf 31338833174537) (lf 31338833174537)) (node (lf 100949364644900102929465358) (lf 1044951124778221630) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2056315)) (node (node (lf 1946263557) (lf 113262784528456) (lf 1946263557) (lf 1946263557)) (node (lf 11476983951) (lf 9371810772940340330536) (lf 11476983951) (lf 11476983951)) (node (lf 1777817) (lf 639588116121894924) (lf 1777817) (lf 1777817)) (lf 3473689)) (node (node (lf 46731190509587) (lf 7822239221555506102288) (lf 46731190509587) (lf 46731190509587)) (node (lf 35737953443865) (lf 927847081589669952) (lf 35737953443865) (lf 35737953443865)) (node (lf 15906676901) (lf 8707800028486463782924) (lf 15906676901) (lf 15906676901)) (lf 3408201)) (node (node (lf 10478164998020038557708) (lf 7822257240352062128152) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 17114325151) (lf 950373880517230612) (lf 17114325151) (lf 17114325151)) (node (lf 17114718415) (lf 1062940778772791334) (lf 17114718415) (lf 17114718415)) (lf 3277185))) (node (node (node (lf 13221798021) (lf 1116979577059827742) (lf 13221798021) (lf 13221798021)) (node (lf 128104447385737) (lf 7822194193255813709854) (lf 128104447385737) (lf 128104447385737)) (node (lf 696403) (lf 720654014831771656) (lf 696403) (lf 696403)) (lf 16779215084)) (node (node (lf 43432789811215) (lf 6346364587667236257808) (lf 43432789811215) (lf 43432789811215)) (node (lf 35737416605713) (lf 9150422824656682041388) (lf 35737416605713) (lf 35737416605713)) (node (lf 1663131) (lf 738667307924226060) (lf 1663131) (lf 1663131)) (lf 3195173)) (node (node (lf 2080579607) (lf 9150512881256066826256) (lf 2080579607) (lf 2080579607)) (node (lf 94905178124557991190806554) (lf 9150539936938691559502) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15503777959) (lf 1062930883168141332) (lf 15503777959) (lf 15503777959)) (lf 3424597)) (node (node (lf 10805829777) (lf 756691601501437980) (lf 10805829777) (lf 10805829777)) (node (lf 12953567392) (lf 1062965521542905892) (lf 12953567392) (lf 12953567392)) (node (lf 7852679219) (lf 7674728333653995716650) (lf 7852679219) (lf 7852679219)) (lf 837748700024881168))) (node (node (node (lf 40133852274697) (lf 954857684640227372) (lf 40133852274697) (lf 40133852274697)) (node (lf 15772115115) (lf 864777994706092062) (lf 15772115115) (lf 15772115115)) (node (lf 1098997070630109380) (lf 747672308155727880) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3219847)) (node (node (lf 26939175854089) (lf 927820693310242832) (lf 26939175854089) (lf 26939175854089)) (node (lf 16308986035) (lf 9372062976718496792620) (lf 16308986035) (lf 16308986035)) (node (lf 876645) (lf 8707628891700623392780) (lf 876645) (lf 876645)) (lf 3178801)) (node (node (lf 31337759285257) (lf 6198817661073102192664) (lf 31337759285257) (lf 31337759285257)) (node (lf 1423172670715281452) (lf 950363984107126792) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1117020816129425576) (lf 7674611236765148987428) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3309923)) (node (node (lf 10773096719422698307588) (lf 1116985074618007580) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1026937276495052932) (lf 950363986388828202) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16712114389) (lf 1062957271447273520) (lf 16712114389) (lf 16712114389)) (lf 1143993478645571600)))) (node (node (node (node (lf 1204359) (lf 107212987154460) (lf 1204359) (lf 1204359)) (node (lf 12282290311) (lf 954865381221548060) (lf 12282290311) (lf 12282290311)) (node (lf 1053955576127045770) (lf 116012436029496) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 66528440393785) (lf 1062957271447273532) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 13624254603) (lf 1116994973108994106) (lf 13624254603) (lf 13624254603)) (node (lf 59927477723173) (lf 9150359772062875484200) (lf 59927477723173) (lf 59927477723173)) (node (lf 1108004269683425430) (lf 936823494652952584) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3408145)) (node (node (lf 114909770817673) (lf 6715389541134645952528) (lf 114909770817673) (lf 114909770817673)) (node (lf 855784546461073558) (lf 7822284280641524072506) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 7852630117) (lf 1098955282677432332) (lf 7852630117) (lf 7852630117)) (lf 3195197)) (node (node (lf 10671579283) (lf 7600833261072361553944) (lf 10671579283) (lf 10671579283)) (node (lf 12953575583) (lf 950357387439915022) (lf 12953575583) (lf 12953575583)) (node (lf 1941677) (lf 8707800041680603316260) (lf 1941677) (lf 1941677)) (lf 3449251))) (node (node (node (lf 2483200005) (lf 136352529055772) (lf 2483200005) (lf 2483200005)) (node (lf 26940786647049) (lf 1144030862041055260) (lf 26940786647049) (lf 26940786647049)) (node (lf 936862535504150670) (lf 1071972723750453328) (lf 936862535504150670) (lf 936862535504150670)) (lf 2056435)) (node (node (lf 95117487743109) (lf 954876381639639118) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040419471) (lf 9371900844932887904296) (lf 16040419471) (lf 16040419471)) (node (lf 1007709) (lf 6272559594774731063308) (lf 1007709) (lf 1007709)) (lf 3391773)) (node (node (lf 10182728842672787832836) (lf 7822257235954015617040) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11511056563710617518104) (lf 7822347334334842257472) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1892455) (lf 9003074034455920082956) (lf 1892455) (lf 1892455)) (lf 3375437)) (node (node (lf 10551960982613777399822) (lf 7822284261949826400280) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592317) (lf 1098994317488193556) (lf 4362592317) (lf 4362592317)) (node (lf 17114718443) (lf 882798990016774186) (lf 17114718443) (lf 17114718443)) (lf 684626312694005776))) (node (node (node (lf 2617319431) (lf 1144021518340046878) (lf 2617319431) (lf 2617319431)) (node (lf 1044928033423917192) (lf 7084369466302363254814) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1745107) (lf 7674512142180183867400) (lf 1745107) (lf 1745107)) (lf 8523800687)) (node (node (lf 9731956871) (lf 684626313029550096) (lf 9731956871) (lf 9731956871)) (node (lf 1369121227708629008) (lf 7822284272944942678060) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 6241820701) (lf 7674584201973245181964) (lf 6241820701) (lf 6241820701)) (lf 3326245)) (node (node (lf 3691241495) (lf 9372062961325334003728) (lf 3691241495) (lf 3691241495)) (node (lf 102816351084699) (lf 630578720192692232) (lf 102816351084699) (lf 102816351084699)) (node (lf 66527500509225) (lf 1062939682751217700) (lf 66527500509225) (lf 66527500509225)) (lf 3408215)) (node (node (lf 12953329817) (lf 864777994168942620) (lf 12953329817) (lf 12953329817)) (node (lf 581699) (lf 116009617260582) (lf 581699) (lf 581699)) (node (lf 9224480056519836713138) (lf 107756703383600) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 864770297789153296))) (node (node (node (lf 79791760605864921497911300) (lf 1144021519279570988) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 33538393350187) (lf 9371810767442782191646) (lf 33538393350187) (lf 33538393350187)) (node (lf 1098995421161226388) (lf 765686706665242632) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3293443)) (node (node (lf 44531361882121) (lf 6198817656675055681552) (lf 44531361882121) (lf 44531361882121)) (node (lf 16443138197) (lf 9150422830154240180278) (lf 16443138197) (lf 16443138197)) (node (lf 942183) (lf 76969572433932) (lf 942183) (lf 942183)) (lf 3326257)) (node (node (lf 84628054252196339615170568) (lf 7600770210677578252312) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35738356244511) (lf 87970326142988) (lf 35738356244511) (lf 35738356244511)) (node (lf 7449960523) (lf 90163980402724) (lf 7449960523) (lf 7449960523)) (lf 3309929)) (node (node (lf 10773348923200854310916) (lf 864785690750451740) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15503843527) (lf 1071972721200316458) (lf 15503843527) (lf 15503843527)) (node (lf 2023543) (lf 1062977062656868400) (lf 2023543) (lf 2023543)) (lf 756694357796782104))))) (node (node (node (node (node (lf 90117) (lf 878304192119652376) (lf 90117) (lf 90117)) (node (lf 15369347237) (lf 1144008871808172060) (lf 15369347237) (lf 15369347237)) (node (lf 57729796874309) (lf 129756532932656) (lf 57729796874309) (lf 57729796874309)) (node (lf 16712130803) (lf 107756703416376) (lf 16712130803) (lf 16712130803))) (node (node (lf 756683911430455428) (lf 954870335600754742) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 59926403964965) (lf 9150512888952648220702) (lf 59926403964965) (lf 59926403964965)) (node (lf 581655) (lf 74770549178376) (lf 581655) (lf 581655)) (lf 3178761)) (node (node (lf 10035389090457605750796) (lf 7600770206279531741200) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 134152365310100) (lf 9150449851752004452406) (lf 134152365310100) (lf 134152365310100)) (node (lf 1876131) (lf 1044912086343614476) (lf 1876131) (lf 1876131)) (lf 3309875)) (node (node (lf 7969714099905612644488) (lf 6715371531134182948888) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 34638576148511) (lf 116007872430092) (lf 34638576148511) (lf 34638576148511)) (node (lf 15906726091) (lf 90163980468260) (lf 15906726091) (lf 15906726091)) (lf 3260781))) (node (node (node (lf 1335443) (lf 107214597963804) (lf 1335443) (lf 1335443)) (node (lf 26940786663461) (lf 954868679756480540) (lf 26940786663461) (lf 26940786663461)) (node (lf 7315431437) (lf 116011227922492) (lf 7315431437) (lf 7315431437)) (node (lf 113643491687329514818043960) (lf 1062977062656868412) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 13624500363) (lf 927848738507571264) (lf 13624500363) (lf 13624500363)) (node (lf 130303739125901) (lf 7822239234749645635624) (lf 130303739125901) (lf 130303739125901)) (node (lf 8120901705) (lf 7674701293364533772296) (lf 8120901705) (lf 8120901705)) (lf 3195157)) (node (node (lf 3422724115) (lf 7822194185559232315408) (lf 3422724115) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 1144016568389795898) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6778560549) (lf 1062926485121630220) (lf 6778560549) (lf 6778560549)) (lf 3408193)) (node (node (lf 837756402512576650) (lf 7084369463003828371480) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 140200551866551) (lf 950350790772703252) (lf 140200551866551) (lf 140200551866551)) (node (lf 1648386740300103758) (lf 91263223595046) (lf 1648386740300103758) (lf 1648386740300103758)) (lf 3416479))) (node (node (node (lf 11074084997) (lf 837759151492251678) (lf 11074084997) (lf 11074084997)) (node (lf 31339370061833) (lf 7084306415907579953182) (lf 31339370061833) (lf 31339370061833)) (node (lf 5436465169) (lf 6272523563778688778248) (lf 5436465169) (lf 5436465169)) (lf 17114816699)) (node (node (lf 94567463469188) (lf 1117009266760155220) (lf 94567463469188) (lf 94567463469188)) (node (lf 104465014505614) (lf 7822239236948668891180) (lf 104465014505614) (lf 104465014505614)) (node (lf 614427) (lf 8707529812508821061644) (lf 614427) (lf 614427)) (lf 3359007)) (node (node (lf 10268876933) (lf 7822284257551779889168) (lf 10268876933) (lf 10268876933)) (node (lf 34638710399019) (lf 9372062987713613070400) (lf 34638710399019) (lf 34638710399019)) (node (lf 6912794663) (lf 1062927584633257998) (lf 6912794663) (lf 6912794663)) (lf 3359055)) (node (node (lf 720663361889681550) (lf 1143997876692123672) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 4362575929) (lf 116009482977316) (lf 4362575929) (lf 4362575929)) (node (lf 16040927441) (lf 93462515351594) (lf 16040927441) (lf 16040927441)) (lf 711647910458277904))) (node (node (node (lf 10134610055) (lf 878307491996762156) (lf 10134610055) (lf 10134610055)) (node (lf 10994736881380184383522) (lf 9371765731446508404766) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 64327135043605) (lf 6272631650169745866760) (lf 64327135043605) (lf 64327135043605)) (lf 140204511707326)) (node (node (lf 10671480967) (lf 711647907975233552) (lf 10671480967) (lf 10671480967)) (node (lf 11289668611578869858322) (lf 1116987273641525292) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 14564335777) (lf 747674507984289804) (lf 14564335777) (lf 14564335777)) (lf 3326247)) (node (node (lf 10671546515) (lf 837753097467166744) (lf 10671546515) (lf 10671546515)) (node (lf 1126004372998013082) (lf 950350789967396872) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16712016103) (lf 6272640672762163413028) (lf 16712016103) (lf 16712016103)) (lf 3391835)) (node (node (lf 352291) (lf 774711497837576220) (lf 352291) (lf 352291)) (node (lf 5704851525) (lf 1062965521677123622) (lf 5704851525) (lf 5704851525)) (node (lf 16712114419) (lf 114354578489392) (lf 16712114419) (lf 16712114419)) (lf 954852740864573456)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954852741401444376) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144912192706764834) (lf 927841584031383580) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 99135754527527676485877828) (lf 950373882530496562) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 17114783987) (lf 134148203708472) (lf 17114783987) (lf 17114783987))) (node (node (lf 1138699) (lf 1144014369366499382) (lf 1138699) (lf 1138699)) (node (lf 33538393350181) (lf 9372062969021915398174) (lf 33538393350181) (lf 33538393350181)) (node (lf 2023641) (lf 1044909887320358920) (lf 2023641) (lf 2023641)) (lf 3326217)) (node (node (lf 88520417992845) (lf 6346436645261274316816) (lf 88520417992845) (lf 88520417992845)) (node (lf 31339772796967) (lf 7822347328837284118582) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990891) (lf 801717703512834060) (lf 1990891) (lf 1990891)) (lf 3211577)) (node (node (lf 972865490711117960) (lf 7822176175558769311768) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 106115691405495) (lf 882782498349154316) (lf 106115691405495) (lf 106115691405495)) (node (lf 15772246187) (lf 936838887815741476) (lf 15772246187) (lf 15772246187)) (lf 3482023))) (node (node (node (lf 872488965) (lf 107215269134364) (lf 872488965) (lf 872488965)) (node (lf 31339370061863) (lf 116553870278684) (lf 31339370061863) (lf 31339370061863)) (node (lf 12249124504285802430476) (lf 129756532932668) (lf 12249124504285802430476) (lf 12249124504285802430476)) (lf 1121531563521933528)) (node (node (lf 24740957921293) (lf 1116999922857476160) (lf 24740957921293) (lf 24740957921293)) (node (lf 129753983303820) (lf 7600923341861002149928) (lf 129753983303820) (lf 129753983303820)) (node (lf 16711885013) (lf 8781587002582412951560) (lf 16711885013) (lf 16711885013)) (lf 3375385)) (node (node (lf 7748434236364146507923) (lf 7084369458605781860368) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772715033) (lf 9150539925943575281722) (lf 31339772715033) (lf 31339772715033)) (node (lf 15638241445) (lf 7674728317161321299980) (lf 15638241445) (lf 15638241445)) (lf 3547567)) (node (node (lf 10478164998020038606868) (lf 9371765728147973521432) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12819292319) (lf 116008409333780) (lf 12819292319) (lf 12819292319)) (node (lf 17114718439) (lf 1044926379994841126) (lf 17114718439) (lf 17114718439)) (lf 3539327))) (node (node (node (lf 13221601413) (lf 927848736225869854) (lf 13221601413) (lf 13221601413)) (node (lf 92919941079177) (lf 7084324430306089467934) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027448465) (lf 7231754255613330292744) (lf 14027448465) (lf 14027448465)) (lf 16779215084)) (node (node (lf 43431850270731) (lf 1144050657881211000) (lf 43431850270731) (lf 43431850270731)) (node (lf 130854635749518) (lf 837764093523214380) (lf 130854635749518) (lf 130854635749518)) (node (lf 2056403) (lf 87970325954572) (lf 2056403) (lf 2056403)) (lf 3490079)) (node (node (lf 954846693886673028) (lf 1116971880478736400) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 67623924949035) (lf 1117009263874179144) (lf 67623924949035) (lf 67623924949035)) (node (lf 15638257831) (lf 81367618945044) (lf 15638257831) (lf 15638257831)) (lf 3539279)) (node (node (lf 855771350710796430) (lf 9150539907251877609496) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953567392) (lf 950367284521107492) (lf 12953567392) (lf 12953567392)) (node (lf 15973843152) (lf 1044928579018129450) (lf 15973843152) (lf 15973843152)) (lf 819744752043212816))) (node (node (node (lf 13745036271623) (lf 927848737165393964) (lf 13745036271623) (lf 13745036271623)) (node (lf 11611234443) (lf 7822257243650597011486) (lf 11611234443) (lf 11611234443)) (node (lf 102762974708232082422267924) (lf 7674584199774221926408) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 25770786880)) (node (node (lf 9346855575561) (lf 837748699420655632) (lf 9346855575561) (lf 9346855575561)) (node (lf 12550856883) (lf 9371873825534146887724) (lf 12550856883) (lf 12550856883)) (node (lf 1704096) (lf 765688906493804556) (lf 1704096) (lf 1704096)) (lf 3260715)) (node (node (lf 1253401) (lf 954846689523630104) (lf 1253401) (lf 1253401)) (node (lf 33539064438813) (lf 116007603994632) (lf 33539064438813) (lf 33539064438813)) (node (lf 15638241449) (lf 8560036937906308562980) (lf 15638241449) (lf 15638241449)) (lf 3514795)) (node (node (lf 1400995) (lf 92363808899100) (lf 1400995) (lf 1400995)) (node (lf 125358554259650) (lf 950357389318963242) (lf 125358554259650) (lf 125358554259650)) (node (lf 16712114389) (lf 882809985133166640) (lf 16712114389) (lf 16712114389)) (lf 1116971880478695440)))) (node (node (node (node (lf 1335429) (lf 1116999920173121560) (lf 1335429) (lf 1335429)) (node (lf 11342766215) (lf 864793387331960860) (lf 11342766215) (lf 11342766215)) (node (lf 1663051) (lf 14160461880) (lf 1663051) (lf 1663051)) (node (lf 16577781943) (lf 1062953972912341052) (lf 16577781943) (lf 16577781943))) (node (node (lf 9597722763) (lf 107214866546746) (lf 9597722763) (lf 9597722763)) (node (lf 59927477755949) (lf 774711499716657192) (lf 59927477755949) (lf 59927477755949)) (node (lf 1728663) (lf 936823494652919816) (lf 1728663) (lf 1728663)) (lf 3293453)) (node (node (lf 88520417976457) (lf 7822176171160722800656) (lf 88520417976457) (lf 88520417976457)) (node (lf 93696104703966975552176150) (lf 9371900852629469298742) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 7852597349) (lf 936825693676175372) (lf 7852597349) (lf 7852597349)) (lf 3391803)) (node (node (lf 1946378251) (lf 6862963498122637312024) (lf 1946378251) (lf 1946378251)) (node (lf 12953575607) (lf 950340894765252622) (lf 12953575607) (lf 12953575607)) (node (lf 1941739) (lf 8560172045895129923620) (lf 1941739) (lf 1941739)) (lf 3375481))) (node (node (node (lf 1409392645) (lf 116559171977244) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999399) (lf 1117005965339246620) (lf 57728185999399) (lf 57728185999399)) (node (lf 100949364644900102929432590) (lf 1071972722542493758) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8523833451)) (node (node (lf 3020136461) (lf 116561319460936) (lf 3020136461) (lf 3020136461)) (node (lf 16040419495) (lf 954855485617012776) (lf 16040419495) (lf 16040419495)) (node (lf 16711884953) (lf 639588116927201292) (lf 16711884953) (lf 16711884953)) (lf 3490073)) (node (node (lf 15944596496389) (lf 9150404794865009737744) (lf 15944596496389) (lf 15944596496389)) (node (lf 66524816023593) (lf 954868679756546112) (lf 66524816023593) (lf 66524816023593)) (node (lf 16443547845) (lf 8781587004781436207116) (lf 16443547845) (lf 16443547845)) (lf 3424585)) (node (node (lf 1302559) (lf 9150422813661565763608) (lf 1302559) (lf 1302559)) (node (lf 9371810785588751548574) (lf 1044951121959649300) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 2089199) (lf 801734195516145706) (lf 2089199) (lf 2089199)) (lf 89619861889040))) (node (node (node (lf 7231862348606289805445) (lf 1116982328389730334) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 92919873962120) (lf 9150359766565317345310) (lf 92919873962120) (lf 92919873962120)) (node (lf 680003) (lf 639585917098639368) (lf 680003) (lf 680003)) (lf 1999084)) (node (node (lf 43432789794823) (lf 6715299469142098378768) (lf 43432789794823) (lf 43432789794823)) (node (lf 35737416572945) (lf 9371783753541599313964) (lf 35737416572945) (lf 35737416572945)) (node (lf 2056347) (lf 738667308461096972) (lf 2056347) (lf 2056347)) (lf 3227941)) (node (node (lf 3691192343) (lf 9371873810140984098832) (lf 3691192343) (lf 3691192343)) (node (lf 105015911276715) (lf 9371900865823608832078) (lf 105015911276715) (lf 105015911276715)) (node (lf 9076870068535266164902) (lf 7674728321559367811092) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473749)) (node (node (lf 12953329823) (lf 774706000279355420) (lf 12953329823) (lf 12953329823)) (node (lf 1581216) (lf 1071972720797663268) (lf 1581216) (lf 1581216)) (node (lf 16577896691) (lf 8560172049193664806954) (lf 16577896691) (lf 16577896691)) (lf 878304191582781456))) (node (node (node (lf 40134926016521) (lf 954870334929666092) (lf 40134926016521) (lf 40134926016521)) (node (lf 8633913990596238000266) (lf 7600923336363444011038) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 972894631594852500) (lf 747672308961034248) (lf 972894631594852500) (lf 972894631594852500)) (lf 3227907)) (node (node (lf 44531361898505) (lf 954842291477118992) (lf 44531361898505) (lf 44531361898505)) (node (lf 8929061901273685835922) (lf 7084387493895012302902) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 942181) (lf 8781415867995595816972) (lf 942181) (lf 942181)) (lf 3211569)) (node (node (lf 10330428896601853558792) (lf 6346391613663047041048) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1423172670715166748) (lf 1044951121154342920) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 1925227) (lf 8560054952304818077732) (lf 1925227) (lf 1925227)) (lf 3342691)) (node (node (lf 10773348923201055662114) (lf 1144006672784883740) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1630279) (lf 950367284923760682) (lf 1630279) (lf 1630279)) (node (lf 16443547861) (lf 1044949469739221040) (lf 16443547861) (lf 16443547861)) (lf 1144021517400522768)))) (node (node (node (node (lf 1597575) (lf 92369915805724) (lf 1597575) (lf 1597575)) (node (lf 15503646887) (lf 1116994970222805020) (lf 15503646887) (lf 15503646887)) (node (lf 5436432453) (lf 127557509644344) (lf 5436432453) (lf 5436432453)) (node (lf 8121131113) (lf 1071964470836232252) (lf 8121131113) (lf 8121131113))) (node (node (lf 10403045515) (lf 1116999922454822970) (lf 10403045515) (lf 10403045515)) (node (lf 59926403915789) (lf 9371720700947792756776) (lf 59926403915789) (lf 59926403915789)) (node (lf 1777753) (lf 1044909887320457224) (lf 1777753) (lf 1777753)) (lf 3440913)) (node (node (lf 936828446616682632) (lf 6862963493724590800912) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1107989974220161190) (lf 9150449853951027707962) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 7315693637) (lf 855760899175579660) (lf 7315693637) (lf 7315693637)) (lf 3244349)) (node (node (lf 10671579275) (lf 7822194189957278826520) (lf 10671579275) (lf 10671579275)) (node (lf 17114341567) (lf 116008006647822) (lf 17114341567) (lf 17114341567)) (node (lf 15906676909) (lf 8707908128071660404772) (lf 15906676909) (lf 15906676909)) (lf 3506553))) (node (node (node (lf 4630683653) (lf 139648916504604) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128485) (lf 1144050653250650140) (lf 57727649128485) (lf 57727649128485)) (node (lf 1071971074416656526) (lf 1098994321514725456) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 2056427)) (node (node (lf 774698310208405636) (lf 954876383787122766) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819161231) (lf 6863008545114027376684) (lf 12819161231) (lf 12819161231)) (node (lf 761883) (lf 666609713886167052) (lf 761883) (lf 761883)) (lf 3440925)) (node (node (lf 10182981044251920580612) (lf 9150422809263519252496) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11511308769138242404392) (lf 9150512907644345892928) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 7449944167) (lf 87970460073998) (lf 7449944167) (lf 7449944167)) (lf 3391821)) (node (node (lf 10551960982613777367054) (lf 9150449835259330035736) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356228145) (lf 116009886548010) (lf 35738356228145) (lf 35738356228145)) (node (lf 140203773452495) (lf 936842186350526506) (lf 140203773452495) (lf 140203773452495)) (lf 878285499884830736))) (node (node (node (lf 2617368583) (lf 774711505823563816) (lf 2617368583) (lf 2617368583)) (node (lf 127554691580040) (lf 819741998432305182) (lf 127554691580040) (lf 127554691580040)) (node (lf 1728707) (lf 87970057420808) (lf 1728707) (lf 1728707)) (lf 8523735103)) (node (node (lf 10671497359) (lf 7600743184681767469072) (lf 10671497359) (lf 10671497359)) (node (lf 1369129474381414416) (lf 9150449846254446313516) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 761885) (lf 8560027917512914272268) (lf 761885) (lf 761885)) (lf 3162407)) (node (node (lf 10268893331) (lf 711652306021744664) (lf 10268893331) (lf 10268893331)) (node (lf 138001260109995) (lf 950337595827666952) (lf 138001260109995) (lf 138001260109995)) (node (lf 13282196222757368004648) (lf 10737909808) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3424599)) (node (node (lf 12953329809) (lf 86866250678300) (lf 12953329809) (lf 12953329809)) (node (lf 1614019) (lf 116009617293350) (lf 1614019) (lf 1614019)) (node (lf 2007157) (lf 114354578456624) (lf 2007157) (lf 2007157)) (lf 878307490117713936))) (node (node (node (lf 92919001325703) (lf 878304194132918326) (lf 92919001325703) (lf 92919001325703)) (node (lf 26941055131661) (lf 954849988058873886) (lf 26941055131661) (lf 26941055131661)) (node (lf 778329) (lf 765686707470549000) (lf 778329) (lf 778329)) (lf 3318163)) (node (node (lf 44533509398541) (lf 6346391609265000529936) (lf 44533509398541) (lf 44533509398541)) (node (lf 16443023509) (lf 9371783759039157452854) (lf 16443023509) (lf 16443023509)) (node (lf 942187) (lf 76969840869388) (lf 942187) (lf 942187)) (lf 3162419)) (node (node (lf 10330573028832560988168) (lf 7822131139562495524888) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 69823350956091) (lf 950349690724188172) (lf 69823350956091) (lf 69823350956091)) (node (lf 7449960491) (lf 882795691481890852) (lf 7449960491) (lf 7449960491)) (lf 3342697)) (node (node (lf 11611218085) (lf 94562832187420) (lf 11611218085) (lf 11611218085)) (node (lf 15503777927) (lf 1098994318964588586) (lf 15503777927) (lf 15503777927)) (node (lf 8523817079) (lf 1099005860212703280) (lf 8523817079) (lf 8523817079)) (lf 774708756306296856))))) (node (node (node (node (node (lf 90119) (lf 878307490654584856) (lf 90119) (lf 90119)) (node (lf 8412490009117514285188) (lf 837769590141796380) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535120437257) (lf 116010422566962) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114800375) (lf 114354578489400) (lf 17114800375) (lf 17114800375))) (node (node (lf 756688309476966532) (lf 1116992774085738550) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 33538124898317) (lf 9371873817837565493278) (lf 33538124898317) (lf 33538124898317)) (node (lf 103367511432038938879508502) (lf 74770817613832) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3211529)) (node (node (lf 10035389090457605750792) (lf 7822131135164449013776) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 16375906452) (lf 9371810780636921724982) (lf 16375906452) (lf 16375906452)) (node (lf 1925351) (lf 1062926485121531916) (lf 1925351) (lf 1925351)) (lf 3359031)) (node (node (lf 972865490711134356) (lf 6862945483724127797272) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 69823216705591) (lf 76971384471564) (lf 69823216705591) (lf 69823216705591)) (node (lf 15906726059) (lf 1044925280483213348) (lf 15906726059) (lf 15906726059)) (lf 3309933))) (node (node (node (lf 1597587) (lf 102265520603164) (lf 1597587) (lf 1597587)) (node (lf 31338833174565) (lf 1116998268757737500) (lf 31338833174565) (lf 31338833174565)) (node (lf 12249124504285802479684) (lf 116011630624828) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 1121531563521933528) (lf 1099005860212703292) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 7453250302387237781643) (lf 954868685058244672) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130303739076749) (lf 9150404808059149271080) (lf 130303739076749) (lf 130303739076749)) (node (lf 5973286937) (lf 7674728314962298044424) (lf 5973286937) (lf 5973286937)) (lf 3227925)) (node (node (lf 3422773267) (lf 9150359758868735950864) (lf 3422773267) (lf 3422773267)) (node (lf 35737953558569) (lf 7822347331036307374138) (lf 35737953558569) (lf 35737953558569)) (node (lf 15906709733) (lf 1071933684510588940) (lf 15906709733) (lf 15906709733)) (lf 3440961)) (node (node (lf 33537050976269) (lf 819738699897421848) (lf 33537050976269) (lf 33537050976269)) (node (lf 12819325087) (lf 950352989795991572) (lf 12819325087) (lf 12819325087)) (node (lf 1648386740300070990) (lf 91263492030502) (lf 1648386740300070990) (lf 1648386740300070990)) (lf 3359103))) (node (node (node (lf 13221568645) (lf 878304192522305566) (lf 13221568645) (lf 13221568645)) (node (lf 57728186064937) (lf 756691603649003550) (lf 57728186064937) (lf 57728186064937)) (node (lf 44535523123217) (lf 630578717843881992) (lf 44535523123217) (lf 44535523123217)) (lf 16846315707)) (node (node (lf 94567664820356) (lf 1117009268907638868) (lf 94567664820356) (lf 94567664820356)) (node (lf 130854635782310) (lf 9150404810258172526636) (lf 130854635782310) (lf 130854635782310)) (node (lf 1007643) (lf 738678309214519308) (lf 1007643) (lf 1007643)) (lf 3408159)) (node (node (lf 117108257235077) (lf 9150449830861283524624) (lf 117108257235077) (lf 117108257235077)) (node (lf 33539064487979) (lf 954876376337989704) (lf 33539064487979) (lf 33539064487979)) (node (lf 16040927463) (lf 882793497827508244) (lf 16040927463) (lf 16040927463)) (lf 3408207)) (node (node (lf 855771900802187414) (lf 7822347312344609701912) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 4362575921) (lf 116009483042852) (lf 4362575921) (lf 4362575921)) (node (lf 15906709713) (lf 936842186350592042) (lf 15906709713) (lf 15906709713)) (lf 878288798419763216))) (node (node (node (lf 11208351879) (lf 94568939323436) (lf 11208351879) (lf 11208351879)) (node (lf 10994736873683535806474) (lf 7084387480700872769566) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 102762974726248130400632900) (lf 738665108900970504) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 140204243271870)) (node (node (lf 13892837519) (lf 756683904920027152) (lf 13892837519) (lf 13892837519)) (node (lf 11289920815357227327522) (lf 1144008871808401452) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1769680) (lf 765688905688498188) (lf 1769680) (lf 1769680)) (lf 3162411)) (node (node (lf 10671546503) (lf 864774695634042904) (lf 10671546503) (lf 10671546503)) (node (lf 1126002723126591642) (lf 950352988990685192) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15638257833) (lf 747687701318516772) (lf 15638257833) (lf 15638257833)) (lf 3440987)) (node (node (lf 417827) (lf 819747494782369820) (lf 417827) (lf 417827)) (node (lf 6778593349) (lf 1071972720931880998) (lf 6778593349) (lf 6778593349)) (node (lf 16443662549) (lf 127550328635440) (lf 16443662549) (lf 16443662549)) (lf 954870333050617872)))) (node (node (node (node (lf 1106053) (lf 954870333587488792) (lf 1106053) (lf 1106053)) (node (lf 10847144904496058220550) (lf 954863182198259740) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99135164195684672269221896) (lf 1044951123972915250) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577880247) (lf 936856480001851448) (lf 16577880247) (lf 16577880247))) (node (node (lf 1006739467) (lf 1144021519950659638) (lf 1006739467) (lf 1006739467)) (node (lf 26941055082509) (lf 6715389554328785485864) (lf 26941055082509) (lf 26941055082509)) (node (lf 1777815) (lf 1062924286098276360) (lf 1777815) (lf 1777815)) (lf 3178765)) (node (node (lf 114908697059469) (lf 6715371526736136437776) (lf 114908697059469) (lf 114908697059469)) (node (lf 34638441930791) (lf 9150512902146787754038) (lf 34638441930791) (lf 34638441930791)) (node (lf 1990851) (lf 76969840934924) (lf 1990851) (lf 1990851)) (lf 3277113)) (node (node (lf 1269787) (lf 9150341748868272947224) (lf 1269787) (lf 1269787)) (node (lf 12953575611) (lf 1044951121422778380) (lf 12953575611) (lf 12953575611)) (node (lf 9224444023324234301610) (lf 1044925280483246116) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3178869))) (node (node (node (lf 1409359877) (lf 10939334684) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663433) (lf 136347495497756) (lf 26940786663433) (lf 26940786663433)) (node (lf 100949364644900102929465414) (lf 130856044576828) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 136905708339416)) (node (node (lf 1946296333) (lf 1144019869408149568) (lf 1946296333) (lf 1946296333)) (node (lf 129753983254668) (lf 7822284270745919422504) (lf 129753983254668) (lf 129753983254668)) (node (lf 14564368537) (lf 9002947931467330224136) (lf 14564368537) (lf 14564368537)) (lf 3408153)) (node (node (lf 1220629) (lf 819734301850910736) (lf 1220629) (lf 1220629)) (node (lf 66524279136297) (lf 9371900854828492554298) (lf 66524279136297) (lf 66524279136297)) (node (lf 16443613413) (lf 8707745985290935238668) (lf 16443613413) (lf 16443613413)) (lf 3342663)) (node (node (lf 10478164998020038606860) (lf 7084387477402337886232) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 17114325175) (lf 950363984912433172) (lf 17114325175) (lf 17114325175)) (node (lf 16040911055) (lf 882796790993616934) (lf 16040911055) (lf 16040911055)) (lf 3178881))) (node (node (node (lf 11074183301) (lf 954852741804097566) (lf 11074183301) (lf 11074183301)) (node (lf 128104447402149) (lf 774706002158518302) (lf 128104447402149) (lf 128104447402149)) (node (lf 14027448465) (lf 7674476113383164837896) (lf 14027448465) (lf 14027448465)) (lf 2048244)) (node (node (lf 17043571204103) (lf 684626310076760080) (lf 17043571204103) (lf 17043571204103)) (node (lf 35737416605737) (lf 7600896322462261133356) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728667) (lf 882793497290637324) (lf 1728667) (lf 1728667)) (lf 3522847)) (node (node (lf 1237015) (lf 1143993478645612560) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 1144030862041055304) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16040911015) (lf 81367887380500) (lf 16040911015) (lf 16040911015)) (lf 3375445)) (node (node (lf 106113677910169) (lf 9371900836136794882072) (lf 106113677910169) (lf 106113677910169)) (node (lf 1581246) (lf 950373881590972452) (lf 1581246) (lf 1581246)) (node (lf 15973810384) (lf 1062942977796046890) (lf 15973810384) (lf 15973810384)) (lf 819734301515366416))) (node (node (node (lf 13745036271621) (lf 954857684640038947) (lf 13745036271621) (lf 13745036271621)) (node (lf 15772000427) (lf 9150422816960100646942) (lf 15772000427) (lf 15772000427)) (node (lf 134704738771141) (lf 8560027915313891016712) (lf 134704738771141) (lf 134704738771141)) (lf 3187075)) (node (node (lf 26939175854093) (lf 864770297587531792) (lf 26939175854093) (lf 26939175854093)) (node (lf 16308953267) (lf 9150539918246993887276) (lf 16308953267) (lf 16308953267)) (node (lf 14497218720) (lf 7231889365801174908940) (lf 14497218720) (lf 14497218720)) (lf 3309867)) (node (node (lf 13745439023113) (lf 1116976278524887064) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738221912093) (lf 74773166489608) (lf 35738221912093) (lf 35738221912093)) (node (lf 136904835899561) (lf 765702099828031524) (lf 136904835899561) (lf 136904835899561)) (lf 3162467)) (node (node (lf 1466531) (lf 927833887449874460) (lf 1466531) (lf 1466531)) (node (lf 116561454579844) (lf 116009885696042) (lf 116561454579844) (lf 116561454579844)) (node (lf 2040053) (lf 936856480001851440) (lf 2040053) (lf 2040053)) (lf 1116999919636250640)))) (node (node (node (node (lf 1597573) (lf 1144003925751349272) (lf 1597573) (lf 1597573)) (node (lf 15503532199) (lf 102259413696540) (lf 15503532199) (lf 15503532199)) (node (lf 647243) (lf 116011227922488) (lf 647243) (lf 647243)) (node (lf 9372063017957968363702) (lf 936856480001851452) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10403029131) (lf 927848738104918074) (lf 10403029131) (lf 10403029131)) (node (lf 59926672416781) (lf 7600833269868454576168) (lf 59926672416781) (lf 59926672416781)) (node (lf 1630359) (lf 855758700152324104) (lf 1630359) (lf 1630359)) (lf 3162383)) (node (node (lf 114908697043081) (lf 9150341744470226436112) (lf 114908697043081) (lf 114908697043081)) (node (lf 93696104730989123407757334) (lf 864793387868880954) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7047258181) (lf 1044912086343680012) (lf 7047258181) (lf 7047258181)) (lf 3522875)) (node (node (lf 3959660571) (lf 7084324427007554584600) (lf 3959660571) (lf 3959660571)) (node (lf 106115691372703) (lf 950349690858405902) (lf 106115691372703) (lf 106115691372703)) (node (lf 15906726061) (lf 8707745998485074772004) (lf 15906726061) (lf 15906726061)) (lf 3408249))) (node (node (node (lf 2483134469) (lf 116561319460892) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241161) (lf 1144027563506122780) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405666967695) (lf 1098994320306765886) (lf 131405666967695) (lf 131405666967695)) (lf 8523833403)) (node (node (lf 80999653353768227677749252) (lf 136352529055816) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819193999) (lf 1144006672785145896) (lf 12819193999) (lf 12819193999)) (node (lf 778333) (lf 7674485122781442850828) (lf 778333) (lf 778333)) (lf 3522841)) (node (node (lf 46731190542357) (lf 9371765723749927010320) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524816023577) (lf 1116998268757803072) (lf 66524816023577) (lf 66524816023577)) (node (lf 16443547813) (lf 8707908114877520871436) (lf 16443547813) (lf 16443547813)) (lf 3457353)) (node (node (lf 10551960965571011592206) (lf 9371783742546483036184) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1581121) (lf 1062965520469164052) (lf 1581121) (lf 1581121)) (node (lf 1958095) (lf 93462246850602) (lf 1958095) (lf 1958095)) (lf 107215269134371))) (node (node (node (lf 1105927) (lf 1116979577060089886) (lf 1105927) (lf 1105927)) (node (lf 127554691580068) (lf 9371720695450234617886) (lf 127554691580068) (lf 127554691580068)) (node (lf 942163) (lf 639585917903945736) (lf 942163) (lf 942163)) (lf 2089087)) (node (node (lf 9961376916589078724614) (lf 6862873421732043227152) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11215908654132547092496) (lf 864785691287486508) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 137453047988378) (lf 738667308729532428) (lf 137453047988378) (lf 137453047988378)) (lf 3260709)) (node (node (lf 2080563219) (lf 9150539902853831098384) (lf 2080563219) (lf 2080563219)) (node (lf 105015911211163) (lf 9372062995410194464846) (lf 105015911211163) (lf 105015911211163)) (node (lf 1908841) (lf 90170691289124) (lf 1908841) (lf 1908841)) (lf 3539285)) (node (node (lf 106113677861009) (lf 819741997224149020) (lf 106113677861009) (lf 106113677861009)) (node (lf 1597507) (lf 950352991003951142) (lf 1597507) (lf 1597507)) (node (lf 16443662515) (lf 8560226092389193351210) (lf 16443662515) (lf 16443662515)) (lf 864770297587589136))) (node (node (node (lf 40134926082057) (lf 1116999921515298860) (lf 40134926082057) (lf 40134926082057)) (node (lf 1417261) (lf 7822284265248361283614) (lf 1417261) (lf 1417261)) (node (lf 1098997070630109332) (lf 7674593206973476683784) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3252619)) (node (node (lf 44533509398543) (lf 1116971880478375952) (lf 44533509398543) (lf 44533509398543)) (node (lf 12013838485) (lf 7600896327959819272246) (lf 12013838485) (lf 12013838485)) (node (lf 827427) (lf 9002776796880513089548) (lf 827427) (lf 827427)) (lf 3244337)) (node (node (lf 10330573011789929414664) (lf 6715326495137909162008) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1564735) (lf 1062965519663857672) (lf 1564735) (lf 1564735)) (node (lf 7449976939) (lf 8707628904894762926116) (lf 7449976939) (lf 7449976939)) (lf 3228009)) (node (node (lf 88255274378863047984037892) (lf 819749693805658140) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5302198343) (lf 1044951123436044330) (lf 5302198343) (lf 5302198343)) (node (lf 2007269) (lf 1062963868517138480) (lf 2007269) (lf 2007269)) (lf 107212584484888)))) (node (node (node (node (lf 1204363) (lf 94568939094044) (lf 1204363) (lf 1204363)) (node (lf 15503515783) (lf 1144016568389681180) (lf 15503515783) (lf 15503515783)) (node (lf 5033730061) (lf 129756532932664) (lf 5033730061) (lf 5033730061)) (node (lf 8121131065) (lf 1044949469739221052) (lf 8121131065) (lf 8121131065))) (node (node (lf 11476787339) (lf 1144021520219095098) (lf 11476787339) (lf 11476787339)) (node (lf 59927477723149) (lf 6863008542915004121128) (lf 59927477723149) (lf 59927477723149)) (node (lf 5973385289) (lf 1062924286098374664) (lf 5973385289) (lf 5973385289)) (lf 3457297)) (node (node (lf 936836693155217544) (lf 7084324422609508073488) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1107989974220161174) (lf 9371810782835944980538) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7315693605) (lf 882782497342455820) (lf 7315693605) (lf 7315693605)) (lf 3277117)) (node (node (lf 12550660251) (lf 9150359763266782461976) (lf 12550660251) (lf 12550660251)) (node (lf 140200686117023) (lf 116008006680590) (lf 140200686117023) (lf 140200686117023)) (node (lf 1957999) (lf 9003056033251550101540) (lf 1957999) (lf 1957999)) (lf 3539321))) (node (node (node (lf 4630814725) (lf 139651063988252) (lf 4630814725) (lf 4630814725)) (node (lf 31338833158153) (lf 6346436652957855711262) (lf 31338833158153) (lf 31338833158153)) (node (lf 1071971074416623758) (lf 5239505895649074839560) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 2056379)) (node (node (lf 79174300680324) (lf 1117005965339246659) (lf 79174300680324) (lf 79174300680324)) (node (lf 16040583335) (lf 7084369473998944649260) (lf 16040583335) (lf 16040583335)) (node (lf 680011) (lf 666609714691473420) (lf 680011) (lf 680011)) (lf 3473693)) (node (node (lf 10182981046451145187332) (lf 9371783738148436525072) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11511308769138242289688) (lf 9371873836529263165504) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 7047274535) (lf 738668407435853838) (lf 7047274535) (lf 7047274535)) (lf 3440973)) (node (node (lf 86441664369572064459407374) (lf 9371810764144247308312) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592313) (lf 130856044986478) (lf 4362592313) (lf 4362592313)) (node (lf 17114718415) (lf 1044928579018031146) (lf 17114718415) (lf 17114718415)) (lf 89619861569552))) (node (node (node (lf 4765048839) (lf 878296496611885096) (lf 4765048839) (lf 4765048839)) (node (lf 127554691563656) (lf 7600878300367170224158) (lf 127554691563656) (lf 127554691563656)) (node (lf 1990867) (lf 87970057486344) (lf 1990867) (lf 1990867)) (lf 115457101795695841518534718)) (node (node (lf 113810124972175) (lf 7822104113566684741648) (lf 113810124972175) (lf 113810124972175)) (node (lf 1369129474381381648) (lf 9371810775139363586092) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 778319) (lf 8707601870102859120652) (lf 778319) (lf 778319)) (lf 3211559)) (node (node (lf 10671562903) (lf 756688302966538264) (lf 10671562903) (lf 10671562903)) (node (lf 855786745484361882) (lf 950340894362599432) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 13282128667113555558440) (lf 114359947362352) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3473751)) (node (node (lf 864779649745617040) (lf 954849988058529820) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1630403) (lf 950363986120392742) (lf 1630403) (lf 1630403)) (node (lf 1675405039932162148) (lf 127550328602672) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 79169669586960))) (node (node (node (lf 92919001325701) (lf 878307492667850806) (lf 92919001325701) (lf 92919001325701)) (node (lf 59926672416811) (lf 1116979577060130846) (lf 59926672416811) (lf 59926672416811)) (node (lf 729111) (lf 7231889363602151653384) (lf 729111) (lf 729111)) (lf 3326211)) (node (node (lf 44533509398537) (lf 6862900443329807499280) (lf 44533509398537) (lf 44533509398537)) (node (lf 11946721428) (lf 864791188845625398) (lf 11946721428) (lf 11946721428)) (node (lf 942147) (lf 855760899175481356) (lf 942147) (lf 942147)) (lf 3195187)) (node (node (lf 10330573028832560971784) (lf 9150296712871999160344) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35738356211743) (lf 950352989259120652) (lf 35738356211743) (lf 35738356211743)) (node (lf 7181262891) (lf 936838887815643172) (lf 7181262891) (lf 7181262891)) (lf 3178861)) (node (node (lf 11342749829) (lf 927836086473162780) (lf 11342749829) (lf 11342749829)) (node (lf 57729259987013) (lf 14160429104) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121147447) (lf 1099008059235991600) (lf 8121147447) (lf 8121147447)) (lf 878296495538143256))))) (node (node (node (node (node (lf 155655) (lf 107212584845336) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 864791188308672540) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 116010422599730) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712130791) (lf 127550328635448) (lf 16712130791) (lf 16712130791))) (node (node (lf 756688309946753158) (lf 1116999922186387510) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 59927477723179) (lf 9150539910550412492830) (lf 59927477723179) (lf 59927477723179)) (node (lf 1777875) (lf 882780298319101960) (lf 1777875) (lf 1777875)) (lf 3227913)) (node (node (lf 10035389090457605734408) (lf 9150296708473952649232) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1499191) (lf 927841584031531062) (lf 1499191) (lf 1499191)) (node (lf 1990887) (lf 1071933684510490636) (lf 1990887) (lf 1990887)) (lf 3424567)) (node (node (lf 972861642219094152) (lf 7084306412609045069848) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 69823216705567) (lf 116007872462860) (lf 69823216705567) (lf 69823216705567)) (node (lf 16040943787) (lf 1098968476816965668) (lf 16040943787) (lf 16040943787)) (lf 3162479))) (node (node (node (lf 7158066364012550996100) (lf 107214866432028) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 1144019866924613660) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249052440094292082700) (lf 116012436029500) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 136905708437736) (lf 1071986461069115452) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1155085) (lf 954870336271843392) (lf 1155085) (lf 1155085)) (node (lf 95119165653132) (lf 7084387486198430908456) (lf 95119165653132) (lf 95119165653132)) (node (lf 8120901657) (lf 8560226073697495678984) (lf 8120901657) (lf 8120901657)) (lf 3277077)) (node (node (lf 10403094675) (lf 9371720687753653223440) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558553) (lf 9150512904345811009594) (lf 35737953558553) (lf 35737953558553)) (node (lf 16443580645) (lf 1098955282677465100) (lf 16443580645) (lf 16443580645)) (lf 3473729)) (node (node (lf 10478020865789331144716) (lf 7600878297068635340824) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 17114325179) (lf 950357387842568212) (lf 17114325179) (lf 17114325179)) (node (lf 17114718443) (lf 936839987327270950) (lf 17114718443) (lf 17114718443)) (lf 3383707))) (node (node (node (lf 10000375941) (lf 878307491057238046) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128457) (lf 6715389548831227346974) (lf 57727649128457) (lf 57727649128457)) (node (lf 5436416017) (lf 630578718380752904) (lf 5436416017) (lf 5436416017)) (lf 16846250171)) (node (node (lf 1171471) (lf 1144030864524427348) (lf 1171471) (lf 1171471)) (node (lf 130853293572238) (lf 9371765739143089799212) (lf 130853293572238) (lf 130853293572238)) (node (lf 104576584825608356753915930) (lf 87970325856268) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3440927)) (node (node (lf 14295441557) (lf 9371810759746200797200) (lf 14295441557) (lf 14295441557)) (node (lf 34638576115755) (lf 1117005965339246664) (lf 34638576115755) (lf 34638576115755)) (node (lf 16577798375) (lf 765693303735009300) (lf 16577798375) (lf 16577798375)) (lf 3440975)) (node (node (lf 855771900802187406) (lf 9150512885654113337368) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 4362543153) (lf 116009483075620) (lf 4362543153) (lf 4362543153)) (node (lf 15973843176) (lf 882798990016872490) (lf 15973843176) (lf 15973843176)) (lf 774708755769425936))) (node (node (node (lf 7305658333200028598407) (lf 107213927022636) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 90068884532266470469812234) (lf 837756396941819934) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102762089264516544363790356) (lf 738665109706276872) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 8523817025)) (node (node (lf 7600770206283894702214) (lf 774698303697944592) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11289920813158002606098) (lf 7822347323339725979692) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 14497218720) (lf 6567806579146423091212) (lf 14497218720) (lf 14497218720)) (lf 3195179)) (node (node (lf 12282224791) (lf 83567715778584) (lf 12282224791) (lf 12282224791)) (node (lf 9224227823600260169882) (lf 950357387037261832) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136904835915945) (lf 747687701855387684) (lf 136904835915945) (lf 136904835915945)) (lf 3539291)) (node (node (lf 1351843) (lf 837761893560287260) (lf 1351843) (lf 1351843)) (node (lf 4899512325) (lf 1098994318696153126) (lf 4899512325) (lf 4899512325)) (node (lf 2007283) (lf 129749620326448) (lf 2007283) (lf 2007283)) (lf 1116971880478433296)))) (node (node (node (node (lf 1138821) (lf 1116976278524944408) (lf 1138821) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 1116992771199516700) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99135754527527676485877768) (lf 1062965522482430002) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 17114783975) (lf 882809985133166652) (lf 17114783975) (lf 17114783975))) (node (node (lf 2885787659) (lf 864793393975787578) (lf 2885787659) (lf 2885787659)) (node (lf 59926672416805) (lf 6862963506918730334248) (lf 59926672416805) (lf 59926672416805)) (node (lf 1728711) (lf 7674647250169005228040) (lf 1728711) (lf 1728711)) (lf 3195149)) (node (node (lf 88520417992841) (lf 6862945479326081286160) (lf 88520417992841) (lf 88520417992841)) (node (lf 34638307680295) (lf 9371873831031705026614) (lf 34638307680295) (lf 34638307680295)) (node (lf 8929278100447367282850) (lf 855760899175546892) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309881)) (node (node (lf 2080612379) (lf 9371702677753190219800) (lf 2080612379) (lf 2080612379)) (node (lf 106115691405471) (lf 1062926485121818636) (lf 106115691405471) (lf 106115691405471)) (node (lf 1941613) (lf 1062939679261163556) (lf 1941613) (lf 1941613)) (lf 3228021))) (node (node (node (lf 2483101701) (lf 13086818332) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128487) (lf 139646433034268) (lf 57727649128487) (lf 57727649128487)) (node (lf 100948774286038799349235726) (lf 134154579509308) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 136905574121688)) (node (node (lf 3020038157) (lf 1144021520621748288) (lf 3020038157) (lf 3020038157)) (node (lf 12819194023) (lf 9150449844055423057960) (lf 12819194023) (lf 12819194023)) (node (lf 2040025) (lf 720654015100207116) (lf 2040025) (lf 2040025)) (lf 3424537)) (node (node (lf 15944596496403) (lf 7600878292670588829712) (lf 15944596496403) (lf 15944596496403)) (node (lf 66524279136281) (lf 9372062984415078187066) (lf 66524279136281) (lf 66524279136281)) (node (lf 15906676933) (lf 8560226075896518934540) (lf 15906676933) (lf 15906676933)) (lf 3375433)) (node (node (lf 85837127663780156267462668) (lf 837753098406936600) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 140200551833759) (lf 950367283447365652) (lf 140200551833759) (lf 140200551833759)) (node (lf 1958119) (lf 936839987327369254) (lf 1958119) (lf 1958119)) (lf 3211649))) (node (node (node (lf 13221666949) (lf 954870333990141982) (lf 13221666949) (lf 13221666949)) (node (lf 128104447402121) (lf 7600833264370896437278) (lf 128104447402121) (lf 128104447402121)) (node (lf 1712273) (lf 8707493781512778776584) (lf 1712273) (lf 1712273)) (lf 2048236)) (node (node (lf 43431850270727) (lf 6198790635077291409424) (lf 43431850270727) (lf 43431850270727)) (node (lf 26941055115281) (lf 7822257251347178405932) (lf 26941055115281) (lf 26941055115281)) (node (lf 2056395) (lf 6272631652368769122316) (lf 2056395) (lf 2056395)) (lf 3178789)) (node (node (lf 1677910035) (lf 7822347307946563190800) (lf 1677910035) (lf 1677910035)) (node (lf 94905178124558541550600218) (lf 1144050653250650184) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16577781927) (lf 1062930883168043028) (lf 16577781927) (lf 16577781927)) (lf 3391829)) (node (node (lf 10805829785) (lf 9372062965723380514840) (lf 10805829785) (lf 10805829785)) (node (lf 12953567392) (lf 1044951123033391140) (lf 12953567392) (lf 12953567392)) (node (lf 15839592656) (lf 1098971775351881770) (lf 15839592656) (lf 15839592656)) (lf 878301992559493136))) (node (node (node (lf 22541666230281) (lf 954857689941966892) (lf 22541666230281) (lf 22541666230281)) (node (lf 12550758539) (lf 9371783745845017919518) (lf 12550758539) (lf 12550758539)) (node (lf 134704470204565) (lf 8707601867903835865096) (lf 134704470204565) (lf 134704470204565)) (lf 3195139)) (node (node (lf 44531361898509) (lf 79169669267472) (lf 44531361898509) (lf 44531361898509)) (node (lf 12550824083) (lf 9371900847131911159852) (lf 12550824083) (lf 12550824083)) (node (lf 843877) (lf 8560054939110678544396) (lf 843877) (lf 843877)) (lf 3326251)) (node (node (lf 31337759301653) (lf 1143997876691763224) (lf 31337759301653) (lf 31337759301653)) (node (lf 11658630518499585654812) (lf 116007604027400) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 16712016041) (lf 765702100633337892) (lf 16712016041) (lf 16712016041)) (lf 3228003)) (node (node (lf 1351717) (lf 954855485616750620) (lf 1351717) (lf 1351717)) (node (lf 125357547602052) (lf 116009885728810) (lf 125357547602052) (lf 125357547602052)) (node (lf 136905641205973) (lf 1044942872669356080) (lf 136905641205973) (lf 136905641205973)) (lf 1143993478645309456)))) (node (node (node (node (lf 1138823) (lf 1144021517937393688) (lf 1138823) (lf 1138823)) (node (lf 127005875314855) (lf 927843783054671900) (lf 127005875314855) (lf 127005875314855)) (node (lf 614411) (lf 116011630624824) (lf 614411) (lf 614411)) (node (lf 2039929) (lf 1044942872669356092) (lf 2039929) (lf 2039929))) (node (node (lf 11476770955) (lf 954870335869190202) (lf 11476770955) (lf 11476770955)) (node (lf 33538124849165) (lf 7822194198753371848744) (lf 33538124849165) (lf 33538124849165)) (node (lf 2023575) (lf 882780298319200264) (lf 2023575) (lf 2023575)) (lf 3375377)) (node (node (lf 114909770817677) (lf 9371702673355143708688) (lf 114909770817677) (lf 114909770817677)) (node (lf 105015642841255) (lf 7600923351756606799930) (lf 105015642841255) (lf 105015642841255)) (node (lf 7047258149) (lf 1062926485121597452) (lf 7047258149) (lf 7047258149)) (lf 3178813)) (node (node (lf 3959676955) (lf 774702703623634968) (lf 3959676955) (lf 3959676955)) (node (lf 140200686117047) (lf 950352989393338382) (lf 140200686117047) (lf 140200686117047)) (node (lf 1941733) (lf 8560226089090658467876) (lf 1941733) (lf 1941733)) (lf 3424633))) (node (node (node (lf 4630618117) (lf 136350381572124) (lf 4630618117) (lf 4630618117)) (node (lf 31339370061861) (lf 1117009263874179100) (lf 31339370061861) (lf 31339370061861)) (node (lf 1071971074416656582) (lf 1044951125986181200) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 2089211)) (node (node (lf 95117487743115) (lf 139651063988296) (lf 95117487743115) (lf 95117487743115)) (node (lf 16040583339) (lf 9150539916047970631720) (lf 16040583339) (lf 16040583339)) (node (lf 761931) (lf 720657313635139596) (lf 761931) (lf 761931)) (lf 3375389)) (node (node (lf 46731190509573) (lf 7084387473004291375120) (lf 46731190509573) (lf 46731190509573)) (node (lf 66524279021593) (lf 1144019866924679232) (lf 66524279021593) (lf 66524279021593)) (node (lf 15369543845) (lf 9003056020057410568204) (lf 15369543845) (lf 15369543845)) (lf 3539273)) (node (node (lf 10551960982613777399830) (lf 864774696171208728) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738356260913) (lf 1071972719723921428) (lf 35738356260913) (lf 35738356260913)) (node (lf 140203773485263) (lf 93462515286058) (lf 140203773485263) (lf 140203773485263)) (lf 136352529055779))) (node (node (node (lf 1006706695) (lf 1116999920575774750) (lf 1006706695) (lf 1006706695)) (node (lf 1044928033423917192) (lf 6863008537417445982238) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 679955) (lf 7674485120582419595272) (lf 679955) (lf 679955)) (lf 8523833455)) (node (node (lf 9731956875) (lf 7084234350616960499728) (lf 9731956875) (lf 9731956875)) (node (lf 1369129474381414440) (lf 7600923344060025405484) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 761941) (lf 7231862344203410636812) (lf 761941) (lf 761941)) (lf 3309861)) (node (node (lf 2080563207) (lf 9371900831738748370960) (lf 2080563207) (lf 2080563207)) (node (lf 138001528610987) (lf 9372062998708729348180) (lf 138001528610987) (lf 138001528610987)) (node (lf 57731139051561) (lf 90170691387428) (lf 57731139051561) (lf 57731139051561)) (lf 3359063)) (node (node (lf 10805780625) (lf 837756396002066460) (lf 10805780625) (lf 10805780625)) (node (lf 565315) (lf 950357389050527782) (lf 565315) (lf 565315)) (node (lf 16577880243) (lf 4026990640) (lf 16577880243) (lf 16577880243)) (lf 864780748316999696))) (node (node (node (lf 79790579942186610048679940) (lf 1144008874291871788) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26941055131685) (lf 9150449838557864919070) (lf 26941055131685) (lf 26941055131685)) (node (lf 9002984002601856041108) (lf 8560036922513145774088) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3285391)) (node (node (lf 26939175837705) (lf 1143993478645252112) (lf 26939175837705) (lf 26939175837705)) (node (lf 16443138213) (lf 7822257256844736544822) (lf 16443138213) (lf 16443138213)) (node (lf 876647) (lf 801717702841729036) (lf 876647) (lf 876647)) (lf 3309873)) (node (node (lf 10330573028832560988180) (lf 711652308840333336) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35738356244535) (lf 1071972718918615048) (lf 35738356244535) (lf 35738356244535)) (node (lf 7315742763) (lf 90163711967268) (lf 7315742763) (lf 7315742763)) (lf 3260777)) (node (node (lf 10773348921001831055364) (lf 837764092583575580) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 98531217785703672605851654) (lf 1062965521945559082) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007253) (lf 1071971067906097200) (lf 2007253) (lf 2007253)) (lf 878288798956634136)))) (node (node (node (node (lf 1335435) (lf 107213926793244) (lf 1335435) (lf 1335435)) (node (lf 8486322021408760414342) (lf 105557948629020) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5436383245) (lf 130856044576824) (lf 5436383245) (lf 5436383245)) (node (lf 66528306077753) (lf 1062963868517138492) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13624270987) (lf 105564055601216) (lf 13624270987) (lf 13624270987)) (node (lf 95119232770189) (lf 7084369471799921393704) (lf 95119232770189) (lf 95119232770189)) (node (lf 8120901717) (lf 1071931485487333384) (lf 8120901717) (lf 8120901717)) (lf 3522833)) (node (node (lf 1204243) (lf 774698305577123856) (lf 1204243) (lf 1204243)) (node (lf 1107986125593821334) (lf 954865381221662778) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 7852564549) (lf 936825693676208140) (lf 7852564549) (lf 7852564549)) (lf 3350935)) (node (node (lf 12550627475) (lf 9371720692151699734552) (lf 12550627475) (lf 12550627475)) (node (lf 12819325111) (lf 950363984509779982) (lf 12819325111) (lf 12819325111)) (node (lf 69826438324303) (lf 765703199339659302) (lf 69826438324303) (lf 69826438324303)) (lf 3187075))) (node (node (node (lf 9463472261) (lf 774708756708950046) (lf 9463472261) (lf 9463472261)) (node (lf 57728185999397) (lf 6715371534432717832222) (lf 57728185999397) (lf 57728185999397)) (node (lf 1712209) (lf 720652915320127496) (lf 1712209) (lf 1712209)) (lf 17114816755)) (node (node (lf 774698310208405636) (lf 1117005970372755534) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040386703) (lf 819749695013699628) (lf 16040386703) (lf 16040386703)) (node (lf 679963) (lf 7231790286609372577804) (lf 679963) (lf 679963)) (lf 3490077)) (node (node (lf 10268876947) (lf 864770298124697616) (lf 10268876947) (lf 10268876947)) (node (lf 1531963) (lf 9150539929242110165056) (lf 1531963) (lf 1531963)) (node (lf 7449927751) (lf 78069352497166) (lf 7449927751) (lf 7449927751)) (lf 3457357)) (node (node (lf 105014166282395) (lf 954846689523990552) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362592305) (lf 950350791846445092) (lf 4362592305) (lf 4362592305)) (node (lf 16040960233) (lf 1062942977795948586) (lf 16040960233) (lf 16040960233)) (lf 79169333723152))) (node (node (node (lf 9597689991) (lf 864783498371137576) (lf 9597689991) (lf 9597689991)) (node (lf 1400875) (lf 7822239229252087496734) (lf 1400875) (lf 1400875)) (node (lf 1728659) (lf 882793497022201864) (lf 1728659) (lf 1728659)) (lf 140204511772910)) (node (node (lf 13892722831) (lf 9150269686876188377104) (lf 13892722831) (lf 13892722831)) (node (lf 11215908654132547092496) (lf 927836086473392172) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1040479) (lf 6272640659568023879692) (lf 1040479) (lf 1040479)) (lf 3227943)) (node (node (lf 10268893319) (lf 774702701744455704) (lf 10268893319) (lf 10268893319)) (node (lf 1126004372998078634) (lf 116009215262728) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 13282196222757367775272) (lf 129753110380592) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3539287)) (node (node (lf 303139) (lf 1116979577059786780) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 950367284655325222) (lf 1663171) (lf 1663171)) (node (lf 1675403390463279188) (lf 134148203675696) (lf 1675403390463279188) (lf 1675403390463279188)) (lf 107212047974416))) (node (node (node (lf 6198790635083801870468) (lf 107214598111286) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 33538124898341) (lf 1144001175227007006) (lf 33538124898341) (lf 33538124898341)) (node (lf 680007) (lf 7674611221371986198536) (lf 680007) (lf 680007)) (lf 3350935)) (node (node (lf 10035244958226898321416) (lf 7084261372214724771856) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 16376021156) (lf 7600923349557583544374) (lf 16376021156) (lf 16376021156)) (node (lf 106994141370981130044981282) (lf 882782497342357516) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227955)) (node (node (lf 88520954912905) (lf 9371657641756916432920) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823350956087) (lf 116007872364556) (lf 69823350956087) (lf 69823350956087)) (node (lf 16040960235) (lf 1044925280483147812) (lf 16040960235) (lf 16040960235)) (lf 3195245)) (node (node (lf 15369314469) (lf 954857684640038940) (lf 15369314469) (lf 15369314469)) (node (lf 40136939708425) (lf 14160461872) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523800679) (lf 1062947375842558002) (lf 8523800679) (lf 8523800679)) (lf 819744752580083736))))))
set_option maxRecDepth 524288 in
private def p24282 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcec10480051cde323c17b861d19591a063c78c9309ee31d42a08cab061a328c63f81e30e021a0433686e504ca024474f46819912324c0018c7519320f0474d8c5901161c0411086f10e2e0b5434085df81d2069405d8c4c8a330f043c78c7f03c61c043c08262811739ac6478e8f001e31d438080030442322464982f518b232641e0808b0dca19b4378871705aa03a428c85411956177c62b80ed018a3132340cc8907821c041b945df8f1e31fc3808c8901260b046268ca3034a1a0228ccc89192639ac647800319320f043c787010442022c372866d0e2e0bd462c851918ea31fc7308c570126177a045c51901161e3c63a8c7f03c61c04001822104c2099473e84f70af6328c7308ea199563a7e1608c568a3339ac647808b001e1e3c63f81e30e021b6c36e866d0ce21e34373826509e213ec2bb8ca90a620bd417b8c590a3232b2735c08b0f1e31fc0f187011cd61b7433886e704c20d1464c4e6b811639bc3c78e6a9cdf1e3c63a8c7f03c61c04001822109ee13e413286e70dd219c433a8c930dba1bfc1858e6f041139ae63a8c7f03c6000c1108e6b04153a7637486df1cc13a6e17a8e6b191d1e3e6448c930f1e3a661e08c988f1f3a64651878f03c23a646518c930e02000c1108c89056a315c7438e789d2f19b474b4e999d3219b436d8c93000608847398c75049a0acc2e64e998e02000c1108c891d2f1bc416b4e9581da0b52749c19f06c13a460f0830b05c93a3e0fd80029cf339cc02d8ca31cf20832746c6db0f3e1bc416a466f8cde002a187c1e104160834187805b19460ad462b4e798a820adc655470184ea3264644827918fe0a443808c4c9ce70784186820b0412150402d8cab0572315a3c7c2af18e91df674282dc800732240f3800304ea1df41028049189a0a4464c477d800609d4644853119520a5413e8c4d18fe1c06024809701851bee3cf86fa8d030edc1a1836e89eb1a0435a40038006324a028c77d0df5000e64c8701195a32241e08003189a3a3402884f109ea147c6528e6d054231fc04782650dca19b438b85df18b20bd473c45df989a32640d2837280a33a342988003189a322464c83c10e0232b473c80511ce60a8417a8c7f18b2078c04781a506e61c5c38d866d0cea1b943c7826509f6146628c85de80a3000c6268c8919320f043808cad00a201346528c59034a118c1b9871b0cea1e3c30e85e09cf31c046478e791ce601341804e7983ca3a346448c9907820a8473c8c7e9d1b14dc6548003189a108c6524e838c3a1772001cc8919320f040248e73053e31fc0f1800318b20bd46478e79868a3a0c3c0ce7906e11df63cf8716800701247398701195a080c001851988c2118c652800987b60fc2001cc8919320f040248e73054a1c046568ca90a320a7c63f857703c63a342c8877d0f0219b433a86e50d4a1e3c13285e10006002419b813a9d1b1c046568ca90a3215dc644877f8b220b5c744877e9ce7079c102852b0a62173a380cc990e0239cc14f8c4d1d1a322417d82f718b2324c64781a500660f040f2812306de1c5c38c871b0cda19c433a86fb0de61a9417182d7065604e2746c7011ce60a7c6268c8905ee324c64783c10682328c15a82af18ae046c63a80ed04560c2c486839312213a2e3478e898f421bca739c7010a6a32240f38e6d040a0bec17b800f0052012462c8c93191e31340d283c11d12313465281e7067e09cc2c28e729d130794091836f0e2e1c6c33686750df61a94171813906120cac6518a8f071a2a42380c5351912079c63f81e30e02081417d82f7009231646498c8f193231341e083451cf51c0663f81e31912079c7448c9905561c040248e830dca1ba417d82f70cda19d462c8c93191e1bc437f83c105b60b8c16b80e9060e0c2c1228c75194e152c05e8017043d1c063808c7e9d1331fc64c8e890e030d143804e89854a313464c8c7f03c6322417d8c59078a39ea3b9c79f0db51b7e33a86de8cff13fc33f87728b0316042c184d49d0709d47418c889d0f0b5c742c6db0f3e1bc2741ce8304c631342bb82a519513a0e047827b04c13a0636e8e7f8f421b9a73ec34319310b8e09182e28e030bdc64746778cee1c0273dc1a5011e0a141b782611cf339d438b4e779cea1a3229bc3db00a214dc1f746a987b6014429b83f08cf719ec3544e758f3e1b92739c423195139c63d086fc9c970794119830b1c9639be00382e68d271da43494e6d83ce014429b82049cd70c2c6494e698f221b4a733c58b014609ca3b7c6750ede13fa732c53b0ab5398e25484e69cc3078c02d820c9cbf1a5c72ec7a70d85396e297864a9cb3121436387990eb5395e1998329066a260a4d1c32d066e268a72ac5ad0a1d027e243809b013e1352729c4e30cbe133c21b4e518f161cd2727c22f044631b2323c4af09d1191632386450a1d39361e083389c9714f410745618f461d3a2afc56109de157a724c4d908ce06a4723c7511c8b1e6435d4e43882a109a720c63b0a1d09660f381e904b138fe0ec89d89c7b18f471dc26906c538e632186629c6f13842538151066a06ec71ac17b06bf1b0c3d386aa83171b2c3b587a88303062c246818086bb0d7c269835c9c6713840c784b49c6316542cd850e9c5f06740e244b586fa38b223dc45108f612d42344e2d82b206da04cc09501321352715c1df03e9) (q (ReplayFast.packedGroup 6 0x38b40da837501a216f43314eed90b62a6419784a702b213841c48e2d0d861e9c54986ab1dd701c40bd4ee9826a2a5c773c5f70c992a564f18a8d15222a547738a3d0916216c54c8a910cce022454d4a95951a2a444f18ee9147a38cc364878b0e92138454a4ee9951a216c54c8a9106523b8c0e781d1121626044f180c11526021c0568071188d3b9e24d815910b62a641948e330d861e9c35584b10952260454b8ee5826a05da771c9e310b62a6454684e9093612c42548a9313022a5c770c153065e3b7e22884d9026a05dc35687a30e9e3b761f184669db7113c275439d873a3b6631b8ed78b66198a76ac85b1532199c5484ed3828e11d2768c44d08793b3e30486289d4b120c0ba4e9f8d861b143d387a30d6e1d343b181a91d3e119a3c7c3950f1e017c0e4478f872a3a943c78199004d3b362c986529c830e3c7174c5788b2315a366c72b0d9921761d08e2e90b717b4313885b10ba12bc2b4856309ca18a42e286031c82192a765c7990e0d3b263cc86ae9d8f181c301850e952b139421f844f0892242c54a8a93082a03441fa842e9d8b18f43264ec3815a129403883f516b205ec320c4850d561e9c3ab463f8c8218fc2874ec188b211d275fc1591d1d3af63948ca5037111c622c84709d7717b475cc605095e18a275bc19506d206aa75ac1ab1d67328c3564c75831e054463a81b69d630d7c0bb4eaf82a23a3a044c3b11d51021e043800d01113ab630285e30bd218dc2d545bd8b7a2a52656c13508a232b2755c6051d5318dc3304ea785d60d822d5c65f0b4f169c2d5850e9d4b0e540b381c49d47073c2744e6b894211447354ea18ed61ca274fc41d098d1e963d387a49d3703ac0d4427184e2143a74cc21b06453a5e25584e887470e8c3804e8f89c20de40cb81b69cfb02b40388c3e9cf31d3c739c7a30e6139be3cc87509cd711a40bb8e618e9e1e8c3564cad88d232ae3a887990d7606aa654c5e30bd2143a652c76b0d95328e3d186b899271b0c3d38720991f063c7198c75835631ae36187a70d6d31660ae8e2e98af12ac23a478f833607120fac03d03e91b6e19a84a702f5154603c86db0f3e1a0a2a7c5510a9e1262380c6430dcb184433040059912000c6358c5900091b4e02380c289e309b428743718f360c3e3b586b2800b32240028ca3000631ac649823707763982045c097017500a636887a10de60b62002c0050006022c6354005800631ac0ef800518ea0abc15e82bb191231fc6558c5704ee164437487910da600a2002cc99000a31fc0018c6b04fe001463f800318d600a427886cf18ae1e7c1608701195500160028c8f000631ac15b8c891956150418786db0f3e1b3c62c8028800b000c63581df1926322411b8ca9194a1b3c3cf86db06e231d40028ca30dca31fc15a8e7918ad1b960028ca306e231d46548ca50d9e1e7c649800318d6322411b870109e23a82002c37118ea32a465286cf0f3e1b9436d8c93000631ac644823703be0c34739820b041231fc27b800486e30dc46518ca9194a1b3c3cf86e5000631ac0ef82af057a0aec3c78c7e995332240018c6b18b30a2c64c4371992632241dd8371000631ac11b81ed03be39ac63f82b118ae32b462682a31952147414782d718b207ca656cc93000631ac644823719590a8e2c28097054609ca735cc9319120eec0018c6b046e09dc730c46f194932b614680ed194a329e16a8c599d121b421b8cc93000631ac644833f18b2328c1dd8c9905160dc465246fd861a150437e4ca59926000c6358c89046e00a262cc33f06a6324c0018c6b1932322463f8277078208dc62c40c581421352060c0c1001e031262cc37100511c062bd87008f1f32ac62b85918af61c6a014c00318d6077c01444f180b6077c278820d09de13dc0f986750e3513c60ef86db0dba1e7c3d086cf0dce07cc278871a805307cc2c881f10a3a32b40148ca88f0312242458e528e3b1e2438e47758c6e193238dc09104c91c062a08e608dfb077c112820a8d03026406146759cea1b3a317c7730d9d11be3688e8905ad0fc60d28518805314b40018c6b005200f401c8ca518b20f6c23783f08b23077c29081f28aeb15d42c84519811a03b405a43718da61e4438d83708117322411b8c92800732646448c930782022c28c84f709e2000c1268ca719261c041108c8905ae1bd433a86210eea156a28cc0030116093465386810a7632ac64c85190dfa328a313c627091618ba340cc990006022c1268ca719261c041108c8907821a0417b8cad0a26187c16b855b0dea1c5e3c887748dfb0af404545198f1e31fc73e85188d031e3c63f8c8f068a14666448519192519c60d0819f004d19b60f18343076e39ea2efc055004d022e3c78c7518fe078c38080030442324c340808b191e0c2c10586dd0ce21b9c37e8c99068a3a4427d82628117324c6448e991d1e1a04045878f18ea31fc38080030442322464c81fd05ea31643c08ca90aee398433686f10e2e0b542ef83728f03000c12d85bf195632243c78c9300061e04380822118fe31d4340857b1d2e39860f186db0dca0834002c00504c91e061e38c888d1f1e843474681800607ec00181fd193231d42a08cab09ee1e3c63f81e30e021a0413182651cfa024474f8ca28d03322464983c10d02000c63a878f18fe078c11086e50dce19b433887090dba) (ReplayFast.packedGroup 6 0x1d8c3b087a30f4e1cc43a28739081e10b421485570ae91cd630284b31e2d1ace2de84b30636191c2728a9903ae292c792891c8d5f17b431345bd86362b6c3a18995066e129c56a80750b7a2b7431b86b314960ebc7a68abd123a021c2fe815316da2da45478c5d0d561ac43d3878b0eae1cd42428f1d15260fcc2728ad7091616c472945bd863605f456d8743132a129c564819509be18d43578f4d14963b4c0a883870b791abe4ca831b15aa01d419b891d010e1abc78e84490e5e2b5c06087a709b61054056876116b2131a357c4e509522b6426c81350d5e05ca7a6c1d11db51d0e54c8a4b15b61d0c18d4f3580e63cd27a5c58f0c9d3d262aa862293c7156403983e308211b9625689e2875f0ebc3724f478762198a7a2c5f50c953d0e35a872e9e7711442334f23815a06b20bec47d02f92a6e1d3866082fb0c6c54d8f2302fa06cc7a084a91e763cf431e864d0bb63c3c4cf8efb15dd3cee0be81b31e463d0418d8a9b1e7a3cea7a0c4e909ca3cfe22781dc9e7b0ccc198899c9e7712a4791817d153618f432685db0cce267477d8aec9e73136479bc1351cd53c8e23e8f229e672b947818f3180e6041a795cca30e453ca62bf8a949e4712c427284e903ae3ca421f817d1536138418d84491e5624945718ae905a603441fa84151e462a5a795c17d15360c6c7958f3305a601cc79787a70d8638cc79880d11e6b2a4c08287330f321a6a799cf0f15c93cc657583a315813cbe03986971e5b02b40834f2b9e1e249a794c17d15360c6c1c084e5031e138422486671e3f24945748ebd85a603440dc8e5f152d315e16980d11d7a0f2254dc17d0c7a0c6c78f86b308fa2b6a359c99502a2063c27081b3094e3b4c35586b10d661e9c3c5876b0d861cd43cd81b706ea265419b84a715363ca4245866118ae2b72794c99509d213940ee843f08962b5456b80751e4f0fd42074f1f88fa3c7a792c43f09c2112456a8ad700e603441fa8415015a0404791c42f1e431ad434b4f1f95b60c6c3a1817c9dfb136c77e4743896213a427281d7123a10fc27084491e3a2b5456b872f01a20fd420a87a70e853c762248ad515262b5a78dc5ed12153c663048f178bda18a278ac1e705fd37ae1f18dea9e2718143144f11809a052a76ac2ff1daa0c02381c7030cf3002c3b486789e1f18f476b49e38bee278a786c5250a1d3c2e0a881769e13029c08d4ed7874e3b5a783c5bf0ca53c16037817a9e0702b44934ef9815a2462716c4e1071238b2774c5b30cbd3b9631e8f009dbb0dd476b4ed5809a0812769c151066e2a3a753c5f90bfa12640b08abc82fb11f40be4e2f99461a623a7ce510d6105f60be8a5314960c6c722874f03ba23ec71784ea8e9f05f45298e4512e6292c18d8333094e18f42278a4d09ca01d42548a5108a2136409a81730d5a1e8c3a78f0108d139165298a4b063612c427484e503ae23ec717c2d3087e11245268a4f00e62a4c0568737020e1a7e395869e82fb11f40be49819d921a6a3a1c743085d1ad63d3874288fb18f42f6864c82fb05f40ce831b08fa0ccc1928ac507421c0223ec17d0c7a2a641d286b503a211f2380c63d1d4d11f6380831b05a611f2380c9251dae199c49346b59c5e1234274447d8636021c641843580de01cc4cb417d886a2b6c257886110c6067431e85ed0d6a192a0b9c17d08fa05ca35ac6290c4e124430386030a4a13542c1850e886b067431e831b153226542538337074a260456e86610cc61c0424584970922167455e84e5039613540a9843f086a031c2098a8f15ae1ad426e84310e561d2a4c0c3a51532265419b84a7033a18f41b08c570f361dac3598a8f02a6260262bc5fb0c9a176c3118a9b8ab22b5254cc1cf1ddd131626284b903551c96764872488eb116423a4a97815a110c0814a938ab2128c03983f5088a103a548c6070ac61892547c17b00ea2b5223ac5eb08e928f62508ee493c71164769498185d62af2485c6530c52165c2c98ec690bb158c2f6862490b717b462b45bd86be06da18dc5bd06362a6c1cb89e310ba260454885bd06362a6c308863710b6198425483af152e3b7451e485d8962216e2de831b1536184431b84e50cbe1704327431b90ba216c54c84df1daa07640ed81d313c626044858a3d094e05440c78e45151e0e1c0db86c30f4e1aac549807102ea04d418d8ef89c8b217476a89e303a628f40c781d91302054442d8a99094e076c485863d1dd22a4c038817509b61abe05686af1c8a06a2780c5db0c993bfe0a48141004d3bf605681a890bb21741e785bd0726217218dc4a9152d0c6618c849706353bee26c813502a239aa744c6111d511b9e3738e8905a93be60968135152e3bde22c85f708e921765488eef1302278c42e8a3d1dba2a5c77ac4a909d13b760a8885b15320cd425384d9026a05dc73586ab0bb61e9c3618e8f1d8a2a3a42ec5bd02ce21745478a9110b62a647778981094e278c2748a9309522a5c3a8c45109b204d475b86bb0f321d4476e43978c6e18441cb86608e271e8c3894ef388a20f8c2324ef1807e02fa382c7a70e093bbe25884e88b7316e454a4eed87ea3b8e3d3875709092a56305860f0a1d2a3617083108e931e2c3a445bd951a278c7718a9503a628f40ed890b03b2260442d8a99065e129c0ac818f09c23bb454d86371dd205dc35587a70d86))) (q (ReplayFast.packedGroup 6 0x26540a884a702f61ab42b084d9026a1e8a3d3c9f90f622b6c0e88a4b1cf618664ca8151031e138403484a70aae114426c81350f4e28f41978abd15aa2b2439386c50d9a158479d846907fe18643ac4ac986ea2b247448adc95930dd41c38c7515911e9e0c786ab0d5a397465187a69dd30fd42164edd8a520fba752ce6102e93a8610882ca9cf7395456c41a183423bfa72ac4a909c9393e30e84689c9318dc32f442d882a10b271fc2f5049a0c7a63ac21110b70bac18c47b18f6212ac2ab85eb0c4e15b463a885a995b11c4760814907dd31d623889e3809e0fba4d1c3e302ea398479d47b18f6227e44ca8ad9026a13642508ad507c63cec3a987551ca213d4752840c8f632b64034844f0f611e8e3d18f3a8f6327e44ca813509b212843d18f3b0e9a1d5472e86c103a2292c0c781510f4f06d40d480c71e111e8e1f18ad48f43163c2e3479f8a520faa3ccc6730d21155e2ab89f88f2f010402284728f23109421686b50e711e3e26e8ea08f1715fc72a478982ce1e3a3c3c4e118e91dee26c8cac8ee3078c73d476d88a239222bac49d13c507d629181f48a2314442ba471b83c21c6a3b5c33313451da61168e4e85c70794171472b839e38fa0dcc4e1037108260f0820885cf079417342e583ca0b92174c1e505d108360f0820c84170784105426583c60992130c1e304c1099e0f1826684c7078c131446b88a211aa0f9c1df03e507e60ef81f8885f1374217446988a211a2232c45108c906f627081bc836b13840da41bb89c206ea32ec4df0cb910ce26e8432885b1374216443189ba10c20fbc1df03ed07c60ef81f08e2b1cac38a46bf8ed61afa339c7910ce51a963c886a48d0f1e44343466f8f4219ba38cc7a10e311a8e3d086a28da31e84368473f8f161cfa34ec78b0d391cb63cc872c8ebb1e643cb475b8f461d6a39dc7a30e751c7e3d3875c8e231e9c38843f78e3e0fda3b3c71f0ef51a263b486888ecb1e243d8470d8f121c32353c7890d4d13fe3cf84fe8ec71e7c3c346958f3e1a5227fc76d09fd1d863b884fe898f1d9c263475f8eca131a3aec761098d1d6e3b184c6890b1d7424247598ebe1212396c75b090919f63ac848487ef1cb41fb400b8cfa002a339c6730015083e0f0820e9da705640dbc4e1036d12d627084b49d7f076c76d459183c616421f5c3db07d5176622e85d88257117c095420583ce081210fc1e9043d11e622c847888e71164239447788b211da20cc3df08310fb61ed83ec87df0f6c1f7427383d609ca179c1ed05e50a8e0f582a29ccf07ac73349e3888e278a75ec1670756072a75ac3e308193a860da84c3085d39ce08c80869ca718dc1d74e458b262a52687c5470ae131762cb85f50ca5316638986c498af181404447418ed61d025b6c3f51c861034739873a959b05840c34a9b8c862a6a565ce7908151d0e75a81728e67073c62c472789c205440db472589b204d475b46c38c7618e4287417d8d8612bc0be47218f321cca233c451026a3adc72384668e0f3c1c313417d8d863aec0be46b987921c940bd44758b2e1c1a0bec6c30aae0c6c390874302fa11d4572899f00ea3d047a6808701823c0c62344758aae0dec7a0855706361b0c3a184e51e9a10fc78c836908ea0b4c21a83c90e4e1e2c34e8f2c88eb234448f8919094a01d426d81530f0605ec49186ad08ea1e8c09686b91d6d05f62ab8721063605f44c98acb00ea3d047a680871236030416980ad18891d0e19283311e322642390c6c30aae05f418d87430e420c942728a99089e030478c83b3158e246477c837b05a633f2390c31b02fa155c361874306d22b342728a99087e113c52a83790e412b3618d817d0aae1b0c3a18369032a137c31a837b1532139422784491e3203041d98acd015a343a566c921123223ec25a84db082a1b1464787a3025a1d8c23a84c708a2248a365c6cb1d420f223abc2070b3a0b123a1cad30e86137c32384e5031e0e040eb844912363af456646c38aae05f418d86c309162da43ab48619e560f22360c72b0d811d5e258875709523cf45b68667133a2b8c4308aec96db267c5728aef10c301d43c1c4d9026a05cc7598eb68d871b0c7a08a8f0636155c3618f3d1e9a021c0608783124a267403780ad188d1e0e0608667133e2b944938f0300ea0b4c6224721924e0b4c49383c90e4e1e2c34e8f328e0f164c28746c38aae05f418d86c315c62b2c27484e515320ccc0ca836903ae1124526891f15be13841bc8c568d8721842ab817d063613a42728a9903ae112472284e1031e1b0c568892515d20de475e46c3831e138421f83330ab2128c5b485f90c222db43838783096a1b0c3d387211e5e0f241b4891a8f072b043c189188e0f0b4c48d892112320fd475f81590d861b1c3d387990e5e1c1c207822d06292db631b8edc96d318dc7744a8f8c6e1bfa431c5e70bea169a430c55710c22b8c3338ae490c30c6c0be85570eae06542728a99087e113c2248e4509c20de478f8667124e2bac169878381a23cd23abcad10cce2b4a3a1ca9914911bfe2d98f468d671e4437f45bd8d763b240b945578b7a12bc272843f0d66265430b817d1592065443088630636113c2248ad5123a021c56b80c1094a01d426e84db015a10545ac866b0f621e243c18557098e18c431a8add0c0a3ab432f85c30c49155e20a83f509ba) (q (ReplayFast.packedGroup 6 0x34ac770c44913311e2e4cb88d118ba03041f580ad07c6187468843f3932e127427087fd0ff6136422881591c5a180436286c70ac21cb41f983f51332112462e878b0bb63bca3c5c64d0ca6133c31c878a836f074c4b987fd0ff60e5c31b87071322267478081b6886b12bc75286090bb618b44cb85550ade0f8c223849d063610d478b41b7893e06dc36285611f5a11920dbc159036e26541ba8f93132539ae65181ac952305d41878f9715212e062ce85c695a305442dd86c70c3a3b2451e4a918942074c0ed8a91170239ac0a88faf0bb63b14568861d147a1aac72e85bb1c5a2aea568c4a115a12e0625081d303b6136477f843f08922e0447d8a4d149e01c47ba4b819dfe2a440ed8faf0bb6189c2e28652952312840e981db15222e04735ca4714a63b845264b8182a22e0474d85db1e2639ac3ba8ac69e271dd45784a9183a6185c2578eff1f563e8474d85db1522189c78985690b8a21dc43c8f849f5f04d426c84a108d21d3472e8e9b1c5a24627d6c3e3132d3a7e19b806f02e52b4626f813509b211445298ad1031e18d474f85ba8f171e2c21b4fab94aa20fc420870695b3074c528886f10e61c1c56c8aed159e3c0c1af899495b318dc1c88ad91d893ea600780809f4f12bc78c4ea5895e3b3a74dc151031e128409a84d91d4a11a43a687551cba1b0474d81b49f4b1c7c35b4ef7893a3bda735c151026a13641978f6d1cd61aac2ed8e5d1d8a26543ba8ad2970304d426c8b81124e39ac7d1c6371e013e860ed87c70f92249438389269f3f0d7c7164ca5813a009a5c0c919065e24923d4c5250ca501ae33f806b00150c3e0ba81db03a6239c4e9895f13fe054422884a113f601c45c08a01061e27d41cb8a030bf61ea41c589f68f531284228815109c218d42dd8197070e1b143638ca50e5a1ea41f983f50cba27f42ce8449086e104c7cec4d70eb50e2e1c583cc861f27ec038815109c217f41878f030aaa1aac77183f513fa3e6e22485b50b992e064fd8eff087e11244fe83e301a20fd45c04f99872a0f32383c6371d5a1814383865e9f2f0e4c1e64f05866e3c127cac3df09a93e4e2d98e389f230ff43114f6786ea0f32082c07302093ca61c683cc8f3716c421b430f865e17f478186ab061e39743cd89950c463b944fb4f119e3227d2753c3e31c292b6e2a285270a1d1c060ce870085ff0bac380830105fe049c7884ad98c9e14b47548f290cc52b5e72e85ba95ab14b4525c57f0a1d1e9e06887a7086127e60688100923b03440da45bb832e3d9a0bac175096213a40ba84b103ae073c48e8a4b13f2063c26d80ad15aa111c2dd8e5508922b5c20a83f501a210bc3a28ca30e7606a47ae8e428b7705d40eb891d15aa111c4fc80ad09b6073c525818f09622b640be8451093a0f8c3b6812d1efe139456d844915ae0fd45b680691d4d16de2dd85b70a1d104631b84db031e0f8c3b6812d1f221b14398840b0822120c03481b7030e0dd424b86609f23158478084649c5b063c7164f8f831e06da744c0d1134510ae2328e8908553e3626b8e431d1211927c5c0ad07c633327c4c71f0e713e1e35b8e5d0d6a3dae7b581b49d4f05d40e78a4b03ae247406884e10962061c753814d1e110fbe2cb83ee9f0b1b0c32544c1898210a2722c5971c893e0e20a871e9f03012c1f64f7f8ade1aba7bec0d103713dee2598f778ade18b2071c1cb01c3038407180269d4f05d47bb8187029a124c753872c9ef3181432f4f77891212540c3456d8ada143a7b5c483085d26561c181971da51e9e26181b482eb26540ba891d0f4e27e47b58ad509d213ac03884a9087e112456c8ad709b23dd605683e316d93dce31e864e9e9f02b47a74f718c6e3dbe30883ad0cc13db60a9832f14793dae3d38995094e191c56d4f6987c2109a7b3c3870e4d3d9602583ee9ec73b247844f61812602fa7afc56f0c4d103e1fa80d1081e3c22752cea508d1103e390840e9983176c23247a782ea24744ca8cc1087e2b5403884a513f2138c2248ad7015a136c3d38b6c970310343908f088c83054c19785fd1e062e043204f5d87c204b42394f5b890605ea10bc2170c26154a7acc04501013d5e16b86790ded3d562148f538e7e1af2727ce4f02e51e3e0a880d10f1d3d463a486c8998305d448e89951caa2b644fc80c1026a02b46604f4f89b6328c39d81a91e8f130c2134f3d808e02ea79ace6102e53cce30682ed0bb13cbe13783629e4b1214728840e99832b640ba891d132a2b54038844707c631346608d2b00820fb278fc35b09a93c760ce81ca9e2f104473cce7908c93c2636387470f1d3c1e01f80bf002e0202781c153065e05ea4d1c3f5085d186602283ec82eb05d421f84eb02ea10fc4ca81d1149627e40a884db1dfe2b5456d84e5094a12a456c81350c32268a77fc4af09c93bde1f18f3b084a3a2639f87529597135c5654175889e05d2565c3e315963cea73dc163004d354e034840c82eb05d42754ca787c6354a63ac4af09d92b266538e2a957b105421747b1898610ba0bac44f02e91e9e1f083e315b217dc23847a388f214dc18247858c6e198a3b0c3e31e7514463c285108aaf19e43b0417593f226543d88adb094e155c3d381d11496063c0a887a3065e2af456487270d8e3b240ba812d026a2b6456ec4a91ded1e8e4fc87a70f622b6c73d81d11496) (ReplayFast.packedGroup 6 0x2e4013412b85de04aa0adcd0908c632ea095c15b0255057e6f08d7b053237c2033c15f00cd37a60f681e9063d35366f08de908c63532531c37914c520ce2288f9c904320cc41a80268bab208c410802689cf39e4205444b860a0bf42ea82f2838f0e940e341c38896139c244848d087213440e1476189ae1d82531c37706f6298a48dcfc712353c8e26d8f229e0b129c7824acb893a2b2a7f3c4a720b508760f4821c9faf0dfc8064f8584f63f9a781c5171fad314613b8c508e03129c78143f787b20fda1d0c4a71f0907d61d0870083bf077c0fa41cd82ba0732830c4a908e53f262588fc8a0bf18f4773505d83b23bd20e6c1cd1c811e4620a8790a0b717f41978622a0b317b43295057895211c2826c7c1106a20bc057842a98ef127425188c48ed3134c32741b1836241343b48d6b047231da82ac13519792b5e56b874ca0a70d5426a5051888e10aa827c0ad197d411e30890469efb18f426a479b870e3df2226c44d0f353a9e2208ea69a2f33e468b827d19d11e6e1ef83dd0f3541360d88c8b1afe089c6d4504b832a1dea824c4b308b60f74304904782c21262822c3db1fc9410e1c982f287370e6c76c504187c6229a81fc8b707c623227dcc3351f7115b62ce85550b8d159e2b3856c8ef712843bd4a47958e291c1c38abaa07b012c81dc52f001140e62d785a90a1d40de108831ea06b07b40f583648b1b16342874fe980b63fa2819c06100fd40c600980c29f9f01247e7502f8a5640b60248204a05711f41d94727832e1c9a814c52b04a2409e0218204a033093c80c46d780f21a2436b4feb84f63faa1f8c03307e10dc61b88622a04b0abc1e650238bce143a10ec509043a009a810c54b043d407e030805f058d40268048a78a03b0e1c579501b89e60b9a80cc54b00c2087a80bc7211e4d403e01981a5201d40560c5865ca0270bdc32650118616279252bc38106fe0dec52b500f8d2602d2806c389070a2992805c0591fe940261c18b1c85cb0d1c18482e4a00f0c34105500580b2083a801c57b04c9400629d855c9fff03a405e4ffd80b63fd27fdc061004d3fe602d820c9fef3a1c1054ff58a8208327f9c57b036d3fc602d853d04191a1e34386f49fdf1d9c37141b7836e0b527f6c03503e13fae047857b05b206de0db82649fd30b64742820c9fcf023c1324fc1807e04247e04fe5895617ac2384fe38b5a0fe421b4fe18a52011400449f9888627e27efc4691c8e3bf2215c49d0855026e093809b004d3f7667d8d790536379a7b6c0451db931c625384d9026a11a43aa84f50d823db40d480ab0f9d318629785330ca506c60d8823b045e091c63041b1836209041148c70836306c46324fdb802202f26b9cd731b96363413b8de49ae73f6c13c828b1ae53f6e6bf827f1b793f6666d8d8d1a420a346f24cdb9fb2340c1458cda9fb30a5c1488d7e8b733aa431b85b89faf08a40f94fd5801e00740a54019801a00640a54fd380420054061491b923602b44fb4fd180863f3e29882049f9b18846864ef99df227d27e5c6211b853f260ec84e89f8f02cc05788ea9cd7362c68f828d1bc5396e73586c4897717cc72d8470836308d46b241af89b602cc0d741a7834e12ec0d845478a8e1852235c65510e211aa7e2c5970be6192a31fc6630cca183c31f4fc380963f0604980bc9f7f025c05e431383c2079418940d781ae09ca7dec5650b5e173225ec6c90e921b1c27080d107ea1cb425e842e9f770fd43964fb9894e05da7dbc0ad088e040224ac43d0876125426881ca8b07160c20c4fb5808e012c2394fb38b5e0b1a7d8c6610b7316e43314f498bb63d220e3c19d038d066662c834c82c706640b181c4871f0e3c0e34faf8aba01e43bcc6890ef13eb601f80bc9f5702b41f18cbe9f431664327435d84d20d7273dc63d06c105960b28e7a9f2701c40b94e3b826a12840c78e3a9f2302b47c64f85893e128c4df49d582a605444ea4f758bfa17ec5084eed89ba3bb27abc7210c36102a792c4dd07ea3c92242ce5109093cde26c81531e6d3c4e0c787269e0316643294eb1894e01c4781442b89ae0f8c2154e3b82b23ac47694dc18b320ab2200c4011c7637046db829719c938ee13b828d051633aa6e0c27f050233ea200c4011af233441428d6c8803100466782911add34ee13b828f05163732628c27f0506379a200c27b04f233521ffcde91a120a146e0417988a20ffc3a687550ac23b8c27a879502f2100431149a98b320aa223dc1511d621c9a235c60113510ffe228847b08d60ffc0bc86ab09ea3b8c3ce8f9087ff0ffc2038ee30f26188a56cc15902a625f2567c5490a8e12623d4c439058210da293c5270f512a462fd85fd126926ae0a9817690e317ec2fe89aa82670344099486d87c63e323c5c44909d50c3e1c68e3a836f39fc3794133995e314407b8d3a825f0c6417a8252819305d418781b71336076c0e9892314a21e2c5618fa715da05d41cb8aef15c201c42528151031e21c4436838b159e16ec36286c70d92136c056844719463b2434e810103523c1408380c9019a04cc0978f568f17076c4918ae100e212940e98a5110de21cc56c8aef1c5a1b1c7648f0315da10d62f683f3895e242a0dbc30f02ea13640ed81d3152223444b9818f036e267c1f98991086a26743c58997093a234462e80c107d602b41f184471f1a)))) (q (q (ReplayFast.packedGroup 6 0x3e5c49848f38242250c1e98e3d12ae180449c8385124607ec09089430fca1f8c0e981d911e6241446e8e2d02b21b1c7648ecb086a2554253832f1f3a0c440969068924704844a18923120a3a3e0e98182924704844a188f312460e6c4ab4923924624e41b581970242250c7e488dd0b7643dc3624e3d82420e6c4a1494f89162da24a4c1d30c8d16460ce85908973166482c41218242255c87a89050f0225244a784410971048687a89050cce255409086468e2b13843a3874b0e5a1b3486e4591874a38f204dc1cf0962436c04d81c482ef054c197817682430ed40d981dd0962139421f84490972253a069c379082a136c0c784e10e3e131c3ad86b70d9a1c543a281ad1d6e4344747834f1dd200cc054812101a6164433c86ec89731054479818f09c223cc87c893906d212e48788922897309d405984b901822e1287cc8f30c7a3e8449180c106da02cc5c284b8a1e33c0484285ed21e112e605984db215a1adc35e871f0e7e18c425c50f5a1ea43cc4aa50f7994642b287ac667151e255a879c7e50fc610d2878c9570cce255284bc2d70dea1b7c7fe4e9d871a09ca38dce9d0e35163622d845d0992132c2c6507fa0fe425c03a806f129141fe83f89be8baf12c427645d3802e003c041407f802e003c03f43038ba6175c18150ef8ba20b9a290c521007207da876c00f04d60812875c51703ed06261858188a18f08940fb50a389a6072a802c3810f0d26ae19389aa9fbb075c7774eeb894a3baa79acf350ec1335635a8e5d031e431a256c4db0f46415c09683e12146069a1e8c1230271094e0f381e904a506263b986fb200a13e4173418584c23a04105409b8312061402f80410135060e1cc83d0828b12b40a28182837b065c0ac838303792b5e7ee8cd495a3128426c8ad115ae11a2803c22b200d16262c48272879f38241858dfe872b0e541e745698c0e180c2878ca90ad143a601981a50169439e6bb8d85045e359a7eed0e71fba0a2c1468d229fbb439c68282971fb9439e14c829b051e33ea66ad0e719aa334414e8fdc99ab0a4c66a50e79b0233741488d8ea1cb180418a50e3a072171a870c6b51cba3daa790cf21152d070e31b864a81bb03740e150df8a4a15c286ec4bf0379436e0ae81cf039143662ce9082a1af113c63a50d5826a11ea869c1350f0d43460cb83790371433e1ba81b8a19b43341c383791679433658b8381165110ce35a8e5d0865041616981048db7295c36d41c383a2070a3b0c49d0ec1104624e841082f312940bc4641894e19027efc4d91fbd12f622284bc9e2f127478b4edf89423b7a5b6c44116d942d62b780869d9f12ac2f58ece8863034485a843099ab0a5466a5097922601c45594d41842a096a65ac07115691ec665a80f71a8113fe27f85dc8ad315a431341bb8d6a397406881bb0372120c3d84797a12e1e5c21246f98df20b627cac45b1f29432e168810294c707b45314fb982a23ee2033c21300cd432616882d306351e9e03481868437086c165443381a21e9c24184329f630e9c7d850c7882a3dae0688f6a8317062c0de4f2f8ce23cbc0134e99873e3a62234c13508d13a161b590ac883b1074419435f85b23a14104413f80ea0d7a095c13f025543160ac837d0375430e149842894af0e0452b50c189d2122c75450bf845a402a85ec36d215942ee06f85b51da142e61fa844108191d3e3a78f26a16f011c0a550b58e961b340da50b3a11e2aa21f3c3e70aad3da620a8f689a2f163c68b8289052a36d271ac1511c6a06d262ccc59069d42c602f80269e573cac0d650af815a0f8c3b6412b833e04aa25bc4b7035913fe27f878ca15b136c05981ac875b08441d64e5f9cbe06e2855c51703f10d761d3835c8f37065c3cd50a992be07ec4ae50a7815606b2841c3e321063ba2852cfb501793ba62208ee8a14710547a9cf53084d3e1e06884151f0e06b2850c6c10e95427e1fa852ea03b0e2480e5083a106425a84ec3e3212d426e34f8754a12f127c26b84648a5f034420a909687d714bc1f550238bea408a21dc5b5089210ea84cc4491ca9425e0dd8f512125162e1b184198b16106284ac4431c85424e221842e9d13111c20a8e88a1231124575508f8422216a2f2c6c30bc9423673784649cbf397c08147818b6211243c5878109c9422e270841501a2110c26081b508fe1d6c36247038e060b9a844c415106537060fd8dc0a10f084c12b505b8c6e416c5b44ec18be63b02842c6371f411796327864d0bca38c2841c7490ea510b620a86b50e3e11fc216508180ea05ea6b9c54d04b518560f481eb036235cc18d45098a12143430a80b8a0ff262c03988dca0fb0fb41f58537008a14a412e507b8b82197a83cc72d0ebd318663083ea86a3078c0f28350a0ef07ec18250758b0a09ca839c1e703d60a9a838c48b091a0c7a837c1fb055926064c08100a0db27341f189c280a301441b7506b862e0bca834c2e105f9419e3638ec91e09419631b864ea0c7163c21544b98c9e163c25c505b9c8a193a806c061010504be108812e9f3b0cbc7854a6383ce0bf23cbc58f0bb619420c1c7970305295e1be837915f51b6e52b8a6314dd130620a80d1036a3d4421744b9897213021afc37902a21c9c1af86da90b70e7c42d43ad8b660eb41654e799b0231446df4d098bfa17ec58240b987ba116c24c40b7816e) (q (ReplayFast.packedGroup 6 0x6062278efe820b04140b580e90c8e250c0c0447f89b6063c26f84150886130448e843108fe1b1432b875a8ad3063c63f8efc830307741da80c8820b04144cb89fb09b63bfc21f844915be034466a8d6f0d2e2a5c7e483c502e9041607481050182207c05681810c8e20740ee886b10d215a40be4181876a2bc40ec905d18ea0604666844907c62b9a578c999089239540648c74903f27f440ec4491dfd04162238e890e961b3434f810502ea034440e818f1ece06e240ec81f103a10d2082c0d11d5a12bc1c090c5020a06e418d818f13ea18247bb4a53875a2bc45298e3715da3bd472a843f089e1124571892515d23a24068874b0d9a3b744ce81d9140205d40c7838103713b7603889f9140138de1d68af11dba24947b1838115c6280426c8e37133a12c4272843f089202b41f18ae9212a06ec39c4f63940205d476e8925031e3d8c7e4899c9ec7128409a90af15c53b7623083ad15e2113c7128a01133a38dc49cc93902e938de26c8135070240141e190d485ff0f1417f4caf96da02b45004a499dc61d3484e494f81a211141fa81511ec63baa0c0c3ed0c320602489c1511dbd219e0568cae875b0eb488948659caa03242754411894a01c420743ad8caa3ab476e83ad0f0227ec4fe841111ce219454c89d301a23a243a586cd218a43444fa83a313ed21963c089fd13f6239c4af8071151e257c47383b503ba274c86080d106ea38da208c3b51e9a253a1d6ca8f0caa3ab476e83ad122629244328867082219547568edd075a21945248913076a05f447d8a51018202b41f1907d19fd219e1da86370786193c63080c110ce07747a084eb091641ea433c6370c9e12c477784e50b8a377467c8dd9080e0694641817f1a9510464898edd075a219452483b5123203047878b690c22104467c891b0d963be2208c4b109ca10fc194862115863be4208486590ca219c82d4a49876a253a1d6c3b5075a253e7ee8919929e3d02489c4a91f210eb61e383bf076a05f448988fb0f02063c48f892109460fd41d681b90d921d2448c84a90962048486a88d09233139421f8abc875b247c3c0892107ea23ec27080c7075a2da448c848b0bf212d40ac8f910fc61b342288758922718dc78785b31492068c063891320b529267b883c5077e1e045b48f0f0916139421f8a49149e2b0472dc4db015a063c72d84b49493434c5268a4907ea065420a8f232142424a869c18f03761adc7914edd94021e045748a8f14a63b74272843f089e249426d8cd501a235bc34b83c5152d3e462fb81c315ba05241f784709dbb122c25484b11d522bb44ce83751d7343541e190d29d5b3e4476e8eb9103e207475644e7893a0f8c22083f509cd3e4675d8eff087e44940be8f5f224611242278ae50bb63e42894c3271e6d426e09a80710ec2426c79651259f9244927c8caeb124e0f8c24e8f90a24b44943235127831e1dea892d125076a17ac06451259d723b7643c88770869013e3d19057009e3b72891c87910ee446c577512182ba295288fc1ed1e293dee1f18e028ad33dec2b785690b2616a42e3485d8c0e217288ed029000509c613882c8a23712ac2f5890aa23307544735117864e445a7abcf570e8d445e0a991158e4a3acc51e5113873605d20e1c5f7038536ae00d802502d202e26d1cdab0476368a649c3c9192638ca888c3e316d90fb602783eca1ab063c25090d48347008401281a31f29443e03988dd89ae2372886c3b52217250c0644e3580de065c71a50d389b2434a884c4db1add441e75989aaa20b063c23d4f3f9dea3cfc72a5103895e3d02297c1590a5d157e02b840700f21de42af51018a523d9202dc53d0466016a87fc30b041506260918188a1fb1dcc3c64c5b80b214f411a820e80b7016c62d50fb8182332a87cc0af01662332870c0af016623d234cc275018112de38b86e880db03440c780ab05a2040c34b869921c2328c25b406b80da01aa86ed0dd0ec138ee1be83271c7543de26c813506f20da43c350f580e2111408046cb86f20ca43658994a1e30e943994f338c723cca79dc1351e7543763a686b51dd13fbe0ed86469e3f0d6478f4fdf89b211a27d2c3e11f3b17dc82b4f87826a12847ef49f9815a335434b89f89e6304b456e4e4183a639042468f209e5f00fc0408f25802e02f20d4c4d9026a06a2276c4af03a613b2790c1d309d13c5e26d80ad21293aae26f84d908a2065439286351f4938f60eb86469c4b075c2eb4dd1859e3cc26b7c18f015a110c7c34c7f99aa1ada0e3c0db038d026e0ae809a863307b40f4831898b708347f7855a90b7063c0688e3485ff1054790842e843337442038c7e834318f4175839f10b60d8418082ff04320682628c5991ee50ea61d48eaa92af1004153817492ab0cc409a80751e6903167338585018a09ca4a1c5f715ba415c329814907dd084e12e825b03fa084c797493981920f4a1b3c1ed03d60d9a498ccc701d6316a491c2891ad9244e0f481eb058d1b0622887250d821d62482c9051a7631446db49059af2363c13e8d6e91e7188430e8e2491bb111c1f18f16871f074c1c747e587ea129c79287590c4213d477547e38242250c79487278e4e04841e989428e4f38f44ab89390242250c0e98905070e076446e87270d8e3b240a888f312261f943f1843512aa0cdc253907f02f523ce090894311e6) (ReplayFast.packedGroup 6 0x1f044178153064e1284775807107c61ac472890b88a1b05ac284c3b5220512ae26e83db1fca105441988b288ef0f6c00a80250042006c7f2882087fb01c433f41bf8c7a14320bcc4ab0be211da05cc83102f2228c05c880907be116c41f88b107fa22fc19a8667118218dc26a818d037e113c3f080710b7a3bf20dfc3df08b618dc26a80b9101213942758e55091622ec7548913037e212a1fec8b1017220240bc83db002a008400d84af0c8e3f947a081d1117602f43f08081015a0f8c0388c4a817305e445183db002a00841fe88c10172212c1c08eef03ae20c43f08667117e41247f288b1017a22ec05683e3205634a205cc3fd118212c40ae80b90a12220430488bf02f2199c451450987fa073c258815d060e191c28443fd89623a8c1ed83fd1176051c83043fd87ba116c258904711020ff439a88be87fb05e44518831109613642288e330d8e1d7436285610d9a0564270849f0bfa0ca43ac863703463b142ed862308ca0ff4458450d833a3e520bcc1790c7a219445f8fc910121434440832f10d622ec43685db1f2a20c40ce8efb109521b6762817890d7417c0bc450d871605e60bc88c1073a0e5e31b81a282f3219445f8fc91012129c1cb888102a60cbc2fe80250a1a0bcc44a801509be0e14418883f220a212c0e98ef51176052c45881790bb60c021cbcfc91012225443288bf106221a445d839711822b447cc884a90d30f6c7ce48659f4e11f482280150a1a009417985ed06023f240a548418c12059c05c483f87b604b409a90611175126626584988b4b0dac85345a38b4613dc2d2481d81a21a5c54b47fd9d9a11c41ed850e8823054420847fb9bba18746fd47e59a32188469b47c9822e03023e3c7c70c3618746ee8d85051a34523e3c7c70f9218846c3828d1a311f266ce828d1a6d1f1e6fd878f8c42377a397ce2f1e5915de2bb8f848cff0fd41f1841521723d0c21746418e7e109a242c3f5090a42e230cc195094a0f8c05681350ed913fe822911a89833c5476a41e183c2150433f446998ce08b46b4440f864e0ca44ce43ad844a37721cac5e71e6506867ef8f3b0a3e13fa0b7c44313f1041639c842881bb03744fd80dd020a05bc33381751f92068477a8ae1132e3afc48f80ad01823324197861d157e3a6c1ca8a4c834304140b7866702ea3f24886416f81ba0eb457240dd820a0eb42078667140604141d6840f02de199c575909915de21dc43c8469066a05ac260892701ba295471d90f71df62b1c56985db0341130609a80711e69103e234816b2216103a234c16f020a0eb4234899f1dc2199c4324469820a0eb42588fc909ca05d43339090881f05bc2078eef1dc213aa207cef502de13ac227878b018227f44908ae7015a0f8c0388c3f0c3233320c1c071094605442078621129d05be1fa8105094605bc260816b0c821114038840d0e5e1cc472e86b50e761e3c2348175221a060c78b89d288d31904222816f07ea041425184c100e2103439b84f5075a199c19a8a0308d205cc7988aee8c830eb43e38927140613040b781050946113c72a8aef09b204d479d875509ea19047dc8f4d14a91f1e08286670c8313040b58865087e113c47386410f13250c3f1464189b610541fa813521ba2b2c77b859d0aaa1e82260c105075a1304320899f11a2199c75f81748c8304143e383ad1fba249a260c16f020a128c1d684c1025a190425887c91406136c0568f1716da1ce403486b5030e3a24890464181d2030420a816f07ea041425183ad133e257c33384db015a3c5c0ba8b6d0e7201a435a9093221a03c449844c1820a0eb426086411dea1e244cf89730cce074c0ba47899dea04141d6905d039e05d43338a548c8311140b783f5020a128c1d687890f92280c3208aee8f9304143e3c6671f9205d23c4c44502de0fd408284a31336257c320cacb015a186c7c644c1888a0eb4260856914051306222816f020a199c0ba8e891f921d147a7895e82df0f847ce84c102de0f8c4ff44c1820a0eb425883e315de199c40e416f82de0f8c4cd416f87ea137408283ad07c62bbc439886f0cce17ec0ba80c91d7e13ac06087e3087e02b4038864116f233244fc8c3f0fca2b0c528878902de010465b4469826a136425184c11e4e188430d81731cc211a2260c7310e6e158427a8e4e820b041426087c7039e26740e8892515c601c42528a01015a136c22380c10f922db457484492132313430c8d2a8f9304142608ae307c20f8c7ce8aec8f8f041454c810509823bd4576899d09423d343c5892515d22b8c03884d707c632ba2f5c1d121ad13062578f4d15323c8426087c70f92013e2f5804f0c4d1f2677f8449087e12bc3e4817d1e211f262578f5f0ade176c3168609157e2b0477c8ac3094a21b2260ceff089210fc25784c1132e1ff43fd899912be02b488d890b1336176c1f1849d1f191f1e2578f2102ea3d341938153107e1f243e388e7123e3b7c88d87e2907f12bc7908175064e3d3454c85ed1ebe0c6c04390c900de320a082c10514a5207e2ed8f8c903b05d42748fc90191041608284af149a210441f8eff1216446c21f844f0892176c52888fb149e135c1f1849d082a0fd42328f8d0e9a1d4c35a8e51212603ac85c44bf80e203442078f090aaa18b42fc84bd897a1cb425f891c820b041425781810f921f1c78d44c191a2))) (q (ReplayFast.packedGroup 6 0x16f4257884102420054012904502960f6c010801b110604d405e8fab10fd006e25788410242054c1938601208a137400a8021003602f404083fd1d8622ca1fec153064e180426e8451094228f43558ee307ea06fc4494121a08a1f3c09087bb0f820c9c0a98edf0fbd0e3e32381b4839b12ac0da83db002a008400d80bd039a1f6c450882b015a0e3c0e78805208a0204038904118950e3e3ed80ad07b63bd48208ccc839b01ac05c8015004a008400d81d309da3a5c21f851b0f82209c4178821071e073424e80c707fa1fd228dc1d31d2e005401080bd00d60f6c72087d311263e2c44b44ab8bd606d223bc12d0f4d115e1ba8f8e885f04d44d541b5885e3f740da442f817206d441c842f088222d2217c455089e10bc45a4455889e3952217c81307b6005401288c5029604d465341b580d6226c21781b50fda204c41c80150042006c05e88b5010202b40388c3f037e07721f3c0bd07cd06d600d8021036a039c0358e41113506d605c806b11361fb422a842f102620e41c7885702a2063c0da86c90e921fb474488b488ab031c0688857071f06741c7442f8172115442b801b0042039c22b88390fda0054010842e88af1fb422a8857017201ac44d81d9115620e426d8d6f06da314443a445580d643c444d442f817a11da099c5f71e0101ae0358fc900d63afc099806b0172137421787f50fee201c3dd819509b60e740e98415102e3bd431a880d08a20f8c419442f802a008405e813300d60f9c0e988190f8a212430c8869109d0f9e00a801b01020f6c01280211dea052c1f3882f10421f041f1807118bd0f9e1f387e31cfa22ca1f3c3db026a351465b83e3015a1f7a099c06b067e02e40d9813303b621a40d186310c6e17c430288350fc622cc038816e82670f9c00a80251dea052c0d9833f01720f6c010801b1db6039c04081330f821eec3ef872707c604d46a243e7802a008476d80bc87ab37246dd828b1ae10d2e6518f22837b0d2c38f40cf864e3baa035c0cf037a02e439a806b085e20e41ea833f0c6e0f9c0d183af0fea21a42de442f867e10bc41c83d58cce20f2035c06b08aa113c7128e5518ee0f5422b8667102d115e33387511191115619f842f9e9a0e5a1eac4db18ee204c40488c480d712ac425806b0fe6136c0ca836907b63c8c6b786bd0e7e199c78b8859207e4184254812d01963a8c40b40cb866a01c43a1406b802a008405e819506d20fd426e83db07aa006c3db87ed1196105422084db015a3c8c6b786350d6e215c43686b50e3e10b40e7842f08aa115c5c78b8b0b42167c04088130196146c0358b5890cf166406e484b8b1e06541b4859901ba20fe20a844109b642b40598f548fe7199c3f94735819e06f405c88b50e6a199c45b4735905e20fc3ef819506d2105422184db1e4602b46b786bd10921cfc214858f1532201c4178e5303861cd241fc44f1c4a395440388b321ee3d34424447b894e0cdc71a40cf819e1f6c23d8fdd100911ee06787db1e9a11ea396c44f03a2398a23dc0cf0fb606f405c8847114222ac23d887d089e395441588a715a23dc4457447b908e05440cb83f5094e13741ed85fd065e0e0c4ca847b0d8e04b4396845120c2229a3dad06105f6415a1f3c6371532068a067c0b9095622bc41581950c6a22841fa882b01d21ed426e83db07aa005401080bd082a110c05684db107e41840968efd0d6e1ad4216871f085e16842cf845508ae2e2c06580cf07ca0f9a41fc4db082a1374453904108a220ce7c48f16898f0f6c72a90411a5512ae19f8637151e068a0bcc3db025a04d40bc88c8886303dc7f541bd895602e42188833037a38f43ed41bd837a212c42341bda09221f419f84dd07b606cc0cb80d1037a1b347f2882b0346229c318845109b2105426348339f9210c223bc0d110cd10c625784ab086211dc82288331e42213a419c0b9086212ac23b8833082a0cfc26e845109ae191c0e981db10321f140ca81351dfa1adc437871e906712bc79087f688ef211c82288a7100a20ac2f587db0c322282218c4ab01723bfc21f8477100a10c422787da88630f6c7f288a709ae054420a81970baa10c431886350b3a3de445744778c8e0f6c7f2819703660cfc0ed81a30c6218dc2f8860508ee43cc26d85d48c0b10540cb84dd09ae20cc2ea86c50b761fca2f8c415032e137440687bb102e20cc362879a8bab054484544b584e60b0a255c5f1095e12ac25a8f19100112d6255886b107e02e41ed8015004a008400d90491fca38f42ea88830f9e0da426c8d6e895702e42f8886b107e18140cb833f096a12ac437c631034512ae71e8415032e137436286c9106612ac3a484771d120da426d886f0fc5181618384af032e13741ed8dab1fca18144068817132a18d484486c490df0f6c830812d1fba323c3e0486b8be202e4425886a90db03a426e841509b63c8c05680bd0d6e2de438f486b8bd641143fa87bb100e20341b481951e460f8c432c6bd0e7e3c5a425c1cf0c8d20fe2f880b90fee0f6c71e88490f8a206426d80ad06d206540d686bd0e7e3c5c1f18fe5109d20c625c80dc8be302e42f8850c90130f8c23347e1994642f22f8d045095e21042f585bd0be21cd6459911710fd17c639a8153064e17c239ac8830c321f3a2f8c19506d244543f18f231d663baa2dec015004a008400d85d51042) (q (ReplayFast.packedGroup 6 0x2f5430f8ff121fa1782128cbed0996194428e8bc103aa05c45b28bbb022605ac1528f0680032e945f583af000208845f683b503aa14745e081e702e22d943a8824b04a22e5c5ea8bf506163fc4370870d0c420cea000c3af04421d0c5d28beb02462fb41da833d17aa0c2c19c87090e161dcc37d86a305ce0f4427c8001041d0cf61d782210e862fac5d28bed17d214745e0824b049a2d945fa802d07a219ec387833c80a30c241a0805105c51d0e1d7851d178207ec5d28bef099613341b28beb17da0754249848701ba0dac3a1830b17aa092c1268b65030e2fd40b887b7135d1d0e28e8bc103f608845f683b517de2fa417186fb0e120cec726862102e22fd48148b64875f14745e081d50996106432741d58fea14745e081d517d22fbc5be829103ce117422d8bed10020aac3cb83af04561fca1d7c1d508b21e5c7f08bf317da1fd43ed8b7d17de14745e084cd099612442498743174a06944f7846317f60bdc5f5836513ce0d041d78bf08e8714745e081d500861d0a1d7c3af17aa0c7c80847978a3a2f040ea804308b2117c3cb8be917da2fd412287f516fa2fbc2488487174a0694316862113e120065f4851d178240a418d824517e91fd60ea8be917de2df4148851d1782124424381fb049609445f68bf50fea2e940d2880105ee2fec315861f140120065ea8bed0922124c5f5831f061627d23facbf517aa2fb428e8bc10922124c24382fb05ea2fec3158beb063e187c1858ac483ab2fa45f78b7d052214745e081d50fbf07ec06e41d596fa2d945f480f70fb60ed45f782910a3a2f0422c845f0922121c3fa82ab04022fb4121880105f62fec3ef8bf50c56187c5dd891503aa052a3efcbe904861f7a400cb6517d22fb41218bef16fa0a4428e8bc10926121c5d28187034a05c485447f78ee642fa3efcbe90a3a2f040f385bf0fbe2fe45ea8e8d217d1f7e22e845b0fbd1fd65f4831b04862fb23edcbef16fa1f6c5d281a517d20a4428e8bc103ce117422d8bed078205d415581fb13d209141158bf50fe72f543efc54b1c611f6e28e8bc10fa7132c17d864c8f8b132c32842298a2e08a429e855c8f8315143e247b788b21eda28ecbed17de2fa414582370a3a1b4437987c08f8b117422d852514951f065f48bef07820b5a28ecbe9046e2fbc14581f103e61f0428e8bf68f83116401e803517e640f45be47bb854e03723dbc4071f022fca3d3c05701e201e219ec621078e0cf23cbc14b02fe2eea3a1c74317751d4601f845b08be024c858474388b2117c0bf814a8e6b2eb40b88b708e4f2eac0b88b6e8dcf2d8c0b88ba28c8f121c26a461584f2348a144c615051233941438cfa85130a741448db68c2b34146df82851bcd184e309828d052a09ec6ba46138c26337413b8cf08c2709f41478cce8c0b127477945f18af6402c740826486af0d5c829415b82b633fa2dec6431f6109660f3825882ef129c0bb44e789ae139a033c07b00cd16862508f3a8a3704347e1450d89423f7a20cc2a51f9d028e0518418889b113400d44ed89ae1e5a12cc2590c2910b626e842c898f135c77b44ab8c263a621fec38120390f9e6358f22875f0e4c80c43ad86da429a1c7c03f1ec10d5656b830f855a037205dc03f012e045405d426380960fba119c57b0dce098a0e6c30f039a439c11582331afd0c3e1878da3046e08fc6d4430f9ace35941228d6a839b088c11483ac824309142ad40b9893e114426e83f5149101ae31e85990ed20c3a00dc35500d602e462880dd1fa6006c75f844f105622840598441098d006e090806b18a2037431e8355003602e41c78ec5039a193c43485db0b1e41321c7cc5101ba02cc1c780d1082a136c0e68cd51ade1a5c39c90c3152d0e3e62880dd071e06343ed8fc91d8a21a43dd85db0fc60e2c638435580d618f409081b3003602e41da838f031a0ebc1aa83db087e314406e836d00da1f7c7a5883e87b713ac27284b103b90d5600d812100d60ebc2278fdd1caa0d5433388b7102e23240a883351dbd0d5622784e509163f7400d806b075e18f41c783a31d520ff41aa8fa101ba3f4c1b68dd71a1a09ec6e143af8cce3c3c41e4397865e3bea035c1210366006c03583af1122199c1cb889c875f3afc090801b00d602e47e488930fa611140c18802824301ac09083db09560ebc44881d3002a200c0108edb07cd0ebe1ed806b0956006c09084ed104e200c1ce8891066a21a431b83af112e21ec7d18f3689db199c44e44ab837e04821fec335065220021edca9902410ea62fe81531dc506d623882fb08e5048603588450242211c00d86671e1e2162090c06b1e52211200dc01b00d606d40908844839b110c22087de836b06d423e81cd036a006c03580b91122209c0c78fc91006411444b84d91fde068c3e986310ba907360da8fa703990e3e1ef845b1ef907360da801b00d602e40e6887b071e3c3c446438f90fe0ea41c787ce875338f42868800871f0e040688e890e961b34411818f037107360da806b017205641be81211dfe113c449909f0fa505e662880dc80db0db4036412188fa06d2012c3890c024054716401b839a12ac0da806b0172005401284af10820e3c0e790450296048400d83a9095e210405c8015004202f42de8c5707b640fc0bc904e8753205c1d488028037073c00d81bf1005006e82284af1082) (ReplayFast.packedGroup 6 0x176c182418984f6023c0c2c513185a304c80184b7030904e629d85130271061629d8139848a187c2ad40a5800e02941e08ba9180a0f0460f81a500660edc1e0827b011e097c22c90030dd21bb4734869321d2146407d80f705a63fb409c82f70d522dac6108c170496010c01b413997920aec5ca40a5800e09ec04780a50a9604e45db8bb3200639d437881e1175104e613d808f0cda1dc419f8185200604e473a8c0d0de20784602418588ba117c0c440a5800e02940c2833f0ee10626608906b186506160d2866d006609ec04781391822302480186ed0d26146415d8b98827319b413d808f08ba117c1798317182a30cc80186e90dda39d473486930de2075487481e1179203dc61882f716e204e461a40a5800e09ec047845d08be2e9c5db90031cea1bc40c282f3014a0c5c1a18bac830b097c26684cb06c60e340038ba705d6097c26684cb06c609ec053817512ae07ec10f8ba9057601845c98b5d04863a52052c08f04f62edc8018e750de21ba47348007174e097c22c8ba903aa07845d08bb305ee09345dc818900763f845d7400784f6023c12f84cd0996117422d82e1000e0d141b280a517520bf41808a63078214d40c28bb720061ba473a86df0de2099c0f08ba31766152c126858d031238c48144185800e0d1426680a70996097c1708365014a2ea4531830104f6023c0f785390a8a15345d98ba3048a0c2c0c241ef80ce06de15580dc814b09ec12f80a7034a27dc15381fb13ce09ec04782610ee21bb4169900e800f001c0f7906880cf117422d8ad4800f2f1c0db83470466001c61182bd1859001e60982e10922124c18f823317b608ac18582e300ce029433b90ef000e048c1048bb50dba39fc2bb40a58dc21bac12884f71f09019e171830b0456079c0db8347069209ec12f80a7099a132422d845908be123c6168c23055627d418d8ac30ef607f41608991014a019c01342e38616079c22e845b0a6230b42bf850f0a72094436e8e711cfe3e1427d82e702462eaa119cc1304f6023c80186e90dbe08cc1338bda857f1aa45ef426784560c2c132c5410415094611590fe8467023c13d90030dda16740db834704ca080c10082510a9608ca128c1e7011e097c0f180a7099a132422d845908be163481d8bab18463094019812307ae19e402a8251004d0996132827b063609141218c2920522dba132c221049610c45b741f98d52305a0dbcc1304f6023c12f81e3014e1334264845b08be06dc13286cf03aa2eac019812303f20ba417184fd09f60c1c185830904ce1ba4339805517b607a42a682bf043e029415e802703fa2f22132ce7504c106de0db8c2c83f319dc3758260836f09ec04790030dd239d437883c7046606dc5d541d5806a08dc0f841b78d6639a413d808f03c600cc09182e305d20c1c185830909e613f40fc867300aa075411081b683ab3a540ea8b95177e0aec5e4423384f6023c8018e750de20f1c61481e1848a0b5a0eac1b7049a2f6a0dbd02117b506261e08493090e061c0c4877116b9062613d80f7048626141198171176d00ee09c803b031206dc2118b74836f029c000827b05560c6c12184231839062600081fb027b09ec06e403b800209ec09c851f07ae023c0f384590926121c3e0813d044209340fd8189007604b42318187133605c43738b7716be150480180c90dd20c9c36f820a80770934110800104f6023c01d857b20061bbc0db8b5d16c60bd40f085d116cd06de13d808f01ee06da01dc1fb049a000426684cb0922124c5db8c2d17ca38fc17a836518220d1401d41b78be23fcc1e08bda83132dac60f85f117b104f60f387c1000209ec09c851f07ae023c29581e308ba116c09e81b71752307c02682f50af6400c1028189180906de09c800104f6079c3e0813d011e099415280f7036e0bd45d58bb707823fca0dbc13903ce1f04000813d04f6099415280f70636023c26684cb06ca06dc1e081d4836f14ac0f3845d08b612442498ff3185a30441a281b70ae6143c2a5831f17ca0c2c54e42a5800209ec0478b7716ba2dbc2bd900305ea0f040db86e916ce03b435983450ba22d6c1728e9116e20aec5b1426583ce14ac22e845b048608ac5ae8b63009a152c7188204827b176c2318487092604b40c3827b011e1164180813d034a19b44f7896b04ca2dac60f80f7200639dc874426588b2090c39a822b06562d8c18b8a0c827b121c249818708b2304c5b787270486262a01bc463006e000404781a504ca43a4348868d0d4a39d409e900302d630e47398bbc84cb03a480f808284a30aec05241398272166481441d583ce1f0413a851f07ae078c22e845b175630b417a857b180e09940c4c5d10dd21dbc29c8e308273176c3e240018a3a2f043e9800080770c2c55d40018996193c0ea851d17821064152800117de2fa4248849317da0f0412882f717d600ec814824b17ea2f5418f830b0bda1884581403b974a14745e0825105ee2fac09184cb099a0d9400081d5054a2fbc5f48bed078205d422c903d17e600ec20c82210926121c5b2818702e226b41b585ed027226ec350862103122fd41268bd484a32fbc5f48bed0782075422c903d17e614745e08419054a00045d28493090e2fec12884630a3e26e419d8186800314745e084cb2026000219dc22103aa14745e081e70ea240a41258b9717ea))))) (q (q (q (ReplayFast.packedGroup 6 0x62461282050aa6003c021907516de0abc20383611566118c0f7408f800e000401d806706360a84047406783f6019c0c380dc839b146474582d8830f0a440c2c2951855019e0fd80510052001c000848f0922124c24381890aa6085c1258187030a019c609418588b2061414886211851061630b8185127106de0c482150aa5061619a840f13210146028808f8996193a028c03b000e00040c482a10aca171418d8e6d0522309420f8c268077001c000808f00760324028822304562f1201dc051044608ac5e280510456307401d8184811f01441158295183a09d4028822d044608ac1108bc51fa22daa028c051011e0a445ed408f811e11643548051036e2f8c2118bde836f023c003800101930a8406e408f80a22efc11b8bd880a3001c0008051011e152c05a80c9046e08e45b58c1d08b23f840c2c423182d032622c818517963f8406440b583d6117422d80b4830b107c2118bcd0b8a2f42047c051030a023c5e74185846e08ec60d40c996c2090c5e240518442001c00081eb030a062402880c9039a09ac7368c2b08463092064c05116de01441218c1280a3001c0008185019208840f58291034a06dc0ea82f70a6a43b40e68b6716d60f0402882af16e107560c487c4839b116c22f80431ff506de0c482430f8a0694148803305ee30140f28123056200ec5cd8c17011a015c28c83d70f3106260f5845d08b61614298850e830b152c0c28243048e306a0c2c54b030a2dcc1228b6a830b088400380010a02010c102845b08be07ac030826b004d03260038001019208840c28b5d04862ea20c2c1eb08b6117c0218061004e09ac8768e6d0a620612064c1eb08ba116c22c8ba1047608e45d98b5d0a963f840c280b58b0a3c32014c029000e0ae400040678522037201bc22f1fe100a603380a5006e02d401480c8824303b416c402984ea2f145cd822301da00a40f840c9806e001c00082b317b102d60908067806e304c01b8067182a2ea4003800108b20a440d283b7016a0ae40ba8b9b079603b488c80c8816b07ac22e845b040640e2033c007056e000201bc00700020adc003800103d600dc22e845b00ce14d481c40678922124c0038001006e019c1488295016a081c1908487078e18a46178c23079a18741868b02816b07ac22e845b05662f8c298903880cf001c00082b3006e001c000858703d6117422d80670a1e07fc101852b016a0c6a033c06701ba001c134800080cf001c00082b7000e000415c85450a72140401b81eb099a117422d845f0922124c19081cb05e6019c0fd85a703122f5c5ed8bdd06120d0455d418988ba117c1798189061a291a0c4cc0918462eb418581a513e9019e22e845f0922124c19082f30602176c05a800700020c6c1008189063607ac22d845f00ce09ac2ef418988ba117c248849306420bcc5eb8bdb17ba0c241a08a9c816b08ac1228be080cf124c26681cb08b2083436e86e10ee61a3c38686f100ce0eec18682d513ca2a8c19c8e9b147d019e6118bad07e22e7a01bc0070002161c0f580a708be048413a8305055a02d403385390a9a09540e68189006e112a0c4c2fd000e000419f82eb06a606240ea8bc717422efc5e481a5061a27920c4c6cf0daa1dcc38e81b7200e308c0c48bac836f2f6c5d18189878206941b740378922124c01b4185976a108c5d74121800e00042c381eb060a0acc05a8121027b0a341488bc6816b117422d8ada806f0acc15b8320800f029c003803704be02d409e412184aa073418d40b58b820aaa052c03500662e82047c2451789001e003808f1762116420f83eb175d023e053827b04be06da003c27b04be029c0db800703da00dc13d825f0922121c3e0808f184e30dc0d2818905ee30643158c3b048a187c50081fb13e1023e0038037014e09ec12f80fb011e06943dd81ed0f8230a42bf845d08b614c40f7850f1826144c30f8539048a156c3b386f8811f03ec0f687c10afe00cc13d808f08ba116c05a86911cd21c5c0528c2921562f1c29881ef0a1e304c289861f0a720482052c08f006603ec13d80b50d261bdc05380dd03da1f042bf825f08ba116c15382030a1e15340528c1b17c20f0411582d4814b0294117824517b102961e282de800f00dc003827b011e097c053845d08b62e9c60380a5181603ec87486930dee06142bf80dd054e080c0f3850f0f8215346068bd7045e0b620c2cc0b0842303a052c03704f6097c05385c1036d00ee22c86a8806f0294003827b011e00dc6088c0717ae400c73a86f1180a0f0411582d6806f07f4052827b011e097c22c82f7027a07ec100818500762ea460f8bd91842400c37486ed0dbe1a4c85f90e916d603ec01b81f8807702940fe8185027a07ec22e845f078200ec5db8be50cda06941158c330ee208244f4403b814a07f40c283c105ee09ec047825f08b2400c73a86f103c2082c5f38be100760afa105c27b014a07f40c283c1011e400c37486df027a08040fd82f704be117422f8541045642fc1058ff31fea0c1c074805505e60cfc3b88bb901060a920c2c2f704f6023c12f845917b630b46178c13045606142f88c2916de00ec7f08c2484130cfc82141fd84f6097c0c4c0a70f75029600380a5180e06240f7827b011e30b46098bc7200619d40ea41ef85ee30ba0c4c0a504be11640c481ef185200ec3548c2483df) (q (ReplayFast.packedGroup 6 0x58c4dc8a7502a2063c5998b410bf62c0419783891da61b1c7648ecb1d621c0418a87e300d201d4103844f155a035c1ee855504b5035e5808a7516822c641d98635004a16742e582cb058a16642c980d682eb05d40fa8163114e22940cd81c581ba059e2cc83ab02ce0e547d0876918ba132c0e2840f0d85066e0b18b190756059c59989b91e9a1f8c038827501560b5422386bd0d3a04040f280c7155a072c7508211033616a425a417582c62cfc59989b91e9a1f8c0388b01065e3ac435686b10e761a741db8b19074a06742c8863d02ea02ac06084db088e3edc0638f1d091a124c27284d50892104c0518d1708510ede75884f50f3a1aac3d2832f168217ec25383b70c6a19742ce842101ba16647808f490b8d108675886ad19460b52207d0e30536138c56743ff832a0da40d643e786da03721efc66713990f763ae8ee51fcd0f563338b12838f07440e343cb9f7e0aa20b1cfc902c50f067448f510f35058e747816307823ca450c43c182c6277475f87e31456111c4b5807107360f0451c8a370b761b1c7648f970e0228321e0c7e312d628ac03884af078228c42248f9b216a00120b1cf2902c50e160068f24820b02b426d841519aa04121a1c6970201062e1b0843682c73a3c1ef8ebf0fc602b40b1880b101a26c44bd89bf088e103c4e284490685058e75f87e302c6062c5358b25163e112425280711dfe2cac1c28f9715ed062e0b18ebf0fc602b40c5884d109e2a0453d8449088e0d0e1a18fa10b3208ec29385ce8687037406083d48317058c75f87e303163bfc21f844907962d120c5cebf02c60e6c0a887e309b60d0c5a28b4d169611242dd85fb09ca1b142448ca303160ebc26783f086873afc0b1839b0fc602b426d844700e20f742dd86c50d92328c34e83af020203740638fa1099e3e5c21d8b5106862c2a1eec3b516a619a422487ad0ec616d400285a31e5e34ca0b1cebf07be058c535840f163d058e75f87e3088602b41ef83ff14f60e6c544816307ba2a1a0b1c5fb0c6a01c4221841509b60ed47cb816314be054c19787010d561ab435887050d6a0f9c6518e510d3a0c544d183af1526425c796440f8fc60344744874b079a1b3486743ff89b61754884863106d60fc67d080dc87cf110c21643df831e06545354361899e13441b043dd8bda416425c862701ba03042e283d586d6347a1e8c4cf0c99062e0cb8635070e062a1e5c4af00360f0445c84348783054425284e107ea12fa1c2c32f0686216c5968781164907260d38e2f020d058e1c2838714bd03860b180e103910ede1c2837716810ebe0ca85a486df039400d43498b222bba1a3c59115d90d1605581a6830711140c143439f3e1c020f7c1ef13110d060518356836b14dc0da433f9952242a19ec3a50b6a1252181c2830446089c19042fd87aa0c0c13f82fc86070c0c6c5433b801a005c061433980b214f47d74321990a09fc63c431f8912122c2a9431b997631140b88cf885e718e417943179bc233fc1428db8861f0a446e5430988ea193a181c3d504f235f217ecdc904ee378a178c3dd07be10dc00d42ef81ba0b9648282e505de09e41498d7485df36041438d6c85cb241469d82991cf108ce11980dc85c70bbc74942df8b12193a16ac1951d09083604b820c85a7025c13942c19412282c2738a0c857f18f417885e706061762153c1510a1a1d341e68e5d08ad0a9614d90228543135c302429b8b9615142e742899ac6359413c8d6885070a0c6d082771b490a0e145827f1b3d0a063be8264829716d400d90388047004c011814b14c509ae00f903084d30dac825426789ba4222130c3371e7109561ff82551a4e09ec6e74255852209e467a425184623382120c2b90b9508ee2678fe30d8508ce1448233047609ec30a423b846637341488cf084670a4c14a827d19d5087e00e80110185083601f80c283c3184c0f0820d0536248a106ccd1050633920ccc635032e0e1c0cc85ba8417065c62c8994841303f407887b0840309a406e41fd866e43520fcc01d1fb507be1f1898a83db0f9c716418b886e10e42ce80c7031619720f2c0ab1ba107863098d811b7e0a0468241d5815a1afc3a08f471e45073679583c8836f21841d641a593ca0ccc507418981321b4a071c1670756038a0c3c5670c4d04f682b89e30f4504867238760816b12943908ec91eb61032052c0a5130e395c4c640a5814a2a7c1978aae814b0c9c72b8aa4811f145c1208e2a80cf073c5434051854e00ee20080dc80670eac04d4029874a038a003c03b00660294028802903e21b4437980070002019c1e283bf18460ad40908b9c80cf00ec0288033014a00a423781f080530144019802900ce2e84052803b000e00045e381a5016a2e5409e808f05622efa09ec2b104a902d607681cc80cf00cc0288067014e0c3a033c03300a200ec00380670001023e5e984cb0922197c4f983c50cb6425c5e482b51729019e05a80dd178e152c5df853908be0f147fb8269060e112a028c13d006700a40038001091e1244028803300ce06dc0c340678fbe00ce014803b00a2019c003800100660c6c15085c68067123c24882750522061c7368bab185214c40c48c25006608142a9804305622dbc5ce80f70abd019e028803b0052001c00084cd09961164247849100ce023c13a8291030e39b45d58c290a62) (ReplayFast.packedGroup 6 0x2154428897d14da445c0a7ceab06f618d40ca83690e4a1adc388834f0afa1dec1a685d10d7639bc3d284d90942119c28f84df0bba06843c685ff0df61974877853f029e1b020bac00b068e2cbc4e790f7151503fe00580ff1fba31441f380dd0182438467d83c71a1903fe0ba8c5101ba0f9c07f800b076a3b1406090e118ba179c0d381dd1995069e31e819d074a06fc81a8d1b2072196c692417598a2037400584d91d8a176c0ba818f027e27040d390bc82eb0ed40e38f41091a03fc0058a7d0712215c429897d070e08440ba40ff80160d1c1ee8fdd12b202b42308c5107ce030407f8b4e87bb002c1a389cf026a04fc54581c712b202b41ee859107cd0f760908b4e87ab1274220867e877b039421d437f86fe0dec57c43898016071c847897d024a298219fc4dd1f050c4e1bd838114d9099e0c7819514d903fe63080fe824b445c09241d5826a0ef2005c00b02fb0ed40be41c9815633ea0d5c6051c8e0ffa0d3ce470c0905f6259885d0bda12e43578f7f02f906660c7819a82fb3bfc22485c51d9a006c0be833e832717141aa41918c0e180c718400b801614220bac19912e904fe09a83dc80172a641a385eb001611f47d381911dfe112400d843f095e13642f684b902ea3dfc06e90c9062604fc4d789a5131206541bd8325036d04fe26c83e303aa1ca409f89a1130601cc06b413f86fe04fc3fc890a83233bfc22488e111a6235446d83d5032a0da431a826709723dfc39180dd027e233a005c5eb1f4e0d1c0c881351dfe10fc25c8f7f07ce037400580b30356432484d81c900de2a820c8cfa7026a06440c986bb09720d120c9c1350325048609081a68627263c47080ad09b211844e1906d010e1274223807316da2724188c4490009049626f84a108a244a40a98389064e18041bf82eb0d561ab47648ee307ae147c38287a50ac243941898125062106ae49689551219064e7648e6f07121d845844191926a0e1c4a6405d826a136402e80b3034e1aec7648e6f071210842d0405d958e0e1c572400b894204d426f84d908a244a40a98389064e18041bf838705d61aac35684f50eb20f5c28f83e90e0a1e94651831121ca0c4c0d584c50ba201742a181930322197400585570b3e0fda092c543024910861f18b08881f1e0c0378cb487bf04d41c48eb306890f7675c83b9077b063c26c81ab0d763b242508787077a3c2a1eac37f06f624a2174d0170d3504962e884a109be136422881a10bba18cc3c6865d0df615e417481250ebd0d161f3834501b90f0e49a8e3312110ede6558760875b056472c4389894210ba1c3c153064e3b7a1b6c3f508821ad455e435d8c6e197c2d585c11e890d2e8848b26868f3dc40448ebb1dde073c0eb834706960d74530893322121e04586435d9d76022477781cf03ae0d1c1a584b109ca10fc1ae8e5b09b229b43c08195015a3c8c5418a7d0d7a10541f1864086bb022477781d7039e3aec228890709c238cc0ac878116d21b1c4a8894b0bf212747dd434b8c6e068c1b483e70eea193c44c8a6d127617d42f3858f05c204142db8b268693063c7198c6b07590d1e75d8ec50bea0d1c44288870b790d1e0448eef039e3aec1a383b907860f9c1a48e3302b21b1c7658a9b06ba17e4546434781123bbc0eb81cf1d760d1c72d834990ae214c82d43478fd21fb482d433d893a42ba09fc2cd027d0c563f086c486130fd42208aca81130ed404442ef9e020372175c4d9147a39842d042e19c92165454a42c58cca198c24b90a283c3423435d4105888604120e5c03f0ba602f20bec1eb03ce05f413581e0838b0aa41774199947e255452d417586d20db425c8992827f0c941e440ff87c63472012c02502c602265478918804b02240b180ff027e272c5438b57031e05441c08f8f0d8a328c7a08b4b0916123424d802518a242f4576402596ae2a1c1c08b2b06d206641708025038a0cc40ba41c5950e05447c786c71d9205ec03a8175a06e2ada012cb2b06d22d5c31a8a87070205447c786c50e26063c1a7825f0d8e3b2c58883b3064e43943ab8024827f02241ef80ff02c604fc0ee87e301120cd43c5866715122d344a78b52827f02241ef844f01fe0224272848d02ea2a2409f8b2d18a203741b6818f118e23241088b13033742b46358e32827f2a245a68eaf027e1b1455c8ca309b60b541ff80dd014e37020bac667011103fe04480ff13962d5c7a68b4b0fc61294038817516560d1c1b682d1033607d4588419b82a60c9c1bf86b882eb3d343f189cb169601c425288c5118606541b481751622066c16881c483371f8c4e58b4b00e2111c7968e2f1e4505d61b4819502a60c9c0cd817a81ff02241ef80891e9a1f8c3338b4d00e205d41a480ab05a203fc34d8ec91d6207d458940ff81fe041c063843f088a0cf45a941758112199c46388c91e9a1f8c0ba8167165a0da40ca8b4d07aa3ac40cdc34b0d5905d63338b2d1e9a1f8c5a6807101ba0b4406bc2d5088e1cba044c16313722cfc06b89191ee22c041d886ff0112134c24584971e9a072c2728b330fc6031c21f80711d6202b44c040d782c62cfc45388a513722d042fd81751e82123406b819b1632084631e839505d612ac184419b82c629d459986350b760e1c36286cd19461eac32e859d05aa03742cc85cb0b8e10fc224844f0aaa2ce420887e281af))) (q (ReplayFast.packedGroup 6 0x442435b86bb16a62ca45a490cd1cba1c8424f90f707c60cf47c789c9025a120c2588d53159901b602e8067031e06cc07183b501120f6c21f80cb01ba0f9c168806d024224645b484490962125c57a8b0b160e035c23b833c8243002c194817481974214044c05d00ce06cc1da83db087e022406e83e700da032c2248b0e81970b4403380e300160d2436584d91659022603381b3076a0f6c02e83b314ae063c07180cb01122bec444888b16263e842248b090c62034c58740cb81c60da41e28b2d18c237ac591408980160ca4700405d80160174199808901960e8c847891681970ca449a87cf0f96416a02ec0e301121f8c02e83a318a231844a683e71ef50176044805d096218f4033818f03663144272864f01ba030422485c104a6006c724878520b612441a081e70801022662880dd07ce0304098405d81c604dc02e802480cf019c044409b87560c6404d40898112113c272848b16d2032a081d02308ea192a065c0cb032a0da4071813701123b6c0eb80251e9a25fc53f81350199032e044844f09ca122c5b480e3026e022476d81d7004a3d344bf8a6f14fe04d462883e705520482044c1f5019602242588a99020623f40ca80e30fc61364272843f0f024214480890301ba0f8c20a90bd01663d4a081c1f50196040c1b481950c6e022454c81a309621394097861102c20e546f4835c825f038c0448a990f02421406e82d100163b641ba812f09b206dc194862114b6297430e84e6825f0b440058a5f09b60ca40db4103819607d40448a990962038c0058a6b093e210c272843f0c6e068c3c08b6914ce29a472280ad07c6207c32540cb81960b0c06581f50205026e86d836f0135040e071827109b212c454c84e514de29fc22480ad07c62a1443283fe819707d40718137004a032c49e88e1026a06541b480cd1299032e0fa81ab01ba02ac16883e701c604dc01284d9001605940ca83af0d761af4764869d0e7e040c09a833507be032c0b981b7081e2c240348375025e352a081c0e3026e009426c89c320da111c78b84270206272420980c7087505960718137004a002c4da8135066a0d147598164835707d40d542c395322422138ca99151106ae0718137004a3c042ed81ab127a23841b4904a8357002c0d58135066a3e1c28681950eaa13d40b241ab815a13644da81ab138507d631e8ed703ea43c425882711212314406e80ab0c7a1394762864f14fe10fc2ed906283eb09c402ec3b51e1e314406e83e700ba07d405981dd21f501761f380dd01c6318406080b300ba41b468e427181c604dc1388024855302cc0bc427181c62a647878a8882cb05944da40e182ba0eac07040e38dca038a129c3150785086e7b4906081c721a41da8f3f01c612a4272843f21320ed479f872d0016086c1948335134e234c2fb80ad1e020f9c256421b895213a4272800b0bee11c46568f010a521f2406e80b31a32186c68a4213888615a2108c44319a9023e017808e821304241c741ed89b216820e4c163144504de30b81368387094c10941bf894e0ea20dcc4450821059e25482ad0552025c85241659f262c8a0a4c14b0436059a0a0c9b506f225fa099c715029d019e333800a80670d04165400b801604dc0998025096213a4019836907ce314459540338266002c09b80331622009403381d71cb61f8a099c033026e395421f905f213204cc0b286e50bee2b7482b8f01025a05241f780dd068a070c16880ab19461c8c0dc814107920c9c25689c6837312b458641659caa113c82f8033026e24cc4a5893b09b61b9456e88df025a12940b241a7876216e20b2d1071d6d00a60b28028820f01c4222810682830ddc1bf8b2e8067002c09b81411ee22d5c01283b5006606cc0c783811fba1f8c1ed80ad087e11245a8910901a20f1472f4033801604dc0a08025118623140198a868283069c1d581b90036038e25485f715ba32b40a481410a0612ec26980e2837303942da84490929069e22a83b51dea1b940ee413382660f9a0a7c415029d05f62ce85ca826f04dc0be8508834341dc06e417586fa324a0b3c14b04e1053e22089a2826f002c2f5804f15321f8c05684b91efe4324060907f010e3112098c2d1039100a60ce83a506ce00a2092c5630b9903fe0f481eb0585033626c83b68017002c07f814f04ce04947ee84d908a20ed40b384df06260f6c224817503420da431a8f230d6e1aec72e8711067e1c7c7378351069a2a0c45e8b47082e18143b081ed0372174409b8131019a1c0a0d0c175076a053c0928fdd07b6112421f80ff001629b45908b27069603441fa82fe82eb0ed40a781251fba0f6c2248167001603fc133894b0fce1fac49d8951120e18d40694167801603fc0a7812509623f741a38b2f151625641b4910916aa1124272414f953204961da8175001604940ee80ff034204fc3c588df1366271c1b49108824b069c26f817501fe002c26c8451024a237c4d9819506d218d479186b70e3e0cfc20983bd138d049626c8135094204940b381950c6a0dec39284670d6e0f5c3888351029d059e07f800b1276226444d8af91642059c05683e70241069e0ba80ff00160d1c59789cf12b218645a7417581fe3d340d081750016099c227813f101e20444d984e50c6a270424480d32176271a069c36909b2114419f80d30d6e0b520d0c1750016) (q (ReplayFast.packedGroup 6 0x17dc0b1859920ca3f2401183d303a610842f385db18ba0f34035814b002a171c2e58e730ae215542718449159e05340658151037207e45208a450c3225c20fcc4d91d36260c20889848373057446e89ea82a323e447282a7119d032e0b1837503f60544065826112f221c405c8976826f0e140fc8168819713641d081fd1f1e0dc436281370ac20cb4065846482a306e47ba82c1065a0cac0a88331077a276a0fdc17b04c2103a00ac59907963c042f38c5d0296171c0fd906f0aca26a400a84f08843133c7d044178ff6186c3c7438d9bae18846f2432b92c6256c4b38995088e01cc36480050e921124744896882f7233447188f711d223bc4ea832b00ea12940bd86ab071a39742dd88ea882743644f64331893e188c19887948823263424f8971132a1b14780856103de330209bc46b081e04dc4d284e7134d04de09b862315b225f423f89c6826f136c3c987951cba1584716813708c9103e46c84e711b50dc64e184e7139106e647b8a1d147625bc4f08a2f08f615640dc80c7087628d20a8c963143a23ac4eb8a15094e17ec0a8855906e23c121e5c01f002602f483943bd8b760544833438981a20ef2156c2951bc5080e15682ab040613c219cc5ed223d0c2686e856d06110cc62b082a0864b0f2c156405d888201720ddc443037500de117803685ff1104192428986620e220bac24702e9052612582fe81ff03fc0a44235846a0ce2141c2830511069600581a487ff100483a8ad687fb129c19b908087ef27840058a7885db183417643d18a9a1732194cd4f1be2118c6fe420b8706082a02ec3e3093a0fd402e432587c6135c1e841a5834a0c9419489f086db0db439c43ef9caa058a1f4c753098619021f3c79f07d6173a1bfc49d06fd06ee06881bb0d2e02bc86543df8aaa176c46e43dd88820cfc39c8e42835f0f8c09a81ed1c8e06ba1e8c3f50f210f262528071088e3ad21e1c4e102b217f472c8994832f065c50943bd87ea128c27081590bfa12f478443b7804a28da18ec6db06390ece219865b03750ec600589d6875b24dc00588ea875323fc00588e2874729c400589da871f24fc00588ee871305ac3b5832b16050e1e0c78a64863b0c748048b04863b0ff47eb8a5885db0bb418e437f89ae44421bec0f501f630f207cc0f919610de63b580a486ef00940e4436f928a111c59a435d88121b5c04741b5836a0d721b4cc7b04ee319a1b3c3d10f510d7670e8c99080e38521adc27b1a3d0d460f582b50c7d0d3e00b8fa8869b0d5c165434b978e2ffc1468b8686270d2c1a68de3062632621a6c0f901f632121a5ccfb06263122113cebf044d001e0038bfe869332f468e84631a4d0b161628c8519f603e46f1425384a6154a170ce451c91089e2cc80c083ab089c0ea8da4849f166c1704249849e37946eb824919090a9615b85c681130a94044434782263eb21a2c77d217d0cd60b88d50806f3a1c01b433382263582113c1d5044e35e2168c05905a10c661188e08862b338c6868231189106d60da8e170812325a0dac403080a326a010c4a90369005600a8020844f089c6424089811233ea010c0210179021600b800f01090b1618982c48337079c0cd431381fa03dc68f42f386b60bca17fc04320650b460158078800f001c5c342cd878e2442162cc4901f6000a152c2a5189203b462a42c381ee3472119c2ab04650a9607880f7196509c6257862c84a71224312424f849e326c1218e06849f091c1228c9083eb0a3c71141e198ce090c6c141d588d208e41118c72839b0ad470941b7856236c20bac40702e906ae8808e188347045c6b041658da21bcc0b2419b8a6a052a088c05f02210666030824f010505d601885150f4e1de48004083807e0454041416581e20b62088c11101050576472895d00e227aa0a2c3b10b660b1205fc275017d050606f85b51da212247a0413f815e23da09bc97b07c625da098c415024104be1f1894a824313843ad86c50e8a3daa071c28d1aad01be038806f155103860ae814501c1035e2fb863716d23f14245860f0c161ff2069cdd7051a360a066cc851bc610146f04089990a03ac69f40679f9a348202ed0831eae3ba2005c00b0cce038c09b806700ba3f74012813f011201747ee80d307ce037402e80e3026e002c1da80671fba009426c818f03663d042458b69019a41b40a0861d01660734166898f20fa380a069c44f210a3e842cc8f01102e205431d82a48113002c333808881970f8c4d2408980ba3f7462880dd07ce022476285db019603341d1844d0ffe416a066c08901c604dc005806700ba3f7401284d9093e063c83681e12159032e0cc80668113038c09b806700ba3f740ea802480bb002c333805c80db11241ed405d80da01747b8806703660ed41ed843f01c61f8c3c0908501ba0f9c0c78089033624ba044c4d9031e42b405984150d6e1af472e873f1c66109c1f1892c80bb038c03687e30016127c228805d00ce063c0d983b50fde1fc449e836921ee0f6c4a688e1087e11242588953082a0fd406980cd07c618c40968089159a01a485c87310e761584276408989c206cc0058a9107860eb449a406d80da3dc402e80670366038c00583b501120da41f38b2d0b32127c32983db1646176c21f8449015a0f8c7c68b28811301b402e8067031e06cc071800b076a0f6c21f84491e46) (ReplayFast.packedGroup 6 0x23d221bc5b508950ede333800b11ea28b40058fdd089e39541db81b3076a10dc0a08a32886f0f8c22083e71d4e0f146f642178b5a085a1e8c63908210dee208837986e2193a190c3d501da0dfa144ca7d08822a0a143c00b076a0e041bd89df21e207f2104cb31001628a20d2c32118c9000600081a504f20a1c60141a597fe09f461540a5814a06941bc82891375062e0c58c8683832cd40058a2c81e7152c1e840ef886e10f40e08360800703cc001820901de314a1bec44908950a66079800501de0df462940cb889216d4065844a81f30a646fa40f381e603e222cc45d08c611646324463851e0a4c633445d991a31bc1458c9c85330a646be445b888e2aa222cc2991909115e1458d9283170a2c63440e385163642065c45701be062c07282b508b6032c1e681dc81971a6422c80cb0522038a22dc78b03b201b222cc0cb1ab60a5c6aa421787f2159410b44578b6a112443385ca831702742da84490316172c22ac3150191062e22485b5056a139431e864d09120bdc0c5444d9a620a4c680444b887a10ee24484e4887301642a890be86cb0dcc1b244358aca3502104c37d0412000a219cc0109a90df6104837c885f1f8c1f1893e81df03d40778c4481e703cc21740f98f6203f407c4431801625ba17fc59d05fd0c2620a84c70b1e0c22217c2090f6203ac6804423833a0e9473d42758aca35ca0a8c27502a10b4e13a82d2818309d406043ff84ea0ffa06ec42301b901ae13a806a864b0c9406e4015802a0372216c2751de1083613a820c880309d4813434984ea40b219dc2751e79059e0b380dc8323064406e424f849e0372194c2750d01087e13a821e84d709d4135431b84ea0cea0c4c2750311042613a8108818b09d4062431584ea41d205dc27501750b7e13a87c8857709d488e429f84ea3a7213fc2750b11096613a8258811709d404540b7816e0372139c275205109b613a902e84bf09d47b0425184ea1b4a124c2751cd908fe13a8e66847b0a7c06e422584da0372102c2750409030e13a80c2841709d4139413d8bee04f2101c20301b905b622083e309ae11441bf8e430e721cf47768e6f02da1d820f7c211020a4424068869705262a5a0f0c00103c209e413b8bc683c32ffc13f8bc282bb0a4c69a407f83c2005406e807f052e0a440088fc91d7e07bc0ae8c6483c3005406e8011014e1004812801501ba01fc14b80110522359400a80dd00fe0a5c1488011014e2b5c20085851d7e0f346bb8e9d0462174c632407f802a037400880a703c201fc7cb8dd71af208f411f8225190a3f6480c8da480ff3e5c75f8f2900fd0576059815c80ff005406e8011014e10041ff809d15ae0d2c12f8fc91d1e01fc06280890c62243447c820b121d078600a80dd051a00447e48ebf0492021c0f04249802a037475f80b31f92005406e828d0022239407b808718cd07be75f8fc9010d06e60dc8cf704f2339a0dcc291050a36ca0bdc17b03370d241488279188505ee0bd8291050a0ca20bdc31b04f233a40b88cb880233ca400a81b90a6a0814007801102a341d416f401187a60764794839b1d1e3afc1e68015037217dc0b18535040a0044007800d205a409c2f382fb0bb639b40f380dd046610447cb819b02d2092415d80e7089207bc162815102f60c5448d904b21f107be128829104f233a465c8c4319da05c412181ee84a30d24128828521f20ca66da81711a8d0946194825119f109261e981d9002a0374163854b0b9a0924271854f000209e41428b7e86a7340c1428dbc86930d246224249849202240a84349850a31e2194c31b03de33fa0dcc0151cda0374329853108320814260800f009a11e41e68163029a0d4c83a415b885a056c14882931a5a34e42318cc2829b09540a68d4d069209ec6a484631b8d056e194829d02b505360a681b902b510b66a68349052a354470c84631c51109e70f8d8b051e378a09bc6d703ed00a609b8d611aae0a3c6ad401b803600a2211c01b0bc9080e00d820286a3006c1a842e180360b82081c01b0205038600d80e0834f006c0d340ff803603fa0c8c01b0321093e00d824e8477006c11d442180363b1a0c3c01b030d107600d85b88823006c23a41c38036070a207c01b20450fce00d85bc8797006c21a43bd8036416a1d0c01b21c50e1600d8862816f006c05b437580361c1a1b9c01b0ce10dc600d86c28663006c654432d80362a52195c01b0c890c3e00d850e804f006c01341f5861e36340fa8de4861f0c3c14582991bf10c3e6cd82931afd0bc613c8c6285cb37e46f2829d1a050b066de830f19dd0aae005883a807707ac0f390730075099e00d81eb194909861f9801b80361124130402380461b12130c5b505e100a6137802883fb2c6c0058a1a83f7217c005881a83f3290c00589d08183030456b41b984f232e42318cec829b0a441428d4708c636e209bc13705160a646af41379aaa0a4c6ac40cb998e332c1458cc480d72b5c04582e4802b3afc00a40238ac2328c0d4841d03d9005625c8275076a01ac0118fc90b320f4c1e68c5d1e023e84842866b03a6176c2fb85e7079618c43d7816309ae1c6422880cb1f2e052c00a85c70b96021c2a385710a9210fc27184490932053409b82ab056a02241b982671f0d05364b6897d138e099c09840cb91ea241c15388de80473e5c7d084cb1e02)))) (q (q (ReplayFast.packedGroup 6 0x2332015c18103da1f543eb805d0c2e06e477f826109fe19ac21f8449127e176c3f1842f0f5a1ebc4a0849d05423e3422886950e9a1d4c35a8e51029e3ba485c8057011a1964015866f01aa0554776405d83da0edc07788d7128a2a6447683a907b601b421f89410dca07b420a893f07ea063c26d84a30bf61f5426f81b90fc610bc228805d0cae41e43ad871f07ba05540ab87310e7202cc05480b10cf2102c288842481df07b40dd894511da17ec1c780ef07e205e41d681950c62136c3eb8c5d027a1f8c22881350ec21d3419f8941089208ea077c38f11da1f5c34c80b3035e163c2c9825506d624dc82f8ec50fc60fac21785db081e04d40b68cbf0856250417c843f0f1601b42d683f901dd09562cb88ed01661a6409e83eb085e34720d7c8ed071e194c327863d075a0dac0ca81af0bee1f8a0f6c07f03d9089e19c83ca83db3f2400a90590ca6176c2fb87e303da3dcc00c88df04d224ea0f6c01911e906fe2c385c6837306e43ec800b0f7d06e63df81b90f9a06fc00c87ea837f06fc7e487b91d4a252476785db0f86449c3f141bf802a0dac1c587d083731efc0dc87f109be18047e487b9037e12943ee41bf82a60f5c22983d90cfa15840f68788837306e47e487b883731efc0df87eb094e06e20dfc7b306e906e61ce87c302b213843d983d708a60f6419781bf07860bac35587d10fc63c2c1c884a9025a3b0420e407b80f6009a0b1c163163106160c28b8717220a4c5bf4185837206145ff41b985220a74601417b82c626e4005896a829b0bc41a5412f85820a1413d8de4820b0c5c13d82911b8d01fe082807f002a3afc7bf801921c104160828227002a05ec09785bf079a0a7c193814d05f60bd412a851303721744741878d0ee61bec72582bd054d06e60dc8d0a829b0054097857f02f6089c08281e715ba058c354814d0b5e103a153c2a719bd04be0bd82f303ce04bc2e683158aca0a262c981db881e0db2097c019025e089c082801505120bcc110817b076a171414f85370a76076c162c31704f233b20edc51503b50a261448cf283b70b142ad412f844e041400a83d305e608840bd83b51a4a076c00c812f0b8a0a7c29b8d1d0a2a3994162c7770eca19aa097c019002a17341f7856f04e614dc162812f1a390a7e677829f1a410bce008817a854f338413c8ce28513341c13c8d2482f7089c02881059d1e00641e981db002a041487084af0b0a05ea082c585020a12bc0bdc1eb04c22174198410580320f4c0ec81db0b0a07ac00a81051d8a19340bd83150c7214c40088017001e0c3c0408434820b0e6c1e981d903b6163c06582f3020a25b447a89df146628b40688443076601c41a141058bb6041448382a711bd04162ed810514fa0a242158352820b176c08289c7054f0a9c1a9c5f702c50bce5aa8a3b12b20414545417b802a3b1418a894307a607640bd42f196fe0a2c5bd40d385e2034c14b82911aed0bc667c8d0d0516334a163cde3052e35f2152c28b19ad074e6e4835b1bc506f60d2828b05e231920d6c27f09a905ee7ea8304803300641e9415b82b634dc30e8d1482b7186c3f2404d8ab2322a00cc1db002a1a640e981d90c2e0f340ad858f1e520e4c179805100ce09cc2e2853707de00642ed82fb05ee013415284db035a06f40bd9054837b235482889ae835b11441b58195035a33ac5c48d1d1a3e342c35b841b03790a9634c832700a209cc15288e912c205ec16242a5865e23348288966809b1a64028827321f23f1c0bd904b058a0a94474832f1bad006634c80670b8a395402885370b7e14c40a680191faa0134102824d058e039c21d8366864f33a467c82791a190bce1e683930c2e056c0ed80150d32076406580a3072a0bcc2e283270a6214b43e34327879a185c0ad839503b2076c00a83930196028c179834f055e171412d800f1e521a64102807f1fb21f1c31083018c922e0c06242f38142007472a8fd5064e19241798300864f191c27242a584f6371c20f8dc880cf019c1528291050a0d4c3108db480cf0e34033827b1f96372a152c2a519f209e467442a58756188414fc2791a05056e1e681db002a1a6411982a503b6005434c823306aa0f3401d81d9076a14dc29587b506ee0c9c14f800f1faa08140ad8565081d0c9e01d832687571884677439f91e6381c30d8e0a872b161414f40eb852e34f40758c6484a7112410b83da824b04941b685630b5e03cc12941258bc617a41bd814b02490e262d882e08047063c0118f12864f1414193436d8c9a0f4432943278a160dea0b6c4a502d9094e3038252803707ac00d4321888a0e2214fc29f0029070e17181c28263110c09840ff873e03fa143c44307c60c8407b80f106da390a10bc44901ca10da0c6c18d1d7906ee4a18667001606ec516882d079506ee333818101d2002c1da844b146e318410b896d050e2a644ef806d14660f040dd817903f9085e24e83e308a2199c0058181088e137c0388217141e18040a98327090a28cc2248e0c842f002c333818118ba01c40b5849d07c6135c41b80e9072a0dec1d582170aca28cc5b690e110ce0e821d5c18101d20ed40438c9718be0ee40ee83ab1941112e0c080e9087b17b441882610d3200ea0c0c00b076e12bc0c087bd04c2178c2f4885d06f506060c083b7876e10f40058f4d0cce277a21ec00b0cce) (q (ReplayFast.packedGroup 6 0xd46a88039038a0024020852100b207dc71485231c323f84236806a808300f41588db11b1e1b3c3b9805c801307146c780351aa200e401e8057193a017c70f802d1c46145c29d90eb0daa1b6418286a70ece15742018e19008a14cc0048f5904ce11840b5811f027500d670480610d9e071402b8c9d008200f402f82b104ce36c408f81291bfe0c2c13286dd006a39c480d4061807a38246c78773038a0ac46d8805d8dfa073201acd8f03e607dc01a81091a4501660f88d8e80af379c2ce85c9007a07140db83551b1e08e470f80fd005e10e4202810d1c3100f66a18de7007a32740788d8f047200bc02b8355038a00b402c816b00ee1a143688055011600c202ccd431bce00f464e80f11b1e0d540e28097005a017402c8e09005a05c419d8d5080b3379c11c816500ab023c0ef81ab1c4500f66f383551b1e00f402a80611b62088c7fa86dd0da201640ef8e1922023c0c7114059807e071404b802d017d00f60be8355007e071404b8d431bce09a42ce80270b8e020c0cc82211b62382410f83c7212d00c670c852303ed00b66f38059193a045470c844f00ca00c41eb802d03d200f407480791a86046c02b80d50b960af41598e131b9a07141df81e3012209b416d80b70dea047c33940d5993a015c70c8e1f080a00c471185c9048e1e9c15e82b30b661a0c7098dcd156a1a5404881270702035203cc44f00b200b408180fe80cb113c016806500aa016464e81151c3200c40748e1f080a379c08d831b00f204961218e0880f301e434486f705b1045609285cf03460452092c44f022a043602585290219045602c802d089e03fa086ce55001103fe11982b10235016602c81191ac1016602c8e1f0b923db470c8333083e348a02cc02d05660ccc119402d9b6200b464e83331b6200b464e80591c323db47118de7045e14f401e80e906aa09247f4811480b3113c6d8802d193a04941998d22805b0c6401e80e9005a03fc02c8e19021a388c2048188821b113c72a879e80b310140c4402d80b200c4017802d1c32363c6a8824905ea38246ff8de706160d7a07fc05901d201e4345876701fe388c114823505d2363c2898e2905ee0f3a07fc0e900b201e434486f7007a113c70f80ff0a6e14ac70c841f1a460d2416c8de681ff03a400c8fdd00b201e434286d10d061dcc01e80ff02ae2aa207fce091b1e431c05284ef060e083a01ec0e9044204346c783550286388c2b5844f1eca387c70c8523007a03fc64e84051ac2042c6a18057026d03fe08680fe828704341aa83330aaa050c6a1810d06aa071404b8de7193a095c0e182b31c4e05d470c804b0185070e0a18d4300ae04346c7822101d209740c4c44f1c3d050e086810306a9043608681891c4504360a18c9d021a08cc6918de7044203a412685371b6238642278e1f0236101415c82d11c4e1fdc341418982860434119855504b60ac4227811a8287043469185371c32358408c8125883e387a08acd43021e3582086cde7022a04940864115889e04542e74125878e382208acde71c120f1c8808e191c1209346d88273193a379c11080e9068a389c2e18e1f043e101475f8fdd0f6a26dc85b8334821b1f7c6f3822101d2363c0e28355012e04947118517021a2b2401e802f0072386464e8d51022a0d1c73183ec821b049471181c506aa025c6f3820d0186043464e82570096350c1598e1902ea389a092c1c506aa363c6f3822101d215ac7b28e190a4600f4564820d193a04346a180570249049e16e86870f4d049601e852301d2113c70f8405026d04361aa81c5021a0902081c10b1ac103fe1998354819708ac18682808033005475f80190d32348c11390e08153139408b84e880c739ac12a828b05223362023c2fb008e01442c2852d00fe023432480c504de018c00680410196160c1a084d506b2067405483db01ce064c020803b05f6179c0a1843d038603fc05280d281530bec028803b089e389409284e502361224245848d05620c8c2f3810301a609d4052406385f6011c02885850a5a023401d8649018a0fcc03f840f0b5e09bc0658583068213541ac812706e6067410e83fb05960364031805f07b612ac0c9831f0aa6421c0d88f410c0e07e40aa8aa9155602a40158321155d011e324804705f608540f0818885f315941b8425d805e0d72045c04b0115085604b80c2837f06fc119406b80d63ed41aa41c384b6085412e81ff0656070a13ac2750aca03cc2a942f39c0a376c13c8dc4835b0d5c0d642f186c208fa175c291189d0a7e149829d188904be097829e85d301642a88c5a832f065c0ca8386832f065c4ec42c7946e002c59f42c5830223da160c0ad1221006e0ce83a505c6006c1b141af888606ba153c0ad09b60cf43b083e307d109fe252807105d2041a138ca3b037628920d4c50d1c8e06a2134c1e703d60712130c58b09a903e621380f905260a2c6cc4255858e340210dce390cc215fc196421380561f5c1de41af89b602b41098211025a1ce410d4105820a0b12059c0b3035d08ee32781b98c7a09fa0d7c0af11d904fe0dd813e82db1824138405b9b62350c02d8e2282af002c0a6cebb02990556005814d837627ca077c45b122102c600782048153281c4958a9900da29640f78afe805700ac4a3408d829a0d2c14882971785017602e802b0736238202ec8d70016) (ReplayFast.packedGroup 6 0xda2032c01108921394244821721760f6a02ec44700b901860d8825700a9017e0f38639081e193202bc067004100d613482f8805708c41218da68047004450b800b162d00860088021006a0ef2010c01104e2004401580e900c2019420a8037004607f400584db015a2d0c02b8a991376186402f82c710ce00840b34065802228cc0058b3a80c30044129402b802200dc0168f4d089e3f7472a83e702820b1c0158b5503022cea015c01107c6110475383091bda0f140308a2480470044011806b144a136c0158a77074a1ccc0e382171376251459d80ad006e0a1c2528071058e2db425483e108e611c431e8179008e193a015c01100d628940d98065128a00ac1ed4065802201ac51281b3089e3f7472a89bb02822cfc59d805b826a019401b402b8022136c2248b3b006e06bc02d8b3e80470044036800b1e1e2d0c037807700f200ac0e3844f14ee35746fb81d71376004426f800b0cb6195c72a8023167d01e6008806d001601bc7878b4301d202b403d837d167601e453b83a50592080434c8d070cb633f203dc01100da002c056807700de3c3c5a180c700f629dc0c780791cbe2cec32d84491bed01ee00880c700da002c03b83a50e6603944dd8b3b00f6105435a89a3006d01ee0568697020e00da03cc211103901de008843f00da002c03b803706de11047128141167501de008806d0016071c1b7406f802200d42d485af03b501b60088a2500d7002c78781bb14750196220830880c304d44dd405b815a08441f18739212901660398054808b0b7c0144037808a00dc005882d077901160228037001628ba022c1bb006f089c0088045166e016454c8f4d042e018458a83a5033a05e4211863d0d32193401b826f04c20bdc04640598022287c02284db166e0e8c0c7805b09623f74272893f00da10fc02c847f03de105424083f10c620482022c011143e227c0228f710eea419458a8afd0a5a069c1d189950d8a328c1c282d5049d01860088a1f032a26dc02d8a711e9a085c26d893f00b202b420a805f00220bbc2ed85f703522cca02fc63509be06541b583af0d321adc5c2871e80b700440e0805b162a18f450f89b7036619342ed805f00220e5c77d8afd066e42ca022c3a720ca1dd4296804480b7004450f89b70382016c00881b3038226dc50f8b3715a2017e79f8b3280b7004431b8f6f0eea2bf42ed832f1df63b9c59940598022082202bc01114ee251403681c107822cea02ac01100aa002c02d8aab00ae2aa42528059122201bc16084db06fe2db47d28aac80bb04d4153405b80220154005805900b6015c0b58087122201bc188405b802203ba02bc01100aa002c02c891100ae261c2588aa909ca2a642248a43155607bc1e08179154d01660088055001601647ee898680b3004402a800b00ae05ac7a68a43031e113c77f8f4115522abc72a849b155a04d41f18ad10eda0aa45534057802201540058ab103f60ef202ac01113d201540a689f080ab00444f48155002227ac0fd877520ca035c17083890bb6104c4f7403d82a6033a01cc35505a6071200ec191037e108200ac03d00720022008cebf00fe00440608014802300441e6805500fe08cc15b85c7079a015403f8233002a07fc1e98f9700ae007411d405780fe08cc00a82b703b20e6402b84e30b95015e0c281e700ae005c0b48acf06f1015e11d823280ab1a6400a40458c86086a020c291052a002201fc29f191900f601e82ad1a3d00f614e844c807337d41488d30806f06741d28362806b22a4005883680630c3c12882be805b07b4016878120ca0e3c018800b042500c62c787bd11e2035c17082ff0fc500b6015800b05890066095807a801300c40048e27005a006401a85b3005500c66f380091c4e00b40188c9d01e203dc6a18d23012602f402482b9038900c601c803f0062379c0048e27005a170c71186991f82072c1928d43049636c470483c7006d00e66f380091c4e348c11980ed0572350a018cde71c3e03ec69180f51a8603f47e08c9c801300240be402f8776032a004c031193a379c01780f71a4603c46a180930012012401680bc805f00646f3802f005a38241668031193a379c01780090b3a00d42e3824d068a36c201ace09078e379a018c009006a00c43ef4035806a00240218110806b00d40048043005a00f401c8db0807b350c6f38dcd0af600bc00482070a823fe438d86dd0dc609cc73887671c46382409c8e2905f60bdc6a88dff0616048c17384f30c42016a01ac03d006a36c201ec009008600b401cc24b201900d60048031047a348c6f3802f0a8200d46a180ed1fd100d601880350ee61bc46f38e09005e0ad470983bb05ad00d66f385411c1200bc8038ffd1c260ad46a14031801209cc5c0402f9c12002401780491bce08840168243045632748068db0805f379c00481e7005a08cc0178c9d1c1209141158e231b6209cc0a490190a960abc0b082ed040500be0928de68013363c01e8009005e00c464e805f06aa088404140318472379a017c009007a363c6f381c506aa01046d88541056a384c0178c9d0176146c70c81df0d9e1dcc8038e08805f01046d8803d06aa379c6c7802d005e42fc01c86dd006a1b440184041807a0ac40e2403986aa379c6c790bf0c5e015201ac04b04bd00266c78e09001208dc6f3400980ae32747048d8f005a))) (q (q (ReplayFast.packedGroup 6 0x6e429a837b001e0814004c5650741000e00086990b2e04f41f5803700060024000802d00a2010400a864d0372027414c85c519b6101c02480eb1889005601d8005082201940018051014602342cb813d07d600dc00080470c92014c26a80c5016a02840cf8063043a1714030400d80021a62001c0010d32003400181e7000a3504208400d8b2e08140078003000200b401b80150bda015401082cf00e60132001c1e70b2e000401685c5062a10641028003001a003c0028411006e005417b8027056a012c21182f11fc6039a013c00900b2066a00ac009000200b432681b900aa01cc0cd40058a0e179c1b640018002001400a803b062a001400085bf0b8a005476d81d103ae039477f806521be121c2a58027021e09cc042805100660ffa013c0011db6075c00281d101de0fac2e2803700aa164c00a811b00560274013820a80570024082819b00ea0f8c0bd40278012001400085c51dfe437c2a58edb03ae074407783eb006e039400a8ec5004e0144082819b05ee101408882f2804f000403280050b8a005408d8edb03ae0744072863d013e160c762804700123bfc86f854b091a121c07783eb0a4a343c01b805500760d0478f80d9004e0c8c02980a500620a44641802b080a3762018cd131a221014623402b857600ac6ed402784de037c01340158002001400a81e7062a106200ac001000a3b6c08b810b00ca16fc1318037022600542a5856500aa02a424380310c7a02642c1834d05fa01ac1418303080a08b46bd40318546011200ac26b05120002002c001006a098c76d80350226002408b8001006e005413c803100be07ac002405f8432100c2048c7c8063002400a8279006e09640028dd51ba610146404005812e16140dc80050c9a10646a0840e802b00dc00a805f0062322202fc4030812321a00ac015006d001601b8009000a036c02f840519160a2c636405f88ae37ba002c0370012001402f840901c600c202fc18b00110016201840700090126004828b05223102020c04101120a9467f40419a3a36241468de0806b00d47ec844f1dfe00fe010862101a500d601b803f0012113c05d8537006a04ba01fc0010a6200ec76d811908023bfc01080670b0a14c42e68fbd00be052a01ac0b30806041200acdf3191610146f7400180020d54329853504663b6c01b8537008200540648f73006a08140078150806b193c1aa8535006900562018407002a046401f80088003030c76d8117038a000402483290c7618e413485cf01db14ac07f826c81bf117c0cf81ad05c5036e6cb828b1be50336076800b1ee9030e04b823a8167002406180b3050a0862061ce1d1a5e0a146ea40b5888e00b2020c0b5018601046f040c985ca01040ae8d20807f00fc14f82ea818702d4020829d1be102d667f8d2d05263472059cd2b189a03f469740b1895201c422184150aaa188404887470e7a3ba4214859d0f4102560eb802c81233b2405a8f5d02e5022614882971af501f622380730ab215d446e87370bb61a7c0f282ee8053219c3ef85650052103a034c3f50265012e22a80b1019101160798fb2805307141128355038a011422c8097005210b2022c355008a01a40048355038a025c061804b00fa03e420280368053044c014407d82be0a4c0af828b1b29006603e8018806337b42038df2805f02440058a04801300bc004826301660024017844f04d6040c01880490832030c2b2809509ca121c2c0805f082100c601780b3089e0024081826b006e022401885650a96041a018c5250b0a0a8c04b80308113033403582fd0112101413b8d8881671a640174009805e1a642278009005e00dc05980490a6e033413e8215011231ea059c037005e116407c80b3081244040fa40b388b2002408680cc8113371c2028dc8805f00bc2278088805f00dc06d802f001202cc00a80cd080a0a5468e40db805e14dc1aa402f805e014429b8037005e036c097810901be101c07d40db8b8a00bc06d803703a6033406f840501f7312413d8c7a81bf347413d8dc681b700bc29b8050805f00bc044844f0177046c15c85cc805f0224292802f190a17142df811b06a2327c06382b501be325472a83bf0cb602ec07d8036805f00dc044802f0b8a046a017c02f0112171408e80db03ae03bc630402f8112171415a82b9056203a4066802f080a36b470d8e0f045a0efc1a2402f9b5e3884708802f1c0902260168089022a08cc04e823a822b00b40448313022a0144158819300c10456016811f022a0c4c2e2812f006e14dc08484070585047e0168313022a022415885c504b6016208ac0af1891042664281091bc902ce6428295189102ae01680ab027e02ca088c4af20e20292086c0f9051e10146c44109880e3782083c1d500a9040e0da803681ff159418740fd880e00da07dc3d5017f28d400580be80b300b402c8036802300440cb40b3802202ca052c011014903de00883f681eb004418e40f180220f6a077c0111e7d03b60088d0881cb00447a040d7802220a206ac01103b9033e0088b048197004451040c180222ce205fc011167902f60088a72817700445a040b7802226f2049c011142502460088af2811f00444d6408b8022223a043c011140d020e008896480ff0044513407b802222b203cc01113b101de0088a7480df0044532406d80222c72035c1a5037a) (ReplayFast.packedGroup 5 0xdc00c8005095200440058147008e13a2005cadd000b0064008800b000a01dc24e8065017a111405683e31f1a0dfc02085db00e604b40074005844e008400c800b000a0154039816f00ca01f406040058032004c01a8004803701d425285590e9e0ff200cc03504d2194c32785f506e200b414d40058ca600a40024011802200b4008804509d5004654c82271286004c0088005806a001462e83a08027007c0098fff0075004601c8555004a176c0148037221e0152006c031001a013c010400d8022006c0dd800d006200dc252801900e205ac07780650046110c04984db015a2db41f09061025a00cc34b86ab0d6e04040bb8efd018e063401740338062003400c803700e2129404984db00ca008c0568b6d07c24184096801100361ad4774859f016201c42528b6d07ca110c20a8f2700861cc439b873b09ea00042148e9f0efd00c600c80110036003402581bb0126017401b401980ca008c008801b001a0604049801900b6012a00cc02d1ca9004600c83bc801b003400d8637000d003601b803300ca008c1fa8a99006600340178655009200c407a852e801b00cc0dd8065001a008c026804b08a2026c019809309b601240188011026101360198093003201240d7806f039e0382025ca190016058a024c02d012a175a023c0e901a900b6227802c808b07440164029800200a2021c44504fd010622382a6807f00040bc40398ca600d600088668067023c005896280630ec4037402b886202da013c0cf0016284200dc06d0016287200cc08b0016209200bc2ab00f500560b683df1d49003e0d08054801b18c4003c00107e1000e06e800180021a6400a80010006006400d85850416003c00b80810002006400d8027001a089c0108007006200ac31b86490156056a015c5850416028411f80c508660a445c640078002000c00c801b0b0a082c01584e9044e00840bf8027001a0e7c3248007018900c600d8019004e1884019829117fa00c420b4033801a006c00c80270602056a018c649018900ae258834e8037006c00680270c9a019c015401b801a0144298800300860814013803b0c7618e4324818700ad0066006803b000618f401880430032005c137836505ee3b1200cc003001a00ec01885310086081400c80010c7a00d400d80d50b0a00cc01885310006010c102824b004e003401d85c11d8a13a418f840e806b009c006847d00ad00ce0188003008618f400d800101e100c600680271fb2089c01f402b8bda0082013c5c5001a000c139800100c602d401b4003800609a4013864f0ca618ec31e8639007214d407683a0804f000c00ac23306aa09a432786530c72)) (q (ReplayFast.packedGroup 4 0x17f4001800b153200140688159070601a2001c0011d7600840328011003e00640c18015000a031c0a24001844e00dc0088001018e019400f801901a2001454c800b0012008c01280210bf600d400380390ed218e42ed8ebd0026054c05c800f0006006c02a4001806e004400b800b000200140048065003e00641e0800c80030194008801f0366000477a8037001e00bc0a74017806e00560328011003e008c00c802507ea053c03884a50e8e1d2c01787210d3e003c793840d095215541f0905721ea024405380af0c4200842f7801d0c5900460328019037600540108035000e00e401b90650c72005c05f8027029e1d1c017872100222a4c0164027802a008401b8019037600d4832844700ca02fc00b80390bb6001c31c8769018e034407b8a991d7a00ac01380cd02a602e400d8011005b000c02a40158376019400c8ebb017e0054015802d01a22a6407b402d806e3aec0dd8065017e053c016802f8e8a158415085db0071005601b81bb1d760054016c04f0021005600c807100ca06ec75d80bf07ea0f2439b801509ea00f4013400d807e0032014cf0f00190096221801e8003000439540238002035a00fc0010195004e00080868023000451c400f80020722005c00101050026000807e800b000403c40038be6002400140018002) (ReplayFast.packedGroup 0 0xdc0008ebb0042128c0088065003e00640148f710026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24282 : (runProg 6 (evenMask 217) (s24282,get4 s24282 0) p24282).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h38 h64 h78 h87 h88 h90 h92 h94 h100 h102 h112 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u112 (R u109 Z2358 109) 112) 126)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s24282 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4076,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u90 Z926 90),(R Z5099 u78 78),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1847,(R Z6474 u88 88),Z1847,Z1847⟩,⟨(R u43 Z3018 43),(R (R Z7733 u92 92) u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z189 u100 100),Z4488,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1101,Z5292,Z1101,Z1101⟩,⟨(R u43 Z2218 43),Z6813,(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3339⟩,⟨⟨(R Z375 u16 16),(R Z4775 u100 100),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),Z5666,(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨(R u113 Z2506 113),(R Z6976 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3559⟩,⟨⟨(R Z612 u92 92),Z4937,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1582,(R Z6061 u92 92),Z1582,Z1582⟩,⟨(R u113 Z2712 113),(R Z7430 u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4142 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z989,(R Z5150 u78 78),Z989,Z989⟩,⟨(R u38 Z1959 38),(R Z6562 u92 92),(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨(R u64 Z3070 64),(R Z7784 u94 94),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4556 u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1128,(R Z5354 u100 100),Z1128,Z1128⟩,⟨(R u43 Z2246 43),Z6856,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3412⟩,⟨⟨(R u1 Z408 1),Z4806,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1411 u92 92),(R Z5722 u100 100),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u49 Z2531 49),(R Z7004 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3614⟩,⟨⟨(R u109 Z664 109),Z4991,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1610,Z6174,Z1610,Z1610⟩,⟨Z2804,(R Z7492 u94 94),Z2804,Z2804⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4196,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1005,Z5197,Z1005,Z1005⟩,⟨(R u38 Z2050 38),Z6716,(R u38 Z2050 38),(R u38 Z2050 38)⟩,(R u109 Z3145 109)⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4672,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u87 Z1194 87),Z5447,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u45 Z2309 45),Z6911,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3458⟩,⟨⟨(R u90 Z495 90),Z4861,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1467,Z5778,Z1467,Z1467⟩,⟨(R u49 Z2588 49),(R Z7112 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3677⟩,⟨⟨Z758,(R Z5026 u100 100),Z758,Z758⟩,⟨Z1636,Z6298,Z1636,Z1636⟩,⟨(R u120 Z2869 120),(R Z7576 u88 88),(R u120 Z2869 120),(R u120 Z2869 120)⟩,(R Z3980 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4330,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1063 u23 23),Z5255,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2155,Z6779,Z2155,Z2155⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨(R u87 Z340 87),Z4750,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1254,(R Z5475 u100 100),Z1254,Z1254⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6947 u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3503⟩,⟨⟨(R u107 Z548 107),(R Z4909 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1515 u94 94),Z5970,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R Z2654 u56 56),(R (R Z7366 u16 16) u94 94),(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3733⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5072 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1731,Z6382,Z1731,Z1731⟩,⟨(R (R Z2972 u26 26) u62 62),(R (R Z7653 u88 88) u94 94),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4096,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z957 u23 23),(R (R Z5129 u78 78) u100 100),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1856,Z6502,Z1856,Z1856⟩,⟨(R u107 Z3035 107),(R (R Z7737 u92 92) u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z193 u100 100),Z4509,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1105,Z5302,Z1105,Z1105⟩,⟨(R u107 Z2228 107),(R Z6823 u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3357⟩,⟨⟨Z380,Z4783,Z380,Z380⟩,⟨Z1361,(R Z5679 u100 100),Z1361,Z1361⟩,⟨(R u113 Z2513 113),(R Z6980 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3581⟩,⟨⟨(R Z616 u92 92),(R Z4943 u100 100),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1591,(R Z6067 u94 94),Z1591,Z1591⟩,⟨(R u113 Z2725 113),(R Z7454 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3823⟩⟩,⟨⟨⟨Z35,(R Z4150 u78 78),Z35,Z35⟩,⟨Z993,(R (R Z5158 u78 78) u100 100),Z993,Z993⟩,⟨(R u38 Z1967 38),(R Z6582 u94 94),(R u38 Z1967 38),(R u38 Z1967 38)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7792 u94 94),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R u38 Z256 38),Z4578,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z5373 u100 100),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u112 (R u107 Z2269 107) 112),Z6870,(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,Z3418⟩,⟨⟨(R u65 Z440 65),Z4838,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1420,Z5737,Z1420,Z1420⟩,⟨(R u113 Z2551 113),Z7009,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3618⟩,⟨⟨(R Z693 u16 16),Z4999,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1614,(R Z6194 u92 92),Z1614,Z1614⟩,⟨(R u120 (R u87 Z2817 87) 120),(R Z7507 u88 88),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4220 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1009,Z5211,Z1009,Z1009⟩,⟨(R u120 (R u112 Z2083 112) 120),(R Z6722 u94 94),(R u120 (R u112 Z2083 112) 120),(R u120 (R u112 Z2083 112) 120)⟩,(R u126 Z3189 126)⟩,⟨⟨Z302,Z4692,Z302,Z302⟩,⟨(R (R u87 Z1198 87) u88 88),Z5454,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u109 Z2322 109),(R (R Z6922 u16 16) u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3464⟩,⟨⟨(R u90 Z505 90),(R Z4870 u100 100),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1483,(R Z5801 u100 100),Z1483,Z1483⟩,⟨(R u113 Z2604 113),(R Z7218 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3684⟩,⟨⟨(R Z775 u111 111),Z5041,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R Z1646 u16 16),Z6318,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z7599 u94 94),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩,Z3992⟩⟩,⟨⟨⟨Z141,Z4342,Z141,Z141⟩,⟨(R u87 Z1070 87),Z5261,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2178,Z6786,Z2178,Z2178⟩,(R u64 (R (R (R Z3288 u48 48) u56 56) u62 62) 64)⟩,⟨⟨Z353,(R Z4756 u78 78),Z353,Z353⟩,⟨(R Z1279 u26 26),Z5491,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128),(R Z6961 u92 92),(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128)⟩,Z3521⟩,⟨⟨Z559,(R Z4914 u78 78),Z559,Z559⟩,⟨Z1522,(R Z5989 u92 92),Z1522,Z1522⟩,⟨(R u120 Z2665 120),(R Z7402 u94 94),(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z3756⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5078 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u38 Z1749 38),(R Z6402 u88 88),(R u38 Z1749 38),(R u38 Z1749 38)⟩,⟨(R u126 Z2983 126),(R (R Z7658 u88 88) u94 94),(R u126 Z2983 126),(R u126 Z2983 126)⟩,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4111,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z967 87),(R Z5137 u78 78),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1863,Z6522,Z1863,Z1863⟩,⟨(R u107 Z3044 107),(R Z7770 u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u1 Z206 1),Z4516,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1109,Z5317,Z1109,Z1109⟩,⟨(R u107 Z2233 107),(R (R Z6839 u92 92) u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3375⟩,⟨⟨Z386,Z4789,Z386,Z386⟩,⟨Z1383,Z5695,Z1383,Z1383⟩,⟨(R u49 Z2523 49),(R Z6994 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3589⟩,⟨⟨(R u45 Z625 45),Z4954,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1602,Z6086,Z1602,Z1602⟩,⟨(R (R Z2756 u56 56) u62 62),Z7468,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4164 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z997,(R Z5172 u78 78),Z997,Z997⟩,⟨Z2020,Z6610,Z2020,Z2020⟩,Z3105⟩,⟨⟨(R u38 Z265 38),(R Z4596 u100 100),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨(R u87 Z1186 87),Z5381,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u112 (R u107 Z2275 107) 112),(R Z6889 u88 88),(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,Z3436⟩,⟨⟨Z466,Z4843,Z466,Z466⟩,⟨Z1430,(R Z5754 u100 100),Z1430,Z1430⟩,⟨(R u113 Z2555 113),Z7023,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3653⟩,⟨⟨(R Z697 u16 16),Z5006,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u87 Z1618 87),Z6210,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u120 Z2821 120),(R Z7535 u94 94),(R u120 Z2821 120),(R u120 Z2821 120)⟩,Z3890⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4241,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1031,Z5216,Z1031,Z1031⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6732 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩,⟨⟨Z309,Z4736,Z309,Z309⟩,⟨Z1215,Z5461,Z1215,Z1215⟩,⟨(R u109 Z2326 109),(R Z6934 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3489⟩,⟨⟨(R u43 Z519 43),Z4886,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1492,Z5840,Z1492,Z1492⟩,⟨(R u113 Z2617 113),(R Z7261 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3710⟩,⟨⟨(R u112 Z812 112),(R Z5057 u78 78),(R u112 Z812 112),(R u112 Z812 112)⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),Z6334,(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2902 49),Z7612,(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z4007⟩⟩,⟨⟨⟨Z159,Z4347,Z159,Z159⟩,⟨(R u87 Z1083 87),(R Z5268 u100 100),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R Z2202 u110 110),(R Z6794 u88 88),(R Z2202 u110 110),(R Z2202 u110 110)⟩,Z3320⟩,⟨⟨Z359,(R Z4761 u78 78),Z359,Z359⟩,⟨(R u90 Z1287 90),Z5507,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u49 Z2491 49),Z6967,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3545⟩,⟨⟨Z579,Z4921,Z579,Z579⟩,⟨(R (R Z1541 u26 26) u62 62),Z5998,(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R Z2678 u100 100),Z7417,(R Z2678 u100 100),(R Z2678 u100 100)⟩,Z3773⟩,⟨⟨(R Z904 u26 26),(R Z5085 u78 78),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R Z1782 u102 102),Z6418,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u90 Z2988 90),(R Z7669 u88 88),(R u90 Z2988 90),(R u90 Z2988 90)⟩,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4124 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z979 87),(R Z5142 u78 78),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R Z1939 u102 102),(R Z6546 u92 92),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z3056,(R Z7778 u94 94),Z3056,Z3056⟩⟩,⟨⟨(R u65 Z227 65),Z4542,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1113,Z5324,Z1113,Z1113⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z6850 u94 94),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3393⟩,⟨⟨Z397,Z4801,Z397,Z397⟩,⟨(R Z1407 u92 92),Z5711,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u49 Z2527 49),(R Z6999 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3599⟩,⟨⟨(R u109 Z657 109),Z4959,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u87 Z1606 87),Z6126,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u126 (R u120 Z2775 120) 126),Z7475,(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4180 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1001,(R Z5182 u78 78),Z1001,Z1001⟩,⟨(R Z2044 u111 111),Z6662,(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨Z285,Z4650,Z285,Z285⟩,⟨(R u87 Z1190 87),Z5407,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u45 Z2300 45),Z6904,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3452⟩,⟨⟨(R Z480 u26 26),Z4853,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1434 u26 26),Z5768,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨Z2575,Z7032,Z2575,Z2575⟩,Z3671⟩,⟨⟨(R Z748 u16 16),Z5015,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u64 Z1629 64),Z6226,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u87 Z2828 87),(R Z7571 u88 88),(R u87 Z2828 87),(R u87 Z2828 87)⟩,Z3975⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4252,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1039 u92 92),Z5248,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6758,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u64 Z3216 64)⟩,⟨⟨(R u87 Z332 87),(R Z4742 u100 100),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R Z1224 u23 23) u56 56),Z5467,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R u45 Z2336 45),Z6940,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3496⟩,⟨⟨(R u43 Z531 43),Z4902,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1509,Z5953,Z1509,Z1509⟩,⟨Z2648,(R Z7303 u16 16),Z2648,Z2648⟩,Z3718⟩,⟨⟨(R u112 Z822 112),(R Z5063 u78 78),(R u112 Z822 112),(R u112 Z822 112)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6362 u92 92),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2942,(R (R Z7645 u88 88) u92 92),Z2942,Z2942⟩,Z4011⟩⟩,⟨⟨⟨Z164,Z4368,Z164,Z164⟩,⟨Z1097,Z5276,Z1097,Z1097⟩,⟨(R Z2206 u110 110),(R Z6806 u88 88),(R Z2206 u110 110),(R Z2206 u110 110)⟩,Z3325⟩,⟨⟨Z366,Z4768,Z366,Z366⟩,⟨(R u90 Z1343 90),Z5660,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u49 Z2496 49),(R (R Z6972 u88 88) u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3551⟩,⟨⟨Z589,Z4930,Z589,Z589⟩,⟨Z1575,(R Z6037 u16 16),Z1575,Z1575⟩,⟨(R u49 Z2693 49),(R (R Z7425 u88 88) u94 94),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3799⟩,⟨⟨(R Z908 u26 26),(R Z5092 u78 78),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u107 Z1827 107),Z6438,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2999,(R Z7678 u88 88),Z2999,Z2999⟩,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4080,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 Z927 90),(R Z5101 u78 78),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1849,(R Z6478 u88 88),Z1849,Z1849⟩,⟨(R u107 Z3028 107),(R (R Z7734 u92 92) u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z190 u100 100),Z4492,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1102,Z5295,Z1102,Z1102⟩,⟨(R u43 Z2223 43),(R (R Z6819 u88 88) u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3351⟩,⟨⟨(R Z377 u16 16),Z4777,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5669,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u113 Z2510 113),(R Z6977 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3560⟩,⟨⟨Z613,Z4940,Z613,Z613⟩,⟨Z1584,(R Z6062 u92 92),Z1584,Z1584⟩,⟨(R u113 Z2713 113),(R (R Z7444 u92 92) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3814⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4144 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z990,(R Z5151 u78 78),Z990,Z990⟩,⟨(R u38 Z1962 38),(R Z6570 u94 94),(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨Z3076,(R Z7787 u94 94),Z3076,Z3076⟩⟩,⟨⟨(R u65 Z239 65),Z4564,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1131,Z5357,Z1131,Z1131⟩,⟨(R u43 Z2250 43),Z6857,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3413⟩,⟨⟨(R u1 Z414 1),Z4807,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1412,(R Z5724 u100 100),Z1412,Z1412⟩,⟨(R u49 Z2532 49),(R Z7005 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3615⟩,⟨⟨(R Z665 u78 78),Z4992,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1611,Z6178,Z1611,Z1611⟩,⟨(R (R Z2811 u23 23) u56 56),(R (R Z7502 u88 88) u92 92),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4210,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1006,Z5198,Z1006,Z1006⟩,⟨(R u38 Z2053 38),Z6718,(R u38 Z2053 38),(R u38 Z2053 38)⟩,(R u109 Z3147 109)⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4682,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R (R u87 Z1195 87) u88 88),Z5448,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u45 Z2310 45),Z6913,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3460⟩,⟨⟨(R u90 Z499 90),Z4862,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1468,Z5787,Z1468,Z1468⟩,⟨(R u49 Z2591 49),(R Z7141 u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3680⟩,⟨⟨(R Z772 u111 111),(R Z5028 u100 100),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u64 Z1638 64),(R Z6302 u88 88),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u120 Z2872 120),(R (R Z7588 u92 92) u94 94),(R u120 Z2872 120),(R u120 Z2872 120)⟩,Z3983⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4332,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1064 u23 23),Z5257,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2175,Z6780,Z2175,Z2175⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨(R u87 Z343 87),(R Z4751 u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1275 u26 26),(R Z5478 u100 100),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u112 Z2479 112),(R Z6950 u94 94),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3506⟩,⟨⟨(R u107 Z551 107),(R Z4910 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1516 u94 94),Z5974,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u120 Z2659 120),Z7398,(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3735⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5073 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u38 Z1742 38),Z6386,(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R u126 Z2973 126),(R (R Z7654 u88 88) u94 94),(R u126 Z2973 126),(R u126 Z2973 126)⟩,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4098,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z958 u23 23),(R Z5131 u78 78),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1858,Z6510,Z1858,Z1858⟩,⟨(R u107 Z3037 107),(R (R Z7739 u92 92) u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z194,Z4511,Z194,Z194⟩,⟨Z1106,Z5311,Z1106,Z1106⟩,⟨(R u107 Z2229 107),(R Z6824 u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3359⟩,⟨⟨Z381,Z4784,Z381,Z381⟩,⟨Z1362,Z5687,Z1362,Z1362⟩,⟨(R u113 Z2515 113),(R Z6983 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3582⟩,⟨⟨(R Z617 u92 92),Z4946,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1599,Z6073,Z1599,Z1599⟩,⟨(R u113 Z2726 113),(R Z7455 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4152 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z994,(R (R Z5159 u78 78) u100 100),Z994,Z994⟩,⟨(R u38 Z1969 38),(R Z6586 u94 94),(R u38 Z1969 38),(R u38 Z1969 38)⟩,(R Z3102 u92 92)⟩,⟨⟨Z261,Z4580,Z261,Z261⟩,⟨(R (R Z1145 u88 88) u94 94),Z5375,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u107 Z2271 107),Z6871,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3432⟩,⟨⟨Z455,Z4839,Z455,Z455⟩,⟨Z1421,Z5740,Z1421,Z1421⟩,⟨(R u113 Z2552 113),Z7016,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3620⟩,⟨⟨(R Z694 u16 16),Z5001,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u87 Z1615 87),(R Z6198 u94 94),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u120 Z2818 120),(R Z7526 u92 92),(R u120 Z2818 120),(R u120 Z2818 120)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4228,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1018,Z5212,Z1018,Z1018⟩,⟨(R u112 Z2084 112),Z6724,(R u112 Z2084 112),(R u112 Z2084 112)⟩,(R (R u126 (R Z3205 u110 110) 126) u128 128)⟩,⟨⟨Z304,Z4728,Z304,Z304⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z5455 u100 100),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u109 Z2323 109),(R (R Z6923 u16 16) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3465⟩,⟨⟨(R Z507 u78 78),(R Z4873 u100 100),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1484,(R Z5804 u100 100),Z1484,Z1484⟩,⟨(R u113 Z2605 113),(R (R Z7228 u88 88) u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3688⟩,⟨⟨(R Z776 u111 111),Z5044,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R (R (R Z1672 u88 88) u92 92) u94 94),Z6322,(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R (R Z1672 u88 88) u92 92) u94 94)⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R Z7600 u94 94),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩,Z4002⟩⟩,⟨⟨⟨Z146,Z4344,Z146,Z146⟩,⟨(R u87 Z1071 87),Z5262,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2179,Z6787,Z2179,Z2179⟩,(R u64 (R (R (R Z3290 u48 48) u56 56) u62 62) 64)⟩,⟨⟨Z354,(R Z4757 u78 78),Z354,Z354⟩,⟨(R u90 Z1281 90),Z5493,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128),(R Z6962 u94 94),(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128)⟩,Z3522⟩,⟨⟨Z565,(R Z4915 u78 78),Z565,Z565⟩,⟨Z1527,(R Z5990 u92 92),Z1527,Z1527⟩,⟨(R u120 Z2667 120),Z7406,(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3763⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5079 u78 78) u100 100),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1778 u100 100) u102 102),Z6406,(R (R Z1778 u100 100) u102 102),(R (R Z1778 u100 100) u102 102)⟩,⟨(R u126 Z2984 126),(R Z7660 u88 88),(R u126 Z2984 126),(R u126 Z2984 126)⟩,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4112,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z968 87),(R Z5138 u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1890,(R (R Z6534 u92 92) u94 94),Z1890,Z1890⟩,⟨(R u107 Z3045 107),(R Z7772 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4520 u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1110,(R Z5318 u100 100),Z1110,Z1110⟩,⟨(R u107 Z2234 107),(R Z6842 u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3378⟩,⟨⟨Z390,Z4793,Z390,Z390⟩,⟨Z1384,Z5697,Z1384,Z1384⟩,⟨(R u49 Z2524 49),(R Z6995 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3591⟩,⟨⟨(R u45 Z627 45),Z4955,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u87 Z1603 87),Z6102,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u126 (R u120 Z2762 120) 126),Z7469,(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4166 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z998,(R Z5175 u78 78),Z998,Z998⟩,⟨Z2021,Z6618,Z2021,Z2021⟩,(R u45 Z3119 45)⟩,⟨⟨(R u38 Z267 38),(R Z4600 u100 100),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u87 Z1187 87),(R Z5384 u100 100),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u107 Z2278 107),(R Z6892 u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3437⟩,⟨⟨Z470,Z4846,Z470,Z470⟩,⟨Z1431,(R Z5755 u100 100),Z1431,Z1431⟩,⟨(R u113 Z2556 113),Z7024,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3654⟩,⟨⟨Z724,Z5009,Z724,Z724⟩,⟨Z1621,Z6214,Z1621,Z1621⟩,⟨(R u120 (R u87 Z2822 87) 120),(R Z7567 u88 88),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩,Z3895⟩⟩,⟨⟨⟨Z87,Z4242,Z87,Z87⟩,⟨(R (R Z1036 u88 88) u92 92),Z5219,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z6736 u88 88),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩,⟨⟨Z318,Z4739,Z318,Z318⟩,⟨Z1218,Z5463,Z1218,Z1218⟩,⟨(R u109 Z2327 109),(R Z6936 u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3491⟩,⟨⟨(R u43 Z522 43),Z4888,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1503,Z5842,Z1503,Z1503⟩,⟨Z2626,Z7272,Z2626,Z2626⟩,Z3712⟩,⟨⟨(R u112 Z813 112),(R Z5058 u78 78),(R u112 Z813 112),(R u112 Z813 112)⟩,⟨(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128),Z6338,(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2921 113),Z7613,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4008⟩⟩,⟨⟨⟨Z160,Z4348,Z160,Z160⟩,⟨Z1093,Z5270,Z1093,Z1093⟩,⟨(R Z2203 u110 110),(R Z6797 u94 94),(R Z2203 u110 110),(R Z2203 u110 110)⟩,Z3321⟩,⟨⟨Z360,(R Z4762 u78 78),Z360,Z360⟩,⟨Z1306,Z5653,Z1306,Z1306⟩,⟨(R u49 Z2492 49),Z6968,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3546⟩,⟨⟨(R Z586 u16 16),Z4922,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1545 u26 26) u62 62),Z6010,(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,⟨Z2681,Z7418,Z2681,Z2681⟩,Z3774⟩,⟨⟨(R Z905 u26 26),(R Z5087 u78 78),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1784,Z6422,Z1784,Z1784⟩,⟨(R u126 Z2989 126),(R Z7673 u88 88),(R u126 Z2989 126),(R u126 Z2989 126)⟩,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4126 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z980 87),(R Z5145 u78 78),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u38 Z1944 38),(R Z6550 u92 92),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u64 Z3063 64),(R Z7779 u94 94),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u65 Z231 65),Z4544,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1114,Z5326,Z1114,Z1114⟩,⟨Z2242,(R Z6851 u94 94),Z2242,Z2242⟩,Z3394⟩,⟨⟨(R Z402 u88 88),Z4802,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1408 u92 92),Z5714,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u49 Z2528 49),(R Z7001 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3601⟩,⟨⟨(R u109 Z659 109),Z4960,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u87 Z1607 87),(R Z6130 u92 92),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u126 Z2778 126),Z7479,(R u126 Z2778 126),(R u126 Z2778 126)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4186 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1002,(R Z5191 u78 78),Z1002,Z1002⟩,⟨(R Z2046 u111 111),Z6666,(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R Z294 u78 78),Z4652,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1191 87),Z5443,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u45 Z2301 45),(R Z6905 u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3454⟩,⟨⟨(R Z483 u26 26),Z4856,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1435 u26 26),Z5771,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u49 Z2576 49),(R (R Z7056 u16 16) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3672⟩,⟨⟨(R Z749 u16 16),Z5018,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1630,(R Z6242 u16 16),Z1630,Z1630⟩,⟨Z2830,(R Z7572 u88 88),Z2830,Z2830⟩,Z3976⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4254,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z5249 u100 100),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6767 u16 16) u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u64 Z3220 64)⟩,⟨⟨(R u87 Z334 87),Z4744,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R Z1225 u23 23) u56 56),Z5470,(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u45 (R u38 Z2338 38) 45),Z6941,(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,Z3498⟩,⟨⟨(R u107 Z542 107),(R Z4904 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1510,Z5958,Z1510,Z1510⟩,⟨(R Z2650 u56 56),(R (R (R Z7334 u16 16) u88 88) u94 94),(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3719⟩,⟨⟨(R u112 Z823 112),(R (R Z5064 u78 78) u100 100),(R u112 Z823 112),(R u112 Z823 112)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6366 u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2946,(R (R Z7646 u88 88) u92 92),Z2946,Z2946⟩,Z4012⟩⟩,⟨⟨⟨Z175,Z4472,Z175,Z175⟩,⟨Z1098,(R Z5279 u100 100),Z1098,Z1098⟩,⟨(R u43 Z2211 43),(R Z6809 u94 94),(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z3326⟩,⟨⟨Z369,Z4769,Z369,Z369⟩,⟨(R u90 Z1353 90),Z5662,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u49 Z2499 49),(R (R Z6973 u88 88) u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3553⟩,⟨⟨(R Z590 u16 16),Z4931,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1576,Z6042,Z1576,Z1576⟩,⟨(R u49 Z2694 49),(R Z7427 u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3800⟩,⟨⟨(R u90 Z920 90),(R (R Z5093 u78 78) u100 100),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R u107 Z1830 107),Z6442,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u43 Z3005 43),(R Z7680 u88 88),(R u43 Z3005 43),(R u43 Z3005 43)⟩,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4084,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z932,(R Z5127 u78 78),Z932,Z932⟩,⟨Z1850,(R Z6494 u92 92),Z1850,Z1850⟩,⟨(R u107 Z3031 107),(R (R Z7735 u92 92) u94 94),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z191 u100 100),Z4502,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1103,Z5297,Z1103,Z1103⟩,⟨(R u43 Z2225 43),(R (R Z6820 u88 88) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3352⟩,⟨⟨(R Z378 u16 16),Z4778,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),Z5671,(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨(R u113 Z2511 113),(R Z6978 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3572⟩,⟨⟨(R Z614 u92 92),Z4941,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1585,(R Z6065 u94 94),Z1585,Z1585⟩,⟨(R u113 Z2714 113),(R Z7448 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4146 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z991,(R Z5154 u78 78),Z991,Z991⟩,⟨(R u38 Z1964 38),(R Z6574 u94 94),(R u38 Z1964 38),(R u38 Z1964 38)⟩,⟨(R Z3099 u128 128),(R Z7789 u94 94),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z244,Z4566,Z244,Z244⟩,⟨Z1140,Z5360,Z1140,Z1140⟩,⟨(R u43 Z2251 43),Z6863,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3415⟩,⟨⟨(R u1 Z423 1),Z4810,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1418,Z5732,Z1418,Z1418⟩,⟨(R u113 Z2549 113),(R Z7006 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3616⟩,⟨⟨Z688,(R Z4993 u100 100),Z688,Z688⟩,⟨(R u87 Z1612 87),Z6182,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R (R Z2812 u23 23) u56 56),(R (R Z7503 u88 88) u94 94),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4212,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1007,(R Z5199 u100 100),Z1007,Z1007⟩,⟨Z2056,(R Z6719 u88 88),Z2056,Z2056⟩,(R u109 Z3150 109)⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4684,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R (R u87 Z1196 87) u88 88),Z5451,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u45 Z2311 45),(R Z6917 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3462⟩,⟨⟨Z500,Z4865,Z500,Z500⟩,⟨Z1471,(R Z5796 u100 100),Z1471,Z1471⟩,⟨(R u113 Z2602 113),(R Z7181 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3682⟩,⟨⟨(R Z773 u111 111),Z5036,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u64 Z1640 64),(R Z6310 u92 92),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u120 Z2878 120),(R Z7591 u92 92),(R u120 Z2878 120),(R u120 Z2878 120)⟩,Z3984⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4334 u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1065 u23 23),Z5258,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2176,(R Z6781 u88 88),Z2176,Z2176⟩,(R (R Z3262 u111 111) u128 128)⟩,⟨⟨(R u87 Z346 87),(R Z4752 u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1276 u26 26),(R Z5480 u100 100),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128),(R Z6959 u88 88),(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128)⟩,Z3517⟩,⟨⟨(R u107 Z556 107),(R Z4911 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1517 u94 94),Z5978,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u120 Z2661 120),(R Z7399 u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3737⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5076 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u38 Z1743 38),Z6390,(R u38 Z1743 38),(R u38 Z1743 38)⟩,⟨(R u126 Z2978 126),(R (R Z7655 u88 88) u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4100,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z959 u23 23),(R Z5132 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1859,Z6514,Z1859,Z1859⟩,⟨(R u107 Z3041 107),(R Z7748 u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u1 Z195 1),Z4512,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1107,Z5315,Z1107,Z1107⟩,⟨(R u107 Z2230 107),(R Z6825 u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3372⟩,⟨⟨Z383,Z4787,Z383,Z383⟩,⟨Z1365,Z5690,Z1365,Z1365⟩,⟨(R u113 Z2518 113),(R (R Z6992 u92 92) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3585⟩,⟨⟨Z618,Z4949,Z618,Z618⟩,⟨(R u87 Z1600 87),Z6082,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨Z2731,(R Z7456 u94 94),Z2731,Z2731⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4154 u78 78) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z995,(R (R Z5162 u78 78) u100 100),Z995,Z995⟩,⟨Z2017,(R Z6590 u94 94),Z2017,Z2017⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨(R u38 Z262 38),Z4586,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R (R Z1147 u88 88) u94 94),Z5376,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u107 Z2272 107),Z6872,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3433⟩,⟨⟨Z459,(R Z4840 u100 100),Z459,Z459⟩,⟨Z1422,Z5742,Z1422,Z1422⟩,⟨(R u113 Z2553 113),Z7018,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3651⟩,⟨⟨(R Z695 u16 16),Z5002,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u87 Z1616 87),Z6202,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u120 Z2819 120),(R Z7532 u94 94),(R u120 Z2819 120),(R u120 Z2819 120)⟩,Z3887⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4230,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1019,(R Z5213 u100 100),Z1019,Z1019⟩,⟨(R u120 Z2085 120),Z6725,(R u120 Z2085 120),(R u120 Z2085 120)⟩,(R (R u126 (R (R Z3207 u94 94) u110 110) 126) u128 128)⟩,⟨⟨Z305,(R Z4733 u78 78),Z305,Z305⟩,⟨Z1212,Z5457,Z1212,Z1212⟩,⟨(R u109 Z2324 109),(R Z6925 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3467⟩,⟨⟨Z512,(R Z4875 u100 100),Z512,Z512⟩,⟨Z1489,(R Z5806 u100 100),Z1489,Z1489⟩,⟨(R u113 Z2614 113),(R (R Z7229 u88 88) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3707⟩,⟨⟨Z809,Z5046,Z809,Z809⟩,⟨(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128),Z6326,(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128)⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R Z7601 u94 94),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩,Z4003⟩⟩,⟨⟨⟨Z152,Z4345,Z152,Z152⟩,⟨(R u87 Z1072 87),Z5265,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2195,Z6788,Z2195,Z2195⟩,Z3318⟩,⟨⟨Z356,(R Z4758 u78 78),Z356,Z356⟩,⟨(R u90 Z1284 90),Z5496,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R (R u112 (R Z2486 u111 111) 112) u128 128),Z6964,(R (R u112 (R Z2486 u111 111) 112) u128 128),(R (R u112 (R Z2486 u111 111) 112) u128 128)⟩,Z3524⟩,⟨⟨Z567,(R Z4918 u78 78),Z567,Z567⟩,⟨Z1533,(R Z5991 u92 92),Z1533,Z1533⟩,⟨Z2669,(R Z7411 u88 88),Z2669,Z2669⟩,Z3765⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5081 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1779 u100 100) u102 102),(R Z6410 u92 92),(R (R Z1779 u100 100) u102 102),(R (R Z1779 u100 100) u102 102)⟩,⟨(R u126 (R u90 Z2985 90) 126),(R Z7667 u88 88),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4118,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z969 87),(R (R Z5139 u78 78) u100 100),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u45 (R u38 Z1892 38) 45),(R Z6538 u92 92),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨Z3047,(R Z7776 u94 94),Z3047,Z3047⟩⟩,⟨⟨(R u65 Z225 65),Z4528,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1111,Z5320,Z1111,Z1111⟩,⟨(R u107 Z2239 107),(R Z6848 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3382⟩,⟨⟨Z392,Z4796,Z392,Z392⟩,⟨Z1385,(R Z5708 u100 100),Z1385,Z1385⟩,⟨(R u49 Z2525 49),(R Z6996 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3596⟩,⟨⟨(R u45 Z628 45),Z4956,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1604,Z6110,Z1604,Z1604⟩,⟨(R u126 Z2769 126),Z7470,(R u126 Z2769 126),(R u126 Z2769 126)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4168 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z999,(R Z5177 u78 78),Z999,Z999⟩,⟨Z2032,Z6622,Z2032,Z2032⟩,(R u45 Z3121 45)⟩,⟨⟨Z268,(R Z4612 u100 100),Z268,Z268⟩,⟨(R u87 Z1188 87),(R Z5389 u100 100),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u45 Z2297 45),Z6895,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3439⟩,⟨⟨Z472,Z4848,Z472,Z472⟩,⟨Z1432,(R Z5758 u100 100),Z1432,Z1432⟩,⟨(R u113 Z2557 113),Z7027,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3656⟩,⟨⟨(R Z746 u16 16),Z5011,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1625,Z6218,Z1625,Z1625⟩,⟨(R u120 (R u87 Z2823 87) 120),(R (R Z7568 u88 88) u92 92),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩,Z3934⟩⟩,⟨⟨⟨Z88,Z4243,Z88,Z88⟩,⟨(R (R Z1037 u88 88) u92 92),Z5221,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6739 u94 94),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z3211⟩,⟨⟨(R Z321 u23 23),Z4740,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R Z1222 u23 23),(R Z5464 u100 100),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(R Z6937 u94 94),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,Z3493⟩,⟨⟨(R u43 Z525 43),Z4891,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1506,Z5851,Z1506,Z1506⟩,⟨Z2628,(R (R Z7295 u16 16) u88 88),Z2628,Z2628⟩,Z3715⟩,⟨⟨Z820,(R Z5061 u78 78),Z820,Z820⟩,⟨Z1678,Z6350,Z1678,Z1678⟩,⟨(R u113 Z2928 113),Z7618,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4009⟩⟩,⟨⟨⟨Z161,Z4360,Z161,Z161⟩,⟨Z1095,Z5271,Z1095,Z1095⟩,⟨(R Z2204 u110 110),Z6800,(R Z2204 u110 110),(R Z2204 u110 110)⟩,Z3322⟩,⟨⟨Z363,(R Z4765 u78 78),Z363,Z363⟩,⟨(R u90 Z1341 90),Z5656,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u49 Z2494 49),Z6969,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3547⟩,⟨⟨(R Z587 u16 16),Z4925,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1572,Z6014,Z1572,Z1572⟩,⟨(R u49 Z2682 49),Z7419,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3795⟩,⟨⟨Z906,(R Z5090 u78 78),Z906,Z906⟩,⟨(R u43 Z1789 43),Z6430,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u126 (R u90 Z2990 90) 126),(R Z7674 u88 88),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩,(R Z4052 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4130 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z981 87),(R Z5147 u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u38 Z1950 38),(R Z6554 u92 92),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u64 Z3065 64),(R Z7782 u94 94),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u65 Z232 65),Z4552,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1115,Z5352,Z1115,Z1115⟩,⟨(R u43 Z2244 43),(R Z6852 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3395⟩,⟨⟨(R Z405 u88 88),Z4803,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1409 u92 92),Z5716,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u49 Z2529 49),(R Z7002 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3602⟩,⟨⟨(R u109 Z660 109),Z4963,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1608,(R Z6134 u94 94),Z1608,Z1608⟩,⟨Z2787,Z7481,Z2787,Z2787⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4188 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1003,Z5193,Z1003,Z1003⟩,⟨(R Z2047 u111 111),Z6713,(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4663,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u87 Z1192 87),Z5444,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u45 Z2306 45),(R Z6908 u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3455⟩,⟨⟨(R Z485 u26 26),Z4858,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1439 u26 26),Z5773,(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u49 Z2579 49),(R Z7070 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3674⟩,⟨⟨Z750,Z5020,Z750,Z750⟩,⟨(R u64 Z1632 64),(R Z6282 u16 16),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u87 Z2833 87),(R Z7573 u88 88),(R u87 Z2833 87),(R u87 Z2833 87)⟩,(R Z3978 u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4256,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5251,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6769 u16 16) u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3237⟩,⟨⟨Z335,Z4745,Z335,Z335⟩,⟨(R (R Z1226 u23 23) u56 56),Z5472,(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6942,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3500⟩,⟨⟨(R u107 Z545 107),(R Z4905 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1513 u94 94),Z5962,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R Z2651 u56 56),(R (R Z7337 u16 16) u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3721⟩,⟨⟨(R Z824 u78 78),(R Z5067 u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6370,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2968 u26 26) u62 62),(R (R Z7647 u88 88) u92 92),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩,(R Z4015 u100 100)⟩⟩,⟨⟨⟨Z181,Z4476,Z181,Z181⟩,⟨Z1099,(R Z5282 u100 100),Z1099,Z1099⟩,⟨(R u43 Z2214 43),Z6811,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3327⟩,⟨⟨Z372,Z4773,Z372,Z372⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),(R Z5663 u100 100),(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨(R u49 Z2502 49),(R Z6974 u88 88),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3555⟩,⟨⟨(R Z591 u16 16),Z4934,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1578,Z6050,Z1578,Z1578⟩,⟨(R u49 Z2700 49),(R Z7428 u88 88),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3810⟩,⟨⟨(R u90 Z923 90),(R Z5095 u78 78),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1840,(R (R Z6454 u88 88) u92 92),Z1840,Z1840⟩,⟨(R u43 Z3009 43),(R Z7683 u88 88),(R u43 Z3009 43),(R u43 Z3009 43)⟩,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4088 u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z936,(R Z5128 u78 78),Z936,Z936⟩,⟨Z1853,(R Z6498 u94 94),Z1853,Z1853⟩,⟨(R u107 Z3033 107),(R (R Z7736 u92 92) u94 94),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z192 u100 100),Z4504,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1104,Z5300,Z1104,Z1104⟩,⟨(R u107 Z2226 107),(R Z6822 u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3353⟩,⟨⟨(R Z379 u16 16),Z4781,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1360,(R Z5673 u100 100),Z1360,Z1360⟩,⟨(R u113 Z2512 113),(R Z6979 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3575⟩,⟨⟨(R Z615 u92 92),Z4942,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1588,(R Z6066 u94 94),Z1588,Z1588⟩,⟨(R u113 Z2720 113),(R Z7451 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4148 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z992,(R Z5156 u78 78),Z992,Z992⟩,⟨(R u38 Z1965 38),(R Z6578 u94 94),(R u38 Z1965 38),(R u38 Z1965 38)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7791 u94 94),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z247,Z4568,Z247,Z247⟩,⟨(R (R Z1142 u88 88) u94 94),Z5363,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u43 Z2252 43),Z6869,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3417⟩,⟨⟨(R u65 Z437 65),Z4812,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1419,Z5735,Z1419,Z1419⟩,⟨(R u113 Z2550 113),(R Z7007 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3617⟩,⟨⟨(R Z692 u16 16),Z4995,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u87 Z1613 87),Z6190,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u120 Z2815 120),(R Z7506 u88 88),(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4216,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1008,Z5210,Z1008,Z1008⟩,⟨(R u38 Z2062 38),(R Z6721 u92 92),(R u38 Z2062 38),(R u38 Z2062 38)⟩,(R u109 Z3151 109)⟩,⟨⟨Z300,Z4690,Z300,Z300⟩,⟨(R (R u87 Z1197 87) u88 88),Z5453,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u45 Z2312 45),(R (R Z6920 u16 16) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3463⟩,⟨⟨(R u90 Z501 90),Z4867,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1477,(R Z5799 u100 100),Z1477,Z1477⟩,⟨(R u113 Z2603 113),(R Z7215 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3683⟩,⟨⟨(R Z774 u111 111),Z5039,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u64 Z1643 64),(R Z6314 u94 94),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R Z7598 u94 94),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩,Z3990⟩⟩,⟨⟨⟨Z139,(R Z4336 u100 100),Z139,Z139⟩,⟨Z1067,(R Z5259 u100 100),Z1067,Z1067⟩,⟨Z2177,(R Z6784 u94 94),Z2177,Z2177⟩,(R u64 Z3271 64)⟩,⟨⟨Z348,(R Z4753 u78 78),Z348,Z348⟩,⟨(R Z1278 u26 26),Z5488,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u112 (R (R Z2483 u110 110) u111 111) 112),Z6960,(R u112 (R (R Z2483 u110 110) u111 111) 112),(R u112 (R (R Z2483 u110 110) u111 111) 112)⟩,Z3519⟩,⟨⟨(R u107 Z557 107),(R (R Z4912 u78 78) u100 100),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1518,Z5986,Z1518,Z1518⟩,⟨Z2663,(R Z7401 u92 92),Z2663,Z2663⟩,Z3741⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5077 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u38 Z1744 38),Z6394,(R u38 Z1744 38),(R u38 Z1744 38)⟩,⟨(R u126 (R u90 Z2979 90) 126),(R (R Z7656 u88 88) u94 94),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4109,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z960,(R Z5135 u78 78),Z960,Z960⟩,⟨Z1862,Z6518,Z1862,Z1862⟩,⟨(R u107 Z3042 107),(R Z7769 u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u1 Z200 1),Z4514,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1108,Z5316,Z1108,Z1108⟩,⟨(R u107 Z2232 107),Z6833,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3373⟩,⟨⟨Z384,Z4788,Z384,Z384⟩,⟨Z1371,Z5692,Z1371,Z1371⟩,⟨(R u113 Z2521 113),(R Z6993 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3586⟩,⟨⟨(R u45 Z622 45),Z4951,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1601,Z6085,Z1601,Z1601⟩,⟨Z2734,(R Z7457 u94 94),Z2734,Z2734⟩,Z3845⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4156 u78 78) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z996,(R (R Z5164 u78 78) u100 100),Z996,Z996⟩,⟨Z2018,(R Z6594 u94 94),Z2018,Z2018⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨(R u38 Z263 38),Z4588,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u87 Z1185 87),Z5379,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u112 (R u107 Z2274 107) 112),(R Z6885 u16 16),(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩,Z3434⟩,⟨⟨Z460,Z4842,Z460,Z460⟩,⟨Z1423,Z5751,Z1423,Z1423⟩,⟨(R u113 Z2554 113),Z7022,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3652⟩,⟨⟨Z696,(R Z5003 u100 100),Z696,Z696⟩,⟨Z1617,Z6206,Z1617,Z1617⟩,⟨(R u120 (R u87 Z2820 87) 120),(R Z7533 u94 94),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩,Z3888⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4232,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1025,Z5215,Z1025,Z1025⟩,⟨(R u120 (R u112 Z2095 112) 120),Z6727,(R u120 (R u112 Z2095 112) 120),(R u120 (R u112 Z2095 112) 120)⟩,(R (R u126 (R (R Z3208 u94 94) u110 110) 126) u128 128)⟩,⟨⟨Z307,Z4735,Z307,Z307⟩,⟨Z1213,Z5458,Z1213,Z1213⟩,⟨(R u109 Z2325 109),Z6933,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3488⟩,⟨⟨(R u43 Z516 43),Z4883,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1490,(R Z5815 u100 100),Z1490,Z1490⟩,⟨(R u113 Z2616 113),(R Z7234 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3708⟩,⟨⟨(R u112 Z810 112),Z5055,(R u112 Z810 112),(R u112 Z810 112)⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),Z6330,(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(R Z7603 u94 94),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩,Z4004⟩⟩,⟨⟨⟨Z158,Z4346,Z158,Z158⟩,⟨(R u87 Z1082 87),Z5267,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2201,Z6789,Z2201,Z2201⟩,Z3319⟩,⟨⟨Z357,(R (R Z4759 u78 78) u100 100),Z357,Z357⟩,⟨(R u90 Z1286 90),Z5498,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u49 Z2490 49),Z6966,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3525⟩,⟨⟨Z568,(R Z4920 u78 78),Z568,Z568⟩,⟨(R Z1540 u26 26),(R Z5994 u94 94),(R Z1540 u26 26),(R Z1540 u26 26)⟩,⟨(R u120 Z2672 120),(R Z7414 u94 94),(R u120 Z2672 120),(R u120 Z2672 120)⟩,Z3769⟩,⟨⟨Z883,(R Z5082 u78 78),Z883,Z883⟩,⟨(R (R Z1780 u100 100) u102 102),(R Z6414 u94 94),(R (R Z1780 u100 100) u102 102),(R (R Z1780 u100 100) u102 102)⟩,⟨Z2986,(R Z7668 u88 88),Z2986,Z2986⟩,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4120,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z971,(R Z5141 u78 78),Z971,Z971⟩,⟨(R u45 (R u38 Z1899 38) 45),(R Z6542 u92 92),(R u45 (R u38 Z1899 38) 45),(R u45 (R u38 Z1899 38) 45)⟩,⟨Z3052,(R Z7777 u94 94),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z226 65),Z4532,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1112,Z5321,Z1112,Z1112⟩,⟨(R u107 Z2240 107),(R Z6849 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3392⟩,⟨⟨Z394,Z4798,Z394,Z394⟩,⟨Z1397,Z5710,Z1397,Z1397⟩,⟨(R u49 Z2526 49),(R Z6997 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3598⟩,⟨⟨(R u45 Z634 45),(R Z4957 u100 100),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1605,Z6118,Z1605,Z1605⟩,⟨(R u126 (R u120 Z2771 120) 126),Z7474,(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4178 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1000,(R Z5180 u78 78),Z1000,Z1000⟩,⟨(R Z2043 u111 111),Z6654,(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨Z276,(R Z4620 u100 100),Z276,Z276⟩,⟨(R u87 Z1189 87),Z5405,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u45 Z2299 45),(R Z6901 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3451⟩,⟨⟨Z477,Z4849,Z477,Z477⟩,⟨Z1433,(R Z5760 u100 100),Z1433,Z1433⟩,⟨(R u113 Z2558 113),Z7029,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3660⟩,⟨⟨(R Z747 u16 16),(R Z5012 u100 100),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1627,Z6222,Z1627,Z1627⟩,⟨Z2827,(R (R Z7569 u88 88) u94 94),Z2827,Z2827⟩,Z3962⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4244,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1038 u88 88),Z5247,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6742,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u64 Z3213 64)⟩,⟨⟨(R u87 Z329 87),Z4741,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R Z1223 u23 23) u56 56),Z5466,(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u45 (R u38 Z2334 38) 45),Z6939,(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,Z3495⟩,⟨⟨(R u43 Z530 43),Z4893,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1507,Z5861,Z1507,Z1507⟩,⟨Z2644,(R (R Z7298 u16 16) u94 94),Z2644,Z2644⟩,Z3716⟩,⟨⟨(R u112 Z821 112),(R Z5062 u78 78),(R u112 Z821 112),(R u112 Z821 112)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6358,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2934 113),(R (R (R Z7643 u88 88) u92 92) u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4010⟩⟩,⟨⟨⟨Z162,Z4366,Z162,Z162⟩,⟨Z1096,Z5274,Z1096,Z1096⟩,⟨Z2205,Z6801,Z2205,Z2205⟩,Z3324⟩,⟨⟨Z365,(R Z4767 u78 78),Z365,Z365⟩,⟨(R u90 Z1342 90),Z5657,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u49 Z2495 49),(R Z6971 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3550⟩,⟨⟨(R Z588 u16 16),(R Z4928 u100 100),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1573,Z6018,Z1573,Z1573⟩,⟨(R u49 Z2688 49),(R (R Z7424 u88 88) u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3797⟩,⟨⟨(R Z907 u26 26),(R Z5091 u78 78),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1807,Z6434,Z1807,Z1807⟩,⟨(R u126 (R u90 Z2991 90) 126),(R Z7675 u88 88),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4132 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z986,(R (R Z5148 u78 78) u100 100),Z986,Z986⟩,⟨(R u38 Z1956 38),(R Z6558 u92 92),(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨Z3067,(R Z7783 u94 94),Z3067,Z3067⟩⟩,⟨⟨(R u65 Z233 65),(R Z4554 u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1127,Z5353,Z1127,Z1127⟩,⟨(R u43 Z2245 43),(R Z6853 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3399⟩,⟨⟨Z406,(R Z4804 u100 100),Z406,Z406⟩,⟨(R Z1410 u92 92),(R Z5719 u100 100),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u49 Z2530 49),(R Z7003 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3613⟩,⟨⟨(R u109 Z663 109),Z4965,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u87 Z1609 87),Z6138,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨Z2801,(R Z7489 u88 88),Z2801,Z2801⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4194,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1004,Z5196,Z1004,Z1004⟩,⟨Z2049,(R Z6715 u16 16),Z2049,Z2049⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z296 u102 102),Z4664,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u87 Z1193 87),(R Z5445 u100 100),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u45 Z2308 45),Z6910,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3456⟩,⟨⟨(R u90 Z488 90),(R Z4859 u100 100),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1466,Z5776,Z1466,Z1466⟩,⟨(R u49 Z2587 49),(R (R Z7109 u88 88) u94 94),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3675⟩,⟨⟨Z753,(R Z5023 u100 100),Z753,Z753⟩,⟨(R u64 Z1634 64),Z6294,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u120 Z2867 120),(R Z7574 u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩,(R Z3979 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4274,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1042,Z5252,Z1042,Z1042⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6772 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R u87 Z336 87),Z4748,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R Z1227 u56 56),(R Z5474 u100 100),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6946,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3501⟩,⟨⟨(R u107 Z547 107),(R Z4906 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1514 u94 94),(R Z5966 u16 16),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R Z2653 u56 56),(R (R Z7339 u16 16) u88 88),(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3724⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5070 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6374,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2971 u26 26) u62 62),(R (R Z7650 u88 88) u92 92),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩,(R Z4016 u100 100)⟩⟩,⟨⟨⟨Z188,(R Z4480 u100 100),Z188,Z188⟩,⟨Z1100,(R Z5284 u100 100),Z1100,Z1100⟩,⟨(R u43 Z2216 43),Z6812,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3328⟩,⟨⟨(R Z374 u16 16),Z4774,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),Z5665,(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨(R u49 Z2505 49),(R Z6975 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3557⟩,⟨⟨Z602,Z4936,Z602,Z602⟩,⟨Z1579,(R Z6054 u88 88),Z1579,Z1579⟩,⟨(R u113 Z2708 113),(R Z7429 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3811⟩,⟨⟨(R u90 Z924 90),(R Z5096 u78 78),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1841,(R (R Z6458 u88 88) u94 94),Z1841,Z1841⟩,⟨(R u43 Z3016 43),(R Z7701 u94 94),(R u43 Z3016 43),(R u43 Z3016 43)⟩,Z4074⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24282 ok24282)
