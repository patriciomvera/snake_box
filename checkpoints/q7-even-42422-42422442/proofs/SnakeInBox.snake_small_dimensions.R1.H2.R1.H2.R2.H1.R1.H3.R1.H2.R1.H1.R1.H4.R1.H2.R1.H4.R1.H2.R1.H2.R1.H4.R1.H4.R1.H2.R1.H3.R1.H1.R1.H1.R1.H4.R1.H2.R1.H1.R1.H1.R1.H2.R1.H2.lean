import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s28250 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162419) (lf 57349) (lf 57349)) (node (lf 88255274414894044026257412) (lf 9372080975723843518480) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1581121) (lf 139652204838996) (lf 1581121) (lf 1581121)) (node (lf 942181) (lf 9003056057440805912656) (lf 942181) (lf 942181))) (node (node (lf 92918464454791) (lf 3342691) (lf 92918464454791) (lf 92918464454791)) (node (lf 837764100167843978) (lf 9371702681051725103134) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8560262142083443769480) (lf 1826872) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1925227)) (node (node (lf 711647915559436422) (lf 878301993499017246) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 864788446778294416) (lf 116559507521576) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 44535388905489) (lf 801717703244398604) (lf 44535388905489) (lf 44535388905489)) (lf 134705544077493)) (node (node (lf 1237139) (lf 1144037463741677664) (lf 1237139) (lf 1237139)) (node (lf 1107989974220062870) (lf 7527172402059630149686) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1777877) (lf 96768163708966) (lf 1777877) (lf 1777877)) (lf 17114783983))) (node (node (node (lf 1335435) (lf 3506491) (lf 1335435) (lf 1335435)) (node (lf 100616656707719) (lf 1134999473395925020) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663171) (lf 950350790235832332) (lf 1663171) (lf 1663171)) (lf 1990851)) (node (node (lf 5033517067) (lf 3449251) (lf 5033517067) (lf 5033517067)) (node (lf 97318390292645) (lf 6863008537417445982238) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928551661581) (lf 1062965523690389572) (lf 59928551661581) (lf 59928551661581)) (lf 13429788191944845590572)) (node (node (lf 44533509398537) (lf 878307492533633076) (lf 44533509398537) (lf 44533509398537)) (node (lf 102816485367955) (lf 9371783753541599313964) (lf 102816485367955) (lf 102816485367955)) (node (lf 1008921229187940496) (lf 7674611224670521081870) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 1144050111280365750)) (node (node (lf 2080612379) (lf 7084261372214724771856) (lf 2080612379) (lf 2080612379)) (node (lf 11585104751532957909018) (lf 8265060181606887161914) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1810635) (lf 107763548586026) (lf 1810635) (lf 1810635)) (lf 3227907))) (node (node (node (lf 10000343173) (lf 3342667) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241161) (lf 918834384642424860) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412634141899923931268) (lf 1004393987374891044) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15906676933)) (node (node (lf 42334217707533) (lf 3506559) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288686607) (lf 116558836432926) (lf 3288686607) (lf 3288686607)) (node (lf 8707800064226900869260) (lf 747672308692598792) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1957999)) (node (node (lf 11879456909) (lf 1135014320695902262) (lf 11879456909) (lf 11879456909)) (node (lf 31339638464533) (lf 139649520484396) (lf 31339638464533) (lf 31339638464533)) (node (lf 9002984002601856041108) (lf 765693304271880212) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 17114833147)) (node (node (lf 10551960982613777399830) (lf 6715425569931664982032) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738356244535) (lf 112163071557696) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321693) (lf 134152230699056) (lf 6510321693) (lf 6510321693)) (lf 3375377))) (node (node (node (lf 13355786375) (lf 3424599) (lf 13355786375) (lf 13355786375)) (node (lf 128104447402121) (lf 13825064988) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120437257) (lf 14161362986) (lf 44535120437257) (lf 44535120437257)) (lf 16577781927)) (node (node (lf 918828891447050372) (lf 1143993478645571600) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11142328842870677880846) (lf 6863008542915004121128) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 113813078204559) (lf 8560226073697495678984) (lf 113813078204559) (lf 113813078204559)) (lf 16846315699)) (node (node (lf 46732801187861) (lf 1144024269602144328) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638441930803) (lf 112162266251316) (lf 34638441930803) (lf 34638441930803)) (node (lf 2023635) (lf 8560036937906308562980) (lf 2023635) (lf 2023635)) (lf 16980599029)) (node (node (lf 15101075601) (lf 7379562399781945344016) (lf 15101075601) (lf 15101075601)) (node (lf 4228309023) (lf 116561655005256) (lf 4228309023) (lf 4228309023)) (node (lf 1040479) (lf 936853181466918968) (lf 1040479) (lf 1040479)) (lf 3490079)))) (node (node (node (node (lf 155659) (lf 3309875) (lf 155659) (lf 155659)) (node (lf 99517145063557) (lf 837756396002066460) (lf 99517145063557) (lf 99517145063557)) (node (lf 175926223028272) (lf 9372081019704308629600) (lf 175926223028272) (lf 175926223028272)) (lf 1892581)) (node (node (lf 110512261111943) (lf 3178861) (lf 110512261111943) (lf 110512261111943)) (node (lf 1053944578863022218) (lf 7822194193255813709854) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7181279307) (lf 130856044576824) (lf 7181279307) (lf 7181279307)) (lf 16040960235)) (node (node (lf 927828394321764486) (lf 10603749406) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 105564995911824) (lf 138549740404776) (lf 105564995911824) (lf 105564995911824)) (node (lf 123709085573325) (lf 1098955282677432332) (lf 123709085573325) (lf 123709085573325)) (lf 1103514964915290292)) (node (node (lf 10671546515) (lf 756683904920027152) (lf 10671546515) (lf 10671546515)) (node (lf 35737953558569) (lf 116560447045686) (lf 35737953558569) (lf 35737953558569)) (node (lf 761939) (lf 855775192826708006) (lf 761939) (lf 761939)) (lf 140204310388927))) (node (node (node (lf 7158066364012550996100) (lf 3408193) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035920284480454790) (lf 918828887084204060) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 55531042086981) (lf 950367282910494732) (lf 55531042086981) (lf 55531042086981)) (lf 7315726437)) (node (node (lf 13624254603) (lf 3219847) (lf 13624254603) (lf 13624254603)) (node (lf 130303739125901) (lf 102265185058846) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114897932) (lf 1071984268823871592) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 139104127639725)) (node (node (lf 10035389090457605750792) (lf 12080930868) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 133603213598867) (lf 7600959372857044434988) (lf 133603213598867) (lf 133603213598867)) (node (lf 1990867) (lf 8781442890692871716878) (lf 1990867) (lf 1990867)) (lf 1693418338862694456)) (node (node (lf 10671579275) (lf 8264898028930557345808) (lf 10671579275) (lf 10671579275)) (node (lf 105015911276699) (lf 113262180548666) (lf 105015911276699) (lf 105015911276699)) (node (lf 1826971) (lf 801737494453698608) (lf 1826971) (lf 1826971)) (lf 3293443))) (node (node (node (lf 11074117765) (lf 3490125) (lf 11074117765) (lf 11074117765)) (node (lf 31338833158153) (lf 1008908577555300380) (lf 31338833158153) (lf 31338833158153)) (node (lf 5302198343) (lf 14161313828) (lf 5302198343) (lf 5302198343)) (lf 15369543845)) (node (node (lf 81000834017453136196747268) (lf 107212047613968) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7449485351) (lf 9298167906335885885470) (lf 7449485351) (lf 7449485351)) (node (lf 1695823) (lf 96766150443016) (lf 1695823) (lf 1695823)) (lf 140203773485263)) (node (node (lf 114910844559497) (lf 12482723875) (lf 114910844559497) (lf 114910844559497)) (node (lf 11363716797751741530132) (lf 8264961099116549947444) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 729111) (lf 792714902036152340) (lf 729111) (lf 729111)) (lf 17114816755)) (node (node (lf 10671579279) (lf 98965710602256) (lf 10671579279) (lf 10671579279)) (node (lf 4362592311) (lf 113262583201856) (lf 4362592311) (lf 4362592311)) (node (lf 8389369933) (lf 11945836594) (lf 8389369933) (lf 8389369933)) (lf 3195157))) (node (node (node (lf 11208417415) (lf 3490139) (lf 11208417415) (lf 11208417415)) (node (lf 128104984289417) (lf 15033171996) (lf 128104984289417) (lf 128104984289417)) (node (lf 99135164195684672269221896) (lf 122607358115888) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 7047274569)) (node (node (lf 1140973579) (lf 107214597963804) (lf 1140973579) (lf 1140973579)) (node (lf 4362477613) (lf 9297978760649094119464) (lf 4362477613) (lf 4362477613)) (node (lf 8191291231262545068174) (lf 7674485122781442850828) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 8389566549)) (node (node (lf 14295408787) (lf 1135019269370642508) (lf 14295408787) (lf 14295408787)) (node (lf 93696104730989123407855654) (lf 123157382692916) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2023623) (lf 8560081973902582349860) (lf 2023623) (lf 2023623)) (lf 16980549853)) (node (node (lf 352291) (lf 109960827043856) (lf 352291) (lf 352291)) (node (lf 106115691405495) (lf 113263388508236) (lf 106115691405495) (lf 106115691405495)) (node (lf 2089183) (lf 114361960628286) (lf 2089183) (lf 2089183)) (lf 3227941)))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 1204357) (lf 1204357)) (node (lf 6641602578041397330052) (lf 1134993975837704220) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575601) (lf 116007603994632) (lf 12953575601) (lf 12953575601)) (lf 1876131)) (node (node (lf 13490069641) (lf 3342701) (lf 13490069641) (lf 13490069641)) (node (lf 59926672416811) (lf 6715425577628246376478) (lf 59926672416811) (lf 59926672416811)) (node (lf 13758980235) (lf 14161576004) (lf 13758980235) (lf 13758980235)) (lf 16846282987)) (node (node (lf 26939175854093) (lf 1008898681950502947) (lf 26939175854093) (lf 26939175854093)) (node (lf 63225878470707) (lf 98967589650476) (lf 63225878470707) (lf 63225878470707)) (node (lf 123709085573265) (lf 127552744914956) (lf 123709085573265) (lf 123709085573265)) (lf 1040503)) (node (node (lf 12282159239) (lf 837748699420655632) (lf 12282159239) (lf 12282159239)) (node (lf 4362543157) (lf 9371954895824997842998) (lf 4362543157) (lf 4362543157)) (node (lf 680011) (lf 96768432144426) (lf 680011) (lf 680011)) (lf 17114603713))) (node (node (node (lf 2483101701) (lf 3547567) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663461) (lf 819754091852234780) (lf 26940786663461) (lf 26940786663461)) (node (lf 112713432342661) (lf 950356287928270862) (lf 112713432342661) (lf 112713432342661)) (lf 7315693637)) (node (node (lf 11476885643) (lf 3441021) (lf 11476885643) (lf 11476885643)) (node (lf 130303739076749) (lf 7822284265248361283614) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 6125057697579801018376) (lf 130306155323589) (lf 130306155323589)) (lf 130307497500845)) (node (node (lf 97316511015053) (lf 837769597188259894) (lf 97316511015053) (lf 97316511015053)) (node (lf 8929061901273685835922) (lf 8265060173910305767468) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102762974726248130400632900) (lf 114358739402766) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8523849851)) (node (node (lf 837756402512576650) (lf 6862963493724590800912) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 138001260109995) (lf 123157785346106) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056395) (lf 855780690384846896) (lf 2056395) (lf 2056395)) (lf 3178761))) (node (node (node (lf 13221798021) (lf 3457359) (lf 13221798021) (lf 13221798021)) (node (lf 57728186064937) (lf 918839882200645660) (lf 57728186064937) (lf 57728186064937)) (node (lf 13490512007) (lf 1044957720103157796) (lf 13490512007) (lf 13490512007)) (lf 7047274567)) (node (node (lf 112711552835723) (lf 1008913528579162128) (lf 112711552835723) (lf 112711552835723)) (node (lf 4228210727) (lf 94569274638376) (lf 4228210727) (lf 4228210727)) (node (lf 100948774286038799349235726) (lf 9127264264) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 131407344877774)) (node (node (lf 3422740499) (lf 954870336271843392) (lf 3422740499) (lf 3422740499)) (node (lf 134702322458773) (lf 8264979113515059462196) (lf 134702322458773) (lf 134702322458773)) (node (lf 974871) (lf 9932570644) (lf 974871) (lf 974871)) (lf 16846250171)) (node (node (lf 1302673) (lf 8264961079325340647440) (lf 1302673) (lf 1302673)) (node (lf 8523358271) (lf 123158187999296) (lf 8523358271) (lf 8523358271)) (node (lf 15101305037) (lf 134152364916786) (lf 15101305037) (lf 15101305037)) (lf 3391773))) (node (node (node (lf 40133315338247) (lf 3440993) (lf 40133315338247) (lf 40133315338247)) (node (lf 1044931881915957384) (lf 1144052852273938460) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 114912455614601) (lf 1004417077924724784) (lf 114912455614601) (lf 114912455614601)) (lf 13282128667113555558440)) (node (node (lf 5301739535) (lf 116559171977244) (lf 5301739535) (lf 5301739535)) (node (lf 4362477585) (lf 102265856147496) (lf 4362477585) (lf 4362477585)) (node (lf 1712209) (lf 9002677717688710758412) (lf 1712209) (lf 1712209)) (lf 68727329169461)) (node (node (lf 14295670933) (lf 13826023502) (lf 14295670933) (lf 14295670933)) (node (lf 135802505322675) (lf 139650057355316) (lf 135802505322675) (lf 135802505322675)) (node (lf 6510288981) (lf 11006312484) (lf 6510288981) (lf 6510288981)) (lf 14093884496544902529118)) (node (node (lf 1400995) (lf 113259361976336) (lf 1400995) (lf 1400995)) (node (lf 140200686117047) (lf 138552156323916) (lf 140200686117047) (lf 140200686117047)) (node (lf 1585320401457348696) (lf 134153170223166) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3211559)))) (node (node (node (node (lf 1204359) (lf 3277113) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 900812289282998300) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 565315) (lf 1044951121154342920) (lf 565315) (lf 565315)) (lf 1892515)) (node (node (lf 1138699) (lf 3252619) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 7822230222052832739358) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 15839518828) (lf 1679437) (lf 1679437)) (lf 15772246187)) (node (node (lf 44533509398543) (lf 11543085091) (lf 44533509398543) (lf 44533509398543)) (node (lf 92487031319405306755432466) (lf 8264961094718503436332) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 123709085524113) (lf 81373390077966) (lf 123709085524113) (lf 123709085524113)) (lf 16577880247)) (node (node (lf 1777813) (lf 1143993478645252112) (lf 1777813) (lf 1777813)) (node (lf 1531963) (lf 7527136375461634375738) (lf 1531963) (lf 1531963)) (node (lf 614427) (lf 9002812842170206535722) (lf 614427) (lf 614427)) (lf 139654889996480))) (node (node (node (lf 4630618117) (lf 3260741) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663433) (lf 12080021532) (lf 26940786663433) (lf 26940786663433)) (node (lf 117111747289221) (lf 1044951121556996110) (lf 117111747289221) (lf 117111747289221)) (lf 16443580645)) (node (node (lf 15944059559947) (lf 3383707) (lf 15944059559947) (lf 15944059559947)) (node (lf 1062944631225090188) (lf 9371846796239801221150) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886822541) (lf 8707601867903835865096) (lf 130305886822541) (lf 130305886822541)) (lf 1067481769849749676)) (node (node (lf 14026940559) (lf 12214255651) (lf 14026940559) (lf 14026940559)) (node (lf 64325255864371) (lf 116559775957036) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704470204565) (lf 8781505941087655018510) (lf 134704470204565) (lf 134704470204565)) (lf 8523833451)) (node (node (lf 1279072873654468620) (lf 7600833256674315042832) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1126004372998013082) (lf 139650460008506) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1810525) (lf 107763951239216) (lf 1810525) (lf 1810525)) (lf 3326217))) (node (node (node (lf 2617319431) (lf 3424597) (lf 2617319431) (lf 2617319431)) (node (lf 92919941079177) (lf 13422362652) (lf 92919941079177) (lf 92919941079177)) (node (lf 8486430125394151096454) (lf 1004399485067329574) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15638257863)) (node (node (lf 774698310208405636) (lf 13087408144) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4228177935) (lf 8264952085320225423400) (lf 4228177935) (lf 4228177935)) (node (lf 114912858300559) (lf 114358336749576) (lf 114912858300559) (lf 114912858300559)) (lf 16577896691)) (node (node (lf 7748434236364146507923) (lf 12885450816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098977826827436180) (lf 8265006135112823734324) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1777863) (lf 6494001601647080685604) (lf 1777863) (lf 1777863)) (lf 1711436586065756252)) (node (node (lf 15101075615) (lf 8264979093723850162192) (lf 15101075615) (lf 15101075615)) (node (lf 69823216705591) (lf 139650862661696) (lf 69823216705591) (lf 69823216705591)) (node (lf 16980353229) (lf 15838576696) (lf 16980353229) (lf 16980353229)) (lf 3359007))) (node (node (node (lf 79791760605864921497911300) (lf 3539297) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90068884532266470469812234) (lf 7084306415907579953182) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8560262142083443769540) (lf 1098994319367241776) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 128108541542568)) (node (node (lf 113809185431687) (lf 1597468) (lf 113809185431687) (lf 113809185431687)) (node (lf 35737416572945) (lf 9298023796645367906344) (lf 35737416572945) (lf 35737416572945)) (node (lf 53331750412361) (lf 96766418878476) (lf 53331750412361) (lf 53331750412361)) (lf 134706483601589)) (node (node (lf 2080563219) (lf 1144030866671910996) (lf 2080563219) (lf 2080563219)) (node (lf 855784546461073558) (lf 7527136373262611120182) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 794713) (lf 127554355527716) (lf 794713) (lf 794713)) (lf 115457101795695841518534718)) (node (node (lf 88253503491431971867082756) (lf 9298167898639304491024) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140200551833759) (lf 123159127523406) (lf 140200551833759) (lf 140200551833759)) (node (lf 1843421) (lf 130857722298476) (lf 1843421) (lf 1843421)) (lf 3326251))))) (node (node (node (node (node (lf 90117) (lf 3195187) (lf 90117) (lf 90117)) (node (lf 99517413531813) (lf 756691601501437980) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738356228145) (lf 9372081013107238862932) (lf 35738356228145) (lf 35738356228145)) (node (lf 942183) (lf 9003074071839315427408) (lf 942183) (lf 942183))) (node (node (lf 110510650499207) (lf 3424615) (lf 110510650499207) (lf 110510650499207)) (node (lf 1053944578930204834) (lf 6641602572536254922782) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8560262142083443753096) (lf 127557509644344) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7449976939)) (node (node (lf 7600770206283894702214) (lf 918841536971112478) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105564995944616) (lf 123156577386536) (lf 105564995944616) (lf 105564995944616)) (node (lf 53331750395921) (lf 97865930522636) (lf 53331750395921) (lf 53331750395921)) (lf 1135041812513980628)) (node (node (lf 1302679) (lf 16913031292) (lf 1302679) (lf 1302679)) (node (lf 9076653868811560468630) (lf 109963377180726) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272265) (lf 8560081975002093977638) (lf 15101272265) (lf 15101272265)) (lf 17114783935))) (node (node (node (lf 1597579) (lf 3522875) (lf 1597579) (lf 1597579)) (node (lf 127005875314855) (lf 810742494416699420) (lf 127005875314855) (lf 127005875314855)) (node (lf 1613893) (lf 950356287794053132) (lf 1613893) (lf 1613893)) (lf 1990819)) (node (node (lf 9597722763) (lf 3506553) (lf 9597722763) (lf 9597722763)) (node (lf 97318390292621) (lf 8264961087021922041886) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114947140) (lf 1062965524495695952) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 13429720636300764741676)) (node (node (lf 10035244958226898321416) (lf 918841538447507508) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 133603213615283) (lf 105564659515436) (lf 133603213615283) (lf 133603213615283)) (node (lf 696403) (lf 792711603501269006) (lf 696403) (lf 696403)) (lf 7852597305)) (node (node (lf 3959660571) (lf 8264852992934283558928) (lf 3959660571) (lf 3959660571)) (node (lf 11585104751532957843482) (lf 112162668904506) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2056413) (lf 127554758180906) (lf 2056413) (lf 2056413)) (lf 3252619))) (node (node (node (lf 11074084997) (lf 3375437) (lf 11074084997) (lf 11074084997)) (node (lf 31339370061861) (lf 1008906378532012060) (lf 31339370061861) (lf 31339370061861)) (node (lf 8412670170696942895236) (lf 1004399484933111844) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15906676901)) (node (node (lf 42334217805837) (lf 3539327) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449485355) (lf 9298113863140357341214) (lf 7449485355) (lf 7449485355)) (node (lf 8707854109071898132620) (lf 8560036922513145774088) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8523735147)) (node (node (lf 14026940557) (lf 1144021519950659638) (lf 14026940557) (lf 14026940557)) (node (lf 64325255864357) (lf 6863008549512073887796) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002017000365523092) (lf 93468420816916) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16980599027)) (node (node (lf 10551960982613777399822) (lf 6862999522521609830416) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592315) (lf 9298077853035035983936) (lf 4362592315) (lf 4362592315)) (node (lf 6241820749) (lf 9002866888664269963312) (lf 6241820749) (lf 6241820749)) (lf 3457297))) (node (node (node (lf 10134610055) (lf 3539287) (lf 10134610055) (lf 10134610055)) (node (lf 97318121808009) (lf 1135020364117164060) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259970569) (lf 14966669354) (lf 57729259970569) (lf 57729259970569)) (lf 15503777959)) (node (node (lf 918828891648401540) (lf 1144021517400522768) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11142328850567661961230) (lf 7084369471799921393704) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 131405532717199) (lf 9002947931467330224136) (lf 131405532717199) (lf 131405532717199)) (lf 9224480056519836713138)) (node (node (lf 10182836931262867980292) (lf 954875284275494988) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 31339772796967) (lf 113261777895476) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728663) (lf 93469494558756) (lf 1728663) (lf 1728663)) (lf 16980599021)) (node (node (lf 123158188507280) (lf 7600923328666862616592) (lf 123158188507280) (lf 123158188507280)) (node (lf 8523341879) (lf 123158724870216) (lf 8523341879) (lf 8523341879)) (node (lf 778271) (lf 1062953972912341048) (lf 778271) (lf 778271)) (lf 3522847)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326259) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229469349) (lf 927828389891653660) (lf 125906229469349) (lf 125906229469349)) (node (lf 1441187619047669808) (lf 139654889193596) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1925349)) (node (node (lf 11342520453) (lf 3195245) (lf 11342520453) (lf 11342520453)) (node (lf 1417261) (lf 8264916051025648255006) (lf 1417261) (lf 1417261)) (node (lf 99740291179273090748661770) (lf 14161526846) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16846266603)) (node (node (lf 927828394254614662) (lf 13087522846) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 864788446778294416) (lf 139649252048936) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 114912858316945) (lf 104463000387596) (lf 114912858316945) (lf 114912858316945)) (lf 9298262528114529304756)) (node (node (lf 12282159251) (lf 774698303697944592) (lf 12282159251) (lf 12282159251)) (node (lf 4362543159) (lf 9298113876334496874550) (lf 4362543159) (lf 4362543159)) (node (lf 761931) (lf 1044926379994841126) (lf 761931) (lf 761931)) (lf 9408965512754617893054))) (node (node (node (lf 1089541) (lf 3440961) (lf 1089541) (lf 1089541)) (node (lf 8486322021408760414342) (lf 954857684640038940) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681079912863791333380) (lf 1062965519932293132) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7852597349)) (node (node (lf 10403045515) (lf 3375485) (lf 10403045515) (lf 10403045515)) (node (lf 97318390243469) (lf 9297996769550045495326) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886871749) (lf 1099008065611399276) (lf 130305886871749) (lf 130305886871749)) (lf 130307900154029)) (node (node (lf 10035389090457605734408) (lf 12080144436) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 8929061901273753084066) (lf 8265042159511796252716) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1728659) (lf 9529917454) (lf 1728659) (lf 1728659)) (lf 1693418338057388088)) (node (node (lf 12550660251) (lf 92368640737296) (lf 12550660251) (lf 12550660251)) (node (lf 105015911211163) (lf 9298086856935755857978) (lf 105015911211163) (lf 105015911211163)) (node (lf 1728715) (lf 97868346441776) (lf 1728715) (lf 1728715)) (lf 3318163))) (node (node (node (lf 13221601413) (lf 3359055) (lf 13221601413) (lf 13221601413)) (node (lf 57728185999397) (lf 12482723868) (lf 57728185999397) (lf 57728185999397)) (node (lf 5302181895) (lf 14966620196) (lf 5302181895) (lf 5302181895)) (lf 9003074085041038983332)) (node (node (lf 81000834017453136398098436) (lf 878300893047848976) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 4228259855) (lf 9371954882630858309662) (lf 4228259855) (lf 4228259855)) (node (lf 61028331806795) (lf 8560081958509419560968) (lf 61028331806795) (lf 61028331806795)) (lf 140203773452495)) (node (node (lf 14027202705) (lf 12483584058) (lf 14027202705) (lf 14027202705)) (node (lf 99517816152213) (lf 100067638165556) (lf 99517816152213) (lf 99517816152213)) (node (lf 679959) (lf 96766955749396) (lf 679959) (lf 679959)) (lf 17114816747)) (node (node (lf 12819095695) (lf 9297969740255699828752) (lf 12819095695) (lf 12819095695)) (node (lf 35738356211743) (lf 8265096213702441074752) (lf 35738356211743) (lf 35738356211743)) (node (lf 6241755165) (lf 1062947375842525234) (lf 6241755165) (lf 6241755165)) (lf 3227925))) (node (node (node (lf 13356032135) (lf 3318163) (lf 13356032135) (lf 13356032135)) (node (lf 792726454291169416) (lf 1135030259721961500) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 99135754527527676485877768) (lf 14161412144) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 7047274537)) (node (node (lf 43431850270731) (lf 107214866432028) (lf 43431850270731) (lf 43431850270731)) (node (lf 3288702993) (lf 9371765736944066543656) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092566125297806) (lf 6567707499954620760076) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 8389566517)) (node (node (lf 117110136283283) (lf 1144026463994478627) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730989123407855638) (lf 9298167918430513791028) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1630359) (lf 801730897383931940) (lf 1630359) (lf 1630359)) (lf 16980484317)) (node (node (lf 417827) (lf 8265060158517142978576) (lf 417827) (lf 417827)) (node (lf 106115691405471) (lf 116561923440716) (lf 106115691405471) (lf 106115691405471)) (node (lf 1826975) (lf 127556100358206) (lf 1826975) (lf 1826975)) (lf 3309861)))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 1335429) (lf 1335429)) (node (lf 8412526040113757855906) (lf 810740295393411100) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1581247) (lf 122604673761288) (lf 1581247) (lf 1581247)) (lf 1925351)) (node (node (lf 110512261177481) (lf 3285391) (lf 110512261177481) (lf 110512261177481)) (node (lf 24741897609229) (lf 6862999530218191224862) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772278987) (lf 14161674320) (lf 15772278987) (lf 15772278987)) (lf 16040943819)) (node (node (lf 44531361898509) (lf 1008898681950724136) (lf 44531361898509) (lf 44531361898509)) (node (lf 92484965266054652776169490) (lf 9371756731943835041836) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 123709085556937) (lf 129751768203276) (lf 123709085556937) (lf 123709085556937)) (lf 974903)) (node (node (lf 1237141) (lf 1008885487810871312) (lf 1237141) (lf 1237141)) (node (lf 3825639465) (lf 138550679928886) (lf 3825639465) (lf 3825639465)) (node (lf 1007699) (lf 7010555475006696325162) (lf 1007699) (lf 1007699)) (lf 16980385985))) (node (node (node (lf 4630585349) (lf 3178821) (lf 4630585349) (lf 4630585349)) (node (lf 31338833174565) (lf 837768490630152220) (lf 31338833174565) (lf 31338833174565)) (node (lf 125908377215173) (lf 116008006647822) (lf 125908377215173) (lf 125908377215173)) (lf 7315693605)) (node (node (lf 13624500363) (lf 3506557) (lf 13624500363) (lf 13624500363)) (node (lf 792728653582860428) (lf 105563719991326) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912724033677) (lf 6493992579054663139336) (lf 114912724033677) (lf 114912724033677)) (lf 139104127393965)) (node (node (lf 114908697059469) (lf 878307492667850806) (lf 114908697059469) (lf 114908697059469)) (node (lf 1482805) (lf 112161729380396) (lf 1482805) (lf 1482805)) (node (lf 102762089264516544363790356) (lf 129751902421006) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 8389615723)) (node (node (lf 1279038238836817932) (lf 7084324422609508073488) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 855786745484361882) (lf 9298167921729048674362) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1663131) (lf 1044931877552980016) (lf 1663131) (lf 1663131)) (lf 3211529))) (node (node (node (lf 7231862348606289805445) (lf 3539279) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727649128457) (lf 12885426204) (lf 57727649128457) (lf 57727649128457)) (node (lf 15503843527) (lf 1062965521542905892) (lf 15503843527) (lf 15503843527)) (lf 108203214782563847118569510)) (node (node (lf 95117487743109) (lf 9663963152) (lf 95117487743109) (lf 95117487743109)) (node (lf 2886000655) (lf 6715425583125804515368) (lf 2886000655) (lf 2886000655)) (node (lf 100949364644900102929465358) (lf 855758700152291336) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 139654017663182)) (node (node (lf 10403094675) (lf 1008913531800387648) (lf 10403094675) (lf 10403094675)) (node (lf 99517749035156) (lf 102266661453876) (lf 99517749035156) (lf 99517749035156)) (node (lf 103367511432038938879508502) (lf 104463537258516) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 2072701)) (node (node (lf 1581215) (lf 100065222246416) (lf 1581215) (lf 1581215)) (node (lf 69823350956063) (lf 9298167925027583557696) (lf 69823350956063) (lf 69823350956063)) (node (lf 16980386013) (lf 12751192120) (lf 16980386013) (lf 16980386013)) (lf 3440925))) (node (node (node (lf 40134926016521) (lf 3473761) (lf 40134926016521) (lf 40134926016521)) (node (lf 1044931881915941000) (lf 6641584558137745408030) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 128107132035269) (lf 1044951123838697520) (lf 128107132035269) (lf 128107132035269)) (lf 128108608430249)) (node (node (lf 2080497675) (lf 116561319460892) (lf 2080497675) (lf 2080497675)) (node (lf 35737416605737) (lf 9297996775047603634216) (lf 35737416605737) (lf 35737416605737)) (node (lf 44535523156041) (lf 90169349013516) (lf 44535523156041) (lf 44535523156041)) (lf 112434676543674628493180980)) (node (node (lf 117110136283269) (lf 1008922877850550356) (lf 117110136283269) (lf 117110136283269)) (node (lf 135801968418983) (lf 8264979114614571089974) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973385289) (lf 1044925280483213348) (lf 5973385289) (lf 5973385289)) (lf 14093884496544902398014)) (node (node (lf 1466531) (lf 9298086833846011674640) (lf 1466531) (lf 1466531)) (node (lf 105015911309471) (lf 139651667968076) (lf 105015911309471) (lf 105015911309471)) (node (lf 1585320401457348688) (lf 129755526299716) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3227943)))) (node (node (node (node (lf 1335431) (lf 3309881) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 918826688060915740) (lf 1368103) (lf 1368103)) (node (lf 614467) (lf 1071972718918615048) (lf 614467) (lf 614467)) (lf 1990891)) (node (node (lf 1006739467) (lf 3375481) (lf 1006739467) (lf 1006739467)) (node (lf 59926672416805) (lf 8264952079822667284510) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162629) (lf 15973638254) (lf 59928820162629) (lf 59928820162629)) (lf 9224444023324234301610)) (node (node (lf 26939175837705) (lf 11543273516) (lf 26939175837705) (lf 26939175837705)) (node (lf 102816619602099) (lf 100067101294636) (lf 102816619602099) (lf 102816619602099)) (node (lf 1008921229322191048) (lf 90169483231246) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 17114783975)) (node (node (lf 1777801) (lf 6641539514444890226704) (lf 1777801) (lf 1777801)) (node (lf 34638576115755) (lf 105565599039546) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007643) (lf 11408965674) (lf 1007643) (lf 1007643)) (lf 17047486656))) (node (node (node (lf 4630683653) (lf 3342661) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128487) (lf 1135006070465789980) (lf 57727649128487) (lf 57727649128487)) (node (lf 125908377182341) (lf 950349691261059092) (lf 125908377182341) (lf 125908377182341)) (lf 15638241477)) (node (node (lf 15944059559941) (lf 3408255) (lf 15944059559941) (lf 15944059559941)) (node (lf 1062946280693858444) (lf 112160789856286) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130306960629901) (lf 9002749773083725561864) (lf 130306960629901) (lf 130306960629901)) (lf 1135037413930401964)) (node (node (lf 9731940489) (lf 12215148598) (lf 9731940489) (lf 9731940489)) (node (lf 29140480991253) (lf 123156845821996) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002018649834406084) (lf 8781587005880947834894) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8523833403)) (node (node (lf 1279072873654419468) (lf 8264916043329066860560) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1126002723126591642) (lf 9372080998813587701818) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510321749) (lf 114361021104176) (lf 6510321749) (lf 6510321749)) (lf 3195149))) (node (node (node (lf 4764852231) (lf 3490133) (lf 4764852231) (lf 4764852231)) (node (lf 128104447402149) (lf 1135017065582231580) (lf 128104447402149) (lf 128104447402149)) (node (lf 1646665) (lf 122606687027238) (lf 1646665) (lf 1646665)) (lf 15638257831)) (node (node (lf 918813498284261508) (lf 1134996725959720976) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7449403407) (lf 98967321215016) (lf 7449403407) (lf 7449403407)) (node (lf 131405666967751) (lf 127552476479496) (lf 131405666967751) (lf 131405666967751)) (lf 16846332147)) (node (node (lf 1220629) (lf 13087801408) (lf 1220629) (lf 1220629)) (node (lf 1098977826827436180) (lf 105565196386356) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2023641) (lf 6567788577942053109796) (lf 2023641) (lf 2023641)) (lf 1711436586065690716)) (node (node (lf 1581201) (lf 102264245534736) (lf 1581201) (lf 1581201)) (node (lf 4228341791) (lf 112163608428616) (lf 4228341791) (lf 4228341791)) (node (lf 1135030266232471756) (lf 15972810808) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3408159))) (node (node (node (lf 9740205152082650513412) (lf 3162467) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 102815948431499) (lf 8264898036627138740254) (lf 102815948431499) (lf 102815948431499)) (node (lf 7969930299079227113608) (lf 14161428530) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1049465172316979368)) (node (node (lf 113810124972175) (lf 138551552344092) (lf 113810124972175) (lf 113810124972175)) (node (lf 106114751766697) (lf 109962437656616) (lf 106114751766697) (lf 106114751766697)) (node (lf 44535523123217) (lf 7010555458514021908492) (lf 44535523123217) (lf 44535523123217)) (lf 139104664461525)) (node (node (lf 2080563207) (lf 15033720928) (lf 2080563207) (lf 2080563207)) (node (lf 1107989974220161190) (lf 7822284278442500816950) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 729161) (lf 129753378816036) (lf 729161) (lf 729161)) (lf 17114816759)) (node (node (lf 88255274414894044227608610) (lf 9371954874934276915216) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 864796144299327646) (lf 123159530176596) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1843417) (lf 134156257230956) (lf 1843417) (lf 1843417)) (lf 3359023))))) (node (node (node (node (node (lf 155653) (lf 3227955) (lf 155653) (lf 155653)) (node (lf 95119098552453) (lf 774706000279355420) (lf 95119098552453) (lf 95119098552453)) (node (lf 1441187619047669808) (lf 138553498501216) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 942187)) (node (node (lf 11342520455) (lf 3211625) (lf 11342520455) (lf 11342520455)) (node (lf 1053936882281627786) (lf 6715389548831227346974) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1663051) (lf 127558314950712) (lf 1663051) (lf 1663051)) (lf 7315742763)) (node (node (lf 927820697673220230) (lf 10603487262) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 97318323159184) (lf 9298167911833444024360) (lf 97318323159184) (lf 97318323159184)) (node (lf 53331750363153) (lf 9002812825677532119052) (lf 53331750363153) (lf 53331750363153)) (lf 1135041812513980596)) (node (node (lf 1237127) (lf 17047249022) (lf 1237127) (lf 1237127)) (node (lf 35737953558581) (lf 112162400469046) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843417) (lf 97867675353126) (lf 1843417) (lf 1843417)) (lf 17114718399))) (node (node (node (lf 1335443) (lf 3350935) (lf 1335443) (lf 1335443)) (node (lf 127005875298439) (lf 819749693805658140) (lf 127005875298439) (lf 127005875298439)) (node (lf 46734412161093) (lf 14161117196) (lf 46734412161093) (lf 46734412161093)) (lf 8929278100447367282850)) (node (node (lf 10403029131) (lf 3539321) (lf 10403029131) (lf 10403029131)) (node (lf 95119232770189) (lf 100066161770526) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344237589254090412032012) (lf 1071979320820219984) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 110016824868412175078228012)) (node (node (lf 10035389073414974177288) (lf 1008913530995081268) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 102816619585683) (lf 9371810775139363586092) (lf 102816619585683) (lf 102816619585683)) (node (lf 1745107) (lf 96766553096206) (lf 1745107) (lf 1745107)) (lf 1693418338862825560)) (node (node (lf 3959676955) (lf 86871082516496) (lf 3959676955) (lf 3959676955)) (node (lf 94905178124557991190806554) (lf 9371864826031473524794) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1810587) (lf 129753781469226) (lf 1810587) (lf 1810587)) (lf 3260675))) (node (node (node (lf 13221568645) (lf 3391821) (lf 13221568645) (lf 13221568645)) (node (lf 26940786647049) (lf 12214255644) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412670172895966150788) (lf 116009483042852) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16443547845)) (node (node (lf 81000834017446539126980612) (lf 112163272884259) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228259879) (lf 9371900839435329765406) (lf 4228259879) (lf 4228259879)) (node (lf 8707854107422429315212) (lf 8707610875103090622472) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8523735143)) (node (node (lf 11879456905) (lf 864793393975787578) (lf 11879456905) (lf 11879456905)) (node (lf 64325255864341) (lf 7527091336166825705524) (lf 64325255864341) (lf 64325255864341)) (node (lf 729159) (lf 9002776801278559600660) (lf 729159) (lf 729159)) (lf 16980599019)) (node (node (lf 10551960982613777367054) (lf 7084360451406527102992) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356244511) (lf 9371864829330008408128) (lf 35738356244511) (lf 35738356244511)) (node (lf 8389369941) (lf 9002947953457562779696) (lf 8389369941) (lf 8389369941)) (lf 3522833))) (node (node (node (lf 11208351879) (lf 3359067) (lf 11208351879) (lf 11208351879)) (node (lf 128104984289445) (lf 14227767324) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729796874249) (lf 950357389721616432) (lf 57729796874249) (lf 57729796874249)) (lf 9076870068535266164902)) (node (node (lf 1171471) (lf 107212987154460) (lf 1171471) (lf 1171471)) (node (lf 11142328850567661928462) (lf 8264961092519480180776) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 131405532684431) (lf 6493893502061884063756) (lf 131405532684431) (lf 131405532684431)) (lf 2007157)) (node (node (lf 10182981059645083369476) (lf 1008918479804039244) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 34638441930791) (lf 8265096207105371308084) (lf 34638441930791) (lf 34638441930791)) (node (lf 1827015) (lf 792723698129174564) (lf 1827015) (lf 1827015)) (lf 139105067245805)) (node (node (lf 303139) (lf 105562780467216) (lf 303139) (lf 303139)) (node (lf 69823216672799) (lf 138551887888456) (lf 69823216672799) (lf 69823216672799)) (node (lf 1843423) (lf 1098982770468175928) (lf 1843423) (lf 1843423)) (lf 3178789)))) (node (node (node (node (lf 1106053) (lf 3391797) (lf 1106053) (lf 1106053)) (node (lf 99517413499013) (lf 1008893184392282140) (lf 99517413499013) (lf 99517413499013)) (node (lf 175926222979120) (lf 1004392885984198664) (lf 175926222979120) (lf 175926222979120)) (lf 1990885)) (node (node (lf 13490004101) (lf 3244397) (lf 13490004101) (lf 13490004101)) (node (lf 26941055131685) (lf 94568603549726) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893214411) (lf 14966833214) (lf 13893214411) (lf 13893214411)) (lf 15906726091)) (node (node (lf 1187857) (lf 1134996726899245086) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 6862999537914772619308) (lf 1466419) (lf 1466419)) (node (lf 123709085573321) (lf 107761535320076) (lf 123709085573321) (lf 123709085573321)) (lf 1135041811574325428)) (node (node (lf 10671546503) (lf 810727101253779472) (lf 10671546503) (lf 10671546503)) (node (lf 3825655849) (lf 123157516910646) (lf 3825655849) (lf 3825655849)) (node (lf 1007709) (lf 104464745218086) (lf 1007709) (lf 1007709)) (lf 17114833121))) (node (node (node (lf 872488965) (lf 3506497) (lf 872488965) (lf 872488965)) (node (lf 1035927981061849222) (lf 11543085084) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111747322053) (lf 1098994316951322636) (lf 117111747322053) (lf 117111747322053)) (lf 7047258181)) (node (node (lf 11476787339) (lf 3391869) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577765) (lf 9371783745845017919518) (lf 130304007577765) (lf 130304007577765)) (node (lf 112713566560397) (lf 76974940848136) (lf 112713566560397) (lf 112713566560397)) (lf 139104127590605)) (node (node (lf 79724190736521) (lf 13087703092) (lf 79724190736521) (lf 79724190736521)) (node (lf 8929043885775664726162) (lf 109962706092076) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 855761998687174670) (lf 1744981) (lf 1744981)) (lf 1693417238545760312)) (node (node (lf 12550627475) (lf 6641602564839673528336) (lf 12550627475) (lf 12550627475)) (node (lf 138001528610987) (lf 116560715481146) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056403) (lf 9002812845468741419056) (lf 2056403) (lf 2056403)) (lf 3326211))) (node (node (node (lf 11074183301) (lf 3408207) (lf 11074183301) (lf 11074183301)) (node (lf 57727112224777) (lf 1135009369000722460) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893181639) (lf 950363985986175012) (lf 13893181639) (lf 13893181639)) (lf 1892455)) (node (node (lf 95117487743115) (lf 878301992559493136) (lf 95117487743115) (lf 95117487743115)) (node (lf 7449600049) (lf 138549069316126) (lf 7449600049) (lf 7449600049)) (node (lf 61028331806735) (lf 9002803816279254106120) (lf 61028331806735) (lf 61028331806735)) (lf 1144045712696983758)) (node (node (lf 7674638247921714299016) (lf 13087752250) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 134702322573477) (lf 7600896326860307644468) (lf 134702322573477) (lf 134702322573477)) (node (lf 974919) (lf 9002803822876323872788) (lf 974919) (lf 974919)) (lf 17114816699)) (node (node (lf 105014032031887) (lf 9371756716550672252944) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823350956087) (lf 116561118134336) (lf 69823350956087) (lf 69823350956087)) (node (lf 8389369885) (lf 104465550524466) (lf 8389369885) (lf 8389369885)) (lf 3293461))) (node (node (node (lf 7305658333200028598407) (lf 3375457) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1044931881915957412) (lf 16912449564) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 99135754527527676485861384) (lf 14966718512) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 7047258153)) (node (node (lf 2080514063) (lf 107215269134364) (lf 2080514063) (lf 2080514063)) (node (lf 4362477609) (lf 7084387486198430908456) (lf 4362477609) (lf 4362477609)) (node (lf 8781650092566125265038) (lf 666609714423037964) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 7852564565)) (node (node (lf 12147925125) (lf 1144026463994478659) (lf 12147925125) (lf 12147925125)) (node (lf 93696104730989123407757334) (lf 9371954894725486215220) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2023575) (lf 97867541135396) (lf 2023575) (lf 2023575)) (lf 1139548161054703836)) (node (node (lf 1351843) (lf 112159850332176) (lf 1351843) (lf 1351843)) (node (lf 140200686117051) (lf 123158993305676) (lf 140200686117051) (lf 140200686117051)) (node (lf 1843297) (lf 129755123646526) (lf 1843297) (lf 1843297)) (lf 3326245)))) (node (node (node (node (lf 1597573) (lf 3506487) (lf 1597573) (lf 1597573)) (node (lf 8412490009117514285188) (lf 819747494782369820) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1581233) (lf 14161084424) (lf 1581233) (lf 1581233)) (lf 1990887)) (node (node (lf 13490266249) (lf 3482023) (lf 13490266249) (lf 13490266249)) (node (lf 59926403964965) (lf 7379508364282998194206) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893197963) (lf 15570985064) (lf 13893197963) (lf 13893197963)) (lf 16040943787)) (node (node (lf 26939175854089) (lf 11274616867) (lf 26939175854089) (lf 26939175854089)) (node (lf 92487031319406406334308386) (lf 7084369473998944649260) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 114912724066449) (lf 134149814779916) (lf 114912724066449) (lf 114912724066449)) (lf 8523800631)) (node (node (lf 1237129) (lf 9663905808) (lf 1237129) (lf 1237129)) (node (lf 4362543145) (lf 139650191573046) (lf 4362543145) (lf 4362543145)) (node (lf 679963) (lf 801734195918815274) (lf 679963) (lf 679963)) (lf 17047716064))) (node (node (node (lf 1409392645) (lf 3195205) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241189) (lf 900818886352863260) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111478853765) (lf 9530138638) (lf 117111478853765) (lf 117111478853765)) (lf 6778560549)) (node (node (lf 7453250302387237781643) (lf 3539325) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062946280693907620) (lf 9298023791147809767454) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130306155323533) (lf 6567779555349635563528) (lf 130306155323533) (lf 130306155323533)) (lf 1135037413930598604)) (node (node (lf 9731956873) (lf 918841538581725238) (lf 9731956873) (lf 9731956873)) (node (lf 31339638579237) (lf 8265069181109560524844) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726248130400632852) (lf 130851414065166) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8389615675)) (node (node (lf 10478164980977407000588) (lf 7379472327789397770256) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1126004372998078634) (lf 9371954898024021098554) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2056347) (lf 1098975073886732336) (lf 2056347) (lf 2056347)) (lf 3227913))) (node (node (node (lf 1105927) (lf 3375445) (lf 1105927) (lf 1105927)) (node (lf 57728185999369) (lf 1135012667535654940) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893165191) (lf 1071972720797663268) (lf 13893165191) (lf 13893165191)) (lf 16040927463)) (node (node (lf 112711552868493) (lf 10939924496) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449436199) (lf 6862999535715749363752) (lf 7449436199) (lf 7449436199)) (node (lf 100949364644900102929432590) (lf 1044909887320424456) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 139654017630414)) (node (node (lf 12013707411) (lf 12885426211) (lf 12013707411) (lf 12013707411)) (node (lf 134152566751396) (lf 9297996781644673400884) (lf 134152566751396) (lf 134152566751396)) (node (lf 1777875) (lf 129752305074196) (lf 1777875) (lf 1777875)) (lf 14020088513050675347548)) (node (node (lf 1843359) (lf 9297978747454954586128) (lf 1843359) (lf 1843359)) (node (lf 4228341815) (lf 9371954901322555981888) (lf 4228341815) (lf 4228341815)) (node (lf 14832804045) (lf 13959299128) (lf 14832804045) (lf 14832804045)) (lf 3490077))) (node (node (node (lf 9740061023700435124228) (lf 3490145) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1400875) (lf 6715371534432717832222) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 1044957720908464176) (lf 114912455598217) (lf 114912455598217)) (lf 128108474212521)) (node (node (lf 5301854223) (lf 123158389325852) (lf 5301854223) (lf 5301854223)) (node (lf 26941055115281) (lf 9371783751342576058408) (lf 26941055115281) (lf 26941055115281)) (node (lf 53331750412365) (lf 6567788564747913576460) (lf 53331750412365) (lf 53331750412365)) (lf 139104664576213)) (node (node (lf 954862087049461892) (lf 14228414548) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015642742935) (lf 102266795671606) (lf 105015642742935) (lf 105015642742935)) (node (lf 729173) (lf 104464611000356) (lf 729173) (lf 729173)) (lf 14093884496544365527102)) (node (node (lf 1351717) (lf 116557896908816) (lf 1351717) (lf 1351717)) (node (lf 140200551866551) (lf 9372081008709192351820) (lf 140200551866551) (lf 140200551866551)) (node (lf 1585320401457315920) (lf 129756331606096) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3244331)))) (node (node (node (node (lf 1597575) (lf 3359035) (lf 1597575) (lf 1597575)) (node (lf 3691323431) (lf 1008898681950502940) (lf 3691323431) (lf 3691323431)) (node (lf 1614019) (lf 950337596096102412) (lf 1614019) (lf 1614019)) (lf 1925315)) (node (node (lf 2885787659) (lf 3408249) (lf 2885787659) (lf 2885787659)) (node (lf 59926672416781) (lf 98966650126366) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388872717) (lf 16376291444) (lf 44535388872717) (lf 44535388872717)) (lf 1941613)) (node (node (lf 44531361882121) (lf 13087637548) (lf 44531361882121) (lf 44531361882121)) (node (lf 100617462112403) (lf 8264979109117012951084) (lf 100617462112403) (lf 100617462112403)) (node (lf 1008921229322190992) (lf 91268994875406) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 17114783927)) (node (node (lf 118757323341960) (lf 6715326490739862650896) (lf 118757323341960) (lf 118757323341960)) (node (lf 11584834533905444192282) (lf 9298023806540972556346) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 104576584825608356753915930) (lf 1098971775351849002) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 16913268928))) (node (node (node (lf 4630814725) (lf 3375433) (lf 4630814725) (lf 4630814725)) (node (lf 31338833174537) (lf 1144013269854748700) (lf 31338833174537) (lf 31338833174537)) (node (lf 8412670172896167502018) (lf 950356288330924052) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15638241445)) (node (node (lf 24740957921293) (lf 3441023) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288686631) (lf 9371864810638310735902) (lf 3288686631) (lf 3288686631)) (node (lf 8707854109071898132676) (lf 6494001586253917896712) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 9298226494919463764140)) (node (node (lf 97316510998665) (lf 12214362166) (lf 97316510998665) (lf 97316510998665)) (node (lf 64324987412517) (lf 9371954890327439704108) (lf 64324987412517) (lf 64324987412517)) (node (lf 8117540287063797563540) (lf 90169885884436) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 8255332411)) (node (node (lf 1302559) (lf 94567664025616) (lf 1302559) (lf 1302559)) (node (lf 9224227823600260169882) (lf 7527172407557188288576) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321741) (lf 127555160834096) (lf 6510321741) (lf 6510321741)) (lf 3244301))) (node (node (node (lf 9597689991) (lf 3539285) (lf 9597689991) (lf 9597689991)) (node (lf 97318121824393) (lf 13690830876) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729259987013) (lf 14161330214) (lf 57729259987013) (lf 57729259987013)) (lf 16040911047)) (node (node (lf 7527046280383705464964) (lf 1135014318145765392) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11142112670088564097038) (lf 9297969753449839362088) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 131405666967695) (lf 129751499767816) (lf 131405666967695) (lf 131405666967695)) (lf 16443662515)) (node (node (lf 46731190509587) (lf 1144021520621748288) (lf 46731190509587) (lf 46731190509587)) (node (lf 134152566636692) (lf 9298023803242437673012) (lf 134152566636692) (lf 134152566636692)) (node (lf 1777815) (lf 747687701855387684) (lf 1777815) (lf 1777815)) (lf 14020088513050675347548)) (node (node (lf 1843345) (lf 9297996761853464100880) (lf 1843345) (lf 1843345)) (node (lf 8523341883) (lf 113263120072776) (lf 8523341883) (lf 8523341883)) (node (lf 794719) (lf 16375513144) (lf 794719) (lf 794719)) (lf 3440927))) (node (node (node (lf 9740205152083120300038) (lf 3195235) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 129205167038635) (lf 92369580261406) (lf 129205167038635) (lf 129205167038635)) (node (lf 8560226109437932765320) (lf 1071972721737187378) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 128108541313192)) (node (node (lf 113810124955787) (lf 139651063988252) (lf 113810124955787) (lf 113810124955787)) (node (lf 97318390276241) (lf 112161460944936) (lf 97318390276241) (lf 97318390276241)) (node (lf 53331750412305) (lf 7231916387398939181068) (lf 53331750412305) (lf 53331750412305)) (lf 139104664461493)) (node (node (lf 3691241495) (lf 15033983072) (lf 3691241495) (lf 3691241495)) (node (lf 1107989974220161174) (lf 105565330604086) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101272277) (lf 134151425392676) (lf 15101272277) (lf 15101272277)) (lf 17114816751)) (node (node (lf 88255274378863047984037892) (lf 138548129792016) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1144019871287689374) (lf 9298167936022699835476) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1843409) (lf 8560226106682844512324) (lf 1843409) (lf 1843409)) (lf 3440943))))) (node (node (node (node (node (lf 90119) (lf 3277107) (lf 90119) (lf 90119)) (node (lf 125905692598437) (lf 810734797835190300) (lf 125905692598437) (lf 125905692598437)) (node (lf 175926223028280) (lf 139653010145376) (lf 175926223028280) (lf 175926223028280)) (lf 106994141370981130044981282)) (node (node (lf 13490004103) (lf 3342697) (lf 13490004103) (lf 13490004103)) (node (lf 8633913990596238000266) (lf 6862963501421172195358) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5302231115) (lf 129756532932664) (lf 5302231115) (lf 5302231115)) (lf 7181262891)) (node (node (lf 927828394321764490) (lf 10940039198) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 105564995944592) (lf 9371954888128416448552) (lf 105564995944592) (lf 105564995944592)) (node (lf 114912858317001) (lf 9395699724) (lf 114912858317001) (lf 114912858317001)) (lf 1135041812513849524)) (node (node (lf 1499287) (lf 711647907975233552) (lf 1499287) (lf 1499287)) (node (lf 3825655861) (lf 113261912113206) (lf 3825655861) (lf 3825655861)) (node (lf 1777865) (lf 11140530214) (lf 1777865) (lf 1777865)) (lf 140204578824383))) (node (node (node (lf 1597587) (lf 3375425) (lf 1597587) (lf 1597587)) (node (lf 1035927981128999074) (lf 837764092583575580) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 55531042054213) (lf 14966423564) (lf 55531042054213) (lf 55531042054213)) (lf 1876069)) (node (node (lf 11476770955) (lf 3187075) (lf 11476770955) (lf 11476770955)) (node (lf 130303739125925) (lf 8264979101420431556638) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114947084) (lf 1062977069569114216) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139104127639757)) (node (node (lf 10035389090457605750796) (lf 12080021539) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 133603213631667) (lf 7527172396562072010796) (lf 133603213631667) (lf 133603213631667)) (node (lf 1728707) (lf 7674638246268285353998) (lf 1728707) (lf 1728707)) (lf 1693418338862825528)) (node (node (lf 10671579283) (lf 9371657637358869921808) (lf 10671579283) (lf 10671579283)) (node (lf 105015911276715) (lf 8265069188806141919290) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056415) (lf 134151828045866) (lf 2056415) (lf 2056415)) (lf 3285391))) (node (node (node (lf 10000375941) (lf 3457357) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128485) (lf 1135007169977434140) (lf 57727649128485) (lf 57727649128485)) (node (lf 1630279) (lf 122606552809508) (lf 1630279) (lf 1630279)) (lf 16443547813)) (node (node (lf 81000834017453136398098442) (lf 139651063988259) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3288653839) (lf 123155906297886) (lf 3288653839) (lf 3288653839)) (node (lf 8707854109071898083468) (lf 792708304966385672) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8523735119)) (node (node (lf 14026940553) (lf 1008913531397734458) (lf 14026940553) (lf 14026940553)) (node (lf 64324987297813) (lf 7600878312461798129716) (lf 64324987297813) (lf 64324987297813)) (node (lf 974937) (lf 6567833605142233874452) (lf 974937) (lf 974937)) (lf 16980598971)) (node (node (lf 86441664369572064459407374) (lf 8264952072126085890064) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823350956091) (lf 7822347334334842257472) (lf 69823350956091) (lf 69823350956091)) (node (lf 6241820701) (lf 9003056039848619868208) (lf 6241820701) (lf 6241820701)) (lf 3178773))) (node (node (node (lf 13355835527) (lf 3391835) (lf 13355835527) (lf 13355835527)) (node (lf 128104447385737) (lf 1135023662652096540) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754527527676485877828) (lf 116010288349232) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1908841)) (node (node (lf 17043571204107) (lf 107214463729692) (lf 17043571204107) (lf 17043571204107)) (node (lf 1450033) (lf 100066832859176) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125297862) (lf 78074720927756) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7852679253)) (node (node (lf 12147925139) (lf 13691805772) (lf 12147925139) (lf 12147925139)) (node (lf 34638307680295) (lf 116560312827956) (lf 34638307680295) (lf 34638307680295)) (node (lf 1826967) (lf 96768029491236) (lf 1826967) (lf 1826967)) (lf 16980549869)) (node (node (lf 319523) (lf 9298023783451228373008) (lf 319523) (lf 319523)) (node (lf 8523341855) (lf 139651399532616) (lf 8523341855) (lf 8523341855)) (node (lf 1827023) (lf 936856480001851448) (lf 1827023) (lf 1827023)) (lf 3195173)))) (node (node (node (node (lf 1138821) (lf 3506485) (lf 1138821) (lf 1138821)) (node (lf 125906229502117) (lf 10603446300) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575601) (lf 1004399483054063624) (lf 12953575601) (lf 12953575601)) (lf 1876163)) (node (node (lf 11342585993) (lf 3309933) (lf 11342585993) (lf 11342585993)) (node (lf 26941055131661) (lf 9371720695450234617886) (lf 26941055131661) (lf 26941055131661)) (node (lf 15772262603) (lf 13154017348) (lf 15772262603) (lf 15772262603)) (lf 15906726059)) (node (node (lf 9346855575561) (lf 1135014319085289502) (lf 9346855575561) (lf 9346855575561)) (node (lf 32439284441139) (lf 8264952087519248678956) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912858284177) (lf 114358605185036) (lf 114912858284177) (lf 114912858284177)) (lf 2023543)) (node (node (lf 12282224791) (lf 819734300642738192) (lf 12282224791) (lf 12282224791)) (node (lf 35737953542185) (lf 9298167919530025418806) (lf 35737953542185) (lf 35737953542185)) (node (lf 761883) (lf 129753513033766) (lf 761883) (lf 761883)) (lf 17114833089))) (node (node (node (lf 1409359877) (lf 3522881) (lf 1409359877) (lf 1409359877)) (node (lf 1384489) (lf 1144008871808172060) (lf 1384489) (lf 1384489)) (node (lf 125907840344261) (lf 950349690858405902) (lf 125907840344261) (lf 125907840344261)) (lf 7047258149)) (node (node (lf 13624270987) (lf 3416479) (lf 13624270987) (lf 13624270987)) (node (lf 130304007577741) (lf 7600923336363444011038) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871693) (lf 6493893499862860808200) (lf 130305886871693) (lf 130305886871693)) (lf 139104127590573)) (node (node (lf 9731956877) (lf 1144021519816441908) (lf 9731956877) (lf 9731956877)) (node (lf 8929061900174174208146) (lf 7600977387255553949740) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 64327135043605) (lf 104463134605326) (lf 64327135043605) (lf 64327135043605)) (lf 2056315)) (node (node (lf 12550627467) (lf 6715389541134645952528) (lf 12550627467) (lf 12550627467)) (node (lf 102816351084699) (lf 9298113878533520130106) (lf 102816351084699) (lf 102816351084699)) (node (lf 1728667) (lf 11811618864) (lf 1728667) (lf 1728667)) (lf 3350935))) (node (node (node (lf 13221666949) (lf 3440975) (lf 13221666949) (lf 13221666949)) (node (lf 31339370061833) (lf 1144016568389681180) (lf 31339370061833) (lf 31339370061833)) (node (lf 15503794375) (lf 1044951123033391140) (lf 15503794375) (lf 15503794375)) (lf 7449944167)) (node (node (lf 112709673787531) (lf 878307490117713936) (lf 112709673787531) (lf 112709673787531)) (node (lf 7449485327) (lf 139648580960286) (lf 7449485327) (lf 7449485327)) (node (lf 100949364644900102929465414) (lf 8707664918298619166728) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 139654017663206)) (node (node (lf 3422724115) (lf 918841539252813888) (lf 3422724115) (lf 3422724115)) (node (lf 134702322573461) (lf 7822257255745224917044) (lf 134702322573461) (lf 134702322573461)) (node (lf 581655) (lf 97866467393556) (lf 581655) (lf 581655)) (lf 16846315707)) (node (node (lf 8191210140077751713934) (lf 7084369458605781860368) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592287) (lf 9298113881832055013440) (lf 4362592287) (lf 4362592287)) (node (lf 15101305045) (lf 129754318340146) (lf 15101305045) (lf 15101305045)) (lf 3375389))) (node (node (node (lf 1122313) (lf 3408225) (lf 1122313) (lf 1122313)) (node (lf 1044928033423917192) (lf 17046683676) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 110514274869385) (lf 950367285326413872) (lf 110514274869385) (lf 110514274869385)) (lf 7047028777)) (node (node (lf 43432789811215) (lf 112163272884252) (lf 43432789811215) (lf 43432789811215)) (node (lf 3288670225) (lf 8264979106917989695528) (lf 3288670225) (lf 3288670225)) (node (lf 8781650092016033906830) (lf 81373255860236) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7852433461)) (node (node (lf 14295408773) (lf 1144026468625399884) (lf 14295408773) (lf 14295408773)) (node (lf 105015642841255) (lf 138550545711156) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798002143725928598) (lf 8707664933691781955620) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 2089087)) (node (node (lf 1368227) (lf 9298077826646756917264) (lf 1368227) (lf 1368227)) (node (lf 106115691372703) (lf 9298167931624653324364) (lf 106115691372703) (lf 106115691372703)) (node (lf 12986944728738600517712) (lf 130854635290686) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162407)))) (node (node (node (node (lf 1138823) (lf 3211577) (lf 1138823) (lf 1138823)) (node (lf 8412526037914533249156) (lf 837761893560287260) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1597507) (lf 950363984107126792) (lf 1597507) (lf 1597507)) (lf 1892547)) (node (node (lf 7379454313395251101828) (lf 3195253) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59926403964941) (lf 7600869293167915466782) (lf 59926403964941) (lf 59926403964941)) (node (lf 8634004080183119200394) (lf 15839420524) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16846250155)) (node (node (lf 44531361898505) (lf 11274838056) (lf 44531361898505) (lf 44531361898505)) (node (lf 92487031301390908245950482) (lf 7527091331768779194412) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123709085556881) (lf 9002947933666353479692) (lf 123709085556881) (lf 123709085556881)) (lf 17114783987)) (node (node (lf 1220745) (lf 1134986279256293392) (lf 1220745) (lf 1220745)) (node (lf 11511056563710617616424) (lf 9372080996614564446262) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1007691) (lf 97867943788586) (lf 1007691) (lf 1007691)) (lf 17047716032))) (node (node (node (lf 2483134469) (lf 3227973) (lf 2483134469) (lf 2483134469)) (node (lf 31339370061863) (lf 1008905279020367900) (lf 31339370061863) (lf 31339370061863)) (node (lf 125908377247941) (lf 14161133582) (lf 125908377247941) (lf 125908377247941)) (lf 15906709733)) (node (node (lf 1155085) (lf 3359103) (lf 1155085) (lf 1155085)) (node (lf 1062946280693907596) (lf 109961766567966) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130306960629957) (lf 90169080578056) (lf 130306960629957) (lf 130306960629957)) (lf 1135037413930598572)) (node (node (lf 11879456911) (lf 1008913531129298998) (lf 11879456911) (lf 11879456911)) (node (lf 31339638579221) (lf 113261241024556) (lf 31339638579221) (lf 31339638579221)) (node (lf 134705007206597) (lf 134149948997646) (lf 134705007206597) (lf 134705007206597)) (lf 8523833459)) (node (node (lf 1279072873654468628) (lf 7527046280379342618640) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1126004372998078618) (lf 138550948364346) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9224371956932425629850) (lf 104465416306736) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3293449))) (node (node (node (lf 1006706695) (lf 3391829) (lf 1006706695) (lf 1006706695)) (node (lf 97318121824421) (lf 1144019866924613660) (lf 97318121824421) (lf 97318121824421)) (node (lf 15503777927) (lf 950356289538883622) (lf 15503777927) (lf 15503777927)) (lf 16577798375)) (node (node (lf 112711552835717) (lf 9664225296) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449436175) (lf 7084360464600666636328) (lf 7449436175) (lf 7449436175)) (node (lf 100949364644899552838074382) (lf 104462731952136) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 7852679219)) (node (node (lf 12013756563) (lf 12886237248) (lf 12013756563) (lf 12013756563)) (node (lf 134152566751380) (lf 7822284277342989189172) (lf 134152566751380) (lf 134152566751380)) (node (lf 1827033) (lf 134150351650836) (lf 1827033) (lf 1827033)) (lf 1711436586065756268)) (node (node (lf 12953313425) (lf 9371765723749927010320) (lf 12953313425) (lf 12953313425)) (node (lf 34638576148511) (lf 138551351017536) (lf 34638576148511) (lf 34638576148511)) (node (lf 16980353237) (lf 15570108472) (lf 16980353237) (lf 16980353237)) (lf 3522845))) (node (node (node (lf 9740205138888510980100) (lf 3514795) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3959791659) (lf 6862945487022662680606) (lf 3959791659) (lf 3959791659)) (node (lf 128106595131529) (lf 1062965522348212272) (lf 128106595131529) (lf 128106595131529)) (lf 128108541542600)) (node (node (lf 113809185431691) (lf 1335324) (lf 113809185431691) (lf 113809185431691)) (node (lf 35737416605713) (lf 105564391079976) (lf 35737416605713) (lf 35737416605713)) (node (lf 44535523155985) (lf 93467883945996) (lf 44535523155985) (lf 44535523155985)) (lf 139104664576181)) (node (node (lf 1237015) (lf 14228676692) (lf 1237015) (lf 1237015)) (node (lf 135802505322663) (lf 9297996782744185028662) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288969) (lf 114360215797796) (lf 6510288969) (lf 6510288969)) (lf 14093884494345342271550)) (node (node (lf 29140078370853) (lf 123154966773776) (lf 29140078370853) (lf 29140078370853)) (node (lf 140200551866527) (lf 116562057658446) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101305041) (lf 129757942218856) (lf 15101305041) (lf 15101305041)) (lf 3260715)))) (node (node (node (node (lf 1204363) (lf 3391803) (lf 1204363) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 11274616860) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630403) (lf 950340894631034892) (lf 1630403) (lf 1630403)) (lf 1925283)) (node (node (lf 5033287691) (lf 3424633) (lf 5033287691) (lf 5033287691)) (node (lf 59926403915789) (lf 9297969747952281223198) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162573) (lf 950373883738456132) (lf 59928820162573) (lf 59928820162573)) (lf 68726792233005)) (node (node (lf 44533509398541) (lf 878301994975412276) (lf 44533509398541) (lf 44533509398541)) (node (lf 133602945179827) (lf 102266124582956) (lf 133602945179827) (lf 133602945179827)) (node (lf 1008921229322158224) (lf 7674593210272011567118) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 16577781943)) (node (node (lf 1269787) (lf 6862900443329807499280) (lf 1269787) (lf 1269787)) (node (lf 11585104751532957909034) (lf 109963645616186) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1810643) (lf 104465013653546) (lf 1810643) (lf 1810643)) (lf 3162371))) (node (node (node (lf 9463472261) (lf 3424585) (lf 9463472261) (lf 9463472261)) (node (lf 57728185999399) (lf 837769590141796380) (lf 57728185999399) (lf 57728185999399)) (node (lf 7822338331541218279556) (lf 14161182740) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16443613413)) (node (node (lf 42333143965709) (lf 3473791) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228259883) (lf 113260301500446) (lf 4228259883) (lf 4228259883)) (node (lf 8117504253868195217548) (lf 6567788562548890320904) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1135037413527748780)) (node (node (lf 114908697043081) (lf 13087719478) (lf 114908697043081) (lf 114908697043081)) (node (lf 64324987412501) (lf 138550008840236) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002018649834406036) (lf 6567806583544469602324) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8255266875)) (node (node (lf 10551960965571011592206) (lf 9371720687753653223440) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564735) (lf 109964048269376) (lf 1564735) (lf 1564735)) (node (lf 8389402717) (lf 129754184122416) (lf 8389402717) (lf 8389402717)) (lf 3293453))) (node (node (node (lf 11208302727) (lf 3359063) (lf 11208302727) (lf 11208302727)) (node (lf 128104984289447) (lf 1135019264605519900) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729796874311) (lf 1004417077253636134) (lf 57729796874311) (lf 57729796874311)) (lf 16040911015)) (node (node (lf 918828891648401546) (lf 1143993478645309456) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11142328850567661961254) (lf 9371756729744811786280) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 131405532717255) (lf 134149546344456) (lf 131405532717255) (lf 131405532717255)) (lf 16577880243)) (node (node (lf 46731190509573) (lf 13423370312) (lf 46731190509573) (lf 46731190509573)) (node (lf 1499191) (lf 109963242962996) (lf 1499191) (lf 1499191)) (node (lf 1728711) (lf 7010510435711887654948) (lf 1728711) (lf 1728711)) (lf 1711436585663037532)) (node (node (lf 1843393) (lf 9371783738148436525072) (lf 1843393) (lf 1843393)) (node (lf 69823216705567) (lf 8265096218100487585864) (lf 69823216705567) (lf 69823216705567)) (node (lf 778319) (lf 882809985133166648) (lf 778319) (lf 778319)) (lf 3473695))) (node (node (node (lf 9740205152083120300036) (lf 3309923) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 129205167022219) (lf 9297915704756752678942) (lf 129205167022219) (lf 129205167022219)) (node (lf 8560262138234951729288) (lf 1728568) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 128108407095464)) (node (node (lf 113810124955783) (lf 819744752982736926) (lf 113810124955783) (lf 113810124955783)) (node (lf 106114751733905) (lf 8265096200508301541416) (lf 106114751733905) (lf 106114751733905)) (node (lf 53331750395977) (lf 7674638245168773726220) (lf 53331750395977) (lf 53331750395977)) (lf 139104664330421)) (node (node (lf 3691175943) (lf 1135030264486920288) (lf 3691175943) (lf 3691175943)) (node (lf 1107986125593821334) (lf 9298023804341949300790) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14564368585) (lf 792724797640802342) (lf 14564368585) (lf 14564368585)) (lf 17114816703)) (node (node (lf 88255274414891845003001860) (lf 139647641436176) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1144019871287656606) (lf 138552693194836) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 843877) (lf 9002947964452679057476) (lf 843877) (lf 843877)) (lf 3457327))))))
set_option maxRecDepth 524288 in
private def p28250 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20c44174f77917e214644a88509eeb0f242034f718342178c7b84f538bc60f947a94f738342178c2bc8f718b8217c443688b90fb23dbe1f08e0c9c2b1c4c1c38e149edb15e42e085f09ed71774389873b07b239963b98f210be1220673283b886330f0420341518c56181c440882510160b241b4836d02a20c627b4c30f07693d9e0b8853e9ecb0c6c1ab4f6386360dfa7b0c5290b6d3d7e05480289ebb15342354f5b8e623c5a7abc5e10e2a3d5a7acc63d04253d4e3988f531c193cd6413882d117221dc3ec88751e6a070275ec5251d791f8e41887e29eaf0f8c3b94f559142204a7a9ce231e2d3b9e77381c09ea3209c41688b910ee1f6443a81c10b1e17c2789c3cd1e263c6a771cee3116d3d3e164836c9e573cac3ec4f4d8e961d243124f238a521d2437147e18fc23c8c2044f4b8bd21d341fb878a9e9314942ea853e9e8f149429f4f45885a14ea7a1c50b091a12fa7a0c82d1de2070a79fc6370d6d3cf6292853a9e7721dc43a4f39834606da79bc5e301da071279ac5490be11f4e29187d29e670c6c1d94f318e6a1d62797c30f1b993cb618d83b69def178477b4f2b917221b277bc5f110da22e43ec88b71ded3be62e68ef89e5321dc3ea81b69e4f101c792c8751e4721dc4164f2190da3c7e45c88b69e3b0c6c1be4f1b8bc21c541e687729e3321b47074f178bc21c541f287729df30f4c77c4f158ee63c4e45b88b9104e101a788c7351e1f178c0be830f07ae0e8440f88af0fb60702786c44d09013c2e71c87589e1322bc4564f078bc60f140d281c09e0b22c442c85349e0721bc707485991422162780c5230ae214d477fce411c1d3bf62f087311dbe1dcc4568efb915e22ea77cc5e10e623b7c45688af0fb622ec77bc1c10aa21dca3e9c53510b222843e981b69deb1d642f88e399c7222b2779c6e50eb13bc643b87e09ddf38ec0db47d1915e1f42776c7291dd721d443b88a29dd30f2c70c8ee7880e3b963ec8ee39172209a770c1870e3a0df276fc7310eb13b760db81fd8fb222e43e7403d807a07f276dc5d5085a14f276cc0a70d7d3b5e33186610add3b5634a86ce9da7186c30f8157065d3b4605380d89d9f20043f24ecd8c6e19e2765c6390cf13b260f28313000a0802098c13101b13abe34780a705520a1a751c65b1d45038e05885b681bf037c00780e2898f197c34a84c704591b7e3478282845707cc36f83731d5e08aa12fc65b04be19e21b8c6570dbe0dc43c187209d8307cc7604ec78c8a1c12762c65b04be399a761c0af09c20404031856e9d8305541a78e6e9d7f10441844ebd8b9e14fa75dc0ad05093ae6306861b0d7112be25784bb0b6d3ade22784809d6b11440144eb38c2a183433c4eb183e6184c30d822d1d5f00641984ead83e6005c00f822d0c2a0cc2350c6830d413aae2bf856e9d53013c29c81749d4f1a2435b4ea5835e06b40144ea380ca08b2750c7870d9d1eee45487ba8f3f1e7c0054e9f80ca0a14309822c9d3b06b41db4e8b8caa3a2a74dc6430d6d225e44b88a91109111620e84b908893a6625b84ab0b6d200645388009d2f16c426148898d06193c43dc6a10c0e2224453887a9d2b2d7c3378ada9d2710742224e9180d615ba733c065045122460f68e668f5f1ebc44847ef914e1fba747c1ed00a2192410b47f38caa19e23d1c7a30fe53a3620f806709ca197422c4e8b8f0a1b3a744c6b50d1b1a2c34685b69d0f189401482250c4a00a438f8e8583220e02741c01f04f60cba740c1ed0c8e1b7410c8011065939fe36e87049ce7095c0f68e7d042a18243058e729cfb003400782290c260a1273dc65b0cf1201e34782848f4f1e9c4034e79883a014432484409cef1e143cd47cd883a014432484428f5705943d587cc9ceb1a3c35c48039152200a739c229098f005c14244c1898e168426047bf90d61efa738c7bd106f226441b4e6f8dba0cba736c1ed00a2192410a4e6b911a1fa644c87e89cd31a6405982869ccf191c36e832f00220862732c0ad0d7f1a5414246bb8d76182c35f4e638f82398645c87d88213154c3ee88a110c1041e08380170211397e36e834d0e11397672f8e5d13da13cc4f84e5f93d22f6c27b8bdc9cbb140427d8be89cb709c4135863d0ced396633b82650c6e0ae272bc0b30b6d395636e86390e05394e05785b69ca31c44395867f8816227c450882a8cfb19fc304867c9c9f0bac5914e4d8bca14942be856e9c971794284848d09d1392606d85d103c538b62f38e2c9c8f1a543684e458d2e0a12349c7510e9e1892241ce21039e06a60d4802888fb120c2ac847c8d231a4c34885b69c87161c0ce4e4190de215e45788569c7f06d442c88a10fa538f62e081b50bde38ee3e88e39915e21ba71bc391080938d60f681ef04dd38ce0b8819c9c63179c226848d0a0e13a2717c5e50a1a38b622684ec9c5711342f2850d09d138a63a3876c997b32f4663823f19951b5634a82888da71b5430986d29c4f178c0d2873b038638963b98e238fc221dc46043b583460e821d9c3b50b6a0eca710c189034e073a70fc6c90209387631c86769c370e4420346a78d4e1ab43124e198bc606847084e178d521abc3124e15861e0daa709c30f069138461e58e0c9c1f17742b885bb0be138360be81c09c1716f428184a48153029405485b69c1305541964e0783ca07f2702c04701b5) (ReplayFast.packedGroup 6 0x3a8a75dc1f11d75399e0f78e669db307c476c4e5f8c8e397a737c1f31cdd22461a688909d030d3474050198cbe391a722c1f11c891b560f886d4843307b410c421783da085a21ec41d0879110e20e84428dc714a437141598a560562109c1ed042508560f68214842307b4108422d83de08b2140c1f1050108a60f78228844f07bc11345438a4a150a29ec5250a7915062928540892f108424b443f883a10fa220c41d088113a62f384e888b3107c22c428983e20a22141c1f105050a1e0f88286850b07c414244eb8bce13aa273c5e709cd13b62f384ec89df179c277478b8bd21e2a197c1f3065d0cc60f98330865b07cc196432b83e60caa704c1f31c113ebe1f98fae9e471c5c7914eaf83e23aba762c1ef1d8939a60f88e689ce70a847394e218bd63882236c50108d9073e2f581ce889f113c2b75017837e16642685015889a143c2405013891a130a6afc5250df6357a808c5e7089a15ba807c3e31cc940361a283471ae1402e2978c789e0b1bc478250098b9a3ce2801c6f12005401e0d08f52909321dc4244f058a461734782500590b622ca33dc63d0cf53c163ac81611e091f6645c87d91edd400e2e68fd68be317742f8500183423dba7ffc38d0e261ca27fec7351de93fee2e8850909793fe644e87249fef17b43cc4f5983da3d621b4cb2306d23fdc3c68b3a9fef26b45684ff59dc6102a7f9c15b1e8d0da65918ad1072a2c8c1b48f8f16813fc6337872a86d30da458f4fef904e10223a2c7450e8618927f6c50b09793fae2d285b50ed920fe450883e8faf20c43eb4fe589e62cc27c7c5e10e763e3a77dc72b113622de45c85e1116e1dca402c89910090f6639d85e107b21c543b9481f8e2a3f947d58efb103d3fa62e0873b1fcf068c1ef8ef79dee15242a38e249fcb1cec1ec8f688353069c0d44fe38af21cec1ef8ef69fc30e34389872a88db19bc039842508d932f62c08cbc9f571cec2f08faa8a67148c2994fb18e221cec7d84b17817e06e229dc53b1e8a10cc35c4369962e1e341b48b409f1b178c7c64f9f8b5615ba596c7d110510da658b83691646178c56883d303ba3f0c59685490a8e3e7c45c88271fc12cb656881a11f860f4c2f183950e2239447f0866f104e26f459688b90fb222dc0e1877701ca03bc3608e2f166d204e3ee88a110263ef27f0c39508153f7e3378b2c9fbb212c3e04fa58b963e923e9c5c70fa53f6e0f683549fb31d9c2604fd782c21f4a7eac161036d3f4e2d2876c9f930d547e483569fa30cfc0db4b17962e2cea7e7c8090f53002c43587a8962b0fd458a4cbd8dfe32f27e6c1af0d7f07c435f453f8a4a175c29f4b1786d22c8c5688875872a0f3c43a49af935e02fc58b4e0d8bc60f947064fcb8a46056c29a4fc9809a08527e3c15b016e06d27b7c5e31edd0da61b481d51519216e43b885a8f8b20c43e2484b9172212a7e2c7471e593f0e17c89bc9f8300fc06c480783e2201a7dfc59b0b1a06da7ddc5230aea058437785c70a693d162928f449f7302fc27b81269db7149476d446b8cde15ec039844909f611aa7bcc8791ecf20bc2064f258bba3db47928e1a90eb0bb44d9436986d221d45464b1586363b824d9c5dd1ef121d63a383f703560edc0f98881136621d45688b151631357e219853a90eb26cc3a383f703560edc0f9888110e92c561c482ed07920c0c6d848758bba3db443a8877105a2b441ca82ed08160f2458d49b38e8e06ac1fb83b703e626cc440c71d11023d2a4d9c3f70bd207443a381ab0772060c0e780ad076e07cc5688b151d3e0e344d98ad106020bbc10e8d7e997b14942eb8f66964b360c12a8cbc86d32b441b48b25167a26b61ca85dd1eda21d443b882d05da10321b4cad116463eec1b483d10bc22a2c7b6887510ee20b4408c3951f710da62f0874703560edc1dc81f3061a0da47d7831b07a202b45688395102204d409b828519a636c43058613048a08e41098e671abd20465688811105a21dc43a8f6d13760be41808db690230e5470d840b05f226b21b4c3d115a20e5438885e103a23efc4dd8b1905f2102c41388b9102208741b44fbf872a15e47b6886d10ea22e443b8811105a228c205872b05f208ec1b489ae9f7b08741b64fbb877e1784568839505da102c416887710ea3db459d4f799ef23db27dcc2ed08151ffe44a87fe9dcf178c77348ad8a4a3d9a1bdc37b11593d062f182f101da3d042044fb79e1220a2440c74d07ea06ac4408fae9f6b0f7c712c5e11c493ece7c287289e2b178478a4fb18af217742e085f110da22e445b8faa82e71cc47d6416b82e605ac0144faf8bd6063c0d581ce9f5b1bac77a4fab87ba1dca7d4c56b0ad20df27d3c5d70ed93e9605f81b49f4712342db4fa182d200a2776c5791c1e1bbc7764e658bba16fc3988e649f3f1f6445b81c10b361dca7cec1610b8e1bbc3e9437b915e22721bcc3790ada0dea7cdc7d510ee22ca7ccc7351f2f1bac3ac4f5d9eba1c92712ce2503813e562d185a5076d3e4e29186e90a693e463c683fc9f1f1c441e38f149f1b0704772cee508153e2e77184089f130fd478e4f87879e101a7c2c85711393e0e1c886ef0e513bf63888efc9deb17742bc85bf1de93e06457881e9eff148c21285309efb22e4408485f9172217c2a94f7b8e2e1c6c3124f799e4a102a78bc59b1e2d14fe2c0853e905f)) (q (ReplayFast.packedGroup 6 0x44a6146829919ed449e1498cf8a243359c8908d62a24b0a3414d8da4a2470a546df5121851e33ca88fc04d223b191c10c46598b1a17c232bc6590cae15ba88dc5bb0a69440688085eea233190c158821893971bbc4e54eeb8e523bac2f751178e221c4c5c84e45876e39141d95115801e0a12889c2a9100d44462c7858d1c49443e17d82baa21b09f4312480f90b6203a885c1a30b9a06e2884c5c10af242aa883c3cb02fa227c20351058b8221dc71d909aa1db43b423c510387d20c6c7ca4f3782fa3cda880c8b710d939067208fba9e071f4478150ff8a0602fc44a50fd8dd21ca287dc65b045943e67428f090fb543de076887ea1eb3c243ac40b9817e02e4215883b001543ce02480d8a19302b4014486b815a21aa3a8c3ef0ea11f663ec886c9f9b0c6c3a690c90e3a0ecc7e6878a9d371a3c74d50f1a09a21b2877c5030a0a2c9a876c0451d2543ae21085b6a1d3191c38150e78b7617ba872cf2b1c1d438e7118776a01f1c5480750e19cc241f286fc56d039d437632a86390c493cde1f08f36a1b71a6405982849e3b15742ad83e91e3943660d290d787b6070a78bc8151eaa3bc445e8f16a1ab06ac7e250d38e221ca2868c7111f55433e33986750c49433631f90cb8d121892864c31b218f1d341db507b81de41ec26950c581de06fa861c6cb0d921892860c641088138360d08e0ca17f06840e050bd88b215ba7a8c17d1ea13e167c28724904b1cd441250bb8f9e39844259081a10206fa85cc0ed038542de73081c2a16b18e470e86150e09208e1d08823116942ce24884c4a16317042bc90a8a15f1f8c45250ada13642ae71d85f0a153228c853cf3b0be11b6e36d8704a14b0e1c39450a38e9a1e2a850c5690901427e0a584eaa13b11342734fd78fa23c247eb509b834206da84cc4871049425e2d984c2a12b112472c50938b7615c427f84252041408e8118534a123110c32084c2a11f01941165067a0ce1db27aec0730cde3d72846cf2b0bdd422e0cf81ce8dc70c9c37150898ab215ac0ce50878c923a4a842c7131dd939561a98e5506b9420e4288872a103153c268507f89ea396283ec3d7034a407283dc599037d41e6226851ca0ef1a2435c50758fa206d2831c1a120c541ce2d8876ca0e303bc43f506f80961102370c6e11c111d568028754a0db20fc234506b81da0492834c42302b614f2833c5b10989419638e83f90f15418e07681be9ea306947a8506190a21f7a82fc7450b6d3f2e3728fcaa0bb1544394505b897a012c22150598b32129282bc04701b1415624786249f673eec3778fb2a0a71a9c24784bca0a31c6418f86e2a09f165c3b8504d9cc23c7c78bcf171c19412e3728f468ea306ac18d8faf076e0ecc3a88ebaa093219c44250478356073a822c6150e053ed60c58fb4914f02b435f484f8fba213c45350438e7641063888772a07f1b1c3bb4ff38dca3fca81ec44d09d140ee3a0879aa07310948175037892212fa732c7111cc940d622484d0a06718fc35b48af832222ba7ecce11085a3f62818ce6110da17c2817c5bb0dd2383c816ce410a6140ae2e085f1034221b4814ce61037d409e0fe81bea04b3c842f8502390ae21bc2f850218a66215c80fc86f0bdd16762ce88c0a02f1c447f1c7310ee53f5e7df87589f870fd43cb4fb5863a05627b6c64508813dae360870d891a139a383c70d0c1a1c1a7a8c73b07ae389279ac59909a106260c481589e030efc0e74e9f8f52181a742c5cd1e613a0e1108e848f8f1e7c3e34e7d80a2192410c4e59890e133a727c31b06f11e8606287a10f7938f60ad8f489c670104022853c9c4f0644709c0610add22e60268540915f062c01448a99cb219f2453c5df202d14ee292853a9143171c7eb489f8bba3d4244cc5dd1e69120e2f58482912b177471e4893834a3f8a236c57308d9222e2dd8f00910f15e47b54883870a384a43fc3df1c4d18d61798fc2807b18d401e487d8b9a3b7a43bc5dd1ed921ae0f88e9e8d4318a435046df83e21b7a263c1f1098d21a60108e8290630bc472745f583e239f218bc5811c65070e2f181c2862b17742fa41eb83d60c5a189c1eb062909e60f5831283d307a413c442b883210aa0fdc1e503f508060f2820089a3177c26845358a4614d2298c5230a6117ce2ee85f28ee717843b941c78bc6071a0dfc5e3037d07162f181c48eeb17843ba47718bc21dc23bcc5e10ef1135e2ef84d689ab177c26a44cf8bbe133a269c5df09a507fe0f281fe83f307940fc48239062208a2cec8770b391f5643b87d48f4322643d047cb91321f2a3dac8990f69218e4548862906b22a441a47c991521f223f3c8a90fcd219e454888a908f225442347c3912a1f0a329c8a10ca51eb645087ac90c3228444f4841915e2102422c8af10892036457880c904b22e4430481d917220723fdc8b90ff5122e412848a90cb2094443483b904a20ea3dbc86b0f6d206644988188f3f229c3cf46539106194a303c87f0c0d218e43e86068b3b21a42ce486190ca1672420c8670b39154e43185528f5b21842a9448b9082122a005c7ad00151e963d2800a8f431e84005421f8e221cec0d28fb483cf079c10f501d82fa07062f181c08bdf17742f7501b874e0a0c30d82811e8b007c1974e118afe17547a247778bc21dda6afc5e31c2119862eb8d5e845719841154ea383de) (ReplayFast.packedGroup 6 0xf3c7a051238c721fca63ac34518e9426e1469122a05f15c4817448b8b82426a20dc41b09153be60d08ef8873f19141cf517b814e45ea86ac0ad050107961f990d4807b079401e50218ae216ec810475f8afa1d7a88fc351223d19862bf8660a4571cec1e390409e470c8c7914ee987163ba2912c5751e0948260b0922490430e844108f811de222ec90447e18fc2070a89ec4ed09d6115489e51eb8636082c10491ea9d571494755522989be1b427c4c71d1f11211e0c38095062d12a628184a9108e439a782d0030b363c12913c1ab0bd61d1c2ec85b6a44b16ec2b890aca447121c8c55221850a0ee290fcdd91bf60d0c6bd521d8c2e183c33c521b92ce1a7c48e4ffb883a10847fd52138afa173c79e45118842187420f86170a22484a90cc41d0842174428b84bca42f107420f86170c1e160c28c847908f6024c33c5215883a188430785810a7a3cf40b887048eab1ba43aa51ffa3fe257a909c6cf09cd484636784eea41f098c10a520d8d8e2612905c41d083e161c23f5209834a481e1ef8773240b15440e05203875616da900d17f056947d62f48527083e21ce38e91f4908f211c43951ff883a107c04891fd8b0e11ea8fdc5bb22c6439a8fcc2651f9147de13291c6a3eb061c2b751f38fa22c5a8f8c18f070147be10182fb04e547b64b78961084a25e28f5c3790442088c7528693076d47a61018354a3cf03dc24a84e88eab17143aa85348ebf173c29e439f8a72110a1cec39f0b360e723abc7570b1a1d7a4dcc5e70bca26e48f38b3509f62caa8f3c4fd0a0a2ca24dcc5e70bca26ec4dc84f9136947960d08ef6a3c717cc79581c2a07f1f8c461903ea3c30d7431f83530dba1c0a889cc4b2382029c88991cc989731b46258c62888b012c3208444a3bf187414251dd87b62a3a8edc34b076d47661408283001e472a8ebc285077547560f981f10775474e0539112a3a31a6c31251cf88163b8c3bb4c4b851a312a8e6cc9918da0a6c625516d809245b28e5c60b042947260538280a38f18f48e2c0490429470e09b8106a383309c625829918d946fe3da87f4a37b023c0f151bb8c7a099c7dac04304293b3e18d83fe98d30dbc1aa4c5b80f231663db87ea988f184c35c4c43930e263c4cc9111132531066208c69188608cc62c4c41988e31041218c5a988f08dc1188c46840309e476782009e5b197c1134c1382ce3ed2607c5a90b4e3cb2606cc51181a304c63482330492303a606cc51045e310c6238237049e31048db8c0c982708bc1188243048a316c8db8c12981f08bc6288c59236e303a8dcc05f045146de02f865b045146d6087805700e946ce8d98a8107c22baa8d9c3e707c629d27a8c7151ea146c6114801d0c493bde3988ef6844b08941bf51af87fa0df27f3c5cd0e6a3f9a8d6c25d00be46ae32f8228a35301640f351a78bd217943cd51378c5e193c89b81faa34b193c33851a38ea61e528d0c6ab0c49467e05686d4a33b06842e081b4a3371c4443f51998af20c52873c57121cd465e32f8e66990b00dc0fc410b815a01940854c5198a232146348247188d31d61a08d7c98a3314463a824b18853146121825118a146561ee83e7150d464e0188e06a32301ac03284e8a31f18cc8c78e6b0d45463e01b8e06a31b20ec3dc518b889213e426851898dba0cb25eecbdd17b613e45f44bdd89ea13fc5ee505f8bb2417a23bc4770c76011422151878aee13e42f751858aee0c52444c6291111460e0329144899f22fc46088511e76133c2a285ee9e4f170479385f0a30333e46b3829f1b7d45fe1418289014e0aea8bec68f0c860a9c35c517b854a012407051798bae176474951778026008406c5175828e14727efcda31af20a346de4d119af2344414c8dbc9b0b3f7c56842d19b2e37341688d84a11b0d740aa833085270a4c8468cf7052a33ca846c29721190a4e6898d7b052636920e4c1c9015604028b9c023002a03828b8c20b0dfa0d528b7cdb71aea0a6c6f6516d8c8608528b5c00303d128964be895f09fe259a4d7c9af144945a63e28878a233191c109508d853e358a6e5c049042135ae84681be9a030a34148828f1ad6372c88c8d00a2cf02a482b51658fa206ca8b1ce3b0371407e3e8901ea2c31a54141515f810a00a28aec0a9227603627cec5751f39456e3218212a11f011c0ba41bb8cbe423a0d9c1b30b1e06ea8acc5790be1455e269858b0bdd45560ad8edaa2a716f42f751518ec216da8a7c0ff01fa00a28a6c0a701b5452e0268542a2930134028853ca28f182c3685145845a1c6c32f878aa22305f4389857907ca4444878d0f10be116463ef88510fba178c07784490f5a164426850758fb602fc2e59074a28718fc38251418e0a191429e50e38b4616941dc474587ca438c70646db8e8a1b6a89fc51f1db6147289ec49500513b6e2bf8edaa277011c025853c8dc30ee437083b29b2709dc6c951198092446289cc0a3020944de33888650fd944d63ec8e0ea2670fac0d583b68ad715742b5847ea1cb439480e51318c361c22378c6f11115408e2dd90228313069c0c44f11834a3c4205cc0bb017144ae24384d29f6715d47d9480f901e44ac83e512f8e8e0eda896c1ad0659203e0be880ea2573bc440a51298dd63ff2407c3d71c290d2629a880f0691449e34f875a96cb1bac3748b64a243448489491271b21))) (q (q (ReplayFast.packedGroup 6 0x4dde1768b08a397172c06181b8912f012405382a523960a12379c6f3112e19c29bac7a907460e7440493738e7a07aa97bd2f7038520860d28820a6e317149b7c6e91e61497e92f84068f57053c3d5536d8af24d4c43c882f25d321b47be8e6125d14dae38084370a854916246850b098518d631a924513551eae3d58808a6d30bdc20453678ede4cfa9b2c0bd03714d8e0328100a6c344ec06d535f81ea2982029c4351c6644ec8a48052a12b13cc84a535d8af24d4a7c9c5c51f254d6e3378726a6b3056c88253558e6a3edc3ac506d85e2272240ad06d10e10dae389817d06d6205479d8ef126a94d5e97a889b1146398479d93559abe163c2f853538b7e17c2775c5791dd542de85b8826a6a31bbc393534f879e492a7b3cf6711494d36417885ca4971bac1c884071056218482e924b0b1e3b9a82ec54920b9497e92f8ee6a69717a438e818721464d2626d856e9d8f14f47638f46a5d31c4c1c592e8a68f0f3c2045345879e070a9a1cf9b037142ee0778487217606e292fc82b0a92497a9a0c3cf1e494cfe2008796a67b06847a0533b88124ce616083a2a66f10043ce53338aea1bbc9995335884611f2999c1a111414cc6200932f8bda1e72996c3c51c354cae1ca82f908154ba61e5817d25d14ca61ca839115b94c9e2129322a6230f4c98849cf938a0e1c4e7532596fa0e1c5ad53238aea170c29852b3830a4aca988c711116e15249844b65a6222d945b5444f8e3e113a990c39507162b9206ec2a501b94c7e07683e724754c76719819ca6371c741fa90a2a633061c0ce5317889a143c3965315830e4c4e04a8e42a6230ccc5b286ef17f94bee37e86f70c49119e2bd85c3084a14c43918466a1db1134286858321da11e432292fb0ed94c3e1c88f8ea61b199c3728724a5fb39e497e8440a6170f4c17880ed081648ec41353098cfe1ca2983c3b9092f1a6424b530585e2049a981c1071a61181e30380390f513b96178838b02fa3b92980c31b23d1497e430905c854736bc1518d9a9d7b15f475e5235a46a497c5b752ff8b061134286847a9d6b107c75a52fd8c820ad2876c50d089a160c8769246a5f7190431b84788b3b121c2ce47bb8f761eca97cc66704dd4bde7318126a5eb1c4c1c58728a5e718dc33b408184060bf404052f185d22cea977c2ed16054bb637487589d9f0eec76783b8a5d71c6c3c5501787ce405a974c1c506da0b1c20552e78df63d1a716c50f1c594b9613a82b2a5c7024c24052e1809249fa96fcd711b920cec6a8482390463cc296ec60f0c421c1291ad25f0dde2ffa390c6170c421c8491a52db8c1e185c33b52d98cae19da96bc26b1d4609ca908c617083e18742109210a5ab028c9694b9187c22e4294ac26325294b4e02e8100a5a311d42398273210f014484352cf887e10f473c80450c7609ca966c60b0c2619e2965c04d042d4b2678b83e506d54b1e0498270a58b013494352c384060d72846d08d06a94b060518100a57f055419752bd8e3e1c6470b52bb96a22db47a88b48a57311542b752b78afa3af47b6875ea56b02cc14452b388a23aaa040c081044209aa958c273219e4a9a957c80f17214ab678f9040a5574aac1ef83d717214aae5da83e516e54aa638890f6a54f09cc135865b1c394a96101910e9f2715d47c952a38d1e1ad2950c55b0aba0df294fc451011211fa94ec60b0c361c1294dc0ef09a14a66305861b0e0549a63899268a52f1cd43988af4a52b191c15591c483170de41c0818b065d496e136925b04e5155e2ab85b6a5271b7493152918c7e19042a1528f8c1a186c35a48258bc620925efc5750af62f7a946cf1115dd133e24384f50d8e133c3bb528b88a21202944c4f522a54a1e321821881bb029c06e528584f60ee2941ce8300514a062a784d6a4ff191c10b527d87ce0f6c5da527b9cc23cda93cc63f0e0549de1868356a4eb179c2268eaaa4e715e42de86ef205949c671c8f30a4df083415d504387be410a936c20304d949ae27a8bc8a4d31c445ca5267927624fc014507988fe41e423e51e7889a479a852c7132149499602f8096a05b13fc212902d0bdd498e3238704a4c313ac277844d0a41395e2f4874d1cae0ee292fc6e90dd62d9a92ec63f2401496e02f822ca4b33c7c7d551318c1644c292bc1ed06a527a627f89e8a4ab1bbc29a525384ee0e8a29dc57f0a75494634e86e50ed9493e1bd8726a49b06947a0524b880e3b9c414859b1e123e5a7dbcfb708114926006800f0201491e2c1850d1e193b9607683cf1dca0712922c63505ee2b42921c2f7081949062cd8f14a47f056c372830d06b548f638f84531c9922de38883d308163e34413859b116d48ee7308f1f0386166c8204b5d8bfa37525abcb5d0dd61ba45ab4b5d96ba1bbc5e75239840609aa91bcded1b4a0e6c6e75235883e149c2b7523394b219bc50f40cd819a034c0145231864205660c08158a4170614036490f83e607bc1bf48f39b7237042978d4a91e3024490e920a8e5b120423d863b1d2501fe29185c3108101f647888f30051000603e800100fd1c9e39385470e5920960d288248eab15d43aa490186ba0d4c36e833091ff23fc4808028921b24344878028a07b143c81e522f8e3a1c5c19651b183de46c289bc247226d463e14f918ea45b17048784f0f834a3c3a58bc5cb162d40e62bb90389e83) (ReplayFast.packedGroup 6 0x510e02b802d021e01e2a0ec0ad05110a7e14f941ca30706ac3a68f4b114e0ee20c6d145230606340e748ad8b0222b2029c57f00a505ae1f491eb06360ecc1bc835306aa088c110816b0e021be413f8624a3d70fa48f554419ba235f419a8ddca74b21b440e83a1061a0df2827c84b1e3e413a798c5cd0fa23c2480493a51e6150fe3e788ab20123a149d2c15b274945062c085d522823d2271cce0f1c723a12a1ec68f0d160ee2a1dc4e709d6115408054398d7e005c11451819aca35cc11d8d5c853f0a7c8c082991a250a7e14f829b19f150766bd941d230142f676b90bc86db1c541b654378d2e0a0a84cc5bd0a0617ca7eec5df0b7a42627c5cf8b24553ee624384f701e2134c7ee8fb8a8430f0c79351cf8e3a1e2a827c4d509a615348274f778d8e0f4417891ce837f13f48ab886d284206fa26bc1c50386153c2a885990b36135c7bb8778a86b00b431484a12867118c215543186de06eaa17c2a7250d22860d188a0a85b1a3c75d542ba0fa3cac9ae48878b82221aa14c6e91ff943a68748356a84f17042f854258dd23bd29f5c1a5078a070a8abc84b1cc24f72428c7df22ae21442a284d4837f17cc18a858b037d41862df85f29e6b13f479a886d20c1446e2b8911a82b306b40ac52b58ae24faa371c7190dc52f7e2bc8bde9d631a6495a4ead86de0e9c7568eb1051147ae0f691eaa2bb14948ae4f5d8af63d722c8c4fb0b2149c62df927126a51c2e1a686dd0e154a6e98f886ca40f069478f8e610e76481a902c65f1da938960be8e24a0c303bc27e9205062a163c2c585450386418494d5423815a4d8a0dfc549037d50862c785f2837f03bc0df84d2a0f703bc27e92050be60efc436878b1cc2212c360907aa30b14148c2520589fa17cc79a886c8eeb398478f87750eee166c902541f8c8e1c2aa0ec29d19e5506e43685f2a833013410c5417a23e4b143b65415882a3592a09c421083a1312693c7310eb533a6674811b1a4d504629585290659503e1c4840aa81b03d45c353c7a78e2efa712c7151c49502e79b8b94a6470074011841f020213a279ac84b1cc203bc0e281c30a9e3cd2982c2f113a549562bc9254a4a302542b551e7a6464944251510781da4c12287c50f23cd037602480dc8ad7161c2b5819c86d7441c1b5540984060d4aa03ce5504e550161e78810a06340c486b5403892202d2a00c6ad21854ee69dc86f70c4a1bf49dc50eb8a4e43aa9ffc2e9081143a68748352a6db4db45df53fd8cba1b429fdd3f500514fe626284c1091a147a9fbcdfb1b4e0a446e051af830e46ba9fac08526314db628289e4a6af16fc76f52e98a521c220acc32502b1495e0f99256913f021c72146f38a16162624684ea88bf1acc3b643cb8dde42921b5c57926ae0e2c1e5836b0dae05f444f840b26da1c4c2f192e90be2383c18a858f0b12357c3ee88611eaa1eb4395836d08be18ac328823b0de549562dd9254a0e71304261853920e54fce2df935327e338e43ad53ef878a492a9f6c3911ef14fae2dd8530a7d314ac2948330a7cf13f45c353e580de06727d1c5e71f454f8e27e80ef2103212c730859b0b2e420221cc4390a794f6e20a8272a0f74f6c83d53e18ce210ac41a8884a0f713f483d53dd81de4f729efc1151a554f7683d93db8a9e135286bc1a521ad4276246850721394f660379318a4f749ec43653c983860b8c3ff87de9ec318943498f60a2af1f7c730885110da455a86bc0ed21ad205627c8815230d1f663ec85eea33b39045ad50ad8b8242b2855d3c911753e162e090ab233914d67c28534a7af114c2b74e419c82383a9eac66f07261caa9e9c6570cf14f46027847a899f16f426753cf90de1f442454fbd8e260e347de53cd8d6603549c653cb8dca434a829c44901ea1352049c5d90a2a024c708842d0dea11f43399053219d4f267c083a2a78f13e45e44f159e2a4eb4203415582aa4f160268174a6770684915873b10fe22ec4618f81105e4cea1cfc04f073d4f0e44c8408a783192422152af976a4abc5b653bf8bda1e6a9dec15b1e713db629e8f6d1e8d119e27f8466a1532c543cd50a7a14e20b277dc7111df61cac2c690a89df71c4477d52458bb203543599244a777013410853b9a0a24ede353876ca463059c91853b5a6662da232cc5790cb14ece0be83cb03894ec62c3816f00a521d643a8ada8cb3209c4168f1f1e76196226fc1870e3a0fd41c190a30bd21d1c29285d70b0247d42b78ea50cba116426f85b6a75f1c44776438383e607bc1c153ad90521f447df53ab9132101a9d4ce19274f3cac43b53a58dca3af29d1c6f50dc5441e1c88579220d4e86861878aa73f0f3c9af81c4a73b07cc0f883b29f4f1bfc7d3539b9f121e6a9ccc6eb272f218485253958af21f649a9539387ce070a7dec17d07c23ef29c8c6410c7e3cf29c7c6eb2149204e0be83e110263dba0dfc8530fc606fa9c6c20305fa0aea9c5c6e50a814e265f1866f16054e1e5cf84f917512f865f084f917ed228e87a88a2a6b70e4c9ad5385885e3dec2b750f59e764d727adcf5b21ea22ea9c1c05d00510b763ed87df1f021ffc1ce82dd061a086c1bf50fd8aea43f21bdc5c50dd24bd41bd8f30a70310249bfcb2d03714df608881b88cb319648205231835a48c2848d091097d4dee2e381b7165a10229bcc2f113f93e361e5817d1f19)) (q (ReplayFast.packedGroup 6 0x274c5c18e5f01da3d748c78d1a88cf1d043a68b9316ea119c3a08b930e5e168c45694251711119e3728ffc886b2d2c21a879f0e821d34233479f8f160fb43c7846796ea44a45c9443596963e1c52285c10af2509c43787d1034206e405b8f091c822e242c085250d8217a43758fad0eae165c34e814d03b6274c07680bf20562e140bb85d5091a4d24261414d948a509c436884b170e5034940902a81ef2914a50935c81332a94a518b7d148a2a942e081a1127a24e404c8b93079e21dc792886d11322d2c7308811197a42fc5738b8902ee4c4c5c181a110ee21b473081c301e642fc0bd81790a9e42e4438883f10de215c3e885c11132441420384090372057c23382e90f4102665be8aa501320f3c5be8a451c1e21b47308879105e17040d0886f0fa206e407b89d3036e05740af857120062d2c49e8939081242fc0e182e702ee05ec04d879f0fca1ec417682e915ce01d458d8c85011e4c4c10186e9254e32ea07bd33d148902665be8a45154a068404c8f4113a502661e78b890b0229142e081a11276226420482e701321f6c73087d110da06e4a139061016e15dc2788b83206e02445c29089033a053427a847b030a06045c3843501ee499a04cca450b82068444c84071712160449e8939217e070c0bb854902f205ec9a9819d10de023c3e88ae7036e06e41c7803501361f1c0b2403b8bda2a9401d8b890132078c04c89d30e2e156c52281a1103638e465e8b9326ba21c441f886110de3c243e88a450b8206e405b80bf017a2e1458d8f491db61b945c187570a0a3d7434e92a515cd38e652281a11c723e1e3c78b929c7329142e0875326ba450443791f31709206e522815b0f1e2e4c9e7935c8133156c2b6870f0132076c5be40998af2291443b887110f221844178ff11f0e0e440ce8171169500ee2bc870f0ada156ca528b930dd24d74811887102b621840ce803b13a6076c7f88b7c8077156c2b68579148a2a942f694a517261ba4811815b0e1e4d74438886121fa067439281a120062d2c71c8b7524621d3443c87c5107e21b4730815d205e00ec21185230bc624f449c810d293e078c20094a7170614147ae845d15ce0e5c42f80850116206c0bd926701321ea2a53c55b0ada06740378667246215a4522893b127e4c4c23c947915ce13c458d8251025702f409554a58bda2a94a52810d0f1e078aa52c5790e1e15b42ad8a4513a6076c5be887710e221847f8819d29474d6452254a190de1f442e081a102b606da7f8c091011e2e0c57383951fe142e61e790b8a93f29140d083bf217152761e884cea937147439650678bb21acc83352478f1a491c3694e7f8c8e0ecc1a68e7ea7a718f49e952cb8c8e4b2a1bcc1f303de0de2a19c62d286552660d5874d07ee0ee2975c7110eed089e1138f2d25d5525e2ea842d097952561e193fe81c739a434780e3050d3e360d08f8c9e270e2c789548f814a036aa45d48f29152a6654a84251531524e294832e8c6b18d45918af705ea2792a45d48b153d52460578104a91f1bac3778ac2a91b186c198483b9e9a4e8203bc83b0f7201da738c67d1b8d032673880c8a9171ba454c48738bd221ca709c1851c2552263c1856ea90f4a6481949cb939627d29fec56f0d224ff2a42c18703060fea4e5c6e913952cde3638b36a9070bc40d080ed0fc14f6605f8fa50246056c9ec5125891a1c34a1d855f035e3e8a84dd483224a426c6c854839ace35ec1488d62a00b1ba474290051f2552060fe8fd4a01b037c2ec80a89aa340346a8433d867a0ce41a18d6c867b35c419e8dc8a8ff31d4806d00d1bb951f617d91ef04da51ee02f9144a8f3021c046928580523a949424fd58b8e3f52a3bc4e5020d470e2ec86b31c513b260e591c284033b243fa81e9000600241004ec98fd220147645475830e0df2409c38d1025501e045816d0412501a777c15b1ddd4b960d1910b074602dc972547382ea067277dc7350769054636283cd0e2a15e41c587291df605444d95471870a101a732c5791cc9429e8538408a47f48fc742546f9cc2207499cd33927d53dd61c58f74a8db14242c4546b80d608a218cc38b063143d687a882c90471cd441150258af2409491550dfa1be1e2a7f7c3d30eea3fbaa34c5630aaa067240ac57708922052a33ce331ed9454e06880d700513f7627a91531fba21b2a32d39d0e9a1c741dc8e831d494a4694885431e8e12e42bf906ea8c71e1436951d18a4e14a42d585ad23a1126e24d846108555186239843c8d730a2c35c4dd185160c0a1a3c63d1cf50cee19d8d3d1afa0cfc6b6433b8676353c19e8d5686770d1c19d8dd08daf1b5c0f5403d806600f403c545f86c62002a2ec18f239e16d40e7545b82fa0712a2cc5871d6a00a4043847aa8af0f0c20450378122161c2ea842d1db614549d8847b02d23ad40679036a5931c549644163829e058aa2ac34f1c11514e31c87048363124c277415382a606c2a28c713102531660f681ef04d500f662c803ca89f1f4443785f29ad706842bc85c11ad551362bc902aa3c706848f1544b8a06030484c9169a2d2049a779cef31d7951263a68fa3091a158426184dd214520063f788012352180c0f540018c5a118c000918da31a10aaa23ce3b20115116295852502e9407e36e832a838f06940be83d7038d17262e480bf203e442a965c3512595) (ReplayFast.packedGroup 6 0x1c2a893c1cb25a53c8639d90411e4245627e4cfdb1f9143ee13590fb04e52cde1168e5a899f0f8c26747ad83aa2cfc3c98a8d0f5a2cdc01d8ee516453ad636080e528d92cde0ee89bc8f5b2cfc59b87ac8863120423e84311d6908ce1198db295cf1bdc57348218e762082892c71107223c5259bcb3f03ba2cda883ce2308e12cde51681d5137a1e4c59185d3151a0bc42ca83d10b0a068498f80ed08e21f043e787e327b2230c97590410d822cdc3978b1f1666142489251018b6612f287ec2f128ad43be38c832706f938ee71d9098903702fc40d90989e3305c42a04b87970e3c6285ed29b284d3e2e2bc817d1f153f361f68fcc9f1703b48154ee78be21524783436d82fa3c5c1b640f78a0202fc07b4b4183423b9a3d6c78d168116561e38f8a8b2316443d6859521893a468a4911c936f3a4485e49b5a1de26dc27f89b4a177068424581fd038138ee71d8b16a16f1b74a2a5061a3f20d52702c0a31c091f662e081a10fb1414617f92c6a08f02fc97b50239b16091c6bf50038a2a130a7f8c1a528a13f960d090029e5f42dc20244358b9610d2595c3c11e5d2c9e59384f91fc92c9e59584f5164d3ee617886c71f7107360e680ab1f3f50ec083449b8c7641ba08bc7b100e901de02b80330c62118424d811700ed3e6e2c08f3c9f0f053ca2f4b7d8baa2df27bcc01701b104c605181309cc7010c9074e39805a1274a194e1f93da030c4ca4d1b8ece319265dc98d0dd6265a632c28b0d75315e14580de972b39b42a04b939f322e367cd9008971305c475e4b8787a61dd25c2c5c1034602f48b185f29707068c9d24b7d80a2452a5bac1e30306411a5a5c71d0701135622484fb09a9162e2bc87110b2e162c8804b1b98ce31941b18c5695cf1d0c8284aa58b9a449a095c2eb025529162e080bd05ee1f1a4e9c38b07920bc44d9493da2b24964436493b85d2103249cc6e92045206e8b2886e8fcb056c0d947a18ba2142425f477989f640d23b9c6c70ef11d5e2eb85b686b31f3c3e88f1f10de1dcc2a385f080770d643ab803b0f3f10043cd47578eae07744e9475783aa2a94522803b172a0d641e9948286b32df41ac81df17191346045819c88e303b49c9435996fa05360ed89d3148a170401d8b950af217c4436931f03a62a92022c6b3056d00ee01d804503a62df2094c877072a3de2022c03b0f3e29140a68b8d0b82134427885f310de1f4401d8183021a04a45ba81a31e7206e40ad80bd017e2c6c5c287570e8201140ce85d90d6629145c685c10fa206e405b88570b0e16049fc87a117110116522814d171a17040948b7509a213c42f9886f0fa2068c0dc80bf170a1d5c2ec80bd16361acc3a08f3902b6043401d80450eae29140a68b8d0b8204a45ba84d109e217cc43787d1034606e405f8b850bb202f458d86b30e8202dc79c815b021a00ec0c1876d08e21b943878eeb072a0e445738b4b2626022c65e86fd08864fe2022ca45171a17045ba81a3037202dc2aa85870b02147c9fc8b891f4601142218fd5034e4f04306864516960cc41ac44718eae29140a68b8d0b8204a45ba84d109e217cc43787d1034606e405f8b850bb202f458d86b30e8202dc08688570076060c2f4876d0dca1f945a58cbd17124ad421193f9098a11c47cf47e58bb21d045228b8d0b8213c42f9886f0fa23ce40ad8879105e24ec49f81611c362e241df853d086e1bd49d0913e8eaf053499b4129821a4c1401d818307ee411c07281ab021a29140a68b8d0b82134427885f310f21f1420087c7025202dc05e80bf00de2c6c5c2879d0e9a1acc2ec83b70eda512436e94551c86147a268ca45029a2e342e084d116ea1f9401d818307ee411c07281d113a61d5c98287c68fcb00ec0e889d303060fdc82381ab127624fc28293e7170603f407f87e50a062e123f2c44d0b0e17a4246909d1c3e1e0436590110b3e14ac7b08029085e023423d47c7a2d217ca3abc03b030613445ba83f7208e07440a68b8d08021e744e98a45017e2e1405e8b1b016e1d341fb81ab080224ec49f86b30bb238a4a4c83b7031a4c1426094490c8a09f405686dd27ce04147bd86251b760174851865506120a8413744d1948a05345c685c10076068c3ab8b930e8221dc43787d110ae06e4268858117121e7c05b8a45017a02fc58d8b850d66176426087a18eda108c37292b489a329140a68b8d0b8221dc43787d1034606e405b8879105e21b4425803b030617a449d893f0f422e142ec81d113a602f458d86b3098613042d584850b66123c2468b8727ce1f1c8c584d11706111c9c247c781ca04440e783bf08111e8652285c1037202fc3cfc1d113a51d5e0a6840108cf1d4c3ce414d83aa00ea07bd0b91cc6441a01dc03b154a03dc0a68b7c886b068405f84f721750536522933d13a500ee01d81dd171903de01d87911719026686b81fd221500ee552803b01323e1c21a8467148a17040d0893b127e05349ae80f710da21bc73087d103b6274c83d90d7170e2dd41f68f230f160d74861820f26ca2c6a0a6c4350af2119c49d893f0dca3ff45ba83ed0f161b040a687010df2430c5c381bf03b6274a399c20328f905365228b89205e108c360935d10e220fc430886f1e121f443728ffd16ea17040d08ef503721d5c2cb8733016e1a74250814d170a123426084c509e2137428585071f2a)))) (q (q (q (ReplayFast.packedGroup 6 0xec40691f51df22612081c4d70206077c3ca48518c3a188401186170c1e0fa47279103063648541d9870323620c6c8f482848207076c47c888910ee21c4430886d1cc217042bc837b0e9a05440d084d7037a25c4011801d0206231c4658e4110a223744fa938f26922332428c87710da39842e081a101de41ec86288510e3a05f44a048cb919641ec862871d02fa247a463c87710da39840d08b1511b243140be803a918b1b943748f1913e922260ef897c90a30ccc37592dd1a6d1e66478897e8b3b080c72a45178c3a183c28b441792d2388c20b44d789ae16743c6897c8d9b2c549a48925266625ca2cec4d702a206f44b8861d0046185c00e86cd12fa17f43ad895f03ba040c3cc88d901de214226bc4d706f605442f6879b12b623e41b5893f162a4d24496933312ed135e3c9897d0f1e05444b881db09ae238c90681be89af167426b479989f623620a8c90b03aa05443cc898112160dec0e9895312e2108429381d111ea234469d8151121607441bd81d312a61e644c08023003a1cc478988ff126d1e664858e5906f5054648581d302a11c861a5834d0a8516e6173926c82a3054448544cfa11606e20a8c15106f70dec4a641518bda259c0a887990947175c875415182a243ac7c7415192ce17b40a88798882f1b1c1e8877682a3259c2bc89710842149c9138151129e23b44a8895d25121c4443788571f7624840f284cf126505462108527244e1c842dc89670af20dec4b8841709461c4444488ef118a258c43b886d10de21c47be8f1f10ae21847dd892303ca24d497a8f1b079a1b9c39c81510eed2226388949d12e1128e2108527244e1d4c2bc8417118e25e44b788fd090e13d4944886d10de21c4425884510ae21847dd892f03ca250c389838b25ea1cac373858723da258425284a3212a030c444472192ce15e42f685eb12e23ee4390897912de4a2443788570bb623f47dd8fdd125d1c867dc896712e21c442f685eb002a009c011801d0bb63fdc816807d0e42079447383911dd940b67fb8711205a52744b1502d90ee21bc42b85eb1f7640b47ee8922a05b1c44a4e4ff78af217ac4a788ed12a24a2443788571f7624847eec1e50e43060c3904fb98842149c9138f8f9fee259e4b3932e9cb30fdc0d58023003a060c0e8925892cf1084293922712ce1d341fb81ab0c3a185c72c86d121bd39664b88579251221b442584f50842149c91385ed01ca488c89586c11e96156c4af841d083e396409c813508f5396628e875a91070c6c8744517a432220c28b4de78342070a69dc97f244e3ee44b24d218f22253a2a6d04f2835151e27a85bd0a8e15342f790831cb132ce0488e42991f09441258cb2824b21e43e2812490a3483469d44d781ea1b1c1f3885109ad2e360ad93e492d303d49c94517883a108428b85d1097d23fe0828fae8ee3148c2b88fdc86f70dec47c475b8b0e107420f847908f6025490e437b91fe17044b8837b0af21d6c3b888c11e7617bc8c384f123fe16723b8c78f0ee226123adc97111fe260c3ad896712d2260a3adc579083a4a243ad886e92d34e14a14897691ff25f40ef837a91e31ba44b9488381aa1ada3adcf090fa217040d1873522163f743ad84a1191d20364bb86e913051d7e1c5840a8b3b13f446c437b86f6256c2ce875f11f200540138023003a068c43b85c110da21bc43c8e610fa220bc0db831902b6203447881d1262623fc0bb8f06901b17040d1887710de1f440db815b0b0e024498c475f86f6167490b897c8b3b0dec4ad897112d21d7c4be88f90b8e068c29185df0a4e107c2c1880d10e62614441873b0b3a48aa406c03b07163e3c4c293cf03aa242a3afc8f912ee20343ce841d0ebe484c0ad86e5130624765c68e84910725f46908966901b0dec4ad89690afe10742eb853d1e7a1bfc372815b123a2614293841f0f1a21cc4418937101a20a418c491d923a3e3a441c527083e1e344398925110624da4b4c37b12b610746f388f910ee170443787d11e72056c4b48dfd0afe4bda6fecbdf13e925a62e0887710de1f4479c815b10f220bc784896921fa27d24b4c1a3083a15fc76d85410dca3a1446e8b1712d1379e4ad837b11f216ec293841f10ee409443c882f06322f7c471851b11992f7e43b8879144b20bc87e451b8b0e21ca1bdc37b274a146c2eb897d083a160447c853d034621dc2e08eee923b0e4465e892c8a370dec48e8a250a362f7c96d841d12be25f44bb89670b7610948168dfd0e46379a48ec97712be23e49d2895b06f625f40d185d912e213e443b91fb10f202dc41794130d66525448e53a58f3a0dee4ad93a50a4e107c4af857b0b0a1e3443991f3130600ec1bd8976a79f23e4293841f0b0a21cc9e0cee900754e964ad89852456230c41781dd21fa23629d0c81d0786494a9c2c5d524294d26293841f260b160443952f78bae14f2963c6e912a11dc639d87110d8e1dc2940c75f223e484a933c3f928b93fe63ac8f091ff1348620e80150842008c2e885130f2e12fc25e86b301b1347e6908d1f05aa34ea92cc105039d483e2b8902ca1d71d1c87551f98b0214f2875c5eb035643aa49cc579127147ce2e79214927b1c4449e4f198b023c628f2c3e723c941d60d09075217d45a68b485eea2cb0f145dc51638bae3cf28a5c14301bd450631f8624a27f1c743cd470b8c8e) (ReplayFast.packedGroup 6 0x3b3c2db81cd1d2605d436081fb16c2015451c81318342379c3ed87df0fc61f443e188c327b24bac4e640f78396103c00483ff07fa04dc0f18585000a03dc3a987470ece1eb418485ff014602b405582e31cbe0eea07bc1cb026e3b24002840f03c617f42fd8009077e04c437282e701ca09e45378a65038a295424c80f7038b170c0e283ad14b1071642a8e611e3e3f8c2a881c5141d09e62e5857317b209e455c8ac508124d341d645738b9615cc5df8601075a2f32300c8551cc2379c55945738ae63edc43e4573893203da098c1cb026e49247648005081e078c2fe85fb0dca00241ff85f90b0a0b9c0728131060e0c242ff80a3015e424430083bf0c0609e455e4009881e04dc0e581e30bfa17e42c28ec90f0615cc004460396f22e641fa8bc48c032f0407b8ef9157504c676481cb026e492420781e30bf217f400285fb0262103c09b8601061104c60988a29091a4242300c40f026e072c0f185fd0b0a00147648601020217fc03383ff14821e143864601839604dc7648005081e078c2fe85fb0bf2492405180af212229722ffc07b24924b4c9b1931904de080c0ba45fb86263afa2fbc56f0b6e019c0e445738bce16ac76145458942327a0e6c4e7039a09a2004c1370f0a0734764877f04d21e1409b81cb0bfa139c2d5800889c3182430586ce89b3127c65044958a0a2f6a21cc01d004604021d6c5731efd0b8e2078137060e072c15c942305c50dc694d8e0e867b3cac86b43138b0e025478642e3881e04dc1848307000a0ae449f826e84f306843f040f794da2fc456689fd17ca068407b42698bce157c27085b684033fd497541fb9aa231d469e83431aad07a619e944083cf2efc28089e480f7006400f81008013002424a81008013018c03385fb001101562928a9913362a542808c9e803718e438440098bce5222002c40f026e0c241328269060e3b240e581e30b0a00140ce856300c6072408080a3015a02bc15c863712e210e2002c973081e04dc0e5830904ca0c1c9248ec9000a028c05680ab015e0ae431b8971087216b44bc8ecf2889001620781370396064c4b981e30b0a3b14764898502e200142b089791ec60ffa002c1cb026e04040338973081e078c2c2830904d20c1c9248ec90bce15bc32b80050b4217dc2e88e4909ce1cb43c48ed51151001638783330202019c02a801d00360e64184826504d208bc183828b1d8a199c92482e7077e03941d687830f2e0dc41ff8753257a45c47148ae706be136433b86250dca259c273845b0e5a1a040cf86c1093207ec17181e70402001413c80090fea07a4001807b0f621ecc3f787e7235207e46ad40098f461ed48d4807b0062356a002c005001201ec8df81e8840320243d387b70fee45ac03d41e78a8a17fc65c8cc50402079c30087f110060c4a2ffc96f0fe2079c6588633040115166678cbf196a18cc35281e70f4622320fdc5ff0c0615141718653199e32d43528e6b03f5194e10083131972202c3d786a48a8b0b8c3f485ff03d2200417287fd10c2194c2a287248fd3180c2ff87f50ff21fa440287af23260c4c3ff48018006002403d87b10f6620043f3886723261ffe3528d6e85c74f2417187fd0ffe218445f8777158a15d439249858202019c00e801b00320c2413483072492179c0ba94451c9a173c32b89850f061e5c71492bd07fd261670e8ea925fd136600e801b0b62124c31286390ed90eb62f384d90a1214341d680db115125e62d5855f081e04dc0e581e312f23b224b9c40f026e072c0f18585061209941838ec907f60ff4a4289730abe16ac4bcc7850bfa139a4b9c71d0bce21cc808865700ce4bcc08080a3015a0ae221cc1e30bce25cc35585090ba210e4273943b0b6e1dfc22980211ec20ff24b9c1e30bce17e42db8e890e8e1d041fe49718d123a2a4b7c80310ce0c4c30086a492cf179ca1d86550b6e1a4475043ad875a480a4b1c2f113ed25860d590c692bf1ba499346a192b60bc446c464f8a2a26f2314c6290c9e1a84824867092bb0fdc8c14001806600022e4c5030b91254601691b4927f02b48934937830e2d2a499c5bd241d24961538e9a825b04b496a474f8db2514a21cc421087109863a782609247484408145118a22040a490c2ab23ed125e158916c816702cc24b491f9ff6040a47fc5c323cd23c62ec93b891c70de474344198ba643b205cc419017123762eb90728a6b15d429a48d187ea4d2a254c5bd0951232e2bd93d4918f05f49644889a5a24b3a371c1af1cad0f2e2ba83ca88734c8c08142618e324e8a0fec1fd162d092e87c907c848309848dc423f83424d9211dc1a50b7e4f0a11cc74f0dc508d62ea8438846708cc11a8b2504a2093c6614235846633046bf82531b1508ce1198235047208ec66a42358466331c1208db2846708dc11f823d199508c61198231230208dc11f8d68846708cc81182430496360a119cd5d1ab209446b04231846208d4119480d89ea27c23ccc2130422182c00782868d9b33b4678833919d5135e2e091e282cb0f1444c8877081221b44378e610fa24df49f541518722059205dc5c70176057c0da410389ae040c997815086f703d49a242f385e604a20a8c15109ae23e4081837b083a20344a9897f1dd224dc366898107a63be492586e50f323c64492480d82a2135c47c810312b6260c77491f30b0a)) (q (ReplayFast.packedGroup 6 0x16c46d782d703420f3c79786030bea374a16bc7410e9a1cbc55581a307860b5a1c7c385093e1d343a0872f0bfe2aac53f81a307860e3c17682d79ba61e1c6ed8daf0786374c2028005104e0b5c69545ff834217fa314c77f1ba517fe2ff83c50e961d3431486331ba61e1c6ed864f85860b3c6cd941d1a5518ce3a093288c5317fc3a093290c070f143978dd31e5e10143c388271bb60b5e40e82d7074517fe3a0874d0b622bcc1e782ed071e3cbc6e98daf0beb039407a80ed0f0e2eac84f89dc870b17d41c245f98566448459f45f58e824cc21c2c3850e9a1d041e181d517650e161c2849f07f2063c38e874103aa07444fc82f106fa1d043a68bb30e5e0c341da8f810a8b20a420443858efe127c1c281d50e821d343a4832b16562e3c1e18f24870b1d043a68b77070a0f246e944d9903a209a24fc74114d90d6e16d82d5048734bca0e8d9e83f314aca4941f5878a4d52098c509091a416c809405d89b215146514009a32a47745904007800e17fc0fa8c6103e214a4293855f0ac20024347805d03f204c4756866522820d72098c5290a4a04c41ad41f9991617fc1668c9a80eb0d743b391e080bb002431b85290a4a1ec4003835c8013090c003800900ba17fc17380b70b56167c15d81f9192e01d42628b33087b128464840758a4a10f424c849f00ea324a21ed18f0d06326a0fccc97048600241738007016e0aec19985f900ba07e43f687af0bfe07d46308603066618cc2928c9b192a30dc34186a5226e463c648845b093210f43058eba80eb18eca30405d800e3122004c299000e07d46308009051617fc62a942d0ca5001e03a85ff03ea31842af8561000e017414585f50f7d0176003824303ea318456882a7192e090c0038ad1041e01d402e85250a52193a02ec59f03ea3184121800715a20a9c3a985ff00ea02dc2d5852519363254314845b0f9a131464884a115f9001e02e87a30f7e080c12185ff0b5a15842b1859f0f6a2cfc3b6834d06fe096400347b5841601d429485250ea6193e381878880bb080c104807503ea31840f882e70a4e14ac3da80ad10d600a402e8270800f1efc05b85ab0a4a167c0038c15210e1f3408d864f09851ed62ff87b50f461efc1018209041602dc2cf80750bfe07d463081f10b5614a429385250a56157c2b085630aaa0674042808f2626096401487cd0cca31742628625135e09fc1b18331059231f23dfc29d192d1ed664482cf18651e8e10585290a4a1e8c3d8c7670e051e8e03a8789992a31fc3918c9c84cf099c65345f58c861a0410a85f50cc9099e6558723190d01d63c482430bfe02dc2cf85ab08e6131464b8c91000e12841338afc800f325c60a8c9b19220a7408d802d0c621284352888d111e1ed43df80c5000e01d23c4c1f518c21a0432d85ff0e5b31741648c9a8487090c11b85ff05923222121c24318b91a9634184a10d45194e1678c2e8487194c352865b0486313c1288c448487090c1238c828d4b194c11785ff03ea31848dc872d0d4a3ab41a9472d8e5a0b3462a472d848a0b3460d46a5989a091460b46538ca617ec60a824f18fd11ce2d585250b3e421c3e6847309851a060f885290a4e1a3c32186248ca7196c329824f04a6320a329c65b0ca630641288c108ca707d463080430a4e14ac0f8805f005202b432d86531872094461946538cb617fc32982cf1951194e2ff8251059e3222301c2cf193517fe2ff81f518c21a540f885290a4e180c32f86250416083c3238f2d1eca4582301cc5d0ca617fc0fa8c610d02229c301468183ea31840f885270a56083413d80290c060174a34465383ea194c6304603858e30da2ffc1f518c207c417380b70c060d7415d85ff0cbe1a041a981f518c20e9c62e82c519151a0617381f518c207c41ae8603016e0aec2ff865f0ca7467c61b82c718b9180e0fa8c610d2a07c4173835306ba458418d84c70c06180414c8c488c0714a429390dc8c0309b41188ad0857f1a2431f87670d6d0af63918c9483eb0afc0fa8557057a0b046458c5d286230da2fcc037006a30ea26cc49d09b107d663d85f903ea0c341a945ff8a52149c86645f998920b0c2fc85f68bf709648dc45f98582326c61b919704b251a22fbc2bd18b915ce63585578586326a249c45b0cf90006250800087ff149429585630aaa51ca1fec5250abe155423f84810966421a1d6c5250a564f12171c6550a52149c31b90ca84f31a2436842018bfa1e720e2c25d236d04c63b39278814700fc293852b01464e0a07bc5550aad02be6df8cf9052e3642004c299053a314a002c1cb026e103c00483ff06be001402ac28b060d00160e5840f00120ff41cc80550a4a072c207800907fe0ff409b8ec9000a078c2fe85fb0bf216141838309015e12343cb87470d663e8c71484bd03920e7c9fa40af8396103c00483ff026e0c240028ec903c617f42fd9249256e065c71a8171060e061c91e852507fa17e42c284390bce0b9c1df80e50f2e1d1c1308e171c521b9437d8625092607342fb85b70d821c3c0cf80af01ee2f044f28ab303ce411c52940f787220804984857b17cd02be51c8b6102622a7202ac1cb081e002409b8ec9000a078c2fe85f901ee01543cb407b841e0d5202ac3fd07fe17ec2c2807b2492179c17383bf01ca1d4c3a387ad061217fc71480ad015602bc35786b3055a) (ReplayFast.packedGroup 6 0x351c6a683391a9125460c3819d0ab60df249fc93f1a82367419f8d94927f24fc6a283371b3124fe1a283391a7d244e7488f3c92233b5c32b8230917f007c00880d8916b175c02948a9a40e1f3a451cf45050d227e2b1856106f9223e021821090d70b9c090811519d1219e30490448fe70fb433c87f30e36428a42dc3f1126d1ede3db8950909349ec9ae48259dae46e2405c1ab077120160be8d6a90074a6c43b445f8bb2117a400c5b3035a3aa426247ff8af242923fec04d257e085e30682168ff3374c6ba87f906860d046f88ec11aa51fe66e98d75066a373226cc1a310450c460c2889e84971acc2ec93f883fb07f4124824f1ad107f66d982451ae5071e0fe8e0c80b7016c53e409f87823da426c947080b700ec02d8aef142e06849ca405b80761d4c0de87fd143a1fe4488891307ae016c57f817104961b9483e87db1f0249dc77d405b8e2617341eb81a50e6a05f42f185230aea1ba48028e851ff2208c0af815d115622cc1888e61103a209442f885b038e0e8c343809f00b61944298862d1d3d1ff6a15803a8ff31ffc3fe87f88fff1ffc5098add15a629cc56a81a510023d4c56f480195a629cc774879115ad1ffe40087ff15c229dc50b8ee915da17343758791252e3d6c57a47ff8ffe285453a85cd1f3222ac78f904315d61e449f78ae28fff3c445018f110dd60c3c0d185cd103e208c54083c10f2229e23fcc7f915b11ff63fe87ff10032bcc53f880f15d11ffe2bc86eb26a649c4438939915c11ff65398add15aa50ac56947f995ca2c149468a7a8fef175485947f58b0e40523f8c48d1fd91fbe21190668fd317049b29369148a067c3f447ed90e2218443788570aee4ad423187248fd303947804125824a439a3f3c86f21311f5e05f87d51092416458b47b5a6fe10123d8c28521b60a0c0d785b686b70f041ad47af8bae4b9a3d5c1a5078a4eaa3d1c5cd1fad1e1e1fb89608efb18c401c842a820b02b4082477b8c860ab473184b1055a1f34736826509011d26317824d1c0d1a963048c468d07176426146538baa3e8a327c5d5202518ce2ec84be8bff1704a2781b2899b1c047a3440787aa0f6c548438f834617349a18e84865705841a442d7a49e3a12121c2d70656101c121872f071e3eb41c785a30f22068c3a48741099a17d4319438f8f222da40d187410bfe16041c7935c8c673e745fd45ffa46a3ff21c7c38f10dd13362e6815b1725127e111838084870cac16b840704862d6c3bf85cd0e921d042d1849f03aa1bac7cc922511661f54804815b0bea1c1c55883db1be1127e0d185cd0e5e168c26685f502b6127c0db44cd96ae13347fe8b58899b13342ba88a0899b3eb45e5449f8fae22d47cc440784861d345cd82d70e9a127c3c884071761127e3a68b52880f1cbc7d6432b8e9a0cac52543858af21bac45190a486570cac0ed849f131a0e1451b840705ae0cf49ae449f85ae0e148948a68880f0cac0e9838505ae281c8948a0c870b1e44195c24314a50b5e24f832b03a60cac16b82430e921d043a685a303aa2f4c2e08b9d0346101c777887686571d041c2824305ae17fc266874d0e92168c3bf832b080e4afc77044cd83421d243a0874d0e5e168c3bd877f0f2213340c3837d257e17d47ce8bfc8bff1d0455a879115910e162ff83848c5318ec31c8f3c8bff0b5c3a487410e9a168c3bf86290e3a061c1be830d257e17d42bc942710de215c2ff8fbb175d17fe2bc942710da207439785fe8c5344243a487410e9a1cbc2d181a109163f540ad85f5175e3c3c5c545ff87b60ed2266cbb315923c3c5c744078bea2f3c0b0840686572e741958b7f061e0f5c6e644078e0e2d5c6ab42d78e822dba121c2d70e82090c5b7435b87160b0e2bc8f2684871d3416b8401080e17fc319864f06b60fec3a5877d048636dc6f785b103c60b0c0a58137104e37a42758d2f1cc213345a68b4720fa2a5a1adc5cd0e9a17fc3be874b0b6a1cbc0c1877f1bde073c1ad8d8d05863a8c4148deb1e1218a439187588c9f1d3416b84070bfe18cc51b90f5058518ce203874d05ae18cc51981dd03aa26349268a068c6717343a685ff0e821cbc16188291e121d6491a8f3116a517fe1e183c91685101e319840707f21c743a682d70e821d2439785a303a207542ff85f50e0e193c5a88b65078637c2327cef510ee1ba44e58879144a2d3a319c2d71471101e16b86330c9e101c50381a50586209c4168e611e764d7451b81dd21722632203c64f0b9a18cc1af82d70e5e101c3e88f811e123bec9b787591e72442c0a7c14f006a1eac36b44078c6620a4161c40705861022327c74d05ae1d243a0872f0b4628cc549864f034207747a089c28c671d3416b86328c9f28cc5498b51220a3bd40ad86e90bea2d3a319c3cf07862a4a301c2ed15b50b5e16b83910c51100e3a0879c85af100c38e83bf05ae1d043a687490b4617fc37585f50e0e0e446ee45ff830e4afc1be45f58b023b1a201c3c307921d341e78aa105ae1d3439781d51f5a2dca1c7c5cd0e5e168c3e88f09036e3fcc3ac43858e822b3216bc77f0e9a1d041c285f5093e0b5c161838f0e921d2c3be84028beb0f3c1e18aaa880736dc6f7835b1b1a095c6ba8341066a354c95f8dcc85871d2c3a684030efa1dfc121cdef05860b3c12142d78e961d3416b864f0efa376a16bc7410e9a))) (q (q (ReplayFast.packedGroup 6 0x61c808845509bd30e665e879c98671bec7144c2f8c2a4afa0c8c19104420dfa26cc5cd09b1309e3728e3c983713cc81a4c1982de08d260bc3b3225a0ee254ccea50d21122e24590bb0fa2152454c4ae99e622ba204fc3c1013e4eb4a38481ba132206c71d859910de056c2cd84231e124e2c3ac4599817e426471d886f0b3221147054c1187864d52600ced30d212ffe03384e502092ff601d821d160522e673e88b8886710cc2a04b8d8d1a1ada5accb8d024504b68e186b3091a14245ac81310d06448c718812d248d2fde0c3831b2462080c26882251d9e3ccc7528085044209ac1bf80050ad2482a5acd1c30d66427437e813086ab2d641aa422584fa09ec31280290e3e089203dc6fd00f52f868de931897bf09f415a4bd382da08341a94bcf811e4c625e3c0c313d52f1617882e9137d2ebe3638d28975b3d445d84baba1fa3b8c7d5481f938e274440f89d88e8b1c543a24b9d969a0dfa5ccc01f01b5011605b8044972705b4106835c971717647a1442f8982130c217905496f752042384b778da6041c3638d38826317440984b7582a21eb25b3c20323d22d667e58352969f14243864b4d8ade3b5ca354b4b8ba20ae426284c30a261f32084c7150bc238340be8108873b0b041ce49d38fa23e044e94b478d6246825a1c3c905da503a59cc0b720cd13460b684d0966b1744599c50920252cbe0c78f8896571c741fc91f088071c741fc84030f150ef61fb81ab07792ca615a92e1056d2c9e76c829e964b3c2c9a94b13830617a4589838093a73c244e943679b92361c1b38dd296272c4c83292670b5a3b5c7334b1387f2060c32f91970452073c03585af10e52c3602d8b048de305843784aed879200ea562cacd1e0a2a724e9cefb247e40224bbc711079e4cea0a6c44b018b03140ea8bcd1582077499e89f4818b112c5e68bfb029a0314560879b03a227d45ef82f113a62eb45628975962a00ea062cbcd17f621dc43c882f10de1f444368e6103420f3c85c837b1abe42fc8e588111bce27d45fb817716722c04072808f0f3621dc43c882f10222c047928b67007625dc4ba8f89175a2bb406247e19fde3ad43f04affa61a09ca57ac1a303712bce1fb8b7495d71d041fc906515ce2baa576c2fd24722b9c10182231c2e0ad415d92011d62050c36484ea95d71b2c36481cf1c2e4bec7e94ae3979a112e2258a6491070fa418d888315631c641be444b83a62b042258ab103b62fac4fa81a11c752b7e2c38091262d1fd633387f49587025487d4abda29a0ad2558c1df17f52a96454910a95134a6c84c451da4c214722d8c5b10b660eda49bcf090fa2472c2cd8aa490bf011c88747cb8346472a16ec27705b9112e0ef844a8f7b06842c9c4711c46405a26bc3571f8e0ada225c499029a2fea0bfc41315790536532809b829a2b8c04d8bcd03a237f20b2c5930e7e3a7c0bf844b10bd054605e82f72701026e0a68ae301362b7c1af8bcd02a22b0c43b83c3029d05460a68ae315be026c5e6835f078a03165ff814f10ed026e0a68ae30346170404d8bcd126e2a2204dcbeb029a2b8c56f8ab115820a2c0c381a30b822fac3d583c515d6059479c81b913ea056c01a924519662f842f984d710da026c73080c51e0e1ef40bc87cb02a12ac6558887710da398486b90d913ea03d49228bc695bf0534571803b06b62b7c5584a89951221dc43c882f292905960d185c102c92bae3e787d11cc221bc7734ae9905243f2571c1d303b627d40a6887710da398486b8ac095c3207c01d433d867a21da56fd3a720f92b760d1936495b321dc1ed814f90da21bc40e87d11e12053a55ec4151b6d0536532814d17592ad61fc871d1d06060c0e784830b5e022c0b6908910e505360a68ab515792b5e06b926e95ab022c1354abd957a17b48548bcd158207444fa82f1158b2b145b34ad387221032562d3ed10ed2af65e6803b13a627d40e88ac09573274c01d4ab5829a2ad45e685ed21520f3c7928b66956b2ad49d4803a956b3dcc5bd4937879e226420482e9167107262778102829b2fac55a814d126e2c540ed89f510063002032c065039124de0a68ab9126e2d9a3e3c0bd0f8d24de0ed89f50e0e06841f485c10bda1e5498d89370cbe105443b886f0fa22ffc3758ddd0372122c6e08c75023617ec66f4ab995721e3c6004ab990ee0f9c436877524764c7c36086c701ca27d43798bf6829b2ad47b9814c956b074c5604a9990de509a54bc5ed0f292a56175841519f12a462e091e4950702f40d94a819136429253fc3c3029d29e639a92e48feb02443fa414f83463bec2e68e852012442c7e8814e94eb0aec159939125450dde8e4829e86eb0dd41bb89b694ab17447d1426980ce157c2db826929210cee196833a948b44841598ad0946f35f46e082991a2928a6006801701c128963a383ba944716842d280b489cf107c21084e7020528566d78d07053a3762501c3211d390a1e053828693bb445410a4979964e2cd459784ff16510f764bc927d07ba2b2a4e5cdc11a2a0a3c6d349af98da318c1478c26815f02bc4d789cb051e344a4e5cda5135f0a741488cf68eaf14943ab499b961e2c4c5118b0d1fd22a0a00cc019001a05d24c2c1610b8e38fc7dd4979a4fa2a9a4b9c58112dd25c639d827707ba42ac7d5496f8bae39f4748916292cf175c2a14961851e) (ReplayFast.packedGroup 6 0x1dd67a48e788d230f449ff432b8dde0caa2cac3c31b6d15163b7879e882f2d9c37f814c86db1dbc1a4c0450f3d07d643b8879105e3dd401d412da6e229fa090d337008b077402285950eea1a42022c349008a1a44090859513ea0db41e98711034207d43a98417025a15143d68c0113d915163a3876f037a10044f888d911ae234c46a803b0b0a48c4573831b00f62fdc4d5839505da17f42a2412d808a1a4438881a1082e0d24090859506da1dbc0de81f50ea610044f888d911aa00ec09687ad05d21f82096c31b15ce16143a3807b17ee04b21a4c595069227223e9c6ed1d3d1ed688390408d873bc4238469183ea1e346504595a67a0112098c32323d101160ee869103aa04c455481a30e760f1c91588bb1f020e8c13a87d1024205342e381f5134a1b0c58b859515ea2aec1738044826307740fa869103aa04840a685750e8e26943e98131156e1ed438882f107a23ddc7288abf0cce10623dac69103aa04c455b87d3134a0d2454e923103ea04840a685c7120e242c3a385d30ea6144c3da857508be1acc37290d3113a215c2988423097a130424880d728b104c63e981d5134a04c452a8aba8fa71a440ea89a503ea0d2454e8121029a171c483890b0e8e16143b78401072a0e2c53e803b06362b9c8b883d117ee1b0a098c121029a171c34881d506922a740fa875302621ed63d680bd0f6904c622d87470e22117c35986fd02623ddc55f4775824207d40a685c70aea1c443a9834913b627240d1873b24560f1c4b888bb11861eb47c08857105e0e84408830d16ce26aa361c1f50ea61eb45ba93690b364ab4413469196ba07d22a2c3d3116e4c44205817902f61b9c37688270eea48ec36086c50d8603940798e9f0056321a0fad36703ba1a444fe854510ba1a440ee87d303421ba42e383cf03ea276a3e9c69110ba1514450858503ba15d40d086e90fa6056c1a48121079e4f0438e8187162a0fd498d819d0e0e41b41c091ad1b8522860ee89fe83eb1cd49b881f528de22aa42ec1dd0d22329a33fc38b0cfe4bd2348d33d1912151434882f103aa1ba42e38c1115511a462a2933f03aa15d43488b1515891a4637485750d2200ea42ccf670e510d2609083490eb74ccc0a64545824205321a4c39102420d243888fb302990d261c88121029a15d42e381610dde3eec7ce83491142217442c819f0b360c3441788b11f2e32242a28747076e0efc70d45458f1a2ee2090c121197a1d6c2a28ca31756324c0ee89771385324e0908545197a075454e47e187a61f825d5cca30e2215143ad8121197a2eac5a94545994615146494ca783aa2692649cca3261e1d6c0ea8aa8965b06dc5968e1a813f0e441e0809f1c2a056c825905c96bb1e340ea8ace873f15f40c385250bce09843a385cf0bca30642848fa3091a1a9c75284bd09864fd41cf91c322b91f5e2be841d123e1d9c8b1475b83aa048465e81dd0f1a324c99e81210f1a07743ad81d5197a2a744d28abb159e0e443eb4a558a022d723adc1210e8e295476d8e110a2605a43ad8767188e525c2d991d494ab0754090878d14aa04840ee8cbd1927324c4e44a5599461c4460c81210afa07543a38cbd0b9e149465381a10a8a0f4c49689292172105c3f18b63118629542848f6b25d5329e3888a9d156e0bc41c883d10af63c547f99308994704843c681dd194307544ff933d159d327e88683b8992726942a289fe991712342f3905e99130754566423b878a08ea629c35b0075273e62989ce990f139c89e4b41866e2d02641c3f11dc10ef63a683bc8ffb0d2c3fe474980621d223bec4a10ef931f61a692929833160460c4c75a73a51e2636cc592561318e1fa9464968308f47c3423f8b9a08fa574c38b00750db61c5836c914b02a49b0436d87a60db23f2c7d126c91f5e2e580bf0f6b1c4417883d124821ed2090c40102421e5a2a2c3d30722449470d8b4102b620ac2a48ebd10c24f2a090c1d502422b340ee933d13f904860ea81dd0a8a00ec77489a50242173c45686e502e23ba42e686910af61f9455b41218a8a00ec77481d5114a15ec55b8a9d03ba26942e687d702421f9676d8abb05e20f247ba80bf0fc90486375838b02b6065c3d1882915a6048466847d78a8a00ec77481d5114a15ec55b8a9d0dd607744d28ee90716173c2be82f107923dd43eb8829157645543d148a58a8a00ec77481d5153a1bac348d2f5114a20bc7ba45458d2207740ea8545267a2ba4554454593b626940d187350a8a50fa62ac0a9097d314e1c5839113811a463a691f30b9e15f42f28525162a4c6c1fa871d10e6061c32e838328ea0c9c763816f070201ac75285b70d2248a22a2ce61103a15141e29338989f39f494047d7817e172c3eb840486db0db47c682c90e8931363148676988f173c29285e5085a4ec42898fd9015251623ebc829105a1f443eb9069036531160b48158909b1f6c42693dc8a8b0f14798854494ab295422a8ea48fcb4e04414859b0b9a1f4478487e51de5306e26686248bcf179c38f93d69803172c06182e92701153627e86c70a99121e2438c1a8393107c21081c889cb14942c0887323ea1c740c385e908060fe432e8383188a1e742eb947518021b4427284551c42120c737816f1e8d311638e818707f20e0c292858110e647d40b8819d162602547468ab4987714942c088730e3a)) (q (ReplayFast.packedGroup 6 0xb9c9788b6904063e241398081083e149c0b3c51b25b5020604792390446080c1398ae70102385c15d9201019a182c0b393150ced0b762ca8405012605341da81a1079e4dec0ad93150a162b9c0c3871d011e0b74844890f03424dec0ad85c7008a10249c08829016e1f4442b897d17c6138c5f6932723961b949618b3a8a1701149da42dd808a4ccc5b483cf05ba0bf410192391b6e4a9c63442dd834201145fc8bb116760dec07a82dc876b024c0a69333008a2c545b44093808a32f45b48045030e1c7448793490b022f3c0b784cf079e056c65e808f0bd206841da92f10126491459685cb17d9024e173815b0a4a243c2858093034201145fc8bed06f6172c76e450b936e0dfc6178e5a876b0e4402281870e3a243c9a48581179e05bc26783cf02d2056c65e85e9034238dc79788271052039440e87d1036e3efc2e583b517da4914285896f190e1e143fc43b5808a0f3c292890f0b720ed4186837d06fe0dd40498bec8b7303d45d344058342061c02285b9029a171c1e78405072a2c0a202c04525de101441487d1036e056c659867d2712375a2dcc045197a2da402292ef03420f3c71b88271056398443081c10aa20dec5fc8b03030e1c7493a88cb17c5165602289f689cb011460344e38bb2142c80994010e19133e2c0852510e6175c38e85e907ea4c6c61d8e830cba2a64368436da7820c02195c3950e550c7699e8301808a027c56340fb820603ec491409f86da027a0c4c167063a0622179c6e508bd0b7e374838e82a3465c0468482813f027c0a881d105be21dc43c882f05e652544ed42f390ee21e4417886f0fa20bcc2e08183017a1fa456e81b30a0a056c5789313173d0b7e0e8804508020b7c854887710f220bc574893a85bf100443b8879105e01141808af301ca0b7c49d839113910b7e43b88790f8a20bc43787d103061fa417b82df0a0a2b4c2c38b5e860321dc43c882f05162f145698b7085bf02f45ac81b284ef44641088581117105460e88349013e0a2c022840105d20cac2678277060e05441fc8ee11656100c1119161266e1d0416f89d90786364a16fc04505160ba499b831f06f2100418380bd051617ac0228c6b19f236dc80680df078643cc4a386a721350546200828b060e01141749337197a05340a889d1071636ba0a8c5c7008a0a2c1748401060e36bc1c58b730786068c0a842a38e4636f213bc04505d2060c200830107f21c745958b1304361604201814d0d82465c2e381cf033e0a8c41388290ff61f449b289d9078609dc16f4301808a27dc022932105161004180885c899f0cac022809f05d20d24145840107ee2cbc18384cf017a0c1ca4c8c6b19f2436c06f92270f39133e6db83c913a10cae1a4809f099e0cac02282e908020a2c183889d1b5d133e200828b060e01141748af30f3a0a2c3c3949918d6257491790db117e489c67c80bd178d0f2e06f85d522b90da65fe8d7e81fb430415d409f813e0f2c1a484e30e3a0fe443b886f0fa21704267835b06d221e44178f0910da20742bc81830802515ca1083c3135a04b41c88b830e5e41940e889c926f21a844d580fd1379138e62984cf86d207444ed436990ee21e441790fd06d103f638e83f91d06060c1c0865f1dc20c7c1c1820301fa133a1b4c4e315720fe4770831f03061c741c08383021a1704022840105e204843a0840306d22c7c4a6871d07f23a0c0c183810cbe3b8418f8383021a15e410180fd1c2e391c15c80b722722ad42c3938722d203c45d444cf8206391c70b82b9016e44e426743698cbe0c241b491970452073c00b801d0b4a1b5470b876d069a0ad2271c87710f220bc87e82f110ee21e44178ad316a50f2e04f83cb069221dc437885710da1fec595931b1f5e086c3608b1501ca0744a4c827517fe0b8483683911f7631fc982814c89bb0c6c42b930128122d9c372815b02e21e8c60143cb8356027c1a481d107ee1d340c683cb157200ec4de887710e22184389857907161cac3338879105e2d0c1e489ab0b7226ca1e5c121080207440228af310ee21c4430886f10ae15e455c89cf079605347dd906d13820f244d943cb8e9a07440d581830bd614942c085d704d215bc3c3870f0e2e1ca4704904a823b1754456409f813e0474090834903a20cac1fc804512c61004272814d0b8e0f2c26e83070b2913761fc84dd0e8241945958333008a258c3608203045e068c10d94570786209c6db8d7527021fec12e8c8505ca335c3db87ea89bb01144b184010612165207ec74120ca2cac32f83f91dc20c740c1871d07062bac36480fd25f62e4c014432b808a1004272814d07f23b841868b690b8e15d41c8832a881b18a433c43f38e96168c9a4858102e2306a151c409081a0e541e18aee823b04847d783490e3a257498d804503a2258c0d583f30e8e3f147d785eb293209d45ff867f1656406426e84e30fc20e446d78c7f1baa0a8c12b825d10e616dc6838cd103321da408e81fb138d19fe8cb8b2a813f07443cf803b013e048433f8045167519fe1c58cbd029a15d402289630792102c41487d10cfe1b942e3840107963ce40ad92c3061236ba1e5c0451761027e0228963024201145b4838b081a20ac43088271efa01141e5814d0b02175c04f8bb0913b0e441c58b4890bb0bc46d747e1808a2da23cfcae900760d241e483f71ba5) (ReplayFast.packedGroup 6 0x4e4473a41f592de22fc1e587430e8e1d8419781e8838f301c0ef82dc81df0bbc5814065838e03bc0fa8065167a105c58e92a903b626ea20bc1db0a4e0fa458781a113763e742258581082e1d1c4b783e70b0232346e98d7502fe0f2c1a08d0b1aa6046c0cb8cd6882f2c3c59f86eb10fa105c45985d50faa2c5c5984527961e2c64271c3e502530e1c2674065838e07d40778065276a112a032c1c701de07d4032812916da2d4482188c11de2435c0ed89c683670bbc0bf41298252301c0ed871103422ec439d83df2086481c43f8821099e22ec3e784e3066e0e4c7c085cb03660e8c05b82750a4e0bec0bf82b702221acc4f54527935204440bf4129980e149c0ed81a10a8a0f7c821812911821b0c4fc454593b22ecc2e687310dd61d6420b88b30baa1f5458b8ba08a4f4aec88b92ab255e133c1c38b73240e208443f87cf066e05fc0d981db0222207a032c1c703ea03bc293854503b6301c1f380648b2b1b4c283847a80cb0fa438887470bae14940bf89f7034206f4238931f01da1f8c3e78d2f11862c5c083877717da0b247d180651b19151629381db07d2301c0d0854516d6164c4e3454587ce068409489f908e24c7c3f187cf11862c5c8208bef1f7e17540ad82c28a4f301c5b483e7099e13761c3803a899f104c6e941c78f3603be0fa84dd0f2603ba098c3e51c4903be3a987ad02620b7407784cf038d13960ee89c489c7410c45e886111761f440d0821f1fa23ce419b905c899f133c0d08035173613945e044cf837a00d45cd83df10421c44186907110fe2f240728e4b0ad246ba077c03516b6071c0d080ef16f60532077c75301de1eb21cfc525114903be0d0803501de09862678bc081df00d44ab895b04c204343a381870ba61acc8e184e30a4e17f437d80ef17922ccc91e839f25c218941848bde81df04340de84c901de13ec9814131806a2d6c16e81c702621d6a0e3c1dd080904c60e3813089cb22a458b41c789ca068401a803b038e2f02272c747006a1acc48f91c30dca1394293c95709c62efa272c57b0076413454044e3988e05a476d44dd83be1e5a267cb17093f4c7c3e744178b9a04a437583bf10fa0b0c459815b1e5110263638bc8880b00d44f2437d891a525a1adc03517350c763498c9e83eb07d418e835b06db074c563435b83ea0c743cd43499f3a112a18ec79302cd0b7601a8bd8858716040c385f51e8e1c6436e837c83eb1e540ef8167806a075455941298dd604a2098c03515c22e6a094c5cd1df904861c38fb2813f36bc14c8d7081271c7c24f4081915e49d2022c6e50dd222b40a64035813e0684094809310ee21b47308045079e07040bb81f505860204049887710da39841e78de701e606840e0817b02f221e441793ff1c3204a4199886f0fa220742e0891b12322c7c57a8f3928ae0b7401a82c10f4a0db41d14081808a024c2e0887710da21bc42b8129013e39840d083cf038205dc6f380e5026207d40908cbd029a0b0c85c857904060d540f9830d05ba276c04782fd010209cc20f852702ce248a16ec87710f220bc436881d073a515a161c401273504c604f809310ee21b473083cf1bce03cc0d081c102f605e40bb8879105e501470c8129066621bc3e8881d0b82011420093c1273604c457a8f3928ae00d41608915122e4dd2098d40515e104b618d8b66813f024c098835b073204a443b8879105e21bc78487d110da207404f90fd292a04b44d689a5159a242c4838a8d0076020453e4131813e2aa416183d10586024c43b8e6502520c7443c882f10de215c2e08579013e1a445468acd197a2b045b3831b02610b0e1618129013e0d22161caed02520c74049887710f220bc43788570b8215e404f93ff05862c5418d8a8f23d2105c26e413195d2102c17889a5151a04c416e42c395d20b0c049431d812621dc43c882f013e0c741e8881114f90c76094809f063a0d2658a8ace863b024c43b8879105e027c01d8b4314f904a618e81a1025207d41af809310ee21e4417886f0fa221b440e8e610b820f3c0e08de702f205ec079834915ea3ce4a2b80350582249c495937486db1e9c9b9434982520d245a9431d863a04a60498f25079e04a2180c15b076904a6049887710de215c7dd8129069207d43e885c1013e0114200814d076a056c79c8aa8825304a4301830102520d24049809f06da26b4539436d87220bb40498579013e508453b4129812621dc43c882f15a6027c204812914e50d261b683cf09ca138c0fa84cf06920484202836d0342024c43b8879105e21b4730837b27fe2c440c383f50e3a0e041118ee1064e0c94741931b06f224b45b180cd1c2e430c285c207057513961b6809310ee21e441782e7268d138e04f80450802078a267c40506da21d404944098b8215e41e790a6880b0c041b643b58b022f821b6c09f153a04840fa8187012621dc43c882f10de215c7928fbb15a60efc1b6871d029a0e0c04f82f12692160404989ad14fa2694267816f179d0db60498f25013e0f44567431d813e2a72180d341012507d60fa809282631bdc0984093808a1514049408185fa020216ec08f05fa080c91c8c5904e643ec96b865b003a385c15a82bb04fa189403d863b1d5a377c6698d2d1bc601dc0a18de081270c74022812106da061c18084e50e3a1654202808f121e024c0a6933305ba))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49c42e48045029a17545e040d78af2068c0e985c1006a035c0ad8171029a07449b685ef10de1f4442b911b0a661b9421180eb024a424c5e089e5170a06d459c8b22824b068c2e0803513c22e147d281b516462ce45de40eb81ae056c0b8814d03a6401444e40d78af2068c1cc81d30bd617042f685dd006a26140e8936d0bde21b443788710fa2215c43082f324ae25dc65e8741029a148c4f2895512b22efc4ad8b8501762c8c10192c306a61b9488d92b502ba108c20b84270bb2092c05b80d101ae062401d890127d21c4c0d387250fda3e8c2db8669024a2f2424280eb10821cf40b2418987f21c740c4928285e7074c0e889850bda1e7465e8741029a17042bc803526da17bc438883f10c227945df8af7170a11b47ae8b2305e62f020a8c58703060fe438e840307020c440a849ab89fa2f220a8c183262a05440ce49a983e63f6a4d0cabd057526160e993be92ef074c99748678c2a219c84649738ab61c5c76344a38946175c70b8c330c49194e29286528ee715e443b86e5272e21c20b0c1610b823c0c79c47158e2a0f8c3b94969806a256a07ece7901f9258e18f8ab092bb08241ae44d78e6a410445d87d11f023c2426b4953882a36c2427c62510033d348e786950d120ad2395c581109d0bde01a82f68b7312d42dc425d84ba1caa2b2ccbd12e5139625c84e482cb177c0b2422583e20892217d413085d13ae2d28800839b073427542698aca09a23bdc77b210d25362e6936489af1cc40d184d71df502e605c8122928f403c01d44d79dbe349c1d1830d0dca1a7413a84d68907035c24148d58b0e23523decaa70f7a27624a2c0bd071d24ee47a803512a502861ed80a0923700d450746d7a88e4d4a050c1a30e6a1774245942724e221b4437814f1cc2207448d815f02ba42fc1d18efb01421b5c0bd8fce877b07cc0f883bd1289120e0f890c9090524de2df8b249257163c2c693a09237148c2e28840920f16fc39a89068fcf24dc3f348d782e2235a48ccef5023b1b94374811c922f056c0b890050895047608e844a8fcb17349ae87e510dd2456870803a922750a42254907a7e24d7246ec2cb205515fe9ae893710dd10ce2bf843291af17549b541218e260482224c0f508910bde17b899491ab061c0b6808d811a0672469d07d0075213e0cb94668b230e449884449889215ec2f1817d0e261644427489d913a2f5a465cf37007522f63a9879691671e345eb48b194760e1c523411b9a2e338c08d8dc490fb3c2443e450f87ca00ea040c50f010122a64548adc914b4d3c51c48a1a49a292a44ec03514d921f62e292ec8e93119462d874890eb0a9c736433b8022011c19d485d806a2962415c54513ed13ce34782a70c86277208ccbdd17c62fb42798bf88227053453241118232044408941198232339a089cd25022636ea08fc68f10561b7a08cccf90232343a088c11f022234c214ccc4918d60a64612482b8e8e1ec2414c6f718d520866778d0d0a5e345240fd1770d4e037a406c25b068d1b6636c92628fd70a948e4406980d243ea361c6c31b7a36bc12a8cc88cff19fc6b38cc9049a36f23f4c65f28711f860068f788faf0a2c14247d5814e0a948794405880a26523dbc28b01b11eb62d29100805b01640164729a1b61b4c76a88a70e511e9e2d18e968f4b2d8452e8bc11e4a2fb23cfc5a5212d1d6e57b8035143d1d665e8803514d11d2e1b18c7a8e5704f401f92648e531974274471985a63692387c48d23210d061a08d6d066e34f21a0c3350682353a33dc19b032a15ba327c6551da90a0e73c864f0f99032e2ea8628818f0a2c14140798caa19ea02dc05b1441000e0638003019500b601680788e1b1ba422546f7800e309236acc9d192214bc61f46c38d86336c1278dd68d87094c1288cd08d230a6c6fb467f8cfe32dc1298d788cff091c1228cda8cf30bbc4ca460388b6118424d8df28beb138c4ca42418caa09022e5c2a51db116e6158813f01bd149e29384958a0612522a2c80d13d9032632182ad1cc500e601c80c90855149e4f489ec89cb190483740c181822972271c2f114a50f1e1e380ed01ea278a1e3c9a101e22aba1a4c3c7069245945ec43c795662b3c1e38aa886930f4c1ef8b9a85bb301416e8b3a868702f406189ee8617183430d86b685bb1a7c5f641b9981a2d32032c06503b606e20acc28b05b901960ac8b690b720c2c0dc8527038e112c2eb8064838f06844c2406580ca0a2c1308065038e05640dc830b0b72138c2938343082649f43fc434387d20a2c1a180df07ce342a1a1c1a1069217643a3828b0b02098460c84e50686036405380a507710d0e679841506860a7c3b38a368a4f056403280bd13ed138e2dc81a102b2071c03284e3138e149c5a444e38b7206e40ac81c700ca138c2a2803a89c7138c4e845b9837205641b644e599020f2c683430b82b21e52130c5811cfa244a0fac3e7207e25a20dcc79b02b3077c0ac416781861a7c6894159838e01940b3815903ba00d44f281a1006a09820acc159034205342e380350eb6139405e849f037105660ee803516b61e5c01a89e50a8a02f41458c4f0afa179401d81f50fae15f467985fd02b21d9c68a83431a0d056660c828b05260a7c34188dd03e20c2c2488e6902b24fea2a2c1a10a4f413409887cf0b1a4d9220bcbbf084a2f0216ec29f2242) (ReplayFast.packedGroup 6 0x21b44378e6110ae122446585ed0b82023422585710312058405c878f0be221bc42b84890fa221b478f874700e2222c3728acf007604942cd8f56824b02342e090ff036a2aec05e845f151901c603885ed0b82023422585710312058405c878f0be221bc42b848910e22184422886d1e3e24144848acf157600ec93483e30a0602fc07f90410eee162c39c87370d8a382c431852f084a22143928fff0ce103a610182fb02d9034620a8cfe80e3112c2f685c1011a15c40c4816101721e3c2f8886f10ae1224438886124620d6c03891c30d661b94485803b24d23ffc3928a7d0cce0bec95291ef15ae03448af407182ba057c2b885c10be221e43e2886d1e3e02344828909151a2b3c01d9269017a049417583e3157e41043bb87390e6e1b04362909d156e1414095916900e21fb407487d282db0c445614161847205b40d0844b0ae217040c485f110da398405c878f02c108e62ec816d811a2aa405c878f02d905862388bb88173112c72082f316de112c2b885c1031202e417985f110f21f14438886110de1f444368e61094608fc0b08a970e0e2c44493892d125248d40768f37127240bc815803b02b60574211855102f6417498d82390e4a19ac861866715b6081c928864b16be1ac481c8b6089534c7c5b84161889615c42e0818905e617c4251886d16c64f8c0b044a389520bce225857103120bcc2e085f110da398479b80b912ea128a179c2f30b91128e225857103120bcc251854c8b330bbc1c689528a9b02342e08acd0be221b47308f37263e2e5a251c0b9089617042b885ed0945134e8078a8e85e7134c05c82f3162a00ec0d091350895134e22585710b82062404680b905e617c443c87c510e2218458a874d07da00ec49c86e9205e1c4c7ff815b08461c9453e866724a21ccc55b8a8d0a0a1fb409542f385e602e426985ed0b82112c2b881890be221bc42b848910da3984a0544d385e6112c2f5818885e702e42f685c1011a112c2b885f110de215c244854c817306242258571011a17042f8886d1cc202e41798b5521ae2a7a179c2f301722d4a179c44b0ae217040c485f110da398486b80b9089615c42e085f110de3c2404682f329163a1205cc0b9176e17642cc40b9889615c42e081890be216644368e611196166422585710b8206242f888790f8a21c443085d9152e18ac26982e705f6252457889390dd240bc076815d205615440bd905d01721c92269c44b0312061c2ec862b07e2258c64185710b8217c443c87c510e22184334894912721ba481784d301da056c0ae902b258615440bd8af10e4a19ae17780b98cda19bc12a80b88cd34a643818e5f24b918ae2b885c10be221bc3e8823f163d17ae2b890bc8bb3112c2b885c1206206222ccc5990b9302345664599811a244c554454d928e2b3a0c4c44b1c820622299c5d9276d06260c484f383b62722269d05d1b6a23746f244a9811a2a720c4c44b09a6383c4368e612002062422584a90075134e0ed808d134912a62b885c10bda2c54251ceff09130c6c1f48f1d1c9e303c8818f33030e04b444f83551dae1e54243c4f30bf638a41a89318890708240458aff036d11b64368e61077b06841de412d86360d541f48f33025a47ac01191de885338c456f44278bda468a201c03b21e227fa1decf6f00750d6e0f981ed06a90bce0468a930de22aaa0c4c1890351092e33e86c283130624225878f03b650a44fe4189831206a60ed89da834f0234554418982da3fa40ed89fe82db02347d88ace81ff10a437692b481af160418b84d122bd023607f808d0b02149412581d3130a17b40d481d115e6060c3a681ab01ae00d41de89770bae04145918b5b0af221dc43788710fa22184541815b0a7e1b94852803b04d221ca082c74d035617ac3ab85d70a4a09a4a4c856f0d321c6c38b84a281ff02340e985ed187102360e98035029a467401a81d3130a06a4918895b030617b40e88af301ae0ef4082914f02da03fc2c3808c81ff261408280350bda074c0d481d115e605340c1879d293248c412580e526da2efc0c480ff034e2f02082c0350bda074c4c281a903a22bcc0a685c10ae217c43ce886d1096092c0728bc909fa0bcc5df810503110bce8c584d5090e12143608bc1244e15847a541058b0e1e1ca4c874d246207441fb8103020a31d400684510f3a0bcc8e1949a85e70d3c18840ff81fe0fdc0d585d90d6643ac24194488497074c0e88404836f05b44ae41a981ae074c1ad41a7884a16620c4c5c1006a2c8c41887c682cb108c92841618b8217c443e886e82a3170440d412589fa03c436390e710da212c78f84d30b2e1c52075c0f10a99035e0d181d3030617ac2e080350af2035c5ad895712b607444f28e3b10ee05848948bc110de21c40a68bd7183217543e888610a4a16040db815b1e923b6c3d7853d0dca2efc21190a526b600ec57b93f5263201bc40a8bc90352322a06bc5790346074c0c185c10bda00d406b81d113ca21dc436886f1e3e1f4442b8add164603ac5eb8cbd029a05440ad81250076221c5ec874102ca4c4c57b4165806a2f5c591887710e22184437884512b225542bc8fe11ffe18ac33586e50dce14bc22f8bc1017e382c254848910f505462e0803521fe222c0da853317821b9405b87ee824b256c4ab815121a22f62075c1d303a200d44f285792852)) (q (ReplayFast.packedGroup 6 0x10cc1f6874d044e0da20c0c073030205744ec89d11346068c2fc418180e60fb43a68227030201c420a80cb8b0214941f6939d0e9a17a406581a902e21c041ad82330462083473f8c7d04fa3e541db92151d4a3dec7094181843a268a065c3ed0bb216040c08097019608c2039c1df00e61e52283c54d149501ce28386790a36265420a8c8300e605b418f844b0cd217cc3748a6c8be731e41ab8587246639c2039c85b1906074c1f8824303f2473c1ab91970ab2066c039451b8cf2216c0e98b15263610548cb91ab00d6017c4ca807380e603b450740739a4632bc618839300e6146c51a45078f22074c2f986c5132e291c5268a1114d641f41eb81a51e6a39848728a6310da112c8c290990b02296c52f844d1db610b4283819708f51b160e985f30d8a290c5068a49071a3fc2362ca0f26ba21b4730803b20fa292a2f9c3ed0e9a089c2f98a0e8d6329bc98f8a0e8d330f8c5c88aca8ce32ed43de8bb28cdb2b244fc92a9181119ae0af8a6880b72c340ae805a89af173426b4663a1ae28fa065c0cb0fe518ae7ff90af203917e63898812843b08744e845f3807608761c6821d07c236222f5c74d1d4a0ee22ecc3ed0e9a036a2e4cbb3101e2e3a2d9c3d507b62a8a2d1c78f14dd162e3c780648a9b44a451c44cd93b227e44e389a31e22274221dc5b30b4a12fc15884bc80373acc00d40fd8e8e117c2eb8f9b0a7e38a4272804f809e03f221bca13143a286c9398a18880f17b4032423985de27da11ac3e71721085e1f3899c837f2c1c53d8ae5143a401c58240db8046036a0c0c581086e085a06dc017001e007c1f94097812e036c266415f94c2283c0df899480c3128c0ae80710b0211642e085ed03b6101c372843701b601840ad8539216e0ecc2d8827b012e057c27885f30f4621ba04bd36114e901860ed8581086e036c9ce85250a7a107411c827b08763b6c11a8097030a067403087950bd225cc2b740978052025c0c0819c847310dc1d98b290566462489d84b91731036e2ea8f9521c6462413d801101b6268431f8238886f3a3c965927f0a7a00448c48f94880f4e742c08525080e09ec13e8217099a3e6c7a3804f087605a40c98a97083a00a421b85e91ef615bc851845708aa1b42266c5810baa3e5421d854102de382494789a0887712a421d804b047112a606d89a10c8208e210bc5811d1e3e6c2a08f9502de085c7044407a1c616047cd8f471d1e013c37082b3080e0ad2251c071091317b423644398872248a236c5810a4a1e541abc1870bd21c745a6885a858731f436e8c6c836f4e7415b82bb04f609f41028625115e024a0b5c17124ae160418d910310a24c641a984cd02d63ed20d4d23102e216044568f1906ba0d5c2d1841d041a06a418883f2832b05b43a683ed0bd205c492b85810a4a06dc38082c3011602140ca8095228a4b641368c7d1f2a0edc90a8ea4858706dc3a685e90a4a0c5c2b68185214643ec63e83b31f2a1a543d841b78e9a05c42c08f1906ba3d240db841d1cf20c4404a9145058609c20b9c35d02e60d5a22cca9726ba21b4730900100e205b401d435b8cfa1fcc304835a88670e3401d44078972523a1f9d39d25090d6e3f98ecb08650cf686d86bf09dd0bce32a90a28587280c9ce80291d4a0edc1dc832304fe433a11cc2b3057609f435a41a986961dd42a041a784fe0ee20c4c6f91e4505ce1a58b9482bf12f48e984be82bb02840468acd02ba06a40af415d811a028456680710a4a02840af85c1112616040b981db030e068c0ae887710da212c0c4871d07e2090c43991cf088e1b045f8907f1c7627cc93a84db07b6149c6f4418983462fd471d8a0082e7057c2e08893014201c40b68c0a82bf2edc050c15f014205740ed81a3011a05cc71d89a482e7023455d40a182be0284038852d011a05cc9ae91292856101c0a7417380e214b41af8ad882bf01c42c0815d1746076c0a889da81430284236935c81430ccc0d0815d00e20d7c0ed816d02be3f9c0b98e3b11c2237c05041739fce01c40b6835f066625ac4b680a082bf01c40b681710b024c6403781db02ba057c9ae88790f8a2a444ef8503017e41aa0afc07102be05b60b885812632061c29285e926921c741f8885b1c4e258c76b82290bf6211c1ae8701031102862bc80a082c3182c309880082bf2a445d2415d82da2edc0b6815f16a605741c2803a82bb057c0ae816100e217541f89359058505760b6816102ba05cc4018bba82e705b45dc8a9102c105b60d3816182be01c42ea808d02c22aac54988770dd60e140b9886f0f462a840b68aac834f0cf40ae415f82be069c5db41a990ee245443641a782be057419e85c882bf057403885d50a4a160446b88ad02e24e1437c8edb02be069c54b81890af22e7c01d85050fb106262f4925707e21c74439885b2632389c331883b08b105760ae81a882db056c1f882c282bb01c42c085790b8205847f4942702ba21b44378e610fa241f40ed85d51402236c4ea83f102da4ef4161416d90b6160429288730cc6061c64183f10bd24e142ea88d7115a258c1f98c7d082a213c1e591cf22c217e20b0c08d159a01c42c0815f8af2057636b8c2724e104ae14e8dba824b15dc49b407181721e3c22585710b8206242f8886f10ae21b4038808d1f7612a454e4071817205843c78189089615c42e085ed0be2) (ReplayFast.packedGroup 6 0xf9c4368a5d1e6a383c8c291990d6629842258a5909e20df203dc18721de0c6c799923100f62f4c112412182520064090879306d9048601d8207035a074c09480190f261a6420a8413024232f438981a102fa07043ee8f55180e2da43a283871e9e36c2090c0190f2604a40d68217040e06840d681d3025200643c9869902fa07043ed87d1089627dc05d85c7082610543ee88610e2604842ba82d716d22fb42cc90751606056c101848300ea268216bc52302fa07043f185750bc61c4c2a987dd10c21f6c42b849923861b94298862b0e4a1174328862d27c1081e09480190f2629a2094c0190f1e074c1038a0f00762b3c03883e3197a04a454e420780321e3c0e98793040e00ec7c5820c840f081c62142c38b460062136c711049743dc52542399fd2276a113c1ad13fd085e5d68c06841b29bc8888a68840f17042bc8402835b1e3c00c40e9892a03a208ec36f06a903a65f1850117d9016e4d3893d133d00660ef81ad023a081c00c805b0f2a03a405c8c04823b081c0b0811c840f016c536411d823a06b602d81ad1809047608e8794840b3eec98f8854837f0dc4225411d823a0fa400c837900b61c7477085d91d060c9408a8c0500b606de0388a6c835b0574536411d8f2a06dc08e805b03a606fc0d68ac90b922daa0dfca47147628444078a4c823b006417d811c836f016c22581b7037e291c53588b1210906fe05c8121171d06de51d80b916d506a651883e5140d0666044928a82c31e4420340978d263a9401483b706520c7202dc1df00b501ce1f1821680c3275c1f089a680b7074c02d81a90032025c030815d07ba080c17d807302c2274c26b87db21ae2b2a0b0c15d0ce101860d48019012e080c17d806107e20de442d816d030e3b8411189630cd24b0c0cc819723ea47bc42781610c6e4802030c05b0352057404b8019036e245c0b88b730e2601820dbc20d04064b0c1a986e5061a13645d841a983a61e5404b805b00320fb43a68b1501d2112c05c87330cce16740ad85cd0dd23e4c29a88550aa21c4c7308aa320c62742074cb150e9a0fb4292858102e206a439980e90e0206fa04bc0970f2906ce28581b6812f016c04b81b302ba006417d81d307e2090c38e878b1dc20c340fc8b6910b6061c38e85e90dd64894102844b0b0221cca3b8bb1123a0e3c0ad80b7262a044426d89b6840b268c4ec83db09b106ce04b805b003217640dd83f106f21c747418ee1064a06cc08ac525022906ee1f883790e3a3a0c0388525188a04569a48581005221cc045816f2111025e3ca805b035a025c1df84cf09ba2da204bc05b035a025c121801905f6074c266811516d21bac01d83871b5e377480f86d906ce1e2c12c81bb27be334208ac11516922a6c5a8907d07ae1f6c3e88f8114f10456375811509ba377480f92a7032e4b7a08ac09504e6199c01d86eb070e0b5c3938cd11b5e2a9c44d8115034205f4814409780320bec1f685d900b606b404b81b3889648945b441ad80320bec0ae8071023b0fb42ec80978b024e7429282430bd2025c1038205023a06fc0d985a5035a48541f98085030a09c403582270add04762c085250472047433981b284734e742f485a5035a48541f992b3044f1c5c7bd827d182d06ce1db81b3077209f49ce85e91ef6428c113865f0467197433d8270844f0ee41db939d063a391c19483f3030a4ae20dfc5e925b219dc2b682f2823b0edc08e81b3804e1884196411d877209f41db939d0bd218947bd832925660fca04bc581048617a404b85d5023a06cc136947b04e506ce2c08525216a18a496c81931e8d047604a8e1104e643ec3a792b28197398498f90d7149d016e3ca81d314d2032c02d80190a0e0fc4770818705f606ca065c01900b60fc438e8e830bb2040417d8ee1064a4c6c0c38f8901960de436088f9141e28e4335802901da1bac364808b058634da065c987132616fc00c805b07e20bec0c38ee1061a032c4c881a507b604740d9c16d12c6112c334893902b64b0a08eccbb1045032e1f88019030e024c77088c906f21c7474182fb1f1217641938325131a00a4045820504e6058442782c30c6e217c0fd405b83a6283c02d8a6f07ce1cc482088c11e763bc4065935d1e6e290a065d35d1325016e02d8a0f023a032c534411d9326263ca15899080c3112c2e2806081974d744368e611e6e198a030c20305f6112c43386e924b6199c065859c80b7283c02d8a6926ba21b473088ca80b7006417d874d0bb20fb44c9898f0af24d74389838510e2263443087330406120c3338725023a12a4462401983be06cc02d801909462c0a02dc0191612077c0d981d3003229f42e68019037a068402d81bf23663bdc585405b882a00640de805b07da018458141b38032287a0cdc31b1e66393c7d49423240a13b200cc1df03a60062065c15b0a6901ce4fd89a313b20f7c26b4019882a06cc039801901960f7403286710cda135c0bf82ef13f5032e00c81b30196320c0cd816d063e112c3348239180a1ba46e0419b990607e41ab819b0b0e092a10ec3931b61006606581b30f2a216c58a931b0302197c11c8707235646e400c831116ca19f46da8ccd04aa371a0d9c073019611b403841818b0214941ab40cb8f2a060403980cb02ba06cc106c5b3154e16cc1f08b72819710541f6874d044e01cc06580b90472))) (q (q (ReplayFast.packedGroup 6 0x14940e3818f0252186c3a186f50cfe14ec8b184e5148a4704071401780020574068400183b6105400080170f1e4c6c0af806b00322cfc00d885b07d2061c877874d1f9a043c73e926304b229b40008019167e17a403885250b020f2c077854110e60d0c0ad947700ed01ae00c86bb057e1a2435b864101de06da00dc0191f9a1e3c0c083050359005e00b801b07d20c6c44f9103181e393c7998f1d197a061c2258ed70ae216ec707886f10ae04b424383548037006400b875100020fa47998e4f28460c6c7d492050b6213bc0b580b9089629c44cb8a630b7603aa00bc017023e074c00d80190aca112c707886d0d62265200dc017147210541f4801b030e43bc0e9811f002e006451680190366112c707886f10ae49540ad931503f61d9c953808b0251006e1f4811f273a1d1c00b80190bda061c877806b0036159488c888f0422084c7ac93bb0896105472180150c1214cc361843680d7074c08f8017003217b44c58a2f140a01ac0df401b80320c141f4818721de074c08f8017038e112c707886d040e06ec22582071c1e21bc42b801924aa056c0fd8767053e04a401f8e43143e48cc17a8393003636ca103c999131a26241c993ae834f00641c987111dda505413b844a823f005c068c00114d901de2ff8d0d195a344c03b8ce6802f01c404685ed152e081c20a801680d7034400bc1870bae048400c85650e8e0fa48778379188a160400b8093087201ac0cb80850f5e3a9401481a70c4901ae1f4837927b609ac62690cf04423a940d38028802f061c2eb85650e8e16042928ad1181a0f2c488840d0c0208a40dc8e67104a005c0358373033a16c41d983b7023e3b5419e8e290a7213ac83c851d12f236140fe8ce082431604090420780e22a5c1f4818721de023410384150367061c04980190aca0de42c0818f033a05bc21c81b30251081e038801907d2061c8778305038f175c00c856506f216040c38525031e06740b781290ece3e6c20e81b30d4a1c7c25c838123822d320d9c5d7103e1a9c0ac418f8bae15942c081971c6614fc3b381288003076c000415f87de063c38e838300322202000c753000202e400c8a2d036600042258753017200640af8fcd0dd215c49388a4a82bf061c000844b0dd200042258e0f10de3c240d985710ea602e4445815b1106057a0ddca07263e28f20d9c4150ea6000405c844b0dd21c1c707886f10ae222c95a815b084623cc1758994835b0fa4383931b048600640c38ee110b60c943f4865f077206bc0d6915b21e602ba0d6d09b22423b348478fc11fbe07ec7218e9482bf4d5c9388a4e81ef0ebc86d80f682530a7c768909a8003074c000411b86ee426a087c019164e426a068c019060900060ed80010b02006421385e902da090c1e58a2d07e2473c42d871d0b02061c292875302ba034480890190302311442d85250b0221cc03583f106f20454a3b8a230dc503463a9815d188a0fc48e7885b0a4a1604439806b06f21c742f48187003226dc74688d106ae04540d78653136a10546dd8de9059634c2000c1db025216040c385250002109c1f8816d0e3a090c80891cf0d82057a000c1290b021d4c00c84270bd20fc40b68c8304860f2c8e7800122c2105489080af112222e4943400190b614942c0887300d617a40c3871d136e0fc40b68243239e46ac11784db1d1a00641e5837921de311408a81af0ca61aec2938415053e39f4931825919b2096c0008cbb10d633a408780d08003046c7018dff1c02000468b41298b02061c2928753003205741f4816b025206b421382430e3a216c98d81bb202206bc80c83b8835b1d4c0ae83e9030e04a42c081db06f2311400c816b0a4a109c2f482430e3a21cc42d931b079626dc74184db022a06bc32986bb0a4e37d46878415025504a63a98488824305bc98e40fd835e09ec51240ef8baa3e6a00cc1db003103a6074852713ed01ce07680f11415018647e80711301016e0398060803300643c981d300b501ee2c08e8f229249fc7cd405b825201ec02d80ef13ee0db438880ed10fe2ec2077c07b02520b0c02dc0190b821e3c077805b100624f4554405b8b8208e402d40ef959e00642e08071197a21dc4368e61103a21bc3e880ef21ae2ee2077c9a713be27341ed90d91e72133c0bf83370739032e065886c80f7105409080190f1e0fa421c8129035a085c03d818721de4e7410380ef0126385c0d980b701fa112c56381c716d103f60c390ef273a024c70b81b30e8e036c2eb8581188a03f489d93610df60fcc11388e281df2b1c5b48b0307ce03bc10e420780321e3c21c89f7035b15e420a8071188a160400c85d707d201ec0c390ef0e8e036c9ce820701fa13c43b386fb035a0fcc471861304fa0c7415a82b71652523c21d853927e9085e0948121042e0b0e00c878f180d089e24793f504420214741827d0d3614e472d85690b29085e00c878f0872089c56780ed289a154420a887710e221840388c450b0215e43a383e901b64e743c780fd040e1b9427885050a061c945f38bf30cce31d4218420780e231142c085d707d201ec0c390ef0e8e036c9ce80fd0ece1bec0d683f311c6184c13e831d056e2ca405b93f502b6067c44a41ada29244ec15d40fd988a175c0c390ef0e8e036c07e8e290cc24ec435488e2825329a416180190f1e265450786b11512) (ReplayFast.packedGroup 6 0x5401180d90c3a23d400088e911920484873886d1e3e0f6447587470229048620e842109e2140c31988ee821f1e4c03dc07b03aa24ea03dc11f002a009c011801d011a23f403e85bb011a15e44768e0f204a21c443c88eb10c220bc03d88e703ca23a41c583cd08160744178810e823f23e43c78968822b0a141f5880a821f232401a88ce82031adca0940eb8c3a008c14280b2815f02bc15b807681a3040c20e84210f41033e350801900ee0bac46c40cb854636ba059c2b9052601da050c57907820c641878827105a207479d80b30be101ee3888f8280ef28b403b807b00ca01ec516803516461e4459d407b945a02345468a2d006a2c8c000803b1ee628b203bc07b019e28b401a8b2300ee2c640468071150a32f422c8b3e80ef01ec03b8a2d006a2c8c1cc8b3b02ba32f4038407780f628b401a8b2300ee2cfc65e80d080ef28b403d80eb00ee02840658035082a2c8a065ca2d02e216040808ad102e61b94065857921623ffa050c753006a2c8c0508b1c820328b401a8b230ea601ec0e9819502022a2c8038b3c82031d4c01a8b230af2116426940eb945a00d4591807b0a5a03460388b3a819f28b401a8b230002032e59d807b945a00d403d40b38b1e16341d040ab91aa10a203dc1df164501de2258b23006a28aa033c2911b46369c3918d9a809f09a405580670201001603980350f1e001465e85d70e3a17a40c385810a4a02cc5cd804f15660f6c3c68bd100ee122c03d8b4d0eb610340ad8231033a02e60a28308809f1e3c046804e80ef00d45598bd10602122a039c0730bda1e3c5298cbd14721d040598a4b00ee0f0c8328a0f034a4cb47a0882711321014730881d0b1a16f41bd92530f4a29849228a2c81671c740c3890f0bae17a42c08525188a0fd41c086e3169a088408a40778f1e294c52583c3197a28e43c283911ba501ce3c7804f8f1a1d6200dc957006a23da004c4fb177d001600285250b02061c2278009234d0016004800500360c24027406b844a2892004c415009d001602781870126103c00d804f030e01cc65e861501261c7c111837f00d600140428009076a4afc26f879a80e7088c0358b2b0f3500162c09319257e00147d781e280d7013c035871f030e088c1bf80930036160429285e70c32185c30a8009197a393432e845700ee0a84155826303aa42240028169257e00a41d480b50bfa124472e8d1f078e00d4039840480ef002430485810a4a061c03580cf0e3e393422b85e50cae088c04985d704de1cac059871f030e088c1bf80930c32185c62283a722a60ae2035c01b060e013a00dc04f0e3e185c30a8009030e160465e801b05fa0bfc1118093179e07741bf92bf2036318c3cd401b83b632f42eb807b0c32185c02785810a4a002400d853f1eda05043b3806b08ae052c03b8683005231141818eb1057101ae0ee88730f35006e0b48cbd0bae01ec38f86090012061c2c085250196033c03581dd01aa469c2b780b90cba14e43fb801a80d7002430480cf197a175c03d871f0c32185c0c385810a4a11047cd8761234e01ac2b782b908ae0332067c5d70ece1acc2208f9a81970c0c02740b9a0761db203bc0cf09221a0a027c71f0c2a184c00481870b0232f4292804f0aca01dc1c0837f0172113c32b856f0c02115c06583a71145032e30c86170b02175c2929121213613947cd853d0eca05a47af40b98e3e061c292858100ee0dfc1c085e70bca310405c8ad10c0209ac32a8673011e26e428f8ca518e20b2462f40b9a382473462583a71d5d01de38f8ed7044606e48898ad0809f1c7c30a81870b0232f42eb8525009e01dc714853f0eda4afc2d38ed706fd01de00c91a7001214942c081870e3e15bc22b804f0c32185c309807705760ad40538029188a45fa03bc5250b02061c38f856f08ae3b5c32b86190c2e185465e85d700f60dfc138808f00ee02e40b492bf22a61d1c1cf40b9830e14942c0871f0ade115c22786190c2e00242eb853d1eda12b48a9815722a102ce0ea8f9080ef16040c385251dae1c7c1bf8093009e18543098cbd056e0e9c4348288809f1acc00c8009030e16042eb8525009e0aa43b38f9b00ee4bf2027c7670d6600640c385810bae149429f8f9b009e01de8d3844e80d7160429281870bce02cc38f86190c2e113c2b785b71eda115c0588fa08037184c15c828926361e6a00bc57910b100262eb8187024100060ed8413002e000403880190aca175c0c381210036074c004878f012610540c7812904e606cc3b392f31c223ae2000c0170f1e29bc0008a4b00121c4449e858f12e1002600c81d3001228140008a27002e1e3c517871110fe03b40ed898a8013074c00c80170f1e00040048a8f164221dc43681db1cc2435c4df400983a6005c2e080190f1e00040048f21150e4564436931f03b626c200dc1d303b601ac00d80170f1e01dc5378995141e287c1ef82f502fd01de00d8001142e01ac4c882f5002e1e3c5278077146607dc0d340778002005c3c78991141232f422580cb1c1d01ae00c8a2d0037076c209801700e2175c0c381210b0232f400c878f000217b403b806b0036266a03bceb3081a1c7c32d818a80d7005c20a80710bae061c0908581197a006413085250002006c568860118a219fc0cb92650a7a11bc33d822b07264b7a00dc4150b0232f400c85d704c2)) (q (ReplayFast.packedGroup 6 0x1f9c55d812502b62a0c1f18358824b17547a38edb0dca049455b41cf803201dc03885d710ee21bc43887d110c22a0c7f987fe830702340e9875882d702840ea81df1565058e0508a5303a6283a050c03502c629bc5078017080201ce0ea879c802f00d43c68a69002e0074039803b014200d465e8a6514d210040868e0f10f220bc2fa816a820b17d42054073806a1e345348017003a32f4532874103062c541fc8ae703a241945258b2b0436197c707886d10f21fec41786c10802101401a88f70bea0f0ca4a82e500ee0394078818f039e29847f586fd0359005e01a878d14d21d040c18401002e44fc03983f920ca299436081d1080a383c43688790ff620bc0828af301ca52642fa827505c2086c1c04105806a43f45254017806a1e3401d8017014307444ca40178e260e4401a8a690e82060c2f488f7080204347768a650b0202840d58af30eae0394082848500ee0bdca259243002e297441386e50ca6212c7088a610ef22962050c0350142292a0b5c3c90ebd058e3b780350802283c0ea879a80573184635828d1891004600c80770802004488f864722321bfc72f82151f6a4714199802b0f261d9c20a8a1502d6081c14e8dcf1aaa3374209824f02c637b2103c01900ee2854736840102fe36ac6a58db919920d84103883310722d0440c8d81072e0d1c36142079b7e50d43be84931b7905ae00880190c8e471488c86ff1cbe340c00887670032191c8e28077082a28543c98215005644641998fb5223e100467c8cef195a104c1278d0b02c70d841cb88170f9205ac0b140cb8b5216bc33e858327a5004620a80191cda00443218215009a259c007849700ee112c40382248023105400c80770022471430586090c1a081c14391c700cf032c9fb8067042337643918df6840f07b43a38e29040e45ec20990e280233fac00880191cda01dc20a841304221d1c7d391db0427088c2254211803210548ec80ae802300648ad8dcb00221e6420a80ae802300641088011001e084c306860b22b63fac3a38227065a0fa491042278e8e00648eb4225939623cc410828f1a8614bc6d040cb81964fda0b5ccbd02d5088e4798821053a35546f9852f1bf5087611a8a9a843337d46bb829b1b7507fe62d81fe80d71a540c54015802a01aa04bc015012d085e00a9152840f005429940d7802a035a040c015010107de00a8b4683df005463141e9802a47aa0e4c01528b1071e00a88f0837f005463640cd802a03320ddc01520bd06e600a8ea4836f005436d41b3802a433a0d6c015218506a600a8f7a834f00547a64195802a238a0c7c0151c2d062e00a86248053005401441818cde2f920b5c0711605059e1b0803a82c300542f5415f9af21a446de412d8f0a1382090c1a91479046e00c811b00ed047e1998064822b1afc0594063802a159c2b180631d4a394c014410fa78e2f42060c93f018203aa081c2430f290406637900b187903ee2ea91430a8503061a2833f018103ae4b086cc81a30aac73640cf80324722060cd011b5101f670f80bd01810106020882b09ee13f45f6404197f215142818be8804b01049e840138026006a010c2b5213601da009c01900ee018406881f103e603ac30f81ed0c22004c03e80cf1ada0a5435b9236802700540f881f30766188c30f81ed004a004c01081ef0c2203ec3fc88e312620d841b340eb81a2018400c80770c4607c40f681f30822426c8a181e881a303ac0308411003201dc0f881ed213607b40f980d081d703ac0f881f30766252a07dc1f103e607bc16840eb80c2006403b81f103da07cc03e80cf1ada0a5491b80d18ece07a2067c07d00c207c40f983b303da0e6c3fc407d80c207c40f681f31b2e358c19a8d9a80c3018451c407ba38601da030c03516b600740b08b68804718248a3401d803a2d6c2798023000200ec0308b6f003a2d6c3c781d316e2444454e40618046074c4248a9c804f00540f890c880472d6c00ec0351471005647c8061002a175c00e878f083a008c2bc80010b0232f47cd853d0dca056c03d9427004e21c44a19397125d01ee011808d1215009e00e8023000215e400c8077002a040c20e8f85245a02dc05e80c3119a2e2c49a4023802a0074030878f197a019200ac015003b01ec4ad4015802a007400c80770c3a183c35e9173004625fc47a816712c9008e030841d250203aa00ac01900c2040c20e80150c3a008c30785d5019e034406c401d8af200540138023003a000403e88fb128202347b8890c80fb01f447c40cf80c2187430780ce80fb00640308103083a005430e80230c1e01f48b980d90baa034635b87f080fb0064030861d0c1e01f4067c5d5020101f6046801900ee005430e860f0d7a01f410c845902ce240a03ec01901d50186030807b806a23e2030c061130601ec38692c700f703ec067807b00fa253a03dc07b0206187420f86170d9e2d3a067c07b0c42183c03087030c3a043c28b891f01a21adc06782af1b81043e07d8d2100f503ee24c895b00fb183c030861d0d6a18843818019243637ea03dc0610f3a01f447c406180c200d44ad806100f601f6038897c80c301ec030811f002a009c011801d11fa01f447288f501f6000488888e881f70dc446488ed170e1b042738139039101ee08f85110872018608f807b0896043c03080fb022a02344be41158032) (ReplayFast.packedGroup 6 0x292c0f286b080ef00540b683d1021a00d432c8104802b05b400a8797006a058c65e8122802b01d40b6801500ee028401d4077806a05b403b8163006a09b203bc035117a29b45328229006a058c0b6857500ee0184377859080ef05b438881d5030e00d40b18585021a006c18d92310d6203b4985889b072a287c268819b00f607d403b86e500521c94110808525f1066e18d85d1006a05b402a8213091a14240cd83d30e8e0734360830f25d62894460819f1de2070a109c21314c1036614580d8822b0a2c08a431f85163a9a07ec28b1b9501de07e807681ef0a2c07b4129851604a204bc09700ed085e10b807682e70a2c0b940db81b601da00cc01900ed0c769c6807686330a2c7e0430f85161ca2186c28b22ed0c2e14587e0860f0a2c7da42dd85160b72182c28b06150c0e145941884c30a2c13043018516415a17fc28b07950bf6961807685f72d2c03b41f783ee01da17bc28b17190bd65c9807685e70a2c40342f185162772172c28b14510b86145916685bf0a2c87942d785161ec2168c28b12dd0b0e14588be81c70a2c07142bf85163cfa15dc28b23910ae614582be856f0a2c31a42b5a47201da159c28b22950ac61459076855f0a2c73142ad851639f2155c28b20c10aa61459486854f0a2ca1b42a58516436a151c28b282d0a86145911c852b0a2c819429385163912146d3cd00ed0a261459286850f0a2c962428585161b7a066c0cd00ed0a0614591ba84fb0a2c8e3427b8516458213bc28b114d09ce14586be84d70a2c86a42698516447a125c28b1f9108e614584c6846b0a2c76c4231851639b2115c28b1d01063e0c78076844f1aac03b421f856201da10ac2ad00ed083e1528076840f0aac03b4205854e01da101c2a100ed07d6101807683d70a2c10a41e785160c120dac28b050104c614586bc81c30a2c0704109857601da073c6af00ed037e107807681a70acc03b40cb85161ada062c2fd00ed02ee069807681430f3401a838b0452102c413904d02c5002e08f800b0f2d01fe22f807680df1acc03b400b823e00540628075043605b4037800b0076294c29181250aea1d1408486c1088e2d3c204406f823e294c062821b02da0184102812480170d7c52985d1093205b40868333024a1c440de81a100161d1c1f3847103ea1f8c5e488c30a1212343bb819b0d820732005c1a1037a1c442e3895912aa148c2f08b9b06921cec10f9071240e466c821817b02f21f3c07388bb01763e0442087a90016202420d86050d0e07ac1d24015823e031403a821b02da17840868207113a02845298bc10b8e02fc06f87110aea161409281a1002a2e6c39d821f20e23d44903919b2086153c5e4803b107a1f3c07288bb036a01fc0ad8485263238ac0378bbf03ce105c234401594a604940d0801507ce1ed200ac0c5026215d43888a530b2e061c18d92310e8e04940d08bc1017e171c086931f03ea1f3c4218855179206d411383550832056c46a93130c7a032c00a821482632f04918874714a604940d081bd017e171c2e9801b021a00ec8268f170e8a05f41f2813110861b0483a859702b6089c2048fbd1c5e1d6c92480632625089e5e081e7082e12920b2c66702c9037e10d811f00ea081c44e8065014305b405080df024701841c8930a81bf05b405080350e22092c06285750b0a05b405081bd006a29742e185d3021a1d1c113803b063608a435880ed26161f0442a839506aa287c843820300ee037c183807d19ca33f4091804f084a17f4037847b14b108a601a84e2844f15d41e98035021a05f4826838b118e209c42a88b7061a4cac17b8a1f16ce01da103c753040d05660ac8a7500ed03160628a648437047c20281dd00e9035606a807680cb01945294207823e1e5a0b6cbd9006a29ba08fc1df00eb01d4602816d00c21bac08f8bb10eb2076c4fb8075180a006403b894514d105b603a8c050eb2006403b811f1762076c4fb821b0076081c0b68a6917f602f416f4207980e01d46028759003201dc08f8bb103b627dc53481d3017a2a94563411f843600ec3ac81db07d2074c08f8b1506363ccc72785b11f52508c90284ef040d047e1138759003201d4030822903a62b1c0ed89f701be1f8408f92c1183201240768d190e0e51fa114c0610eb2076c1138047023f1d6400c821b00760fa44bd811f0e9a0362113c759003201dc0ed89f714d202f454a421b94d21d6400c807703b6060c4fb8ac705d60f840bf40758eb20db410d8cbd17f629a42e381db13ee006403b878f180e01d44548bb080eb1d643c78c0714d20db40d0821b197a2fec2e3801900ee076c4fb80bd00ea127c0da40758e8e1d643c78c0708260db410d8cbd03b6089c00c807712f6056c11480d9009201d41a9916f0636143a114c7590f1e301c209836d003201dc0ed89f714d202f411382eb07ce33ea113c4150eb1086e3ac858b14d1084e3698107175d081e4fb8ac701da301c1f38b7717f1073e3c28d2e802b0c6c5738014823f047c534416b803201dc2a0821281b31f8406c81b9014e0ee2092c0a102c605ac0c18ac71566000400c807703b600ec4d281250f1e2b342bf87e5070a2aec2cd891900390496050816302d6060c5598ac700e22b3c092801d197a1e52092c163014205ac0c18ab3003201dc0ed89a5158e000401d80710b0217040e78acd0e62)))) (q (q (q (ReplayFast.packedGroup 6 0x31fc0138251049e08dc64a8c5d0cb617ec60a402780660cf402e802703ea0334080836715f90406107832903023182066c027020203346304101813a31ac02e81ed0abe155464b8101032e11fa080c2e30aad03361028c96813b0cf401380df03ea006402e834b0066116c0f682070406085463080cd013a00e464b409d8abe155432d91d1235a0c240a5847a807300642b0856306fe324463f8c7b184a3174318809d09420d8c01c80dd806a2de2066c55f0aaa11e423f8149067a009c0fa81e6804f009c19e805d06a20d2c3c480838c7a0a7a013c08300ba009c19d80a381723092013c5610aaa0cf402e80a30abe11fc041825518c20134019852b04164a7c12c8027051e02e4080868081731efc63540a3867a020c12a8c6100ba0d2c1a880330b5e16b42d585290abe167c2aa82810c7a01ac23d917d0eda028c10081df0a3a104c10940a38a32076c3ce408380ba013401981ed0abe155405180b904da03740538083026604fc036847f04b609f205cc0330abe1554490847f08f204fc62b40a380ba157c2aa833b01460994064847e8147017419d81ed18d6028c171825b0e59028e2af855508fe16e423c405d8ac6390c051805d0c8e02e41578c6a8173028c19e81f5003202e463540a3a8d20334630813d03da028c0c0413d8dee0cf2066c33d05ce0332080c2b10cc90336066882880bb040402e80330abe1554490820708fe04f462b410198d6017436a81010286020e0f6852b0abe155423d84790502020a080c52513ea0bac19e8525003207d408040cd806645ea041c0830199040658082f91799017619e805d1051001e616800718f1017636a8525089615542af805d08f611fc13282f080bb0cf402e80c9069e0da408082c1000e30b21b4c52514c90d3e19e805d01923274160852502990b060808007069d030e64b852506ce1b545f5405d867a00cc06181f50032149436a8beb06ce30ac003805d058231da1b3c43d1849030e2d6859f0eda030c36a852517d6299c34f8c968187149436a80c317d50d3e60f852f1851030e0618c24867b14a4292833d0c8e1c2219ec3ad0a4a0cf436a8ae2867b01841c88c7e85e3052c18442c182920c220f3c019061106061608c36806700cc0c085150b56157c2cf8555067a131432181e708fe025418341e785e209940f342f18c86095463086810d1e19cc178433d8066060428a84b5067a09f413287d504d90cf60c084b5009200cc28a81ed0a56157c2aa847f069e09b4053833d00510d3e13181e6867b4a7c44b433784aa3182147cc2318420b1c60e4255984a0a3c635421f8a261e72019c1810a2616ac2cf8033098a01bc00c879c8067126422d81ed0a56085c043820f18c2087c64b8c910c6209544468837085600cc60a42558d0a1a8a0c0c5ab0abe167c2aa84bd097e11ec23c8281043d03ae1a28cee8183030449f80eb03020a3c6d683371b6906060608d0901821b3419b8d04813f105400c8a371a221c8c04f8d0682e30894225415380320d54632410382e247e2023c255191d00fe20a80d306ce00fc3b3801918ca312c015863f06da029425c82950d160da415c800b253a0aa4209878b0ab614f40a9834f076500fe20a80190056034c62583670d3a076c1b4834318ae12d425c80ef089600fc19e87b70c6e1ab40548fdf0e5e040c1ae815b032e4f6c23e8755030100fe20a801901a6315c25a84b9007e011c844835d03f60dbc8fe867d25e6196c56a436f882a00647ef856b27b63a521b6c3690d1a0bdc35c8763095d0da63b584bb18c90d9e20a802086b7000403a43598e8e03621abc34b257d0d563c7800a8693004449243438bda047a036c5630abe14ac036433f84aa376212ec25d24ca010c059433d98ae1edc25d80a501521d8c17b433b8c8601340f5431f8d1e0c7a181c3030c1a382219ac2f3001e50ba0a7d429029d028630580a081ef0ec407b433389f61122155c049055506060c08b08865b45fc01041b7802606da194c12f1c0901ae0f8806a863f1f5c00c40d3a242034a155c33306750a7e4d482aa82130a7c0844293806a0e54510428b8cae3ada136cc6118d60a4464b426b83e2184c30d868f085d01b6036802884a70d2c143422d81520b7a114cc49192e0a6c635422199ba332414d8cb6842702b4149826a83fb06e41dd406b8caa01aa0ddc1fd037609346b2420d8e1e08b204dc03501362f2a0f2c55f0a5219940fb41bb84a607f20cfc9ab13c9066e0d283c5292a209c495889882db0e443d541318d1a1904098416382d200a20a8c6430195048e6f68d9f052236da016c7bb00590416321831e8143184c24781ba80f70b046d240779b6e342c1478d9e80cb3bfc95a401d8ede002a00ad1310fad002e00a800b023e000401d85ed003a0834507401d83a6002a00ac125002a0184005811f00e2000401d8cbd08b244446054015824a0054005811f00e2000401d8019003a019460581db0b0227fc11f81510fa22fcc4378edb230a2f9a032c1a10b82006482690070f9e4d940ed89fc803b0054005811f00e2000401d87730a7d0056005811f02b64414092400ba77e005403293bf024a0054005821b14a605b40d08cbd0b262f5a00ac015277e086a00ac01500ee01ec1c8801c80f705b41e88077002a05b401a8e65071629b401d8cbd14ca16ec707902510da) (ReplayFast.packedGroup 6 0x2760b781628113473c0c64047808e06ea043c6e505f9020e6d783391b5501fe0f681f1004101e698385b680db15b42ad83190602067202fc36b024900260048bc880bb173c9d8857d0a4a004c2f285131db610b47088169032e064c23e81c9051618e424881b718a900e61a092de80671a543448020804f021401440078a4a044c20a8007004e08540a08054800f009c01c82150a4a001c3e685ab0b3e00cc25f8d1b0da900ce20a80270066085201cc0270072050402f82148073009c0f682150676095c064804d007201b402e813700bd01762d785ab00b901b612b8265042a157c2b0868104f6199201cc561042a0a1c1a5833b04ae09940268643000e16bc2d685ab0a4a157c2cf83bb0d0219941589091082a00ce0a58054804f14942958027006600e202ec0b500d900e60138525000e1f3401c834d0da900e629280070f9a1b5432392e8806701341a58174804f325c2d5859f0a4a001c3e6805d098a16b401382571ce6318405c803925961db46128c9104ae4b2c00c84a100661ba464e4039a8d239cc12b8007028a0972013c07f00ba009c1018525000e1f3463085ab0b3e131401c8c5d182a324416a800708c6325464d826500f1009e03f80270ac2158c1bf85ab0b3e149400387cd00ba131462e8c7b18fe09a41b18c251922327460a84a106722e045a284630106325203fc0270b56167c29280070f9a01742628263259601fc140878880ff098c0438525000e1f3400c820318c200e421285610ac60dfc03f40878a4a001c3e68c90804f16ac2cf8525000e1f3402e84c528d2098c0138647060e324400c85610ac60dfc61284a100ff31fc63d8c5d00fe0d8c06e407f943629441c48a4080bb081c02e8269193a31fc49082bc80bb149400387cd0daa4a54a3440278b3e149400387cd0b561314061400780ba065c013807f1d1e02242928199000d017603f8027000e21d46308525210e07b425880890abe155424082e30ae5001e013805d00fe08c4003820f18c202243248c6b1cf617da02ec02700fe08c40038525210e07b42958217010e0ff2003c02700fe08c400c80070ea6149402e4089804e08c400c8525210e16ac2af859f0aaa1dec068809c80ff001c3a980270a4a421c2af855502020224132826300fd02e664b82971849022605c802700a2149484381ed0b5614ac2cf8133027a0524066827108ea022426180a700510336013813d0a4a11dc0669468827b04cc01380510a4a421c0f681f507fe16ac295859f08ea022410b84c2826702e40138525210e07b42948133044e06cc04a82708267009c0038753124a0522080c02700320ab40808415029201440f6852b1052029c014808928d1040600c80cd804e0ab463f85610ac602e41a5837f18ba1d2c01d40b98a4a009c843855f0aaa095c12d825907fa120425880b90146006205cc525004e421c2af855504b60964240851308ce001a049c1e300df06f40924007800e01bc013852508ee1924294870906a251a2037c007004e149484381ed0b5614ac2af85550126120405c80cd00de1a0c0438216819b157c2aa8481004e149484386490b56167c11882af027e05243ea8767098502e62af85550126120400380270a4a421c32481ed0b5614a42b0859f019a08c4157813f04b205243ea826b0986062c15c86648127001c01384750ac6024c1a88e428127009c2958ea9004e11d42b18e4280ff087c24040078172060400385ad0b3e1db406680270a4a421c324855f0aaa0ab4118834b027e01fc09e826c80ff009c15687d51052017e20a8054800f04cc05c8525004e157c2aa877b000e0ab40a4831b0509001e0138525210e04cc05c81ed0b5a14a42b1801900fe07dc00381f501263f0c0fc40078a4a009c84382050b5a01fc00c855f0aaa06042588481088a1dec09980b900a219240f685af1d1e0d2c003879700be500c09a810118e61c8c633405f844e14a429585610052065402f878503c9060609980b90a4a009c294852b0abe15540c08357065e06443bd8199888a20a20c8c0b90266060401384730fd6009c239892104da00642cf85ad0eda22720c0c0270a4a014484385ad06360ab4747801900fe06040f787968303083c102847282931494630826d088a0952099c0b928220d2c013856302664c4c118413f8abe155428a92e2826702e4a088525004e421c2d6801900fe07d463f829316fe0e3457c4101a6ee279c1778af880bb421c2d5859f00b902e605c8525004e421c2d6807f019b006444e40b9819a0b9c01380510a4a421c0f6852b0ac21554118810104da02e463f8c7b184a12cc05380290322066412d803b06c63172080c027046203341738525210e157c2aa84450962095463086810ce6025424040cd804e14942af8555019a04cc15681010ef6020c1334101804e033409982310a4a31e46338c77088a095463086810ce60402099cc6b0a4a157c2aa877b040e11cc13340cd8b5a167c34e876d0a4a009c84386490abe155406682ad0266020c09ec2af0902144c20a879c8267009c118869d00a2149484381ed0a5615842aa826d0172308c25980a7005206440cc825b163600ea066c69d019a31aa080c72318e5033600c85ad0b3e1db42928027210e16ac103820305f61e7204ed0030611017610f84c2804f02740138c6a80672f0c01a8a5e804f)) (q (ReplayFast.packedGroup 6 0x342a018ca15009e020c19c829d1a0500be1aa869d00ea0574525890714d900b60d99050804f04342f6821a804348c4013400380aa024c0018d33004200b4689802f1af600cc6fb862f007a01a466e814b1bea1194a2187b910ca00c48d28df8806301a466e8021007a00cc6fb802f1af6000c6998057021a052c6fa8031005a02cc1528d13006e18bc03d8df308ca07fc64b8c99022a09ec187800f01621d342db804d1b1e406490f903d0c8a14dc221404d807a00cc6fb802f1af6000c699806919ba015c0868021029637d4018802d01660134187403d806637dc0178d7b0042093402c4033805e35ec0338cdd006609246ec4033807a0084001802d005e019c66e863b1be6189c6898d7b006e34cc019807b88c212748c6944280cf000c6998021038a363c04e80031a6600840e28d8f007a0b640968dec807b00b401780b30042000c699825f1b1e00f46fc864f009b1e1416c8dec807b000c16d8d32805f00bc31e880d009a363a017c02f1aaa00846fb803d009a363c12b92cb00f500f60018d3300d2337401e802d1a2600843248df308c6510c3d988351c7200ca026c02100ce00bc6aa804d004207ac134826500f708446fd402f807a0084017825700aa1d6a017cd8f004200bc033c0c500cd00be6c780690006056c01e8d33021a00bc16982db05b236946fc8ded074e09ea034c1450041019e02a8021000634cc6e882030e3100f6010803d00b3051466e403d804200f46d28e731b1e08f46ec403d867e37dc0018d33045e0d1c1698d8e8067052c6fa402d828200860018d331b7e019c010802d1b1e36fc0018d33006602bc9028785059637b2019c0031a66172c03d40219b7e35ec0108109046a00cc6fb8247000634cc086813b028633746fa8057006100ce0168d8f0042042411a80bb01aa406490280331af636fc03f80031a6604341208cdd00ae09140a18df50c0600f46f9863b1d26126c0d48e7b24ea0204034402d800634cc1638dbe800704e40978d1300b204d42608055026e04246df8df51be6127466e8461021a2f6c5e0847d006a0ba4176880d000600b46c74059826a04bc09b80af021236fc64c808900b237e41648d8f101a0b346f681cb0216427422690150aba029202cc137025e0424324805103ba02bc056807f04ee467c00c805901f239dc04b86cb0f35016609b812f015e01646df4089826e04bc05781091b7e0a0c0448df900b3518c80c80591bd9022609b812f015e042473c879f0f4e0a0c6df86c10592363c08581cb0112002a052ce79210e030c755409d85b637e2033c2cf1bf1015620a8dbf082637b402a84131bda10546df805900161e442098ded1bb2105400c8075000200ec11c83610042373c406822b00cd01661628d8e80ab0b346fc4007800e015402c82eb0809016667c80bd0809013e02c8dfa808f17445a7804f28d900ae2c2809d0b9e3b1a003c0550bd21d3406380d10b0a0bfc62b85d1029a001c015804723a608a2023c5e90e9a031c068802b014e1edc02583010b0a0bfc62b85d1029a001c01a91d3008e033494c82d6808f2d5ca0382b71a9614bc6dc402b8b0a0bfc62b85d1029a001c186830b004200ac18282e1097212bc15480a503720c640239319280e0aac0304047856e23ca003c30d0616001c3ea82df009207f4054804718fa052436a40d183c601cc063c06f0f1a078a052c0a7014a312c01584ae803f06d4063801f2919033e27a85471dd5032e0778174819301d40468a52806300c43a440c38ab6428203bc63f00ed028600c831f044501de34780ca80b719f432540599b820a7468a402f9bb235546e78d8f19ba2d040178059022d011e1a581548053011c0ab803f00b601240f980a5005200640ed830a808f016c00c803f02a6011c12984bb252212e4321844b0daa0db42f4800a80b70d54209805b0002047a02dc03f0142105400c80c900a2054c25884ab096e0d2c02381f302a2041418289250d1626bc19b80c302ae0cc40d781b90356016c851855b1e920c443e6405b803210543ca81e11f3e016c03b40c9807e054c05080c906960064023841508962494112405b8222016a064c5d50e4102860a9803f0032011c1448b7d050e0ab420a817100f30cd400c404784d21b741a68767283e0ab407d403f882a0064064803f01a604243478767052900fe00c803f082a054c01080a701c2012c62b813b025e08a48e682b305ca104c06486dd008e18e403580a1037e4a9c34b8e2d023643ec1d7807906361da438240a1a59a1f5a01fc0c90dba07cc20a8019007e00848e68229014e033c1d883af01421f5a023c019082a057c10c813b04424f6c23e8465008e2bea050c48f0141033e20a803f019e0082050c60b0b6e02842ea8702807f032436e841500321d9c31f84bb01a23abc625803f0056075c161833105ee3abc01f81d900320ae43b384130b6a473c3ca40d18032037406881ab007d0376064876708260064a1e8294819303240a98415003203743b584bb01a61a3c04fc2bf013d037620a801901ba034c07183b1054d038e06480dd082a034c347801923820a6416b40dd8192474c0e9803e81a316d42d485af0b4a0ebc07140cd9bf635f414d8dc0819310540108109014e006406481db060103260fd835d00c1030e74c81308173067c03a4007800e08b205ac36b141d) (ReplayFast.packedGroup 6 0x2c707886d10e2398443080790076024458a806107224d443778667266a019203cc03502fa4ecc0728e31273d017e01a806b00be2992035c01f003640da02fc075006a007c707886d1cc24fac0728e3126bd007e005805f0076007c08980050021007e02f803b0016005c00f8035141e01d401e85771c1e21b443888791cc22074430882f00e6292c1e28f0700d6386c2a8806900c201e40149233065501e6a4a828c80e701d40058017006a283c707887110c200f41fa8b1500c20e449a886ef246601940478463079e334a035c3c5034a08ec39a82e727e60e8c34e829104ea0354057405f80ea017c00f402f802e00d405a401f80ea00f42bb800b002e0144027942710da39841de807300a201d401e85770016005c027942710da212c00f802f00a601ac829402f80a2002c36486cb005e0104005874d00ea126400d8011000a071c0388e4100c100be1af80750342126400d800b07b600bc0348741000a071c0388f9d00c101ce0058017009e01e4039401f8016005c360801f009e01cc360807981ca03d4379805280ef4004028401f8d82007c03a803d0aee002c00b8035141e0c544368e6100ee039407a86f314c1007e03a803d0aee002c00b84f1003e16240728073006a283c03b8e6110da383c9a9811300d20dac002803a80ef00d400593b321b200ec98d8a4a80e701d401e85770016005c028804f284e40ac436817d1cc200ec86c931b008101560338501000f297401a80548003000400340718002026a004c0010011006e000801a80db000405c406b8002043a034c0011139019e000840480b7000499240598002255202bc00112b101560008bc080a700045e440518002294a027c001156501360008a57011a2f52012c02500a5012600087cf2012056c455943f1d0a021c5ab40438f0a1dfc0e64031839e34d200bc017000201ca00bc017006200044598022808300045cd403183aa00c201ec85d007900fe34e8b34807b00045df403990ae211434e876b031e193422984ef090a210447f84a70e7e1cf4303403785ea3fac3b68c130b3e168464384ef0286052c0a3855921120c7408487fd173900ce30586fd01ce037c17a832d087e031402d40318002119a017c14f10ed00b60008796805300043ad40238002032200fc001021e00d452c8a6109f201d200cc03514c10056000879a802300043ce400f8002078a006c00124d62f242f7877101ea4204436400387f600060ed80190002104c01f80030f26007c1d9912f01620bcc0018793003e000401f8413225e0ecc058874722661e3c20a8019021245bc0948c5706020c6460c835300722544021400386860064000803f0826007c3ca83b30e9a0edc058800300da08d43c54003800200fc00f8019082a104c1d981090d1e01dc04f400183be000c00080190462004400f800d001e00541a4841508261e540518f950dc6040c3eb860b2532092a00ac01f08260eca006c01f000600440f6801900921f54185841302c21e52000c019068603f400040038826000c1a1801e80070d0c00c8003009207b41ac8795000601240f680190e9a0362001c41503da0064005878f0f22003400f800107663e542d8874d041224941db8a03006606bc0dc8085030a0c5c225800309e2005426284230f9a0c440ad902100e900560008185062e006420a8a15003e07a400685211112161c83c825b007601f41b2836119e9000e0f684c30006421c0e480e8801f000400f800d082a0044104820b06961d1c1a68029006d003600f8415005202bc1d880190002028c1a5831b064607b43ca85e9001a1a5411c878105ae003c2ea804d046219240c5806b0465003e20a8029015e0064006879504e6003c05185e90d2a007c1d882d700020c6c11c832303da176c00a802303d601ac0d6917504e1008e1a686491e31005620a8029015e0064139800f054a09dc000801f063608e434a834d06960c8c0f68003002a06b4274820b0ab205ca00ac1ed0032008c0208119005a07aa006c413003e105401480af07621e543c5856d0ab60064000834d06960c840f6816b046219240d4827f01ae007c00080290826105405783b10f2a1e2c2ad834b069a05ac0288649003208c42b693130885000620a800d000200542258019055a1c2c0aa822500f2088a00ac019001a0184000844b055a005400c80550e0e00c200ac2870512003c383801901420302000c015001a0064156801f142a00f402a804f00020c940308c7d05ba00bc5be80ca809f00f400c830300ad00be0278345005e0a746a54057802a00f400c82ad045616040b5403d8032104c00f8f9504c100560068019055a054c143830501f5003600f8019001a104c014833507650036008801f003202bc01e81af1fd6003400a4043824201c410e400d9fd60a84021800d0b4a1d1c15180af07560ebc2d480a305a222d495082d70c262cda01ec0af003e1d1c00c82ad007a0fa41db805702aa013202bc5d701ee0b42026c0190896397c111403d803e1d1c00c82ad08260edc1158e290bae112c0aa8222805f03ac0274003800604ac687401f86b600ec1aa801f02ba01d200fc019082a00bc00f841302460f54525401f80320aec00f8413082a00bc00c8a1500aa00cc0b38d03053a36aa00fc01f003100de00c8fa70eda112c8bc82228067006402a817f053a))) (q (q (ReplayFast.packedGroup 5 0x8fc00d850d062619cc0058675034e199c04a85870f1a01a42e6803b0e26113401a8049006e010457185cf005e0094393805b2462062418b81b3035a018c0d8401d8016007401a8017000a00ec02980650af603b40d083e128b617e43ed87dd0fbe398401487d110ae21843e1802100c21e349c780688043017c00b8065000a08fc0fa8753002e00d401d87130af6000c00d8585009201043a680270ba214242468047008a010c365872501b60834333802104dd009e3a98003000a00d40038055017e257c0938ae305ce173c0138158803b15ec03a803b0b82007401c80350be221b47309001009d00e601a8017009900de2ba86e91f2614c4392815b02c900ce081805c805f173c02286eb00c1003e001800e8033000c00c40278afa17942e7839e8043022c010401f8dd2053200cc06f001d00363c6800a800b019c001c00d006a00dc525802700ea01ac00580030af2007c00385bd0e82006c2f8886d10f23984425882f005e473c360806f00ca3c1c9f5932d000a153c072806120fe2b9c00c81ad01565254019402f804e01d4005800d005e00ea01bc00b006e009c03a806b0016000c2bc800d003e001c2de874106d617c401d8871239e001458a88610d82044c03080730dde0e4406787270fea0062001c00d004e01d4005800307ee0fd4032836b0075000e00680351496007c003802700ea16f4001806102da0492001c00b000600de00b80648007003401a8a4b077e007c003802700ea16f40de81a50336000c44c83bf001a007c003802700ea16f40358cbd022615d4707881110de00a442b808f018a07d408e82b4801b007c003802700ea16f42ee800b00d61d042f4801b00a2016402b802300ca06842bc887710da21bc73087d110ae01c41df87830f0a40740e08de7007605dc2a5817b02f203941fa80050082044c3e580f3001a3eec07f8e2d00c200f457384ff126600e4372803680e3009c03a8051001601ac43b886f10ae1f44436884b1cc2008c03281a10e82007c003801b00e240740e08de70076153c07291cf000a1b04089907f1f76006403086cb0d922b9c0558b15031601043e5803280e3002c035802700ea0144011806500e2009c011806507b60102038c3e100762c5400280611c82044a035c1dd0021019648d804e803f077400f40198032014a02fc78d00d1007e24c800b00ea017c0288023009e007c03580711c1e21b49048e6100c22c5403b803a803f017c020805f00a2008c027801f00ea126400d8587012240dc0388e0f0ae221b48568e6102b64c64469405f806a017c0e88a0e80bf007c00d805f206e044a02fc03500be292c03a801f0a2a) (ReplayFast.packedGroup 4 0xd4020801d030e005c0098009000a01a400d80ed00c2002c00a871d07ea090c000814d01b639347708455064e00aa00dc01100c9005e00e8017162a00b200bc035008100560d08fe51faa15248134009801200d4029401183aa060a004c009002a002403a80110e82007438e8035000a02342e0907b009d0046008800983aa0024002843500c90026005801700ca0684003878d00d61324083800501e201a42e685e50bbe007401a858500121b0498d80410e6a0f6c86b8c35186e34bc3ed8f8110820e8c26582d51a6234742898374801300740c3800500ca0684078801b000e1e34034871d099200d4010803d001215ec26a884d22ae214c3e8883d0fc6253423590d9038600a402083bf1f121d3406d90ef1d0601840158fe5029900862c2801d030e1e34035810700ca006c38e85d10bca00d42898d35186e00c4439844f27fa0f6c22882790f5a01040dc804b0f3d007600e84c9006a0014001803b01e2008403a802300da2014032402180760014005801d004200f400b833300c9008601d800b0e2600740028035024a068479b85f90fb61f74014885710c2008400385d10f1a01a42e6803715c610b40194021886a001200ec06f0032002c00e803d006a014c3c680690076001403281a11e6e17e43ed87dd1cc200a43e8885710c2)) (q (ReplayFast.packedGroup 2 0x1940c38007072201847c488a0800f019401a8007149606941e2925f24961b9437480611712044a003c065006a002c58a88a480030004028400380161e3400c40018032002c02f8001006a0044004804f000a435c3ed8f090fa2068c2e687350006026458b875d016e00fc0034003805e007a000c00d0006) (ReplayFast.packedGroup 0 0x37800f000600ec03280011dca0012001c001000601a400280350016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28250 : (runProg 6 (evenMask 217) (s28250,get4 s28250 0) p28250).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3942 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h16 h23 h30 h56 h60 h64 h76 h78 h80 h87 h92 h94 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28250 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3553,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z908,Z4903,Z908,Z908⟩,⟨Z1625,(R (R Z5859 u56 56) u120 120),Z1625,Z1625⟩,⟨(R u49 Z2492 49),Z7835,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z173,Z3774,Z173,Z173⟩,⟨(R Z1089 u87 87),Z5207,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1888,(R (R (R Z6536 u30 30) u92 92) u94 94),Z1888,Z1888⟩,Z2681⟩,⟨⟨(R Z347 u87 87),Z4208,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R Z1248 u87 87),(R (R Z5404 u56 56) u120 120),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2062,(R Z6982 u92 92),Z2062,Z2062⟩,Z2992⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z4708,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R Z1411 u92 92),Z5672,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 (R u76 Z2272 76) 107),(R (R Z7503 u30 30) u94 94),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,(R u128 Z3242 128)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3595,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z970,(R Z5086 u78 78),Z970,Z970⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6046,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2518 113)⟩,⟨⟨(R u1 Z213 1),Z3861,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1122,Z5247,Z1122,Z1122⟩,⟨Z1962,Z6638,Z1962,Z1962⟩,(R Z2756 u56 56)⟩,⟨⟨Z372,Z4432,Z372,Z372⟩,⟨Z1286,Z5463,Z1286,Z1286⟩,⟨(R Z2101 u120 120),Z7101,(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R Z3047 u124 124)⟩,⟨⟨(R u45 Z622 45),Z4774,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1489 u30 30),Z5727,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2315 109),(R (R Z7598 u30 30) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3670,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z999,(R Z5130 u78 78),Z999,Z999⟩,⟨Z1780,Z6296,Z1780,Z1780⟩,(R u113 Z2554 113)⟩,⟨⟨Z263,Z3885,Z263,Z263⟩,⟨(R u23 Z1151 23),(R (R Z5299 u56 56) u120 120),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1992,(R Z6796 u92 92),Z1992,Z1992⟩,Z2787⟩,⟨⟨(R u80 Z393 80),Z4508,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1321,(R (R Z5505 u56 56) u120 120),Z1321,Z1321⟩,⟨Z2205,(R Z7217 u92 92),Z2205,Z2205⟩,(R u109 Z3134 109)⟩,⟨⟨(R Z747 u16 16),Z4826,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1573,(R (R Z5764 u56 56) u120 120),Z1573,Z1573⟩,⟨(R u45 Z2333 45),(R (R Z7658 u30 30) u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3719,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1025,(R (R (R Z5174 u56 56) u78 78) u120 120),Z1025,Z1025⟩,⟨Z1850,(R (R Z6414 u30 30) u94 94),Z1850,Z1850⟩,(R u113 Z2616 113)⟩,⟨⟨(R Z298 u78 78),Z4047,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1171 23),Z5352,(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨Z2035,Z6869,Z2035,Z2035⟩,(R u113 Z2937 113)⟩,⟨⟨Z478,Z4620,Z478,Z478⟩,⟨Z1361,(R (R Z5628 u56 56) u120 120),Z1361,Z1361⟩,⟨(R u107 Z2233 107),Z7406,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u128 Z3185 128)⟩,⟨⟨(R u80 Z823 80),Z4859,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u23 Z1589 23),(R (R Z5803 u56 56) u120 120),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7742 u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3560,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z923,(R Z5062 u78 78),Z923,Z923⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5868,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u113 Z2506 113)⟩,⟨⟨Z177,Z3810,Z177,Z177⟩,⟨(R Z1094 u87 87),Z5216,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u45 Z1898 45),(R Z6558 u92 92),(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R u113 Z2708 113)⟩,⟨⟨(R Z351 u87 87),(R (R Z4239 u56 56) u120 120),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R (R Z1252 u87 87) u120 120),(R (R Z5413 u56 56) u120 120),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z2077,(R Z6999 u92 92),Z2077,Z2077⟩,(R Z2996 u124 124)⟩,⟨⟨(R u107 Z551 107),(R Z4752 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1418,(R (R Z5694 u56 56) u120 120),Z1418,Z1418⟩,⟨(R u45 Z2298 45),(R Z7523 u92 92),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3255⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3615,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z985 u87 87),(R Z5094 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1748,Z6074,Z1748,Z1748⟩,(R u49 Z2523 49)⟩,⟨⟨(R u65 Z227 65),Z3868,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1131,(R (R Z5264 u56 56) u120 120),Z1131,Z1131⟩,⟨Z1969,Z6678,Z1969,Z1969⟩,Z2769⟩,⟨⟨(R Z378 u16 16),(R (R Z4454 u56 56) u120 120),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1299,Z5474,Z1299,Z1299⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7115,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u109 Z659 109),Z4794,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1504,(R (R Z5734 u56 56) u120 120),Z1504,Z1504⟩,⟨(R u109 Z2321 109),(R Z7633 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3677,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1003,(R Z5143 u78 78),Z1003,Z1003⟩,⟨(R u43 Z1789 43),(R (R Z6314 u30 30) u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2558 113)⟩,⟨⟨Z272,(R Z3980 u78 78),Z272,Z272⟩,⟨(R u23 Z1155 23),Z5305,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1996,(R (R Z6820 u30 30) u94 94),Z1996,Z1996⟩,Z2827⟩,⟨⟨Z398,(R (R Z4537 u56 56) u120 120),Z398,Z398⟩,⟨(R Z1330 u30 30),Z5593,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u43 Z2214 43),(R Z7228 u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u80 Z752 80),(R (R Z4834 u56 56) u120 120),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u23 Z1577 23),(R (R Z5770 u56 56) u120 120),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u45 Z2337 45),(R (R (R Z7688 u30 30) u92 92) u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3739,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1034,(R (R (R Z5183 u56 56) u78 78) u120 120),Z1034,Z1034⟩,⟨Z1859,(R Z6456 u92 92),Z1859,Z1859⟩,(R u60 Z2636 60)⟩,⟨⟨(R u23 Z303 23),(R Z4144 u78 78),(R u23 Z303 23),(R u23 Z303 23)⟩,⟨(R u23 Z1203 23),Z5361,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2044,Z6895,Z2044,Z2044⟩,(R u60 Z2958 60)⟩,⟨⟨(R u76 Z489 76),Z4644,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1382,(R (R Z5643 u56 56) u120 120),Z1382,Z1382⟩,⟨(R u107 Z2238 107),Z7429,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u128 Z3196 128)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4872 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1599,(R (R Z5819 u56 56) u120 120),Z1599,Z1599⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7770 u30 30) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z930,(R Z5071 u78 78),Z930,Z930⟩,⟨(R u128 Z1660 128),(R Z5990 u92 92),(R u128 Z1660 128),(R u128 Z1660 128)⟩,(R u113 Z2510 113)⟩,⟨⟨(R u76 Z185 76),Z3817,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1099,Z5235,Z1099,Z1099⟩,⟨(R u109 Z1925 109),(R (R Z6574 u30 30) u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2718 113)⟩,⟨⟨Z356,Z4293,Z356,Z356⟩,⟨Z1267,(R (R Z5439 u56 56) u120 120),Z1267,Z1267⟩,⟨Z2084,(R (R Z7004 u30 30) u94 94),Z2084,Z2084⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨(R u107 Z558 107),(R Z4757 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u60 Z1426 60),Z5701,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2306 45),(R (R Z7569 u30 30) u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u128 Z3300 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z990,(R Z5115 u78 78),Z990,Z990⟩,⟨Z1770,Z6122,Z1770,Z1770⟩,(R u49 Z2528 49)⟩,⟨⟨(R u65 Z237 65),Z3876,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1140,Z5271,Z1140,Z1140⟩,⟨Z1981,Z6779,Z1981,Z1981⟩,Z2779⟩,⟨⟨Z382,Z4470,Z382,Z382⟩,⟨Z1306,Z5483,Z1306,Z1306⟩,⟨Z2176,(R (R Z7139 u30 30) u94 94),Z2176,Z2176⟩,(R u45 Z3108 45)⟩,⟨⟨(R Z665 u78 78),Z4802,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1510,(R (R Z5743 u56 56) u120 120),Z1510,Z1510⟩,⟨(R u109 Z2325 109),(R Z7644 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3684,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1007,(R Z5149 u78 78),Z1007,Z1007⟩,⟨(R u107 Z1819 107),Z6332,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u49 Z2578 49)⟩,⟨⟨Z283,Z4032,Z283,Z283⟩,⟨(R u23 Z1159 23),(R (R Z5323 u56 56) u120 120),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2018,(R (R (R Z6839 u30 30) u92 92) u94 94),Z2018,Z2018⟩,(R (R Z2836 u87 87) u120 120)⟩,⟨⟨(R u1 Z420 1),Z4568,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1353,Z5603,Z1353,Z1353⟩,⟨(R u43 Z2224 43),(R (R (R Z7248 u30 30) u92 92) u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4844,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u23 Z1581 23),(R (R Z5779 u56 56) u120 120),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u109 Z2357 109),(R (R Z7703 u30 30) u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3452⟩⟩,⟨⟨⟨Z148,Z3760,Z148,Z148⟩,⟨(R Z1040 u92 92),(R Z5192 u78 78),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1870,Z6472,Z1870,Z1870⟩,(R Z2651 u56 56)⟩,⟨⟨(R u23 Z310 23),(R Z4166 u78 78),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1209 23),(R (R Z5369 u56 56) u120 120),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2049,Z6915,Z2049,Z2049⟩,Z2965⟩,⟨⟨(R u76 Z501 76),(R (R Z4660 u56 56) u120 120),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1399,(R (R Z5649 u56 56) u120 120),Z1399,Z1399⟩,⟨(R u43 Z2243 43),(R (R (R Z7444 u30 30) u92 92) u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4885 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1605,(R (R Z5833 u56 56) u120 120),Z1605,Z1605⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7774 u30 30) u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3585,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z934,(R Z5079 u78 78),Z934,Z934⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6010,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2514 113)⟩,⟨⟨Z194,Z3854,Z194,Z194⟩,⟨Z1107,Z5241,Z1107,Z1107⟩,⟨Z1943,(R (R Z6588 u30 30) u94 94),Z1943,Z1943⟩,(R u113 Z2726 113)⟩,⟨⟨Z363,(R (R Z4353 u56 56) u120 120),Z363,Z363⟩,⟨Z1279,Z5449,Z1279,Z1279⟩,⟨Z2093,(R (R Z7044 u30 30) u94 94),Z2093,Z2093⟩,(R u107 Z3041 107)⟩,⟨⟨(R u80 (R u76 Z604 76) 80),(R Z4767 u78 78),(R u80 (R u76 Z604 76) 80),(R u80 (R u76 Z604 76) 80)⟩,⟨Z1466,Z5709,Z1466,Z1466⟩,⟨(R u45 Z2310 45),Z7586,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3637,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z995,(R (R (R Z5123 u56 56) u78 78) u120 120),Z995,Z995⟩,⟨Z1775,Z6150,Z1775,Z1775⟩,(R u113 Z2550 113)⟩,⟨⟨Z249,Z3881,Z249,Z249⟩,⟨(R Z1146 u94 94),Z5284,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1988,Z6789,Z1988,Z1988⟩,(R Z2783 u120 120)⟩,⟨⟨(R u80 Z388 80),(R (R Z4497 u56 56) u120 120),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1311,(R (R Z5495 u56 56) u120 120),Z1311,Z1311⟩,⟨Z2201,Z7149,Z2201,Z2201⟩,(R u45 Z3119 45)⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4806,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R Z1516 u94 94),(R (R Z5749 u56 56) u120 120),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨Z2329,(R (R Z7653 u30 30) u94 94),Z2329,Z2329⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3710,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1018,(R (R (R Z5161 u56 56) u78 78) u120 120),Z1018,Z1018⟩,⟨Z1833,Z6356,Z1833,Z1833⟩,(R u113 Z2604 113)⟩,⟨⟨(R Z294 u78 78),(R (R Z4036 u56 56) u120 120),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1165 23),Z5347,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2026,(R (R Z6850 u30 30) u94 94),Z2026,Z2026⟩,(R u113 Z2921 113)⟩,⟨⟨Z455,(R (R Z4575 u56 56) u120 120),Z455,Z455⟩,⟨(R Z1357 u92 92),Z5612,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2228 107),Z7399,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u80 Z813 80),Z4854,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1585,(R (R Z5785 u56 56) u120 120),Z1585,Z1585⟩,⟨(R u109 Z2363 109),(R (R (R Z7737 u30 30) u92 92) u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3460⟩⟩,⟨⟨⟨Z164,Z3764,Z164,Z164⟩,⟨Z1067,Z5198,Z1067,Z1067⟩,⟨Z1884,Z6486,Z1884,Z1884⟩,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨Z333,(R (R (R Z4176 u56 56) u78 78) u120 120),Z333,Z333⟩,⟨Z1218,Z5380,Z1218,Z1218⟩,⟨Z2054,(R (R Z6973 u30 30) u94 94),Z2054,Z2054⟩,Z2982⟩,⟨⟨(R u43 Z525 43),Z4692,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1407 u92 92),Z5664,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z7456 u30 30) u94 94),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3237⟩,⟨⟨Z904,Z4896,Z904,Z904⟩,⟨Z1617,(R (R Z5843 u56 56) u120 120),Z1617,Z1617⟩,⟨(R u128 (R u80 Z2477 80) 128),(R (R Z7791 u30 30) u94 94),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3555,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z920,(R Z5057 u78 78),Z920,Z920⟩,⟨Z1630,Z5862,Z1630,Z1630⟩,⟨(R u49 Z2496 49),Z7838,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z174,Z3787,Z174,Z174⟩,⟨(R Z1090 u87 87),Z5209,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1889,(R Z6550 u92 92),Z1889,Z1889⟩,(R u49 Z2682 49)⟩,⟨⟨Z348,Z4224,Z348,Z348⟩,⟨(R (R Z1249 u87 87) u120 120),(R (R Z5408 u56 56) u120 120),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2064,(R (R Z6983 u30 30) u94 94),Z2064,Z2064⟩,(R Z2993 u124 124)⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R (R Z4716 u56 56) u120 120),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1412,(R (R Z5676 u56 56) u120 120),Z1412,Z1412⟩,⟨(R u107 Z2273 107),Z7507,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u128 Z3244 128)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3596,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z971,(R Z5089 u78 78),Z971,Z971⟩,⟨Z1731,Z6054,Z1731,Z1731⟩,(R u113 Z2519 113)⟩,⟨⟨(R u65 Z221 65),Z3863,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1124,Z5253,Z1124,Z1124⟩,⟨Z1964,Z6658,Z1964,Z1964⟩,(R Z2757 u56 56)⟩,⟨⟨(R Z374 u16 16),Z4440,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1287,(R (R Z5469 u56 56) u120 120),Z1287,Z1287⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7108 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u60 Z3067 60)⟩,⟨⟨(R u45 Z628 45),Z4779,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1490 u30 30),(R (R Z5728 u56 56) u120 120),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2316 109),(R (R Z7600 u30 30) u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3671,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1000,(R Z5133 u78 78),Z1000,Z1000⟩,⟨Z1781,Z6304,Z1781,Z1781⟩,(R u113 Z2555 113)⟩,⟨⟨Z267,Z3886,Z267,Z267⟩,⟨(R u23 Z1152 23),Z5301,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1993,Z6801,Z1993,Z1993⟩,(R u23 Z2802 23)⟩,⟨⟨(R u80 Z394 80),Z4512,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1322,Z5587,Z1322,Z1322⟩,⟨Z2206,(R (R Z7218 u30 30) u94 94),Z2206,Z2206⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z748 u16 16),Z4827,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u23 Z1574 23),Z5766,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u45 Z2334 45),Z7665,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3724,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1027,(R Z5176 u78 78),Z1027,Z1027⟩,⟨Z1853,(R (R Z6416 u30 30) u94 94),Z1853,Z1853⟩,(R u113 Z2617 113)⟩,⟨⟨(R Z299 u78 78),Z4048,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1172 23),Z5353,(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z2038,Z6872,Z2038,Z2038⟩,Z2942⟩,⟨⟨(R Z480 u12 12),Z4628,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1362,(R (R Z5634 u56 56) u120 120),Z1362,Z1362⟩,⟨(R u107 Z2234 107),(R (R Z7414 u30 30) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u128 Z3186 128)⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4861,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u23 Z1590 23),(R (R Z5807 u56 56) u120 120),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7744 u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3561,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z924,(R Z5066 u78 78),Z924,Z924⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5871 u56 56) u120 120),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u113 Z2507 113)⟩,⟨⟨(R u76 Z181 76),Z3811,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1095,Z5217,Z1095,Z1095⟩,⟨Z1913,(R (R Z6570 u30 30) u94 94),Z1913,Z1913⟩,(R u113 Z2712 113)⟩,⟨⟨(R Z352 u87 87),(R (R Z4240 u56 56) u120 120),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1253 u120 120),(R (R Z5414 u56 56) u120 120),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2079,(R (R Z7001 u30 30) u94 94),Z2079,Z2079⟩,Z2997⟩,⟨⟨(R u107 Z554 107),(R Z4753 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u60 Z1420 60),Z5696,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2299 45),(R Z7526 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3263⟩⟩,⟨⟨⟨Z35,Z3616,Z35,Z35⟩,⟨Z986,(R Z5096 u78 78),Z986,Z986⟩,⟨Z1754,Z6086,Z1754,Z1754⟩,(R u49 Z2524 49)⟩,⟨⟨(R u65 Z231 65),Z3873,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1133,Z5266,Z1133,Z1133⟩,⟨Z1975,Z6694,Z1975,Z1975⟩,Z2770⟩,⟨⟨(R Z379 u16 16),(R (R Z4455 u56 56) u120 120),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1302,Z5476,Z1302,Z1302⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z7128 u30 30) u92 92) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u109 Z660 109),(R (R Z4795 u56 56) u120 120),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1506,Z5736,Z1506,Z1506⟩,⟨(R u109 Z2322 109),(R (R Z7634 u30 30) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3680,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1004,(R (R (R Z5144 u56 56) u78 78) u120 120),Z1004,Z1004⟩,⟨(R u43 Z1802 43),(R (R Z6316 u30 30) u94 94),(R u43 Z1802 43),(R u43 Z1802 43)⟩,Z2574⟩,⟨⟨Z273,Z4000,Z273,Z273⟩,⟨(R u23 Z1156 23),Z5306,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1999,Z6824,Z1999,Z1999⟩,Z2830⟩,⟨⟨(R u80 Z399 80),(R (R Z4538 u56 56) u120 120),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1341,(R (R Z5594 u56 56) u120 120),Z1341,Z1341⟩,⟨(R u43 Z2218 43),(R (R Z7229 u30 30) u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u80 Z758 80),Z4836,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1578,Z5774,Z1578,Z1578⟩,⟨(R u45 Z2338 45),(R Z7693 u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1036 u92 92),(R Z5185 u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1862,(R (R Z6458 u30 30) u94 94),Z1862,Z1862⟩,(R u60 Z2637 60)⟩,⟨⟨Z304,(R Z4148 u78 78),Z304,Z304⟩,⟨(R u23 Z1204 23),Z5362,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2046,Z6906,Z2046,Z2046⟩,(R u60 Z2959 60)⟩,⟨⟨Z495,Z4645,Z495,Z495⟩,⟨Z1383,Z5645,Z1383,Z1383⟩,⟨(R u107 Z2239 107),(R Z7434 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u128 Z3198 128)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4878,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1601,(R (R Z5824 u56 56) u120 120),Z1601,Z1601⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7771 u30 30) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z931,(R Z5075 u78 78),Z931,Z931⟩,⟨(R u128 (R u80 Z1661 80) 128),(R Z5992 u92 92),(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,(R u113 Z2511 113)⟩,⟨⟨Z186,Z3823,Z186,Z186⟩,⟨Z1101,Z5236,Z1101,Z1101⟩,⟨(R u109 Z1930 109),(R (R Z6578 u30 30) u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2719 113)⟩,⟨⟨Z357,Z4295,Z357,Z357⟩,⟨Z1275,Z5442,Z1275,Z1275⟩,⟨Z2086,(R (R Z7005 u30 30) u94 94),Z2086,Z2086⟩,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4763 u78 78),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u60 Z1428 60),(R (R Z5703 u56 56) u120 120),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2307 45),Z7570,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3632,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z991,(R Z5116 u78 78),Z991,Z991⟩,⟨Z1771,(R Z6130 u92 92),Z1771,Z1771⟩,(R u49 Z2529 49)⟩,⟨⟨(R u65 Z239 65),Z3878,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1142 u94 94),(R (R Z5273 u56 56) u120 120),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1982,Z6781,Z1982,Z1982⟩,Z2780⟩,⟨⟨Z383,Z4476,Z383,Z383⟩,⟨Z1307,(R (R Z5484 u56 56) u120 120),Z1307,Z1307⟩,⟨Z2177,(R (R Z7141 u30 30) u94 94),Z2177,Z2177⟩,(R u45 Z3113 45)⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4803,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R Z1513 u94 94),Z5745,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2326 109),(R Z7647 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3352⟩⟩,⟨⟨⟨Z87,Z3688,Z87,Z87⟩,⟨Z1008,(R (R (R Z5153 u56 56) u78 78) u120 120),Z1008,Z1008⟩,⟨(R u107 Z1827 107),Z6334,(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2600⟩,⟨⟨Z285,(R (R Z4033 u56 56) u120 120),Z285,Z285⟩,⟨(R u23 Z1160 23),Z5340,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2020,(R Z6840 u92 92),Z2020,Z2020⟩,(R (R Z2837 u87 87) u120 120)⟩,⟨⟨(R u65 Z437 65),Z4572,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R Z5604 u56 56) u120 120),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u43 Z2225 43),(R (R Z7257 u30 30) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3158⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z4845 u56 56) u120 120),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1582,Z5781,Z1582,Z1582⟩,⟨(R u109 Z2358 109),(R (R (R Z7733 u30 30) u92 92) u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3454⟩⟩,⟨⟨⟨Z160,Z3761,Z160,Z160⟩,⟨(R Z1041 u92 92),Z5195,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1875,Z6474,Z1875,Z1875⟩,Z2664⟩,⟨⟨(R u23 Z314 23),(R Z4168 u78 78),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1212,Z5371,Z1212,Z1212⟩,⟨Z2050,(R (R Z6937 u30 30) u94 94),Z2050,Z2050⟩,Z2971⟩,⟨⟨Z505,Z4676,Z505,Z505⟩,⟨Z1401,Z5658,Z1401,Z1401⟩,⟨(R u43 Z2244 43),(R Z7448 u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4887,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1610,(R (R Z5834 u56 56) u120 120),Z1610,Z1610⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7778 u30 30) u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3586,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z936,(R Z5080 u78 78),Z936,Z936⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6018,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u113 Z2515 113)⟩,⟨⟨(R u1 Z195 1),Z3858,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1108,Z5242,Z1108,Z1108⟩,⟨Z1955,(R (R Z6590 u30 30) u94 94),Z1955,Z1955⟩,Z2731⟩,⟨⟨Z365,(R (R Z4355 u56 56) u120 120),Z365,Z365⟩,⟨Z1281,(R (R Z5450 u56 56) u120 120),Z1281,Z1281⟩,⟨(R Z2096 u120 120),(R (R Z7073 u30 30) u94 94),(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u80 (R u76 Z609 76) 80),Z4771,(R u80 (R u76 Z609 76) 80),(R u80 (R u76 Z609 76) 80)⟩,⟨Z1477,(R (R Z5713 u56 56) u120 120),Z1477,Z1477⟩,⟨(R u45 Z2311 45),(R (R (R Z7588 u30 30) u92 92) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z996,(R Z5125 u78 78),Z996,Z996⟩,⟨Z1777,Z6174,Z1777,Z1777⟩,(R u113 Z2551 113)⟩,⟨⟨Z258,Z3882,Z258,Z258⟩,⟨(R Z1147 u94 94),(R (R Z5288 u56 56) u120 120),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1989,Z6791,Z1989,Z1989⟩,(R Z2784 u120 120)⟩,⟨⟨(R u80 Z390 80),(R (R Z4498 u56 56) u120 120),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1315,(R (R Z5499 u56 56) u120 120),Z1315,Z1315⟩,⟨Z2202,Z7160,Z2202,Z2202⟩,(R u45 Z3121 45)⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4808,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R Z1517 u94 94),Z5752,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2330 45),(R (R Z7654 u30 30) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3713,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1019,(R Z5163 u78 78),Z1019,Z1019⟩,⟨Z1837,(R Z6364 u92 92),Z1837,Z1837⟩,(R u113 Z2605 113)⟩,⟨⟨(R Z295 u78 78),Z4042,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1167 23),(R (R Z5348 u56 56) u120 120),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2028,(R (R Z6851 u30 30) u94 94),Z2028,Z2028⟩,(R u113 Z2924 113)⟩,⟨⟨Z459,(R (R Z4576 u56 56) u120 120),Z459,Z459⟩,⟨(R Z1358 u94 94),(R (R Z5613 u56 56) u120 120),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2229 107),Z7400,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R Z4855 u56 56) u120 120),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u23 Z1586 23),(R (R Z5792 u56 56) u120 120),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R Z2381 u78 78),(R (R (R Z7738 u30 30) u92 92) u94 94),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3462⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3765,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1076,Z5203,Z1076,Z1076⟩,⟨Z1885,(R (R Z6498 u30 30) u94 94),Z1885,Z1885⟩,(R Z2677 u120 120)⟩,⟨⟨Z335,(R Z4184 u78 78),Z335,Z335⟩,⟨Z1238,(R (R Z5386 u56 56) u120 120),Z1238,Z1238⟩,⟨Z2056,Z6974,Z2056,Z2056⟩,Z2989⟩,⟨⟨(R u43 Z530 43),(R (R Z4694 u56 56) u120 120),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z1408 u92 92),Z5666,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z7457 u30 30) u94 94),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,(R u128 Z3238 128)⟩,⟨⟨Z905,Z4897,Z905,Z905⟩,⟨(R Z1619 u87 87),(R (R Z5853 u56 56) u120 120),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u128 (R u80 Z2480 80) 128),(R (R Z7792 u30 30) u94 94),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3557,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z921,(R Z5058 u78 78),Z921,Z921⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z5864 u56 56) u120 120),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,(R u49 Z2499 49)⟩,⟨⟨(R u76 Z175 76),Z3794,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1091 u87 87),Z5210,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1890,(R Z6552 u92 92),Z1890,Z1890⟩,(R u49 Z2688 49)⟩,⟨⟨(R Z349 u87 87),(R (R Z4237 u56 56) u120 120),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R (R Z1250 u87 87) u120 120),Z5410,(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2067,Z6990,Z2067,Z2067⟩,(R Z2994 u124 124)⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (R Z4720 u56 56) u120 120),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1414,(R (R Z5683 u56 56) u120 120),Z1414,Z1414⟩,⟨(R u107 (R u76 Z2275 76) 107),(R (R Z7513 u30 30) u94 94),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3613,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z982,(R Z5090 u78 78),Z982,Z982⟩,⟨Z1742,(R (R Z6066 u30 30) u94 94),Z1742,Z1742⟩,(R u113 Z2521 113)⟩,⟨⟨(R u65 Z225 65),Z3864,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1127,(R (R Z5254 u56 56) u120 120),Z1127,Z1127⟩,⟨Z1965,Z6664,Z1965,Z1965⟩,Z2759⟩,⟨⟨(R Z375 u16 16),Z4452,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1292,Z5472,Z1292,Z1292⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7109 u30 30) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u45 Z634 45),(R (R Z4780 u56 56) u120 120),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1492,Z5731,Z1492,Z1492⟩,⟨(R u109 Z2317 109),(R (R Z7601 u30 30) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3672,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1001,(R (R (R Z5134 u56 56) u78 78) u120 120),Z1001,Z1001⟩,⟨Z1782,(R Z6310 u92 92),Z1782,Z1782⟩,(R u113 Z2556 113)⟩,⟨⟨Z270,Z3942,Z270,Z270⟩,⟨(R u23 Z1153 23),Z5302,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1994,Z6802,Z1994,Z1994⟩,(R u23 Z2805 23)⟩,⟨⟨(R u80 Z396 80),Z4514,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1323,Z5590,Z1323,Z1323⟩,⟨(R u43 Z2212 43),Z7225,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u109 Z3139 109)⟩,⟨⟨(R Z749 u16 16),Z4828,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1575,Z5767,Z1575,Z1575⟩,⟨(R u45 Z2335 45),Z7676,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3733,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1028,(R (R (R Z5179 u56 56) u78 78) u120 120),Z1028,Z1028⟩,⟨Z1856,Z6450,Z1856,Z1856⟩,Z2626⟩,⟨⟨Z300,(R Z4124 u78 78),Z300,Z300⟩,⟨(R u23 Z1173 23),Z5358,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z2041,Z6889,Z2041,Z2041⟩,Z2946⟩,⟨⟨(R Z483 u12 12),Z4632,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1365,Z5638,Z1365,Z1365⟩,⟨(R u107 Z2235 107),(R Z7424 u92 92),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3189⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4864 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1591,(R (R Z5812 u56 56) u120 120),Z1591,Z1591⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7746 u92 92),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3564,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z926,(R Z5068 u78 78),Z926,Z926⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5972,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u113 Z2508 113)⟩,⟨⟨(R u76 Z182 76),Z3813,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1096,(R (R Z5218 u56 56) u120 120),Z1096,Z1096⟩,⟨(R u109 Z1918 109),(R (R Z6572 u30 30) u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2713 113)⟩,⟨⟨Z353,Z4246,Z353,Z353⟩,⟨Z1254,Z5432,Z1254,Z1254⟩,⟨Z2080,(R (R Z7002 u30 30) u94 94),Z2080,Z2080⟩,(R Z2998 u124 124)⟩,⟨⟨(R u107 Z556 107),(R Z4755 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u60 Z1422 60),(R (R Z5698 u56 56) u120 120),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2300 45),(R (R Z7531 u30 30) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3618,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z988 u87 87),(R (R (R Z5098 u56 56) u78 78) u120 120),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1768,Z6094,Z1768,Z1768⟩,(R u49 Z2525 49)⟩,⟨⟨(R u65 Z232 65),Z3874,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1134,Z5267,Z1134,Z1134⟩,⟨Z1976,(R (R Z6722 u30 30) u94 94),Z1976,Z1976⟩,Z2777⟩,⟨⟨Z380,(R (R Z4456 u56 56) u120 120),Z380,Z380⟩,⟨Z1304,(R (R Z5477 u56 56) u120 120),Z1304,Z1304⟩,⟨Z2155,(R Z7129 u92 92),Z2155,Z2155⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u109 Z663 109),Z4800,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1507,(R (R Z5739 u56 56) u120 120),Z1507,Z1507⟩,⟨(R u109 Z2323 109),Z7641,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3682,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1005,(R Z5146 u78 78),Z1005,Z1005⟩,⟨(R u107 Z1815 107),Z6318,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2575⟩,⟨⟨Z276,Z4004,Z276,Z276⟩,⟨(R u23 Z1157 23),(R (R Z5308 u56 56) u120 120),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2006,Z6827,Z2006,Z2006⟩,(R Z2834 u120 120)⟩,⟨⟨Z402,(R (R Z4540 u56 56) u120 120),Z402,Z402⟩,⟨Z1342,Z5601,Z1342,Z1342⟩,⟨(R u43 Z2222 43),Z7236,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u109 Z3147 109)⟩,⟨⟨Z764,Z4837,Z764,Z764⟩,⟨Z1579,(R (R Z5775 u56 56) u120 120),Z1579,Z1579⟩,⟨(R u45 Z2339 45),(R (R Z7697 u30 30) u94 94),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3418⟩⟩,⟨⟨⟨Z139,Z3758,Z139,Z139⟩,⟨(R Z1037 u92 92),(R (R (R Z5188 u56 56) u78 78) u120 120),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1863,(R (R Z6460 u30 30) u94 94),Z1863,Z1863⟩,(R u60 Z2643 60)⟩,⟨⟨(R u23 Z308 23),(R Z4152 u78 78),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1206 23),Z5363,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2047,(R Z6907 u92 92),Z2047,Z2047⟩,(R u60 Z2960 60)⟩,⟨⟨(R u76 Z499 76),Z4647,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1385,Z5646,Z1385,Z1385⟩,⟨(R u107 Z2240 107),(R (R Z7435 u30 30) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4879 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1602,(R (R Z5828 u56 56) u120 120),Z1602,Z1602⟩,⟨Z2435,(R (R Z7772 u30 30) u94 94),Z2435,Z2435⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3578,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z932,(R Z5076 u78 78),Z932,Z932⟩,⟨(R u128 (R u80 Z1671 80) 128),(R (R Z5994 u30 30) u94 94),(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,(R u113 Z2512 113)⟩,⟨⟨(R u76 Z187 76),Z3830,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1102,Z5238,Z1102,Z1102⟩,⟨(R u109 Z1931 109),(R (R Z6582 u30 30) u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2720 113)⟩,⟨⟨Z359,(R (R Z4297 u56 56) u120 120),Z359,Z359⟩,⟨Z1276,Z5444,Z1276,Z1276⟩,⟨Z2088,(R (R Z7007 u30 30) u94 94),Z2088,Z2088⟩,(R u43 Z3018 43)⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R (R Z4764 u56 56) u78 78) u120 120),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u60 Z1431 60),(R (R Z5704 u56 56) u120 120),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2308 45),(R Z7578 u92 92),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3633,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z993,(R Z5118 u78 78),Z993,Z993⟩,⟨Z1772,(R (R Z6133 u30 30) u94 94),Z1772,Z1772⟩,(R u49 Z2532 49)⟩,⟨⟨Z244,Z3879,Z244,Z244⟩,⟨(R Z1143 u94 94),Z5275,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1985,Z6782,Z1985,Z1985⟩,(R Z2781 u120 120)⟩,⟨⟨(R u80 Z384 80),Z4484,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1309,Z5489,Z1309,Z1309⟩,⟨Z2178,(R (R Z7142 u30 30) u94 94),Z2178,Z2178⟩,(R u45 Z3115 45)⟩,⟨⟨(R Z693 u16 16),Z4804,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1514 u94 94),Z5746,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2327 109),(R Z7650 u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3353⟩⟩,⟨⟨⟨Z88,Z3707,Z88,Z88⟩,⟨Z1009,(R Z5155 u78 78),Z1009,Z1009⟩,⟨(R u107 Z1828 107),Z6338,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2602 113)⟩,⟨⟨Z289,(R (R Z4034 u56 56) u120 120),Z289,Z289⟩,⟨(R u23 Z1161 23),Z5341,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2021,(R Z6843 u92 92),Z2021,Z2021⟩,(R (R Z2838 u87 87) u120 120)⟩,⟨⟨(R u65 Z440 65),(R (R Z4573 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1355 u92 92) u94 94),Z5606,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u107 Z2226 107),(R (R Z7261 u30 30) u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4847,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u23 Z1583 23),Z5782,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u109 Z2360 109),(R (R (R Z7735 u30 30) u92 92) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3456⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3762,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1042,Z5196,Z1042,Z1042⟩,⟨Z1876,Z6476,Z1876,Z1876⟩,Z2670⟩,⟨⟨(R u23 Z320 23),(R Z4172 u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1213,Z5372,Z1213,Z1213⟩,⟨Z2051,Z6948,Z2051,Z2051⟩,Z2978⟩,⟨⟨(R Z510 u78 78),(R (R Z4678 u56 56) u120 120),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1403,(R (R Z5659 u56 56) u120 120),Z1403,Z1403⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z7453 u30 30) u94 94),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,(R Z3235 u64 64)⟩,⟨⟨Z883,(R (R Z4890 u56 56) u120 120),Z883,Z883⟩,⟨Z1611,Z5837,Z1611,Z1611⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7783 u30 30) u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3589,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u23 Z941 23),(R Z5083 u78 78),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6030,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2516 113)⟩,⟨⟨(R u1 Z200 1),Z3859,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1111,(R (R Z5243 u56 56) u120 120),Z1111,Z1111⟩,⟨Z1956,(R (R Z6594 u30 30) u94 94),Z1956,Z1956⟩,Z2734⟩,⟨⟨Z366,(R (R Z4356 u56 56) u120 120),Z366,Z366⟩,⟨Z1283,Z5459,Z1283,Z1283⟩,⟨(R Z2099 u120 120),(R (R Z7086 u30 30) u94 94),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u107 Z3044 107)⟩,⟨⟨(R (R u76 Z615 76) u92 92),Z4772,(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,⟨(R Z1487 u30 30),Z5715,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u45 Z2312 45),(R Z7595 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3652,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z997,(R Z5126 u78 78),Z997,Z997⟩,⟨Z1778,Z6186,Z1778,Z1778⟩,(R u113 Z2552 113)⟩,⟨⟨Z261,Z3883,Z261,Z261⟩,⟨(R u23 Z1149 23),Z5291,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1990,Z6794,Z1990,Z1990⟩,Z2785⟩,⟨⟨Z391,(R (R Z4499 u56 56) u120 120),Z391,Z391⟩,⟨Z1316,Z5502,Z1316,Z1316⟩,⟨Z2203,(R (R Z7193 u30 30) u94 94),Z2203,Z2203⟩,(R u45 Z3124 45)⟩,⟨⟨Z724,(R (R Z4809 u56 56) u120 120),Z724,Z724⟩,⟨Z1518,Z5753,Z1518,Z1518⟩,⟨(R u45 Z2331 45),(R (R Z7655 u30 30) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3715,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1021,(R (R (R Z5168 u56 56) u78 78) u120 120),Z1021,Z1021⟩,⟨Z1840,(R (R Z6366 u30 30) u94 94),Z1840,Z1840⟩,(R u113 Z2613 113)⟩,⟨⟨Z296,Z4044,Z296,Z296⟩,⟨(R u23 Z1169 23),Z5350,(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨Z2032,(R (R Z6852 u30 30) u94 94),Z2032,Z2032⟩,(R u113 Z2928 113)⟩,⟨⟨Z466,Z4588,Z466,Z466⟩,⟨(R (R Z1359 u92 92) u94 94),Z5615,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u107 Z2230 107),(R Z7401 u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3183 u30 30)⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4857,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u23 Z1587 23),(R (R Z5798 u56 56) u120 120),(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z7739 u30 30) u92 92) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3463⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3767,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1077,(R (R Z5204 u56 56) u120 120),Z1077,Z1077⟩,⟨Z1886,Z6522,Z1886,Z1886⟩,(R (R Z2679 u120 120) u124 124)⟩,⟨⟨Z341,(R Z4188 u78 78),Z341,Z341⟩,⟨Z1239,(R (R Z5393 u56 56) u120 120),Z1239,Z1239⟩,⟨Z2058,Z6975,Z2058,Z2058⟩,Z2990⟩,⟨⟨(R u43 Z531 43),(R (R Z4696 u56 56) u120 120),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1409 u92 92),(R (R Z5668 u56 56) u120 120),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2269 107),(R (R Z7459 u30 30) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u128 Z3239 128)⟩,⟨⟨Z906,(R (R Z4899 u56 56) u120 120),Z906,Z906⟩,⟨(R Z1622 u87 87),Z5855,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z7818,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3559,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z922,(R Z5060 u78 78),Z922,Z922⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5865 u56 56) u120 120),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u49 Z2505 49)⟩,⟨⟨(R u76 Z176 76),Z3800,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1093,Z5211,Z1093,Z1093⟩,⟨(R u45 Z1892 45),(R Z6554 u92 92),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u49 Z2700 49)⟩,⟨⟨(R Z350 u87 87),(R (R Z4238 u56 56) u120 120),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R (R Z1251 u87 87) u120 120),Z5411,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2076,(R (R (R Z6992 u30 30) u92 92) u94 94),Z2076,Z2076⟩,(R Z2995 u124 124)⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R Z4751 u78 78),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨(R u60 Z1417 60),(R (R Z5689 u56 56) u120 120),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u107 (R u76 Z2277 76) 107),(R (R (R Z7522 u30 30) u92 92) u94 94),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,Z3252⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3614,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z984 u87 87),(R Z5091 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1745,(R (R Z6068 u30 30) u94 94),Z1745,Z1745⟩,Z2522⟩,⟨⟨(R u65 Z226 65),Z3866,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1128,Z5263,Z1128,Z1128⟩,⟨Z1967,Z6674,Z1967,Z1967⟩,Z2768⟩,⟨⟨(R Z377 u16 16),(R (R Z4453 u56 56) u120 120),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1293,Z5473,Z1293,Z1293⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7112,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u109 Z657 109),Z4783,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1503,Z5733,Z1503,Z1503⟩,⟨(R u109 Z2320 109),(R (R Z7603 u30 30) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3675,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1002,(R Z5136 u78 78),Z1002,Z1002⟩,⟨Z1784,(R Z6312 u92 92),Z1784,Z1784⟩,(R u113 Z2557 113)⟩,⟨⟨Z271,Z3970,Z271,Z271⟩,⟨(R u23 Z1154 23),(R (R Z5303 u56 56) u120 120),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1995,(R Z6819 u92 92),Z1995,Z1995⟩,(R u23 Z2807 23)⟩,⟨⟨(R u80 Z397 80),Z4536,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1327,Z5591,Z1327,Z1327⟩,⟨(R u43 Z2213 43),Z7227,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u109 Z3141 109)⟩,⟨⟨Z750,Z4833,Z750,Z750⟩,⟨Z1576,Z5768,Z1576,Z1576⟩,⟨(R u45 Z2336 45),Z7680,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3735,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1031,(R Z5181 u78 78),Z1031,Z1031⟩,⟨Z1858,(R Z6454 u92 92),Z1858,Z1858⟩,Z2628⟩,⟨⟨Z302,(R Z4140 u78 78),Z302,Z302⟩,⟨Z1201,(R (R Z5359 u56 56) u120 120),Z1201,Z1201⟩,⟨Z2043,(R (R Z6892 u30 30) u94 94),Z2043,Z2043⟩,(R u60 Z2949 60)⟩,⟨⟨(R u76 Z488 76),(R (R Z4636 u56 56) u120 120),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1371,(R (R Z5639 u56 56) u120 120),Z1371,Z1371⟩,⟨(R u107 Z2237 107),(R (R Z7425 u30 30) u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u128 Z3195 128)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4866,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u23 Z1592 23),(R (R Z5813 u56 56) u120 120),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7748 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3569,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z927,(R (R (R Z5069 u56 56) u78 78) u120 120),Z927,Z927⟩,⟨(R u80 Z1659 80),Z5984,(R u80 Z1659 80),(R u80 Z1659 80)⟩,(R u113 Z2509 113)⟩,⟨⟨(R u76 Z184 76),Z3816,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1098,Z5221,Z1098,Z1098⟩,⟨(R u109 Z1924 109),(R (R Z6573 u30 30) u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2714 113)⟩,⟨⟨Z354,Z4248,Z354,Z354⟩,⟨Z1255,Z5438,Z1255,Z1255⟩,⟨Z2082,(R (R Z7003 u30 30) u94 94),Z2082,Z2082⟩,Z2999⟩,⟨⟨(R u107 Z557 107),(R Z4756 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1424,Z5700,Z1424,Z1424⟩,⟨(R u45 Z2301 45),(R (R Z7535 u30 30) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3619,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z989,(R Z5101 u78 78),Z989,Z989⟩,⟨Z1769,Z6110,Z1769,Z1769⟩,(R u49 Z2526 49)⟩,⟨⟨(R u65 Z233 65),Z3875,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1137,Z5270,Z1137,Z1137⟩,⟨Z1979,Z6736,Z1979,Z1979⟩,Z2778⟩,⟨⟨(R u80 Z381 80),Z4468,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1305,Z5481,Z1305,Z1305⟩,⟨Z2175,(R (R Z7137 u30 30) u94 94),Z2175,Z2175⟩,Z3105⟩,⟨⟨(R u109 Z664 109),Z4801,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1509,Z5741,Z1509,Z1509⟩,⟨(R u109 Z2324 109),(R (R (R Z7643 u30 30) u92 92) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3683,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1006,(R Z5147 u78 78),Z1006,Z1006⟩,⟨(R u107 Z1818 107),Z6330,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u49 Z2576 49)⟩,⟨⟨Z277,Z4012,Z277,Z277⟩,⟨(R u23 Z1158 23),(R (R Z5309 u56 56) u120 120),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2017,Z6835,Z2017,Z2017⟩,(R (R Z2835 u87 87) u120 120)⟩,⟨⟨(R u1 Z414 1),Z4560,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1343,Z5602,Z1343,Z1343⟩,⟨(R u43 Z2223 43),(R (R Z7239 u30 30) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u109 Z3150 109)⟩,⟨⟨Z776,Z4839,Z776,Z776⟩,⟨(R u23 Z1580 23),Z5777,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2356 109),(R (R Z7701 u30 30) u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3451⟩⟩,⟨⟨⟨Z141,Z3759,Z141,Z141⟩,⟨(R Z1039 u92 92),(R (R (R Z5189 u56 56) u78 78) u120 120),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1867,Z6466,Z1867,Z1867⟩,(R u60 Z2648 60)⟩,⟨⟨Z309,(R Z4160 u78 78),Z309,Z309⟩,⟨(R u23 Z1207 23),Z5368,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2048,(R (R Z6908 u30 30) u94 94),Z2048,Z2048⟩,(R u60 Z2962 60)⟩,⟨⟨(R u76 Z500 76),Z4648,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1397,(R (R Z5648 u56 56) u120 120),Z1397,Z1397⟩,⟨(R u107 Z2241 107),Z7440,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3211⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4881,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1604,Z5830,Z1604,Z1604⟩,⟨(R Z2457 u16 16),(R (R Z7773 u30 30) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3582,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z933,(R Z5077 u78 78),Z933,Z933⟩,⟨Z1678,Z5998,Z1678,Z1678⟩,(R u113 Z2513 113)⟩,⟨⟨Z190,Z3843,Z190,Z190⟩,⟨Z1105,Z5240,Z1105,Z1105⟩,⟨Z1939,(R (R Z6586 u30 30) u94 94),Z1939,Z1939⟩,(R u113 Z2725 113)⟩,⟨⟨Z360,(R (R Z4299 u56 56) u120 120),Z360,Z360⟩,⟨Z1278,Z5446,Z1278,Z1278⟩,⟨Z2090,Z7025,Z2090,Z2090⟩,(R u107 Z3037 107)⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4766 u78 78),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R Z1434 u12 12),Z5707,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u45 Z2309 45),(R (R Z7579 u30 30) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3635,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z994,(R Z5122 u78 78),Z994,Z994⟩,⟨Z1774,(R (R Z6134 u30 30) u94 94),Z1774,Z1774⟩,(R u113 Z2549 113)⟩,⟨⟨Z247,Z3880,Z247,Z247⟩,⟨(R Z1145 u94 94),(R (R Z5281 u56 56) u120 120),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1986,(R (R Z6784 u30 30) u94 94),Z1986,Z1986⟩,(R Z2782 u120 120)⟩,⟨⟨(R u80 Z387 80),Z4496,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1310,(R (R Z5490 u56 56) u120 120),Z1310,Z1310⟩,⟨Z2198,(R (R Z7143 u30 30) u94 94),Z2198,Z2198⟩,(R u45 Z3117 45)⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4805,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R Z1515 u94 94),(R (R Z5748 u56 56) u120 120),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2328 109),(R (R Z7652 u30 30) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3708,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1016,(R Z5156 u78 78),Z1016,Z1016⟩,⟨(R u107 Z1830 107),Z6354,(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u113 Z2603 113)⟩,⟨⟨Z292,(R (R Z4035 u56 56) u120 120),Z292,Z292⟩,⟨(R u23 Z1164 23),Z5342,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2022,(R (R Z6848 u30 30) u94 94),Z2022,Z2022⟩,(R u49 Z2902 49)⟩,⟨⟨(R u65 Z449 65),(R (R Z4574 u56 56) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1356 u92 92) u94 94),Z5611,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u107 Z2227 107),(R (R Z7263 u30 30) u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u80 Z811 80),Z4848,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1584,(R (R Z5784 u56 56) u120 120),Z1584,Z1584⟩,⟨(R u109 Z2361 109),(R (R (R Z7736 u30 30) u92 92) u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3458⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3763,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u23 Z1044 23),Z5197,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1879,Z6478,Z1879,Z1879⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨Z330,(R (R (R Z4174 u56 56) u78 78) u120 120),Z330,Z330⟩,⟨Z1215,(R (R Z5378 u56 56) u120 120),Z1215,Z1215⟩,⟨Z2053,(R (R Z6962 u30 30) u94 94),Z2053,Z2053⟩,Z2979⟩,⟨⟨Z512,(R (R Z4680 u56 56) u120 120),Z512,Z512⟩,⟨Z1404,Z5661,Z1404,Z1404⟩,⟨(R u43 Z2247 43),(R (R Z7455 u30 30) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3236 u64 64)⟩,⟨⟨Z894,(R (R Z4894 u56 56) u120 120),Z894,Z894⟩,⟨Z1614,(R (R Z5839 u56 56) u120 120),Z1614,Z1614⟩,⟨(R u80 Z2476 80),(R (R Z7787 u30 30) u94 94),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3591,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z960,(R (R (R Z5084 u56 56) u78 78) u120 120),Z960,Z960⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6034,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2517 113)⟩,⟨⟨(R u1 Z207 1),Z3860,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1114,Z5245,Z1114,Z1114⟩,⟨Z1959,Z6630,Z1959,Z1959⟩,Z2754⟩,⟨⟨Z369,Z4424,Z369,Z369⟩,⟨Z1284,(R (R Z5460 u56 56) u120 120),Z1284,Z1284⟩,⟨(R Z2100 u120 120),Z7089,(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u107 Z3045 107)⟩,⟨⟨Z618,Z4773,Z618,Z618⟩,⟨(R Z1488 u30 30),(R (R Z5721 u56 56) u120 120),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u109 Z2314 109),(R (R Z7597 u30 30) u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3654,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z998,(R Z5127 u78 78),Z998,Z998⟩,⟨Z1779,(R (R Z6198 u30 30) u94 94),Z1779,Z1779⟩,(R u113 Z2553 113)⟩,⟨⟨Z262,Z3884,Z262,Z262⟩,⟨(R u23 Z1150 23),(R (R Z5294 u56 56) u120 120),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1991,Z6795,Z1991,Z1991⟩,(R Z2786 u120 120)⟩,⟨⟨Z392,(R (R Z4500 u56 56) u120 120),Z392,Z392⟩,⟨Z1317,(R (R Z5504 u56 56) u120 120),Z1317,Z1317⟩,⟨Z2204,Z7216,Z2204,Z2204⟩,(R u45 Z3125 45)⟩,⟨⟨(R Z746 u16 16),Z4812,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1572,(R (R Z5757 u56 56) u120 120),Z1572,Z1572⟩,⟨(R u45 Z2332 45),(R (R Z7656 u30 30) u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3716,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1022,(R Z5170 u78 78),Z1022,Z1022⟩,⟨Z1843,Z6380,Z1843,Z1843⟩,(R u113 Z2614 113)⟩,⟨⟨(R Z297 u78 78),Z4045,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1170 23),Z5351,(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z2034,(R (R Z6854 u30 30) u94 94),Z2034,Z2034⟩,(R u113 Z2934 113)⟩,⟨⟨Z477,(R (R Z4608 u56 56) u120 120),Z477,Z477⟩,⟨Z1360,(R (R Z5621 u56 56) u120 120),Z1360,Z1360⟩,⟨(R u107 Z2232 107),Z7403,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4858,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1588,Z5802,Z1588,Z1588⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7741 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3464⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3773,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1088,Z5206,Z1088,Z1088⟩,⟨Z1887,(R (R (R Z6534 u30 30) u92 92) u94 94),Z1887,Z1887⟩,(R (R Z2680 u120 120) u124 124)⟩,⟨⟨Z344,Z4206,Z344,Z344⟩,⟨Z1244,Z5403,Z1244,Z1244⟩,⟨Z2060,Z6976,Z2060,Z2060⟩,Z2991⟩,⟨⟨(R u43 Z532 43),Z4704,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R Z1410 u92 92),Z5670,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2270 107),(R Z7502 u92 92),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u128 Z3241 128)⟩,⟨⟨Z907,(R (R Z4900 u56 56) u120 120),Z907,Z907⟩,⟨(R Z1623 u87 87),(R (R Z5858 u56 56) u120 120),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2490 49),Z7821,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3540⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28250 ok28250)
