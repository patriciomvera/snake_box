import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s29168 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 109964250185800) (lf 90117) (lf 90117)) (node (lf 130304007577771) (lf 1008919572671741998) (lf 130304007577771) (lf 130304007577771)) (node (lf 131405532717255) (lf 1098968476816801804) (lf 131405532717255) (lf 131405532717255)) (node (lf 130307900154029) (lf 114361021104176) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 900812294115631238) (lf 139651064529022) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 8929061901273685835922) (lf 8855365006862502707272) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 974937) (lf 7674638246268285353998) (lf 974937) (lf 974937)) (node (lf 16577896691) (lf 130857453863016) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159239) (lf 954865385248292922) (lf 12282159239) (lf 12282159239)) (node (lf 12953559213) (lf 14966669354) (lf 12953559213) (lf 12953559213)) (node (lf 15101305045) (lf 9003074038853966594068) (lf 15101305045) (lf 15101305045)) (lf 140204578824383)) (node (node (lf 1324114368627269666) (lf 102265856147502) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 99135164195684672269221896) (lf 6493992579054663139336) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449927719) (lf 107763280150566) (lf 7449927719) (lf 7449927719)) (lf 3375437))) (node (node (node (lf 1597587) (lf 918841536971112478) (lf 1597587) (lf 1597587)) (node (lf 26941189349391) (lf 139650863120510) (lf 26941189349391) (lf 26941189349391)) (node (lf 62127843418185) (lf 801737494051029004) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856700463) (lf 129754318340146) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 9887797121270128132100) (lf 837756401773658142) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 958485) (lf 1004384089891045384) (lf 958485) (lf 958485)) (node (lf 1826967) (lf 9002893891570336563214) (lf 1826967) (lf 1826967)) (lf 134706416615636)) (node (node (lf 1269909) (lf 1080973871396290632) (lf 1269909) (lf 1269909)) (node (lf 9371810785588751548574) (lf 14161428530) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1585320401457348696) (lf 6936768495413189017636) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3293449)) (node (node (lf 128104447402121) (lf 918844286421270600) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560226109437932765320) (lf 8560081958509419560968) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13282160193960349040712) (lf 9002812842170206535722) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3473761))) (node (node (node (lf 11074183301) (lf 109964249595950) (lf 11074183301) (lf 11074183301)) (node (lf 61027123585039) (lf 1117015865373229114) (lf 61027123585039) (lf 61027123585039)) (node (lf 114912724066449) (lf 12616957964) (lf 114912724066449) (lf 114912724066449)) (node (lf 1974385) (lf 129754989428796) (lf 1974385) (lf 1974385))) (node (node (lf 927828394254614662) (lf 123156577779808) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 34638710399027) (lf 129756532932620) (lf 34638710399027) (lf 34638710399027)) (node (lf 16711950553) (lf 9002749779680795328532) (lf 16711950553) (lf 16711950553)) (lf 136905775554793)) (node (node (lf 12819095703) (lf 1080987065535823968) (lf 12819095703) (lf 12819095703)) (node (lf 46734143692805) (lf 1098994320709419076) (lf 46734143692805) (lf 46734143692805)) (node (lf 1892547) (lf 103365099356196) (lf 1892547) (lf 1892547)) (lf 3473695)) (node (node (lf 90068884532267569981440010) (lf 1116994973712465964) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 59928551710733) (lf 8707745983091911983112) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905372803241) (lf 8707800044979138199594) (lf 136905372803241) (lf 136905372803241)) (lf 3309933))) (node (node (node (lf 13356032135) (lf 112163072270412) (lf 13356032135) (lf 13356032135)) (node (lf 132504104607889) (lf 1008919579114340430) (lf 132504104607889) (lf 132504104607889)) (node (lf 1744981) (lf 8707529813608332689422) (lf 1744981) (lf 1744981)) (node (lf 132507192107185) (lf 114362363281476) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12013707411) (lf 102264245534766) (lf 12013707411) (lf 12013707411)) (node (lf 138001528610987) (lf 1004399484933111844) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056415) (lf 8560081965106489327636) (lf 2056415) (lf 2056415)) (lf 16846250171)) (node (node (lf 417827) (lf 864793393640194078) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 792708304429219848) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 9003074047650059616292) (lf 7852564549) (lf 7852564549)) (lf 3326251)) (node (node (lf 59926403964965) (lf 8855392013067104190508) (lf 59926403964965) (lf 59926403964965)) (node (lf 1062970472298815690) (lf 882786895388639244) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16040943819) (lf 8707709976285125509168) (lf 16040943819) (lf 16040943819)) (lf 3441021)))) (node (node (node (node (lf 1138821) (lf 123158389719136) (lf 1138821) (lf 1138821)) (node (lf 103915728511141) (lf 136354475016238) (lf 103915728511141) (lf 103915728511141)) (node (lf 8191291231262545068174) (lf 1062940778772611084) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 130307497500845) (lf 8781713125362212110384) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 2885787659) (lf 1144024269602144328) (lf 2885787659) (lf 2885787659)) (node (lf 958515) (lf 8855446073854818779212) (lf 958515) (lf 958515)) (node (lf 974871) (lf 9002803819577788989454) (lf 974871) (lf 974871)) (node (lf 16577880243) (lf 134156257230956) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269787) (lf 1144016569598197818) (lf 1269787) (lf 1269787)) (node (lf 69823216705583) (lf 1062965522348212272) (lf 69823216705583) (lf 69823216705583)) (node (lf 1810645) (lf 91270471270436) (lf 1810645) (lf 1810645)) (lf 1148555359906676926)) (node (node (lf 127005875314855) (lf 16644374574) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912455614601) (lf 8781388844198808289288) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257831) (lf 129753513033766) (lf 15638257831) (lf 15638257831)) (lf 3342673))) (node (node (node (lf 1409359877) (lf 12886278307) (lf 1409359877) (lf 1409359877)) (node (lf 61026184060967) (lf 136354475720800) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912858317001) (lf 1044931877552914444) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192090831) (lf 7674728343549600366652) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 25840603750407) (lf 1008893187614048286) (lf 25840603750407) (lf 25840603750407)) (node (lf 7852040213) (lf 14966390792) (lf 7852040213) (lf 7852040213)) (node (lf 9076798002143725928598) (lf 8781695092272004923406) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 8523800679)) (node (node (lf 1810581) (lf 1008918476381487180) (lf 1810581) (lf 1810581)) (node (lf 106115691421873) (lf 1044951124644003900) (lf 106115691421873) (lf 106115691421873)) (node (lf 1013431976714764496) (lf 8707655926492527198244) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3244301)) (node (node (lf 128104984289417) (lf 1080977171541786702) (lf 128104984289417) (lf 128104984289417)) (node (lf 1663051) (lf 8560090965708674318344) (lf 1663051) (lf 1663051)) (node (lf 132506789404873) (lf 8560136020396645777450) (lf 132506789404873) (lf 132506789404873)) (lf 3162467))) (node (node (node (lf 1105927) (lf 131954482479150) (lf 1105927) (lf 1105927)) (node (lf 1369155862660497452) (lf 954873085050912840) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 132505178546321) (lf 1062957271447273484) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856913489) (lf 8560172060188781084734) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11879456911) (lf 100067102031916) (lf 11879456911) (lf 11879456911)) (node (lf 94905178124558541550665754) (lf 1826828) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1007709) (lf 6567806583544469602324) (lf 1007709) (lf 1007709)) (lf 136905708437720)) (node (node (lf 8191210140077751713934) (lf 1144046256412147824) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681115943859833552900) (lf 1062977070374420584) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925283) (lf 8560172045895129923620) (lf 1925283) (lf 1925283)) (lf 3195173)) (node (node (lf 837764100167843978) (lf 927847087897952300) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 59928551661581) (lf 130851011411976) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150666052579048063144) (lf 9003074050948594499626) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3375473))) (node (node (node (lf 4899020805) (lf 116561118781524) (lf 4899020805) (lf 4899020805)) (node (lf 1080969475564863632) (lf 1008922877649223764) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 102762974726248130400632852) (lf 8781388847497343172622) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057856721) (lf 129755526299716) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1220629) (lf 16644177966) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029098) (lf 1004407181514620964) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1728667) (lf 8707664924895688933396) (lf 1728667) (lf 1728667)) (lf 1711434936395595836)) (node (node (lf 1466531) (lf 927847086958428190) (lf 1466531) (lf 1466531)) (node (lf 13490512007) (lf 9126903816) (lf 13490512007) (lf 13490512007)) (node (lf 16443580645) (lf 6936741474914936373286) (lf 16443580645) (lf 16443580645)) (lf 3309873)) (node (node (lf 33538393350181) (lf 123157516910638) (lf 33538393350181) (lf 33538393350181)) (node (lf 61028331806735) (lf 9932275724) (lf 61028331806735) (lf 61028331806735)) (node (lf 9224444023324234301610) (lf 8560145030894435418160) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3408255)))) (node (node (node (node (lf 1138823) (lf 16644595856) (lf 1138823) (lf 1138823)) (node (lf 846773498580123812) (lf 954865387798429754) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1712209) (lf 846770192460890124) (lf 1712209) (lf 1712209)) (node (lf 1080994218401956012) (lf 130853695766576) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 13624270987) (lf 1144027568137027662) (lf 13624270987) (lf 13624270987)) (node (lf 3422855189) (lf 8855446074954330406990) (lf 3422855189) (lf 3422855189)) (node (lf 1777863) (lf 7231970431693979353102) (lf 1777863) (lf 1777863)) (lf 958579)) (node (node (lf 1302683) (lf 116561118625876) (lf 1302683) (lf 1302683)) (node (lf 140200686117051) (lf 14966718512) (lf 140200686117051) (lf 140200686117051)) (node (lf 1040479) (lf 7010528450110397169700) (lf 1040479) (lf 1040479)) (lf 3195139)) (node (node (lf 1035927981128999074) (lf 1144016571208810554) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 128107668906181) (lf 6567806576947399835656) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781927) (lf 6936768498711723900970) (lf 16577781927) (lf 16577781927)) (lf 3490133))) (node (node (node (lf 2483134469) (lf 105564660326444) (lf 2483134469) (lf 2483134469)) (node (lf 34637770743847) (lf 1008911882130292794) (lf 34637770743847) (lf 34637770743847)) (node (lf 123709085573321) (lf 1062947375842476044) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203773485263) (lf 8707800054874742849596) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 9961593105863866925062) (lf 94569275457580) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 105015642742935) (lf 122606552645644) (lf 105015642742935) (lf 105015642742935)) (node (lf 729173) (lf 129751902421006) (lf 729173) (lf 729173)) (lf 16712130791)) (node (node (lf 1302559) (lf 954876380364570702) (lf 1302559) (lf 1302559)) (node (lf 106115624304816) (lf 1098994320172548156) (lf 106115624304816) (lf 106115624304816)) (node (lf 942187) (lf 8707664933691781955620) (lf 942187) (lf 942187)) (lf 3211535)) (node (node (lf 1044928033423917192) (lf 139654621102206) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13758980235) (lf 7231970428395444469768) (lf 13758980235) (lf 13758980235)) (node (lf 128108608430249) (lf 103365502009386) (lf 128108608430249) (lf 128108608430249)) (lf 3309923))) (node (node (node (lf 9597689991) (lf 112163273752652) (lf 9597689991) (lf 9597689991)) (node (lf 97318390276241) (lf 1144024269400817736) (lf 97318390276241) (lf 97318390276241)) (node (lf 8855446076609906966672) (lf 13959299084) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129722695729) (lf 8707908142365311565886) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14026940553) (lf 918828891647868972) (lf 14026940553) (lf 14026940553)) (node (lf 103916399648939) (lf 1004410478975811604) (lf 103916399648939) (lf 103916399648939)) (node (lf 1007643) (lf 8560054943508725055508) (lf 1007643) (lf 1007643)) (lf 2056315)) (node (node (lf 12953313425) (lf 105564391850014) (lf 12953313425) (lf 12953313425)) (node (lf 125908377215173) (lf 15839518828) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 8560226089090658467876) (lf 1876069) (lf 1876069)) (lf 3162407)) (node (node (lf 1053944578863022218) (lf 136352328155180) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130305886871749) (lf 792711602964119564) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449976939) (lf 8707664940288851722288) (lf 7449976939) (lf 7449976939)) (lf 3252619))) (node (node (node (lf 110512261111943) (lf 123158390112352) (lf 110512261111943) (lf 110512261111943)) (node (lf 102816619585683) (lf 1080987068757049440) (lf 102816619585683) (lf 102816619585683)) (node (lf 134704738771093) (lf 8707610878401625505806) (lf 134704738771093) (lf 134704738771093)) (node (lf 1085498367919587536) (lf 8781695128555888640080) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14295408773) (lf 113261912653902) (lf 14295408773) (lf 14295408773)) (node (lf 9224227823600260169882) (lf 14161313828) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956932425629850) (lf 103364025614356) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2089087)) (node (node (lf 125905692598437) (lf 136352328040478) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486430125394151096454) (lf 8781289765007005958152) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676933) (lf 8781442903887011250214) (lf 15906676933) (lf 15906676933)) (lf 3506491)) (node (node (lf 59927477755949) (lf 112163071557678) (lf 59927477755949) (lf 59927477755949)) (node (lf 100949364644900102929465358) (lf 801730896981164044) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584194661) (lf 7674728336952530599984) (lf 7584194661) (lf 7584194661)) (lf 3539327)))) (node (node (node (node (lf 1204363) (lf 878304192522305566) (lf 1204363) (lf 1204363)) (node (lf 1062952877763674276) (lf 116561118937172) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750412361) (lf 1044928579017981964) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856929871) (lf 107764085456946) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1206988890263601156) (lf 92369581113374) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 499733) (lf 9372026969911710318676) (lf 499733) (lf 499733)) (node (lf 2023635) (lf 8781505941087655018510) (lf 2023635) (lf 2023635)) (lf 136905641205973)) (node (node (lf 10671579275) (lf 139650862809214) (lf 10671579275) (lf 10671579275)) (node (lf 140200551866527) (lf 1004417078058942514) (lf 140200551866527) (lf 140200551866527)) (node (lf 2089183) (lf 8707628904894762926116) (lf 2089183) (lf 2089183)) (lf 3350935)) (node (node (lf 92919941079177) (lf 123158188589152) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107132035209) (lf 93467615510536) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129454243913) (lf 9002803834970951778346) (lf 62129454243913) (lf 62129454243913)) (lf 3318163))) (node (node (node (lf 4630814725) (lf 1080971124496269356) (lf 4630814725) (lf 4630814725)) (node (lf 61026049810447) (lf 8265042167208377647162) (lf 61026049810447) (lf 61026049810447)) (node (lf 123709085573265) (lf 936852081955274764) (lf 123709085573265) (lf 123709085573265)) (node (lf 1080995317913796814) (lf 8707908141265799938108) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 711647915559436422) (lf 109962438246472) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1107989974220161174) (lf 116010422517772) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101272277) (lf 6567779561946705330196) (lf 15101272277) (lf 15101272277)) (lf 17114783975)) (node (node (lf 10551960982613777367054) (lf 1008922874427998292) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1663171) (lf 14966816828) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 7674692301558441803812) (lf 1990885) (lf 1990885)) (lf 3408153)) (node (node (lf 32438747504683) (lf 136350984945708) (lf 32438747504683) (lf 32438747504683)) (node (lf 8634004080183119200394) (lf 7231979435594699227144) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136904835899593) (lf 7674728333653995716650) (lf 136904835899593) (lf 136904835899593)) (lf 3309929))) (node (node (node (lf 10134610055) (lf 1080971125435793466) (lf 10134610055) (lf 10134610055)) (node (lf 132503030833297) (lf 1080976073640771660) (lf 132503030833297) (lf 132503030833297)) (node (lf 1745107) (lf 1099008059235991564) (lf 1745107) (lf 1745107)) (node (lf 13577312605488510795824) (lf 129755123646526) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1204243) (lf 1080958478233501740) (lf 1204243) (lf 1204243)) (node (lf 138001394393259) (lf 14161182740) (lf 138001394393259) (lf 138001394393259)) (node (lf 1810635) (lf 6567833605142233874452) (lf 1810635) (lf 1810635)) (lf 17114816755)) (node (node (lf 123158188507280) (lf 105563719843870) (lf 123158188507280) (lf 123158188507280)) (node (lf 7822338331541218279556) (lf 16376389748) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258149) (lf 114360215797796) (lf 7047258149) (lf 7047258149)) (lf 3162411)) (node (node (lf 26941055131661) (lf 8265060173910305767468) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306960629957) (lf 765693303332175884) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846266603) (lf 7010609521500759752752) (lf 16846266603) (lf 16846266603)) (lf 3219847))) (node (node (node (lf 756683911430455428) (lf 16644571299) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 837769598262853778) (lf 1144046259633373296) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8117540287063797563540) (lf 8781415869095107444750) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1085498367650955440) (lf 130855843250256) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10671546515) (lf 16644489360) (lf 10671546515) (lf 10671546515)) (node (lf 499757) (lf 1098994318696153126) (lf 499757) (lf 499757)) (node (lf 794717) (lf 114359142055956) (lf 794717) (lf 794717)) (lf 14093884494345342271550)) (node (node (lf 1026913085091496068) (lf 8855446048566051340318) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 44535120437257) (lf 6493920521460625080328) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369543845) (lf 8781496947082539794470) (lf 15369543845) (lf 15369543845)) (lf 3227973)) (node (node (lf 59926403915789) (lf 131954281152558) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405666967755) (lf 936838887815544844) (lf 131405666967755) (lf 131405666967755)) (node (lf 7315497005) (lf 8560226095687728234544) (lf 7315497005) (lf 7315497005)) (lf 12215148688))))) (node (node (node (node (node (lf 90119) (lf 112163273441356) (lf 90119) (lf 90119)) (node (lf 103915460059301) (lf 1080980466318344238) (lf 103915460059301) (lf 103915460059301)) (node (lf 113813078204559) (lf 11006148620) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057823949) (lf 8707908134668730171440) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 900812294115631236) (lf 918844288233209928) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 499763) (lf 8855392028460266979400) (lf 499763) (lf 499763)) (node (lf 729111) (lf 8560081961807954444302) (lf 729111) (lf 729111)) (node (lf 16846332147) (lf 134155988795496) (lf 16846332147) (lf 16846332147))) (node (node (lf 819742003734659206) (lf 1008908580776837178) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105565801365676) (lf 1004400585250062384) (lf 105565801365676) (lf 105565801365676)) (node (lf 15101305037) (lf 129752305074196) (lf 15101305037) (lf 15101305037)) (lf 140204310388927)) (node (node (lf 10847144907794593103878) (lf 12886278190) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99135754527527676485877768) (lf 7231862342004387381256) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040927463) (lf 114360350015526) (lf 16040927463) (lf 16040927463)) (lf 3391821))) (node (node (node (lf 7158066364012550996100) (lf 1080971123556745246) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026184060971) (lf 918844287360794696) (lf 61026184060971) (lf 61026184060971)) (node (lf 62128917192781) (lf 846773490995822604) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826438094895) (lf 130853829984306) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1207006484530044932) (lf 105563720646686) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 4093943829) (lf 1004400582565707784) (lf 4093943829) (lf 4093943829)) (node (lf 2023623) (lf 107761669537806) (lf 2023623) (lf 2023623)) (lf 136355885383892)) (node (node (lf 1548443) (lf 136352864796744) (lf 1548443) (lf 1548443)) (node (lf 1144019871287689374) (lf 14966734898) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1585320401457315920) (lf 7231916400593078714404) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3326217)) (node (node (lf 97318121808009) (lf 1080973873006903368) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560262138234951729288) (lf 8707655911099364409352) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1621357445551800392) (lf 97867943788586) (lf 1621357445551800392) (lf 1621357445551800392)) (lf 3490145))) (node (node (node (lf 13221666949) (lf 112163272884270) (lf 13221666949) (lf 13221666949)) (node (lf 1450033) (lf 9371954898024021098554) (lf 1450033) (lf 1450033)) (node (lf 132506252353741) (lf 1062953972912341004) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856946281) (lf 130854501072956) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731956873) (lf 131952670802032) (lf 9731956873) (lf 9731956873)) (node (lf 34638710399019) (lf 129757338238988) (lf 34638710399019) (lf 34638710399019)) (node (lf 16711885001) (lf 90169885884436) (lf 16711885001) (lf 16711885001)) (lf 136905641238745)) (node (node (lf 12819095695) (lf 136354475409504) (lf 12819095695) (lf 12819095695)) (node (lf 55531042086981) (lf 14161576004) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892515) (lf 8707718976887310499876) (lf 1892515) (lf 1892515)) (lf 3490079)) (node (node (lf 102815948431499) (lf 9371783753541599313964) (lf 102815948431499) (lf 102815948431499)) (node (lf 59928820162629) (lf 107761266884616) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789159081) (lf 114360618450986) (lf 132506789159081) (lf 132506789159081)) (lf 3342701))) (node (node (node (lf 7305658333200028598407) (lf 112163273834572) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 864788446778294416) (lf 1080977173152399438) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 64327135043605) (lf 81373390077966) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192074449) (lf 127556503011396) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013723795) (lf 12886081582) (lf 12013723795) (lf 12013723795)) (node (lf 102816351084699) (lf 950357388916310052) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826971) (lf 8707655917696434176020) (lf 1826971) (lf 1826971)) (lf 1144052310303654074)) (node (node (lf 1351843) (lf 8264979101420431556638) (lf 1351843) (lf 1351843)) (node (lf 5302198343) (lf 801715503818178568) (lf 5302198343) (lf 5302198343)) (node (lf 7852564517) (lf 129753378816036) (lf 7852564517) (lf 7852564517)) (lf 3178801)) (node (node (lf 33538124898317) (lf 8855446056262632734764) (lf 33538124898317) (lf 33538124898317)) (node (lf 1062970472097464516) (lf 1044916484389896204) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040943787) (lf 8781496952580097933360) (lf 16040943787) (lf 16040943787)) (lf 3506557)))) (node (node (node (node (lf 1204357) (lf 131954482741360) (lf 1204357) (lf 1204357)) (node (lf 130304007577765) (lf 1144037459110920238) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781650092566125297806) (lf 11140382732) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1080994218402152652) (lf 9003074054247129382960) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 2885804043) (lf 927853686511222860) (lf 2885804043) (lf 2885804043)) (node (lf 4094058533) (lf 1144050658485190732) (lf 4094058533) (lf 4094058533)) (node (lf 103367511432038938879508502) (lf 96766553096206) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16846315699)) (node (node (lf 2080595987) (lf 109964048859208) (lf 2080595987) (lf 2080595987)) (node (lf 69823216705567) (lf 1062972119417978928) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810637) (lf 6494019616045590200356) (lf 1810637) (lf 1810637)) (lf 1148553160883421374)) (node (node (lf 127004935774343) (lf 139649252048942) (lf 127004935774343) (lf 127004935774343)) (node (lf 128106595147913) (lf 90169080578056) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577847527) (lf 130853024677926) (lf 16577847527) (lf 16577847527)) (lf 3375445))) (node (node (node (lf 2483101701) (lf 837764099630121004) (lf 2483101701) (lf 2483101701)) (node (lf 34637904994319) (lf 900825491073204282) (lf 34637904994319) (lf 34637904994319)) (node (lf 123709085573325) (lf 1062946276330831884) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203907735783) (lf 8560172059089269456956) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 43432789794823) (lf 1080950781652107294) (lf 43432789794823) (lf 43432789794823)) (node (lf 105015642841255) (lf 116008409006092) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777753) (lf 127552879132686) (lf 1777753) (lf 1777753)) (lf 1684415537856004198)) (node (node (lf 1810621) (lf 1080976070419546188) (lf 1810621) (lf 1810621)) (node (lf 12953575613) (lf 1062965523153518652) (lf 12953575613) (lf 12953575613)) (node (lf 843877) (lf 9002803831672416895012) (lf 843877) (lf 843877)) (lf 3293453)) (node (node (lf 792726454291169416) (lf 1144027566325088334) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5302231115) (lf 8707664918298619166728) (lf 5302231115) (lf 5302231115)) (node (lf 132506789404841) (lf 8707709972986590625834) (lf 132506789404841) (lf 132506789404841)) (lf 3195235))) (node (node (node (lf 1006706695) (lf 16644595758) (lf 1006706695) (lf 1006706695)) (node (lf 167133284016174) (lf 1008916280579457096) (lf 167133284016174) (lf 167133284016174)) (node (lf 8855446076609906966728) (lf 1098986069003108364) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129856913457) (lf 107764890763326) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14026940559) (lf 837764098355052588) (lf 14026940559) (lf 14026940559)) (node (lf 94905178124558541550600218) (lf 950349691261059092) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 761883) (lf 6936741465019331723284) (lf 761883) (lf 761883)) (lf 1121531563521933528)) (node (node (lf 1302673) (lf 139654620905598) (lf 1302673) (lf 1302673)) (node (lf 117111747322053) (lf 1099005866588143720) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990851) (lf 8707745998485074772004) (lf 1990851) (lf 1990851)) (lf 3227941)) (node (node (lf 1053944578930204834) (lf 954868685662224428) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 100344827939109294114947140) (lf 134149546344456) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8855486620552901755048) (lf 129753781469226) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3457393))) (node (node (node (lf 1188989884648439812) (lf 116561118134339) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1080969475564830864) (lf 1080980471687282772) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 134705007239381) (lf 90169483231246) (lf 134705007239381) (lf 134705007239381)) (node (lf 132507057856689) (lf 130855037943876) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5704425491) (lf 139647641436206) (lf 5704425491) (lf 5704425491)) (node (lf 9224227824150620029082) (lf 1062965521542905892) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2056395) (lf 9002812830075578630164) (lf 2056395) (lf 2056395)) (lf 1711434936395464764)) (node (node (lf 1351717) (lf 954868684722700318) (lf 1351717) (lf 1351717)) (node (lf 15503843527) (lf 6051171642093026263048) (lf 15503843527) (lf 15503843527)) (node (lf 15638241477) (lf 93469628776486) (lf 15638241477) (lf 15638241477)) (lf 3326257)) (node (node (lf 26941055082509) (lf 105565598990382) (lf 26941055082509) (lf 26941055082509)) (node (lf 43435743043599) (lf 747687700647411724) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941613) (lf 8707718983484380266544) (lf 1941613) (lf 1941613)) (lf 3441023)))) (node (node (node (node (lf 1204359) (lf 139651064135806) (lf 1204359) (lf 1204359)) (node (lf 8707709976289488486564) (lf 109964049170504) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535523156041) (lf 855777391849848844) (lf 44535523156041) (lf 44535523156041)) (node (lf 1067481769849749676) (lf 134152230699056) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11476885643) (lf 136354475827296) (lf 11476885643) (lf 11476885643)) (node (lf 7852154917) (lf 9371954909019137376334) (lf 7852154917) (lf 7852154917)) (node (lf 2023641) (lf 7674692289463813898254) (lf 2023641) (lf 2023641)) (lf 7852679253)) (node (node (lf 1269907) (lf 123158188392544) (lf 1269907) (lf 1269907)) (node (lf 140200686117047) (lf 950362887414054962) (lf 140200686117047) (lf 140200686117047)) (node (lf 778271) (lf 7231889378995314442276) (lf 778271) (lf 778271)) (lf 3227907)) (node (node (lf 1035920284480454790) (lf 112163072311372) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 119310502109321) (lf 7231889363602151653384) (lf 119310502109321) (lf 119310502109321)) (node (lf 15503777959) (lf 7231916403891613597738) (lf 15503777959) (lf 15503777959)) (lf 3359063))) (node (node (node (lf 4630618117) (lf 105564659540012) (lf 4630618117) (lf 4630618117)) (node (lf 25841409253391) (lf 1080969476168351802) (lf 25841409253391) (lf 25841409253391)) (node (lf 132505178595529) (lf 1098976173398310924) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203773452495) (lf 8781587031169715273788) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 113809185431691) (lf 11275468846) (lf 113809185431691) (lf 113809185431691)) (node (lf 135802505322663) (lf 122606955347980) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288969) (lf 130851414065166) (lf 6510288969) (lf 6510288969)) (lf 16712130743)) (node (node (lf 10551960965571011592206) (lf 1008919575893114958) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 565315) (lf 12617146428) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 9002812838871671652388) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293455)) (node (node (lf 1044931881915957384) (lf 105564659367980) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 15772278987) (lf 7674692286165279014920) (lf 15772278987) (lf 15772278987)) (node (lf 136905372803301) (lf 8707718980185845383210) (lf 136905372803301) (lf 136905372803301)) (lf 3178857))) (node (node (node (lf 10134560903) (lf 107215270133818) (lf 10134560903) (lf 10134560903)) (node (lf 132503030833321) (lf 927853686309896268) (lf 132503030833321) (lf 132503030833321)) (node (lf 8855446076609906933904) (lf 1062977062656868364) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129722499121) (lf 8781695118660283990078) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 114910844559497) (lf 927836090902626348) (lf 114910844559497) (lf 114910844559497)) (node (lf 103916399648923) (lf 1044951121959649300) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825608356753915930) (lf 8707628896098669903892) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1040507)) (node (node (lf 1581201) (lf 1144006674933071902) (lf 1581201) (lf 1581201)) (node (lf 125908377247941) (lf 15973638254) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315726437) (lf 8707800041680603316260) (lf 7315726437) (lf 7315726437)) (lf 3211559)) (node (node (lf 1417261) (lf 1144019870012129324) (lf 1417261) (lf 1417261)) (node (lf 121510062301381) (lf 1071934784021839884) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315742763) (lf 8781451916583824146480) (lf 7315742763) (lf 7315742763)) (lf 3277175))) (node (node (node (lf 92918464454789) (lf 131954281570416) (lf 92918464454789) (lf 92918464454789)) (node (lf 133603213631667) (lf 136354475802720) (lf 133603213631667) (lf 133603213631667)) (node (lf 134705007206549) (lf 8781397854696597929998) (lf 134705007206549) (lf 134705007206549)) (node (lf 1085498367919587504) (lf 127557308317776) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 116558232961156) (lf 116560447537236) (lf 116558232961156) (lf 116558232961156)) (node (lf 1548349) (lf 14966620196) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 104463537258516) (lf 1810525) (lf 1810525)) (lf 14093884496544902529118)) (node (node (lf 774711505958748292) (lf 1144019869072605214) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1646665) (lf 9002650693891923230728) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 9002803832771928522790) (lf 15906676901) (lf 15906676901)) (lf 3350935)) (node (node (lf 59926672416781) (lf 113262583201838) (lf 59926672416781) (lf 59926672416781)) (node (lf 100949364644900102929432590) (lf 846766893925957644) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584194637) (lf 8560172052492199690288) (lf 7584194637) (lf 7584194637)) (lf 107212988088350)))) (node (node (node (node (lf 1335435) (lf 105564056305694) (lf 1335435) (lf 1335435)) (node (lf 1062952877965025444) (lf 123158188703840) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 62127843434569) (lf 1062942977795899404) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856897103) (lf 114361155321906) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1207006482449645572) (lf 774706006990356510) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 958525) (lf 9372026976508780085344) (lf 958525) (lf 958525)) (node (lf 1728663) (lf 104463134605326) (lf 1728663) (lf 1728663)) (lf 1117027414004498644)) (node (node (lf 12550660251) (lf 918844284810657864) (lf 12550660251) (lf 12550660251)) (node (lf 140200551833759) (lf 1062965522482430002) (lf 140200551833759) (lf 140200551833759)) (node (lf 1826975) (lf 9002776810074652622884) (lf 1826975) (lf 1826975)) (lf 3178761)) (node (node (lf 128104447402149) (lf 131954281611376) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668906121) (lf 6567833598545164107784) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129454227529) (lf 96768432144426) (lf 62129454227529) (lf 62129454227529)) (lf 3375457))) (node (node (node (lf 10000343173) (lf 107214866432046) (lf 10000343173) (lf 10000343173)) (node (lf 34637770711055) (lf 8855355991966666555450) (lf 34637770711055) (lf 34637770711055)) (node (lf 132505178595473) (lf 1044938474622779404) (lf 132505178595473) (lf 132505178595473)) (node (lf 1144046262788374734) (lf 8781695117560772362300) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 927820697673220230) (lf 112161461502028) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1107986125593821334) (lf 116011093688332) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14564368585) (lf 6936714443421567451156) (lf 14564368585) (lf 14564368585)) (lf 17114783927)) (node (node (lf 86441664369572064459407374) (lf 1080980468466057300) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1613893) (lf 1099000917376532542) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 8560136017098110894116) (lf 1876163) (lf 1876163)) (lf 3424537)) (node (node (lf 90068884532267570048622626) (lf 837769597792239660) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1679437) (lf 7674701293364533772296) (lf 1679437) (lf 1679437)) (node (lf 136904835899561) (lf 8560172049193664806954) (lf 136904835899561) (lf 136904835899561)) (lf 3342697))) (node (node (node (lf 11208351879) (lf 1144021520219095098) (lf 11208351879) (lf 11208351879)) (node (lf 106114751733905) (lf 136353133625420) (lf 106114751733905) (lf 106114751733905)) (node (lf 1728707) (lf 15838576652) (lf 1728707) (lf 1728707)) (node (lf 13577312604388730732592) (lf 130854635290686) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 3422724115) (lf 136350985748524) (lf 3422724115) (lf 3422724115)) (node (lf 105015911276715) (lf 14966489108) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056413) (lf 6936768486617095995412) (lf 2056413) (lf 2056413)) (lf 17114816747)) (node (node (lf 303139) (lf 1008893184392413214) (lf 303139) (lf 303139)) (node (lf 8412634141899923931268) (lf 666607512983797768) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852630117) (lf 8707908128071660404772) (lf 7852630117) (lf 7852630117)) (lf 3195179)) (node (node (lf 59926672416811) (lf 8855355984270085161004) (lf 59926672416811) (lf 59926672416811)) (node (lf 8707854109071898132676) (lf 792714901499052044) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726091) (lf 7231970450385677025328) (lf 15906726091) (lf 15906726091)) (lf 3375485))) (node (node (node (lf 900799099506311300) (lf 16644571203) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1089973376620322978) (lf 139654621298814) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9003002018649834406036) (lf 93468018163726) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1085497268139327664) (lf 134154378182736) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12282159251) (lf 139650191720574) (lf 12282159251) (lf 12282159251)) (node (lf 106115557187757) (lf 14966636582) (lf 106115557187757) (lf 106115557187757)) (node (lf 6241820749) (lf 8707908119275567382548) (lf 6241820749) (lf 6241820749)) (lf 115457101795695841518534718)) (node (node (lf 1026915284114751620) (lf 1117015863494180894) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259970569) (lf 8707529810309797806088) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 103365233573926) (lf 1892455) (lf 1892455)) (lf 3293509)) (node (node (lf 59927477723149) (lf 16644571182) (lf 59927477723149) (lf 59927477723149)) (node (lf 114912858300559) (lf 1044925280483049484) (lf 114912858300559) (lf 114912858300559)) (node (lf 110016382146554406048989228) (lf 8707800048277673082928) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 107214867136570))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 113262785069134) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739125925) (lf 1144030862041055278) (lf 130303739125925) (lf 130303739125925)) (node (lf 131405532717199) (lf 765703198936973324) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057823917) (lf 8781695110963702595632) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1138699) (lf 927851487487967304) (lf 1138699) (lf 1138699)) (node (lf 417829) (lf 9371954905720602493000) (lf 417829) (lf 417829)) (node (lf 974919) (lf 8707655914397899292686) (lf 974919) (lf 974919)) (node (lf 16443662515) (lf 9003083094431732973676) (lf 16443662515) (lf 16443662515))) (node (node (lf 172041) (lf 1080966174814896186) (lf 172041) (lf 172041)) (node (lf 1564735) (lf 950362887279837232) (lf 1564735) (lf 1564735)) (node (lf 1843421) (lf 130851816718356) (lf 1843421) (lf 1843421)) (lf 1148555360443678942)) (node (node (lf 1324114368157466630) (lf 113260972589102) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 114912455614661) (lf 8560027915313891016712) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577798375) (lf 127554489745446) (lf 16577798375) (lf 16577798375)) (lf 3359055))) (node (node (node (lf 1089541) (lf 136352529367070) (lf 1089541) (lf 1089541)) (node (lf 34637904994343) (lf 1008918478931624012) (lf 34637904994343) (lf 34637904994343)) (node (lf 62128917192777) (lf 882802288551657484) (lf 62128917192777) (lf 62128917192777)) (node (lf 110620845065368920025317422) (lf 134152364916786) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1171471) (lf 918821195066474526) (lf 1171471) (lf 1171471)) (node (lf 7852236837) (lf 950362884595482632) (lf 7852236837) (lf 7852236837)) (node (lf 1630359) (lf 9002947934765865107470) (lf 1630359) (lf 1630359)) (lf 2023543)) (node (node (lf 12684845205) (lf 927853683088670796) (lf 12684845205) (lf 12684845205)) (node (lf 1144019871287656606) (lf 950367286131720252) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15101305041) (lf 7674638258362913259556) (lf 15101305041) (lf 15101305041)) (lf 3178765)) (node (node (lf 128104984289445) (lf 136353133428812) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560262142083443769480) (lf 96766150443016) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1621357445551784008) (lf 7231970447087142141994) (lf 1621357445551784008) (lf 1621357445551784008)) (lf 3514795))) (node (node (node (lf 13221798021) (lf 113262784528430) (lf 13221798021) (lf 13221798021)) (node (lf 167129056133164) (lf 918844288031883336) (lf 167129056133164) (lf 167129056133164)) (node (lf 123709085556881) (lf 1071961172301299724) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856946257) (lf 134153036005436) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 97316511015049) (lf 139649252196478) (lf 97316511015049) (lf 97316511015049)) (node (lf 33539064487979) (lf 134154579509260) (lf 33539064487979) (lf 33539064487979)) (node (lf 1117015867454554312) (lf 91269397528596) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 1121531563521933528)) (node (node (lf 105014032031887) (lf 1144037460319125600) (lf 105014032031887) (lf 105014032031887)) (node (lf 97926681079912863791333380) (lf 14966980688) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 104464611000356) (lf 1990891) (lf 1990891)) (lf 3522847)) (node (node (lf 129205167038635) (lf 900825490133680172) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388872717) (lf 114358336749576) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835670185) (lf 8707908131370195288106) (lf 136904835670185) (lf 136904835670185)) (lf 3285391))) (node (node (node (lf 1122313) (lf 113262785462350) (lf 1122313) (lf 1122313)) (node (lf 1080969475564863656) (lf 136353267843150) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 102762974726248130400632900) (lf 6272631653468280750094) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192074417) (lf 8781713136357328388164) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12013756563) (lf 116557896908846) (lf 12013756563) (lf 12013756563)) (node (lf 138001260109995) (lf 950362886474530852) (lf 138001260109995) (lf 138001260109995)) (node (lf 1728715) (lf 9002803822876323872788) (lf 1728715) (lf 1728715)) (lf 7852630077)) (node (node (lf 1368227) (lf 900825489194156062) (lf 1368227) (lf 1368227)) (node (lf 13893181639) (lf 882780298318807048) (lf 13893181639) (lf 13893181639)) (node (lf 6778560549) (lf 130852890460196) (lf 6778560549) (lf 6778560549)) (lf 3211569)) (node (node (lf 59927477723179) (lf 12886392878) (lf 59927477723179) (lf 59927477723179)) (node (lf 1062970472298815684) (lf 1062930883167813644) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 16846250155) (lf 9002857881465015205936) (lf 16846250155) (lf 16846250155)) (lf 3359103)))) (node (node (node (node (lf 1335429) (lf 16644177955) (lf 1335429) (lf 1335429)) (node (lf 130304812916909) (lf 136355548889134) (lf 130304812916909) (lf 130304812916909)) (node (lf 8781650092566125265038) (lf 792726996127137804) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1080994218402152620) (lf 129754184122416) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10403045515) (lf 1080976073842098252) (lf 10403045515) (lf 10403045515)) (node (lf 4094058517) (lf 8855392031758801862734) (lf 4094058517) (lf 4094058517)) (node (lf 1777875) (lf 8781451897892126474254) (lf 1777875) (lf 1777875)) (lf 9224480056519836713138)) (node (node (lf 2080595979) (lf 112163072114764) (lf 2080595979) (lf 2080595979)) (node (lf 69823216607263) (lf 1098994319367241776) (lf 69823216607263) (lf 69823216607263)) (node (lf 794719) (lf 6567806592340562624548) (lf 794719) (lf 794719)) (lf 9408965512754617893054)) (node (node (lf 127005875298439) (lf 12886393000) (lf 127005875298439) (lf 127005875298439)) (node (lf 128107132035269) (lf 91268592222216) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911047) (lf 134151559610406) (lf 16040911047) (lf 16040911047)) (lf 3391829))) (node (node (node (lf 4630585349) (lf 878304193461829676) (lf 4630585349) (lf 4630585349)) (node (lf 61027123601455) (lf 918839889582719034) (lf 61027123601455) (lf 61027123601455)) (node (lf 132505178595533) (lf 1098975073886666764) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192058063) (lf 107764756545596) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 43433863667727) (lf 136350046224414) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015642841239) (lf 122605478772748) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510288981) (lf 8781713106670514438158) (lf 6510288981) (lf 6510288981)) (lf 16712130803)) (node (node (lf 14832607381) (lf 136353133232204) (lf 14832607381) (lf 14832607381)) (node (lf 12953575601) (lf 1062972120223285308) (lf 12953575601) (lf 12953575601)) (node (lf 876645) (lf 96768029491236) (lf 876645) (lf 876645)) (lf 3326221)) (node (node (lf 1044931881915957412) (lf 136355549347952) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 13893214411) (lf 8781451894593591590920) (lf 13893214411) (lf 13893214411)) (node (lf 136904835915977) (lf 8781496949281563050026) (lf 136904835915977) (lf 136904835915977)) (lf 3228003))) (node (node (node (lf 2617319431) (lf 139651063988270) (lf 2617319431) (lf 2617319431)) (node (lf 167133284016172) (lf 1080973874617516104) (lf 167133284016172) (lf 167133284016172)) (node (lf 8265082710607389065360) (lf 13153894412) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 62129856716849) (lf 8560226103384309628990) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 114910844559503) (lf 105564660170796) (lf 114910844559503) (lf 114910844559503)) (node (lf 105016045559987) (lf 950356288330924052) (lf 105016045559987) (lf 105016045559987)) (node (lf 1007691) (lf 7010528441314304147476) (lf 1007691) (lf 1007691)) (lf 136905708339416)) (node (node (lf 1581215) (lf 92369580310558) (lf 1581215) (lf 1581215)) (node (lf 125907840344261) (lf 1099008065611399276) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990819) (lf 8781532974780047196196) (lf 1990819) (lf 1990819)) (lf 3309861)) (node (node (lf 1053936882281627786) (lf 1008911881190768684) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912724082885) (lf 738668406630367244) (lf 114912724082885) (lf 114912724082885)) (node (lf 9150666052579047833768) (lf 130853293113386) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3482023))) (node (node (node (lf 92918464454791) (lf 116561320345684) (lf 92918464454791) (lf 92918464454791)) (node (lf 1466419) (lf 136353670496340) (lf 1466419) (lf 1466419)) (node (lf 134704738771141) (lf 6936723447322287325198) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507057660081) (lf 134153572876356) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 696341) (lf 102266796376122) (lf 696341) (lf 696341)) (node (lf 9224227824150619963546) (lf 1062972118612672548) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1663131) (lf 97866467393556) (lf 1663131) (lf 1663131)) (lf 1711434935858593852)) (node (node (lf 10773348923200854310916) (lf 1008911880251244574) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13893165191) (lf 6493893499862860808200) (lf 13893165191) (lf 13893165191)) (node (lf 15638241445) (lf 6936768496512700645414) (lf 15638241445) (lf 15638241445)) (lf 3227955)) (node (node (lf 59926672416805) (lf 1008908577555300398) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644900102929465414) (lf 765702099425329164) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584194667) (lf 8781505959779352690736) (lf 7584194667) (lf 7584194667)) (lf 3473791)))) (node (node (node (node (lf 1335431) (lf 878296495940796446) (lf 1335431) (lf 1335431)) (node (lf 1062946280693907620) (lf 112163072426060) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 53331750412365) (lf 882798990016725004) (lf 53331750412365) (lf 53331750412365)) (node (lf 1080994217999302828) (lf 103366038880306) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 13624500363) (lf 1144037463741677664) (lf 13624500363) (lf 13624500363)) (node (lf 7852154901) (lf 9371954912317672259668) (lf 7852154901) (lf 7852154901)) (node (lf 1777815) (lf 8781496933888400261134) (lf 1777815) (lf 1777815)) (lf 958549)) (node (node (lf 1269899) (lf 131954281414768) (lf 1269899) (lf 1269899)) (node (lf 105015911309471) (lf 1004407182454145074) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843423) (lf 7674611236765148987428) (lf 1843423) (lf 1843423)) (lf 3252619)) (node (node (lf 1035927981061849222) (lf 113262583939150) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595131529) (lf 7674611221371986198536) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266164902) (lf 8560081977201117233194) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359067))) (node (node (node (lf 2483200005) (lf 107215270019116) (lf 2483200005) (lf 2483200005)) (node (lf 61026049810471) (lf 136352328269882) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912858284177) (lf 11945787404) (lf 114912858284177) (lf 114912858284177)) (node (lf 9372026984762366017742) (lf 9002947960054632546364) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 113809185431687) (lf 102265856852026) (lf 113809185431687) (lf 113809185431687)) (node (lf 855784546461073558) (lf 116010288283660) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 794713) (lf 6272631656766815633428) (lf 794713) (lf 794713)) (lf 17114783987)) (node (node (lf 10551960982613777399830) (lf 1080977169931173966) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1614019) (lf 14161510460) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 97867541135396) (lf 1892581) (lf 1892581)) (lf 3326223)) (node (node (lf 1044931881915941000) (lf 927836086473179180) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 13893197963) (lf 8560136001704948105224) (lf 13893197963) (lf 13893197963)) (node (lf 132506789388489) (lf 8781505956480817807402) (lf 132506789388489) (lf 132506789388489)) (lf 3211625))) (node (node (node (lf 11208302727) (lf 900827140340645946) (lf 11208302727) (lf 11208302727)) (node (lf 106114751766673) (lf 954875284074168396) (lf 106114751766673) (lf 106114751766673)) (node (lf 8855446076609772716176) (lf 15570108428) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129454063665) (lf 127556100358206) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14027202705) (lf 954857688666898476) (lf 14027202705) (lf 14027202705)) (node (lf 138001394393267) (lf 1044957719029415956) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827037) (lf 9002776801278559600660) (lf 1827037) (lf 1827037)) (lf 1007675)) (node (node (lf 1843345) (lf 864785697058684958) (lf 1843345) (lf 1843345)) (node (lf 117111747289221) (lf 15973736558) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852597349) (lf 8781587017975575740452) (lf 7852597349) (lf 7852597349)) (lf 3227943)) (node (node (lf 26941055131685) (lf 7527172396562072010796) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323589) (lf 9529573388) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449960491) (lf 9002812845468741419056) (lf 7449960491) (lf 7449960491)) (lf 3449251))) (node (node (node (lf 110510650499205) (lf 131954483134576) (lf 110510650499205) (lf 110510650499205)) (node (lf 133602945163411) (lf 1144037463540351072) (lf 133602945163411) (lf 133602945163411)) (node (lf 134704470204565) (lf 91268994875406) (lf 134704470204565) (lf 134704470204565)) (node (lf 8892402629997261095088) (lf 8781713142954398154832) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1237015) (lf 123157517303904) (lf 1237015) (lf 1237015)) (node (lf 499771) (lf 950362886608748582) (lf 499771) (lf 499771)) (node (lf 6510321749) (lf 8707745989688981749780) (lf 6510321749) (lf 6510321749)) (lf 14093884496544902398014)) (node (node (lf 1026915284316102818) (lf 1117004868377739294) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 40136939708425) (lf 78074452492296) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547845) (lf 96768163708966) (lf 16443547845) (lf 16443547845)) (lf 3547567)) (node (node (lf 33538124849165) (lf 116561118134318) (lf 33538124849165) (lf 33538124849165)) (node (lf 100949364644899552838074382) (lf 855774093314916364) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584194605) (lf 8707746005082144538672) (lf 7584194605) (lf 7584194605)) (lf 94568939913260)))) (node (node (node (node (lf 1597579) (lf 107215269904414) (lf 1597579) (lf 1597579)) (node (lf 26941189349415) (lf 131954281726064) (lf 26941189349415) (lf 26941189349415)) (node (lf 62128917192783) (lf 1098971775351734284) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826572574799) (lf 127555295051826) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9887797121270128132100) (lf 86871082647582) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 303125) (lf 1144050659827368032) (lf 303125) (lf 303125)) (node (lf 1827015) (lf 8707745986390446866446) (lf 1827015) (lf 1827015)) (lf 136355885498596)) (node (node (lf 12550627475) (lf 927851484065415240) (lf 12550627475) (lf 12550627475)) (node (lf 864796144299327646) (lf 1062972119552196658) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1843297) (lf 93469494558756) (lf 1843297) (lf 1843297)) (lf 3211529)) (node (node (lf 97318121824393) (lf 16644571304) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560262142083443769540) (lf 7231916385199915925512) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13282160193960349040712) (lf 7010564482205951082538) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3408225))) (node (node (node (lf 11074084997) (lf 12886237230) (lf 11074084997) (lf 11074084997)) (node (lf 61027123585063) (lf 8265096210403906191418) (lf 61027123585063) (lf 61027123585063)) (node (lf 123709085556937) (lf 1062952873400696844) (lf 123709085556937) (lf 123709085556937)) (node (lf 1144046262788341966) (lf 127555966140476) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 927828394321764490) (lf 113260973129806) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1107989974220062870) (lf 122608163454988) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16711885013) (lf 7231862348601457147924) (lf 16711885013) (lf 16711885013)) (lf 16577781943)) (node (node (lf 10671579279) (lf 136353670103124) (lf 10671579279) (lf 10671579279)) (node (lf 46734412161093) (lf 14161526846) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 8707709969688055742500) (lf 1925351) (lf 1925351)) (lf 3359007)) (node (node (lf 90068884478223274941366282) (lf 105565331488812) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921925) (lf 8560145008904202862600) (lf 44535388921925) (lf 44535388921925)) (node (lf 128108474212521) (lf 107763548586026) (lf 128108474212521) (lf 128108474212521)) (lf 3178861))) (node (node (node (lf 13355835527) (lf 109964049014856) (lf 13355835527) (lf 13355835527)) (node (lf 132504104607913) (lf 1144026468424073292) (lf 132504104607913) (lf 132504104607913)) (node (lf 1990867) (lf 15972810764) (lf 1990867) (lf 1990867)) (node (lf 132507192107241) (lf 134153170223166) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3422773267) (lf 1144008873016803372) (lf 3422773267) (lf 3422773267)) (node (lf 138001528610995) (lf 1004396186398179364) (lf 138001528610995) (lf 138001528610995)) (node (lf 1810587) (lf 7231916391796985692180) (lf 1810587) (lf 1810587)) (lf 17114816699)) (node (node (lf 319523) (lf 105565331374110) (lf 319523) (lf 319523)) (node (lf 8412670170696942895236) (lf 738665108095467528) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693637) (lf 127554355527716) (lf 7315693637) (lf 7315693637)) (lf 3244331)) (node (node (lf 33538124898341) (lf 8855364991469339918380) (lf 33538124898341) (lf 33538124898341)) (node (lf 990906280989769924) (lf 801722100888010764) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 15906726059) (lf 7674692308155511570480) (lf 15906726059) (lf 15906726059)) (lf 3391869))) (node (node (node (lf 7379454313395251101828) (lf 16644595904) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1089971177395601554) (lf 7600977402648716738632) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9003002017000365523092) (lf 6936768483318561112078) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1990771) (lf 8781713156148537688168) (lf 1990771) (lf 1990771))) (node (node (lf 10671546503) (lf 105565599694906) (lf 10671546503) (lf 10671546503)) (node (lf 12953559227) (lf 1004399485335765034) (lf 12953559227) (lf 12953559227)) (node (lf 761941) (lf 127553281785876) (lf 761941) (lf 761941)) (lf 140204578889967)) (node (node (lf 1368103) (lf 9371954882630858309662) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 81372987424776) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 8781505954281794551846) (lf 7449944167) (lf 7449944167)) (lf 3342661)) (node (node (lf 97318390292645) (lf 139650862661678) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912858267791) (lf 1062939679260966924) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057873101) (lf 8781587024572645507120) (lf 132507057873101) (lf 132507057873101)) (lf 12886237328))))) (node (node (node (node (node (lf 1106053) (lf 123156242235488) (lf 1106053) (lf 1106053)) (node (lf 130304812884139) (lf 1080987063388209198) (lf 130304812884139) (lf 130304812884139)) (node (lf 8781650092566125297862) (lf 855775192826560524) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057627309) (lf 127555160834096) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1006739467) (lf 1008916280780783688) (lf 1006739467) (lf 1006739467)) (node (lf 417813) (lf 8855365009061525962828) (lf 417813) (lf 417813)) (node (lf 581655) (lf 8781442890692871716878) (lf 581655) (lf 581655)) (node (lf 16846348531) (lf 130857722298476) (lf 16846348531) (lf 16846348531))) (node (node (lf 1261056275651919880) (lf 136351925272634) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 34638576082975) (lf 1004406082808283184) (lf 34638576082975) (lf 34638576082975)) (node (lf 14832804045) (lf 134150351650836) (lf 14832804045) (lf 14832804045)) (lf 1148555360443547838)) (node (node (lf 100616656707719) (lf 131952670539822) (lf 100616656707719) (lf 100616656707719)) (node (lf 128106595147973) (lf 8707601867903835865096) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 8781713119864653971494) (lf 15638257863) (lf 15638257863)) (lf 3457359))) (node (node (node (lf 872488965) (lf 1144021518340046878) (lf 872488965) (lf 872488965)) (node (lf 26941189316623) (lf 1080980471016194132) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396644407632502292552) (lf 936845484885409804) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 140203907735787) (lf 104466221613116) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 43432789794827) (lf 954849992085504030) (lf 43432789794827) (lf 43432789794827)) (node (lf 7852236821) (lf 1098994316682887176) (lf 7852236821) (lf 7852236821)) (node (lf 2023575) (lf 114358739402766) (lf 2023575) (lf 2023575)) (lf 8523800691)) (node (node (lf 1548437) (lf 954875280852942924) (lf 1548437) (lf 1548437)) (node (lf 1144019321196298398) (lf 950373883201585212) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 15101272273) (lf 8560081973902582349860) (lf 15101272273) (lf 15101272273)) (lf 3195149)) (node (node (lf 128104447385737) (lf 1008919577503727694) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262142083443753096) (lf 7231925392399170682888) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905372803303) (lf 7674692304856976687146) (lf 136905372803303) (lf 136905372803303)) (lf 3539297))) (node (node (node (lf 882795696851320965) (lf 123158389325870) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 1369155862660497452) (lf 927851487286640712) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 132505178579089) (lf 12751192076) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856946225) (lf 7674728344649111994430) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 114908697059465) (lf 94567664042028) (lf 114908697059465) (lf 114908697059465)) (node (lf 34638576115755) (lf 1728524) (lf 34638576115755) (lf 34638576115755)) (node (lf 761931) (lf 6494019607249497178132) (lf 761931) (lf 761931)) (lf 136905708437736)) (node (node (lf 105014031999119) (lf 136355549151344) (lf 105014031999119) (lf 105014031999119)) (node (lf 97926681115941660810297348) (lf 1062977069569114216) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 7674728330355460833316) (lf 1925315) (lf 1925315)) (lf 3178789)) (node (node (lf 129204227498123) (lf 918839888643194924) (lf 129204227498123) (lf 129204227498123)) (node (lf 59928820162573) (lf 129751499767816) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150666052579048063176) (lf 127554758180906) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3342703))) (node (node (node (lf 4899020807) (lf 116561118134307) (lf 4899020807) (lf 4899020807)) (node (lf 1080961228892078224) (lf 1144027567935701070) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 102762089264516544363790356) (lf 8707601871202370748430) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507191877809) (lf 9003074065242245660740) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7748434236364146507923) (lf 123154966773806) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010609527555859234970) (lf 1004406082002976804) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2056403) (lf 96766955749396) (lf 2056403) (lf 2056403)) (lf 1711434936395595868)) (node (node (lf 1400995) (lf 918839887703670814) (lf 1400995) (lf 1400995)) (node (lf 15503794375) (lf 1062924286097981448) (lf 15503794375) (lf 15503794375)) (node (lf 15906709733) (lf 134151425392676) (lf 15906709733) (lf 15906709733)) (lf 3244337)) (node (node (lf 59926403964941) (lf 116560447045678) (lf 59926403964941) (lf 59926403964941)) (node (lf 1695823) (lf 1098959680723648524) (lf 1695823) (lf 1695823)) (node (lf 15772246187) (lf 103365904662576) (lf 15772246187) (lf 15772246187)) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 16644177987) (lf 1597573) (lf 1597573)) (node (lf 130304812884133) (lf 105565600006202) (lf 130304812884133) (lf 130304812884133)) (node (lf 8781650092016033906830) (lf 801734195516096524) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8855504637150434525356) (lf 9003083061446384140336) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 11476787339) (lf 1144026468625399884) (lf 11476787339) (lf 11476787339)) (node (lf 7852236851) (lf 9371900865823608832078) (lf 7852236851) (lf 7852236851)) (node (lf 1827033) (lf 97866064740366) (lf 1827033) (lf 1827033)) (lf 2007157)) (node (node (lf 3959676955) (lf 113262583742542) (lf 3959676955) (lf 3959676955)) (node (lf 106115691405495) (lf 14161412144) (lf 106115691405495) (lf 106115691405495)) (node (lf 778319) (lf 6936741473815424745508) (lf 778319) (lf 778319)) (lf 3162371)) (node (node (lf 819747502366670982) (lf 105565599891514) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 114912455598217) (lf 6494019600652427411464) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911015) (lf 6567833617236861780010) (lf 16040911015) (lf 16040911015)) (lf 3424597))) (node (node (node (lf 1409392645) (lf 105564659351587) (lf 1409392645) (lf 1409392645)) (node (lf 61026184060943) (lf 954868686601748538) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912858316945) (lf 11811553292) (lf 114912858316945) (lf 114912858316945)) (node (lf 140203907735759) (lf 8560226102284798001212) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 9961593097067773902854) (lf 1144001176435408926) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 135802505322675) (lf 116009482878988) (lf 135802505322675) (lf 135802505322675)) (node (lf 5973385289) (lf 9003074035555431710734) (lf 5973385289) (lf 5973385289)) (lf 17114800375)) (node (node (lf 120958896783508) (lf 1144026465202847820) (lf 120958896783508) (lf 120958896783508)) (node (lf 12953559217) (lf 1071972722408276028) (lf 12953559217) (lf 12953559217)) (node (lf 876647) (lf 6936777502612443775012) (lf 876647) (lf 876647)) (lf 3162383)) (node (node (lf 8560081976655523119240) (lf 1144046258022760560) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15772262603) (lf 97865662087176) (lf 15772262603) (lf 15772262603)) (node (lf 136904835915945) (lf 9002857878166480322602) (lf 136904835915945) (lf 136904835915945)) (lf 3260771))) (node (node (node (lf 2617368583) (lf 12886392995) (lf 2617368583) (lf 2617368583)) (node (lf 106114751766697) (lf 136352865189960) (lf 106114751766697) (lf 106114751766697)) (node (lf 8855378520966094717072) (lf 1062963868517138444) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 62129722695761) (lf 114361960628286) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11879456905) (lf 900814493138354220) (lf 11879456905) (lf 11879456905)) (node (lf 105016045559979) (lf 950367283447365652) (lf 105016045559979) (lf 105016045559979)) (node (lf 614427) (lf 7231889370199221420052) (lf 614427) (lf 614427)) (lf 136905574121688)) (node (node (lf 1843359) (lf 837761900271321118) (lf 1843359) (lf 1843359)) (node (lf 112713432342661) (lf 15839420524) (lf 112713432342661) (lf 112713432342661)) (node (lf 8929278100447367282850) (lf 107763145932836) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326245)) (node (node (lf 8633913990596238000266) (lf 1080969475228827692) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130306155323595) (lf 747675606019325964) (lf 130306155323595) (lf 130306155323595)) (node (lf 9150666052578913616040) (lf 134151828045866) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3506545))) (node (node (node (lf 110510650499207) (lf 123158188548192) (lf 110510650499207) (lf 110510650499207)) (node (lf 11289920815357025861650) (lf 1144030866470584404) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 119311307415701) (lf 7674593210272011567118) (lf 119311307415701) (lf 119311307415701)) (node (lf 132506789224625) (lf 8707908152260916215888) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14295408787) (lf 12886392976) (lf 14295408787) (lf 14295408787)) (node (lf 9224218816401005428890) (lf 1098994318561935396) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2056347) (lf 9002857866071852417044) (lf 2056347) (lf 2056347)) (lf 1711431637323710524)) (node (node (lf 95119098552453) (lf 1080969474289303582) (lf 95119098552453) (lf 95119098552453)) (node (lf 15503777927) (lf 6936615357632695353352) (lf 15503777927) (lf 15503777927)) (node (lf 16443613413) (lf 8707655927592038826022) (lf 16443613413) (lf 16443613413)) (lf 3391803)) (node (node (lf 33538393350157) (lf 109964048269358) (lf 33538393350157) (lf 33538393350157)) (node (lf 100948774286038799349235726) (lf 792723697592205324) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7315742797) (lf 104465416306736) (lf 7315742797) (lf 7315742797)) (lf 3506559)))) (node (node (node (node (lf 1597575) (lf 107212987285534) (lf 1597575) (lf 1597575)) (node (lf 1062952877965025450) (lf 113262584053838) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 62127843434573) (lf 936842186350477324) (lf 62127843434573) (lf 62127843434573)) (node (lf 1957999) (lf 104465550524466) (lf 1957999) (lf 1957999))) (node (node (lf 909820593553129611) (lf 1144046259834699888) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 499749) (lf 1117024663211212884) (lf 499749) (lf 499749)) (node (lf 1728711) (lf 103363622961166) (lf 1728711) (lf 1728711)) (lf 136905641320661)) (node (node (lf 1532059) (lf 16644571280) (lf 1532059) (lf 1532059)) (node (lf 140200551866551) (lf 950367285460631602) (lf 140200551866551) (lf 140200551866551)) (node (lf 1827023) (lf 8560054952304818077732) (lf 1827023) (lf 1827023)) (lf 3293443)) (node (node (lf 97318121824421) (lf 116561118822484) (lf 97318121824421) (lf 97318121824421)) (node (lf 119311039013001) (lf 8560054936911655288840) (lf 119311039013001) (lf 119311039013001)) (node (lf 1908841) (lf 8707655929791062081578) (lf 1908841) (lf 1908841)) (lf 3391835))) (node (node (node (lf 4630683653) (lf 918841537910636588) (lf 4630683653) (lf 4630683653)) (node (lf 61027123585067) (lf 1144019870951653434) (lf 61027123585067) (lf 61027123585067)) (node (lf 132506252353743) (lf 882808885621522444) (lf 132506252353743) (lf 132506252353743)) (node (lf 1144046262788374758) (lf 114361826410556) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 113810124972175) (lf 12886278288) (lf 113810124972175) (lf 113810124972175)) (node (lf 1107989974220161190) (lf 122607358050316) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 729161) (lf 6493992585651732906004) (lf 729161) (lf 729161)) (lf 16577880247)) (node (node (lf 10551960982613777399822) (lf 136353267449934) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1630403) (lf 12617244732) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 7231970443788607258660) (lf 1925349) (lf 1925349)) (lf 3375385)) (node (node (lf 1400875) (lf 1080958476085477420) (lf 1400875) (lf 1400875)) (node (lf 15772246155) (lf 103363220307976) (lf 15772246155) (lf 15772246155)) (node (lf 132506789388457) (lf 104465013653546) (lf 132506789388457) (lf 132506789388457)) (lf 3228009))) (node (node (node (lf 13355786375) (lf 918841538850160698) (lf 13355786375) (lf 13355786375)) (node (lf 132504104607917) (lf 1008918479602712652) (lf 132504104607917) (lf 132504104607917)) (node (lf 696403) (lf 1071986461069115404) (lf 696403) (lf 696403)) (node (lf 13577312605488510992464) (lf 8781713133058793504830) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 936845489248256136) (lf 1008900884195442732) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 103916399583387) (lf 1062965520469164052) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810643) (lf 93468420816916) (lf 1810643) (lf 1810643)) (lf 8523833403)) (node (node (lf 1843393) (lf 1116987276191432734) (lf 1843393) (lf 1843393)) (node (lf 8412670172896167502018) (lf 16376291444) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258181) (lf 9002947946860493013028) (lf 7047258181) (lf 7047258181)) (lf 3326247)) (node (node (lf 33538393350187) (lf 8855337969871575646252) (lf 33538393350187) (lf 33538393350187)) (node (lf 130306960662733) (lf 738671705165299724) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040960235) (lf 97868346441776) (lf 16040960235) (lf 16040960235)) (lf 3187075))) (node (node (node (lf 110512261177481) (lf 16644571171) (lf 110512261177481) (lf 110512261177481)) (node (lf 133603213598867) (lf 136355549544560) (lf 133603213598867) (lf 133603213598867)) (node (lf 9003002018649834406084) (lf 6936741461720796839950) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1085498367919390896) (lf 129756331606096) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 253975) (lf 131953610326128) (lf 253975) (lf 253975)) (node (lf 4094124077) (lf 1062965521677123622) (lf 4094124077) (lf 4094124077)) (node (lf 6510321741) (lf 107762072190996) (lf 6510321741) (lf 6510321741)) (lf 14093884496544365527102)) (node (node (lf 8412490009117514285188) (lf 1117009266424315934) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874309) (lf 6272559592575707807752) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 97867675353126) (lf 16443547813) (lf 16443547813)) (lf 3195205)) (node (node (lf 59927477723173) (lf 123158187999278) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912858300615) (lf 882795691481792524) (lf 114912858300615) (lf 114912858300615)) (node (lf 7315693645) (lf 107763951239216) (lf 7315693645) (lf 7315693645)) (lf 13087408174)))) (node (node (node (node (lf 1335443) (lf 900827138461597726) (lf 1335443) (lf 1335443)) (node (lf 34637904994347) (lf 16644571318) (lf 34637904994347) (lf 34637904994347)) (node (lf 53331750395977) (lf 11408850956) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826572574767) (lf 9003074055346641010738) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1207006484530044938) (lf 100066162507806) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 958501) (lf 950340894362599432) (lf 958501) (lf 958501)) (node (lf 2023647) (lf 8781532962685419290638) (lf 2023647) (lf 2023647)) (lf 136355885498580)) (node (node (lf 12550627467) (lf 1008916277358231624) (lf 12550627467) (lf 12550627467)) (node (lf 1144019871287689398) (lf 1098994319501459506) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 12986944728738600517712) (lf 6567833613938326896676) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3227913)) (node (node (lf 128104984289447) (lf 139650863005822) (lf 128104984289447) (lf 128104984289447)) (node (lf 7969930299079227113608) (lf 7674638242969750470664) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1621357445551800420) (lf 8707664936990316838954) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3440993))) (node (node (node (lf 13221568645) (lf 13087801390) (lf 13221568645) (lf 13221568645)) (node (lf 61026049777679) (lf 8855446063959214129210) (lf 61026049777679) (lf 61026049777679)) (node (lf 132505178579145) (lf 1098981670956531724) (lf 132505178579145) (lf 132505178579145)) (node (lf 1144045712696983758) (lf 8781713131959281877052) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 927828394321764486) (lf 116559508013140) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1531963) (lf 116011630624780) (lf 1531963) (lf 1531963)) (node (lf 15101272265) (lf 8707601874500905631764) (lf 15101272265) (lf 15101272265)) (lf 9372063017957968363702)) (node (node (lf 10671546511) (lf 1144030863249358932) (lf 10671546511) (lf 10671546511)) (node (lf 55531042054213) (lf 14966833214) (lf 55531042054213) (lf 55531042054213)) (node (lf 1990887) (lf 9002857874867945439268) (lf 1990887) (lf 1990887)) (lf 3408159)) (node (node (lf 90068884532266470469812234) (lf 864793394579718188) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 42336231399437) (lf 104462731952136) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803273) (lf 8560226092389193351210) (lf 136905372803273) (lf 136905372803273)) (lf 3244397))) (node (node (node (lf 11208417415) (lf 109964250579016) (lf 11208417415) (lf 11208417415)) (node (lf 132503030800529) (lf 954876383585796174) (lf 132503030800529) (lf 132503030800529)) (node (lf 1728659) (lf 16375513100) (lf 1728659) (lf 1728659)) (node (lf 132507192107217) (lf 9002947964452679057476) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10134659219) (lf 12214992942) (lf 10134659219) (lf 10134659219)) (node (lf 105015911211163) (lf 950356289404665892) (lf 105015911211163) (lf 105015911211163)) (node (lf 1827019) (lf 7674638249566820237332) (lf 1827019) (lf 1827019)) (lf 16846315707)) (node (node (lf 352291) (lf 954863187164561438) (lf 352291) (lf 352291)) (node (lf 8412670172895966150788) (lf 765686706262343688) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693605) (lf 8781713118765142343716) (lf 7315693605) (lf 7315693605)) (lf 3309867)) (node (node (lf 24741897609229) (lf 8265096202707324796972) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062963875027697860) (lf 846758097832804364) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16846282987) (lf 8560136023695180660784) (lf 16846282987) (lf 16846282987)) (lf 3416479))) (node (node (node (lf 900812293645844612) (lf 139650862964862) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1089973376418857106) (lf 8855355999663247949896) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 729159) (lf 7231916388498450808846) (lf 729159) (lf 729159)) (node (lf 7986913395) (lf 129757942218856) (lf 7986913395) (lf 7986913395))) (node (node (lf 12282224791) (lf 927843787484020794) (lf 12282224791) (lf 12282224791)) (node (lf 12685107373) (lf 14161362986) (lf 12685107373) (lf 12685107373)) (node (lf 761933) (lf 8781713109969049321492) (lf 761933) (lf 761933)) (lf 140204578889919)) (node (node (lf 1324083581831888902) (lf 105564660367404) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 99135754527527676485877828) (lf 6125057697579801018376) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274535) (lf 104464745218086) (lf 7047274535) (lf 7047274535)) (lf 3424585)) (node (node (lf 103915728511147) (lf 954876376337989678) (lf 103915728511147) (lf 103915728511147)) (node (lf 131405666967695) (lf 1071946878649925644) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057873069) (lf 9002947953457562779696) (lf 132507057873069) (lf 132507057873069)) (lf 13087801488))))))
set_option maxRecDepth 524288 in
private def p29168 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b6e36e831702363b6c7e44fcb86163a862888ea09f93146c07f811b02913f1e28c8f7a9f330eb427842b78a1a13e43698f98856b0ad425382b69d433a8409a4fc589b613741754f7b862e3dea777c3ff01791e4e22c8eee8edf1f7c3b7448b8fce1e4c2454fc38d6a1ae42a74eed88b23bb27e0c7ed0f0f1f343c34f998dea3e642904edb9db60bb27dfc0ed020d3e86288830d1f413ef615081069f7711742784fb98b12172a7dbc45f08b203ca7c9c6b30d91110e28184430a511e9e02080228eeb3e4c07b87a7026a1d163ba87449f6b0a9469a4fb38f3e1cee3ea873a9f631ac4356854e9f3f14147d24f9d8a1a043c28f879b0fce03dc1838f9c8e7b3e7c39e4faf87fe18e27d6c6db0db2153a7d5c2391bc53ea628c86dd06321c3223dc4590a0e11ea7d3c6950f193e9622c847a9f4714347c94f878a1610bc1d683dc8f4b159c30647a387520f8a23bc45908ed020e3d287a28103020400380829d7f16cc7c3497f8b06159c75f48b1916225fa313c6270c56153a7d0c61f0ded1f9628887e49f3f1f9c3cd4f9d8e7a04d27c6c2f50dd51f96290879b0fce1cf43f28f8c9f37130c2df86cc9f331e6c7cbc7e70fc93e5614c81069f2712d42904f919d6a1baa3eec7df0fb91e36258845709ea1e32458c15311611e36076878c8f231e443d287e30dd51e3e3ea878e9f1f115c256878d88d23adc74947398f1a1f7c39c4f8d826a122437a4f8b8dba1abc28c83110e0d3e262c187049d6b3ad43ee4f878d5e14642d3854f0db6189c3824f8588b21a642ef854e8e871e943a14f838da61baa7c0c4bd0d9105b601c816c9eff141c1a584788ea301ac3a887d70e3516462c9859109513df62f186369ef71b747bcc6bb0e0d3dde2a2854901ca09fa7bac5670c1d3dce10383029e77162479d4f718ade184a7b7c58f0c6d3db604984f09ed7130c2544ef98b1e178c77c81949ed317740e54f678a8a18323e1c1690f853d962eb82189ec7175411c808b03793d862c4819f1e453d7e02c84a88b9f124424985ce9ebb160c31b4f5b811608cc0de4f59898617143654f57811e07321a4c33307920d227aac75f0e571e6439580989ea705a4342827c9ea305a4345827c8ef71e643bd4f4f9e3a1d1a7a6c36707493d2e2c2854e9e9302240504f4782d2004c13e428182d214f42a2819500260a027a2c169002200640ca853f05013d0e04380989e8319043054f3f8ad2172a75fc65d0b951b3e0218ebe8d8f1b1c24986ce8f6f1f443db4f3d8bae183208ec11f023a008a79dc05b03291c9e3ec87269e731d7438a89349e6f151431b470f8e1e001279ac7510fae1d8c12247118e220012799c5730c193cc60a380b89e5f179427845618666158423183489d23058c7484f2d87b20f442784f2b89d60f820bcc1630ada05e2794c5731e4f058c0bc435f866a0d7a792c5830b953c8e02d81929e431c9c3ec87649e3f15dc0bac16302e93b760b18edc8f87038477447198e321f0a78ec7d70ea1185604483c90c2a06fa3aac163008a15e40bc47158e2a1d520ddc5d303753c6e3058f198bb2176c2784f17825a13c2123c2471e2b1d443eb87629e27153c011818d0a9e008c35e8f1182020af2787c019038609fa0bdc1630aee1a140bd800b04f93c36342869c9e171d4c3adc7d90eb53bee0cb81631e1605dc29a85371df53c2e0038009032614f40e64f098bba0732783c11705d53c160b1817a9e071d643924f01866a01142bc835a9dff0cd4022857906b93bf60b1856d02e91d663eb87589df7064c77cc01103990f9624a82bc87bf0f9426c83de9def0cd41af80230a160ec41f04ef59d7204ba779c7c11de31e643954eef89763bb6284847a9dd71ca43bcc7d10ef13ba6342827e9dcf02240f380a082e7058c0b94ee582c601142bc81769dc71efc3a5c7d10e953b862f38095039d3b7e070868505a209fa76ec5770d0a09fc005817a8f5b1c543d685329db7023c76cc5e3039918562fd87590fae1ef2308c6110a6e185249ac15f009e08cc0c149258fce1cf205fc56b0b8d02f605e8011017d247648e89250842104c49a491d924a248420b891c9daf05a4089811704fd3b5634a893c924b2494495841b12353b4e026857f03053b462e381a50ace0862767c1151d9b02542784ecb811e17740e845cf8a2a149c38284eb080d17362e785350b993b2628a8459097212a2763c51508560eb42044ead8a2e3ab21c3c391070e12a2762c5e30c713b0e2ef86348d7f12a427886870a9e1b6c35f4ec185de0e9e37086df0a9d0e861d3849107413afe19a84750aea0d7a75ec1630af205ea2efc5e10bbe13c275dc3b309e2177c2074eb9822604540114eb78f3a16963ef878c8b47169429585a28233046404b4eb58fbe1e72759c16302ca06c2758c51909521bfc2784eab897e14542188eab09b214a2757c51706ca0eb421484089d5b0d942064eab86ca145421884089d531b74384443d8a2a10f428185289d4f0eb41ed4ea58dba1a2c13f463d8bc6074231dc63d0a7a18ea751c6bb06453a8637a8e9f8e861e943f74e9d8392073408b85e51d37179c27842e985ae024c0e742e785d213bc1734e998afa17543124e978ad2171a74ac6490c8a38e2749c50d095a13d42904e91808205ea747c0e104f93a360ad816c9d173a2c018802b16c93a2e5fb80271705) (ReplayFast.packedGroup 6 0x29e0558155139a12d40a5895501ee110421789c513920d8c286879b124a1e140754029896a272c27a8fef0f361e742d2833f138e143c0148ef9138900a63c2892508ae03dc28988b1106620bc1b98449086a130c2e283a3139e27241b083ab0fa2122c1f6804b014e00a42338469068619fc1c0450f93960cec388433f89ea3fbc3d087cb0f3a16943cd878508ae12d407b8513106620bc2858441085e111c4e289c9139e0d8c24580ed08ce11a419d833f06f619fc28783818c36187430c86ab0a6502ae0aa89cd096a052c4aa80f7116202ac7c28509097a0e044e384f71fde1e7c39d810701d23e9423c8bc50d3200fc03b835a870305544e684bd1dee142425a88b1106220d474e80c300da01cc03b838108f20f7407783b100453bde25a877f0f3e14321c0c33b138a3bdc1c083e106c60eb44e44e9d91623a742e0825f1e1d3e160aa89cd096a052c4aa80f713963dfe27a8fef0f3e1cec7df4f698e9a0dd677880a2815705544e6814b12aa22c403283750b82097c05589cb0a1212f47878f691efe11dc23c869901e21e8a7bfc8b104be170478081b49ed312f41d284a31f353c3e25e8509116220c441a8f0f08ee11e41ee86970d3203c407783af07623c142a78023031606ba787c8b106aa0d4c3d1cf05036902ae25a80aa86eb01940aa89cd096a052c4aa89cf06ea142425e87a30a1a1e743c187dd1d3a271c787847708f21a6409380f10c223c142f98e31052e354a787c9c709ee273c19d8f011e1d3d6e35986ca9e1f17cc30883cb1aa6133437382a50dd93a760aa89cd096a273c286879b0f4627140a5895501ee3a747878f8713913a760aa89cd139e1e8c4e2814b12aa03dc41888350f363c3c4e48509075a0f8428b835306aa11643068e9d0bb2035c79680b51d713c3e3c2892506c603aa3d1c4bd116217141d0834b138e13dc7f7879d0f061e8a1bac4b5139602ae27a8fef0f361e7449287850b4a02ac4e28375138e3be619e871181da119a1bac0ab138a03dc076846706760dd47c389c901d73dfc3e840ab80ca03dc4588833105e0dcc26185c51fca0e941d089c906c20cec3e88467014e02ac014c02901d601ac388871c9def271419d803f0ae20e041ad836106c60f4420489c89da300ec01f847880af015c2544ebb86a611da74ec507075a03241f083dd08160d4c79e47e78a0214a23efc0fb00451e8e1d08fe506760d2c7f1450f8a1e1e8a3ecc0431ded1f5e34b8f848fa73b442e647d18a1e3f9a30ac55d0c291f1e0b38e9c8f8b12d47ce47bb89ea3e3a3d8c5171d7505b62b2816c8f5f059c7b447ab82ba3d6a1a4c55d06911bd60b38ef88a47006c78741bb82be06ea09bc513026d05fe0ae817e8a1b1434291426f82c209ba0c1c15d030506060ae8180837b057c0de41bf82be06fa0e0c15f03810d161998344868f0ccc1a343ef8a1e0fba234c45708d1119622b84648a23144437a413b8a2604ea099c513026504e628981388def144437b46f38a221bca37dc5110df50fd628783f487e7143c1f943ed8a1e0fb21f8c50f07e100163e880048e3f1f4438f47958fb21e52388c7d90e211dde3ec87768e931f643a447138fbe1c4a3c1c7df0f05134e3f384d28ee71dcc3e347998ee61eea3c4c7730f111df63b9877c8e671e6439947218f321c82355c7c50d551ea63eb87a88e1f1f5c387472f8fae1cba355c7d30d5514ce3d785328f531ea429947978f6214ca3cac7ab0a65134e3ca84d28e271e5c26940058e2600127e5c6d7021e3f2a7f8c57f030b05740c241358a2604d27f7c4b50a3f143428f4fed803209fa37cc5110df13e2628c8f888ac300dc2b04f3b82ca3cea7b1c15f1ec53d5e0b38f569e4705947914ecb82ce3b2a774c1691dd13f262c78ec49d5314647544ea582d23a9231ec1670c790d5e19a835686bb0cd41ae468d88ba1a32174c16705d1039e22f80e682ef058c0bb419582ca06520e4c167039114a628a8528832705940c9419182ca06420c7c165031d11f622c847c88f3116423c43b986720ee21acc33506b10d6e19a835a8813145c2044371866e0dc20e8c16703a1072e0b381ca839f059c0e741cd82ce0732205c5170815101e28b8406881b145c206440f8a2e103a386c5190e191c1628c87048e131464384427f82d209fa13ec16904f909e60b4827884f705a413d4e8f82d23a3a383c5190e0d1c2e28c870a9ef70c547e44f6182ca3d82770c1671dc13bee0fe8efa887b12fc21e41498a3605224dfc831106a14647bd8fad137e1c1c08783050fa926ce4e986d31f4226ca7f5c36709513fa621185f31ced3f9e09984cf07dd3f867f289c9074a0e8c220833b1fc2271a7f2c365086a0e927f1c9c713923f862f98fdf87560f2a7eec01301e53f6e1d683e09f131ae47c44fd98ede1cfa7ebc31501fe0ae2221c51508853a862b685ca8a43143429047d58a2603dc09a438388320e0a3bfc7d50efd1db63e8876c8fcb1f9424184811d411e8e32b83ed0bd61e8a7bcc51b06363de2233c45708cd0e0e1b183829fab1abc3644fd38846109420e89c7138a3abc4e44717800a1e6438b47758a261dd276cc1671db13f462b3854e9eff02b44d947858fce1e1231ac5830c693c260b38f088f9b11647bf47cb8f9a1f2a7e7c495094e1b227e6c6b10b4e1b1276dc6bb1db63ea2756c4331d59)) (q (ReplayFast.packedGroup 6 0x42f66eb8289050e0a147098ce720ce34b26b0cc011ac207cc69550bb9a5a300c0f98d62a17336dc6f781d9188d42de2f181caa16b068c0b94ceb8ae63a4265ccceb1a660a8465c4ceb853e0a7467550b3a1662fc40ea8c20a167077c0ec8d1e9a1b303c6c781eb1a1942c62b981749fef163c7fb50af8fc23a32856c3f1098f131c28f50ab8e121c2c35c8faca15313dc28f50a789ee108c28f50a58cf60ffc33950a38082011423c50a18a82151c31c509f8a6e18e284ec50908ed41d61a59074a13713341f650998d0a425e2b7869ca12b1a742ba8478a127136c26e82eca1230ed401147cd89761f32847c1cd0bc6177433b4f7f85da3dfc173508d9f861c2a845c6d50dd542262d090878f321d3a83ac07720e91cf639e8feea10b3f64164501fa03e0d12841c1eb03f2338a840c5a100d641fe39087b8a08b0ffc2284a8f882a03f61d583f081f303f407c4a05951e188450247918be61b54376413ba08a04ea234c79108d141f636d870ca0f730b40ef8d98a0f3072483747e18e961ca23c7c4b109fa1a5475e878f0fc23e3283bc2111d96086a83ac5c308920e82837d06f20ee41d46c881f5181941de0ea81eb03d2304283ac1dd03be308a837d06f1a422fbc0f18d0aa0df41bc5f681ef1a1d41ce0ea81ed03d236aa838c1dd03c23782837c1d903ae2fca836c1d503d63072835c0df020541a66f28c2d03c636627eec0071fb9419e02090658aee3c12831c009003203ca82cc04306bd3ed62c3858509510a3e82c828f1f6a3852147c28f0526350282ccd6720b23912830c4f90a41417e07080f288cf0cf4233505d8d0a3a3a82dc009039941661458e24a0af093c10d5055838a153a3adc75b0ec9414e22080d6a0a3045c815504f8e3217ea826c6b31f35412e26185bf0739412622380d6a08f023c0114f338bba3cca822c9cf07e5410e26c8528a0830ce4278503f84ba0cc281ec4f50a3d40ee317840691ab00a40ab88d49d3f3a7c37c48d791ae00a281cc6951f1940de2c18faca06b1c1c3858fd50d9a1b6c36c85830ad2153a4e6c309139940ce7d68704a063179c04a81cca05f043c18381368fcb043c18586d70fc916f62d885bd0a9d277e2b785d70a9d235601489df11a93e3636a8f8ca05b3a7c7c25029801240a2815c6dd05d540a62858ef4a04f3bac1a250258b8a1b32811c50b09e1277e01489df11ae3a4c3ce85a51d793e160878f84a043054c0a6889a93bf12c425a89de91af054c46b501f8efa1d3a46ac15311a940762e086c6a03718cc318854ea03315c41ad44d38daa134a80bc5691d2e405629f869ca02715d41ab501187620f8a807c6830d39403636e870ca0170d9420350098c5e1c12803c44707c14016356868ca00713b41f0500186c6122a7ffc4f5095a107c19e89549ffb02d40114ffb8a163e1c1d68ff986ba15c41f04ff780b60652753c42d1d4d3fd618b870c9fe71abc3664fe78d5e1c127f2c2730d1916ee2dd854e9fc715e41af4fe18f0e1e827e9c41509153efe30e83f307e2121c26781329f3b175c3074f8f8b0618e27c2c30b0fa93dfe3458e8e9d7b13f40768ebc9e2313ac1f14f0f83121af42ca4ef98d661b3277bc03f00f53af634a84689d6f17142dd835a9d3b014403d49d38632274636e87069367045c36e89b2939f1e1c3a049cd8c3e1bda4e5c4a30d99272626686f28fcf12e43f348cd876618a42034029805223324e3c2e509e1271629f869a937f023c76c48358bbe10141dc483186ca10223efc3b107b91e562cf87950f691e8e2b7860c88cb0ebc278445782021f7a1aac743027100a60aa802881d71304294402980522742053ceb708c900a64e684f9096a00a420888b1014e27240758831139e170422b89c5083e271c1d6835500ca030c20586170c5e274c36985210f361e7c7cb873b0de612240834355939a13e405389c9005222c441889cf0b82115c4e2841f138e0eb445885c108ae097c01484110a163e1c1f08603106a272c1aa87a2906b22c4230835d008a06d2418cfd3084a030c4e284c30b8a3f92075c029116203ac4e785c108ae271420f89c7075a22c42e0825f01d200a42088831106a142c1f086030bfa03b44e584bd08f61a5c2a7862d0cf1115e03b84c31fc903ae01484250846271422b89c6814f12d401484111162106420a89c5138e01dc05380eb0676272c22b89bd88ce16943ce852088af22c403b8029082203ac22b49b38e0a0fe4278495588ce16943ce851e81f303e401148338da61442417c57506b51e5e1d684068d4718841f9469f8d4614e434f47178a3e3adc23447118b1e0652355c5df0c7119fe38b87968c371aec3834619830e3c42299c5f30cad00a601489d08a1f011475e448b87560fb222bc0ed13950e0625e86c708ee3e942dd836180860d6a075c34b014d02ae1e784f0814f17141d04029829605544aa89cd01ee12d405580d1014e272c0148f7e814f02ac06a80d102aa27340a589551162142425e80a7138e13dc7f7879b124a3e5c075847708f21a640788f05035606d44de85890d8217044df89b3139d0d0e3698fa081d7271c27b8fef0f3a1e0c3cd878511620cec07589c50686273c2e0843b13920d8c1d583ed0796185c2f58672868713dc7f7879d0fba1e0c2f983cb099a0cfe373829b0dd903ae25e88b1089217141c28fe1139d) (ReplayFast.packedGroup 6 0x290e2bb8f2693db290c185830d13d9290e8ee8a42a38714243c9c79323851a6e2b7869aa3c7142427851e182a622a28efc509212b425477651dd860e282a8edc3111d5147661839170a3af3ad47c651d58c7e19e28e9c5ff0a9d433e8678672a3a324248b8830711d546a62fc91a8814f107c19e80a70a3d473e2bb869ca39b15bc83ed0f120fa182a8e5c5090f8d472628c86dd1d9a0bb28e3c15311ed471602a8194a3873c0423e51c183720b2a8dfc4f71f453f2e07b8fca81fb188407e51bd800e002405c51bb81de03c401151b98b5616dc7d651b79a5241c46cb51b5839e14dc78251b3866e116c25451b1985a118c5ed518b97ca2f5c0f68bdaa2b305a40b282ba9bcb126422e827f0575336e6ed8de508c6336a418c3a5073e15ac1af44d3821e134a27dc4351061119e27d84669dc707e4771479189fe1e4241ac4d91069262e2ee918a930f262c4c35147861a279287cd159228d2a060ec90f894fb29f4540471789ea1c5a887c5dd221d34fe1508d3ea0e3075483850078a16401a377c5750ddd431628190c4a16b00f485a51af811e07228d6c50b0fbd465e2608fd49d7b12c475e416d82b605b28c1c2010f5d0d2601983489dbf05a476f4955895a13d44aa509b8972460a3b8c61d21361bda164c2c90ee21dbc3a187e9232d4246206840b06da424235cc6b90d6a3eb4313870887db10641b183ec906b024441a51ab875643d28d4cdc11bf6075c71851a7866a0ce4285844707b911a634a8468907312f484e4837906e17cc2fc8838906f22342fa8836a34b142c73851a38972140423b51a18672151c19b854108724682738c33506720f8a737ce6f1bf2191c73851a18c6e101a8cfc44107b9467665c82851981466e31b840ea333068c0bb5197821e46561858511026b122409a519384ba17040d9416b82d642fc0fb90c885bf0b7c278488ba1be084a442c88b082a107c442488b91161064441519188760ce419b903aa0970cd419b904aa31f12f423cc50908f1463625e8478a31708043075189834a1b1a8c3cf05049e3c9a8c2d0f10c16176438251838a0211e2377c47506b916ee2d785ba8dd31304357903489931ba426486eea30317d432c517f91a602b44634b0b899213443ba4b07960e45fc0f481f7161545fe57081f115d945f658081dd1671459628b851b1587001c00480c0957b459455e8ab103ee2b0a87fc16902ce0bba769c04f21fd05760ae8ed2965b059c0e7854700452c1e5968b0703da2b9a8bdcb0103be2b228bcc0c9017945de2c48190a2eb07e45a8517396222b240ec8b00a2e3043c3ea516f8ada069c8b6c03d02ed45968b281f903ea2cb28b5c06b22d31c843a651678a7a183a8b2cae703f62bb2885c1d92215458e1d586d30fd945860198f42a2bf146428d915d92ba28841858a0ea2b7174c0de51598a364564186830912c1456628c851b12e60c1c51b51578b1e06428aac05b031d454e1868a36a2a317442fd4e9987d23a624d7c055032526ae02a89a98b12064a4c5c5170a3226a44c585170a3226aa4d4c61f0c3a26124c3c5170a3226bc4c38623135126ae31089aaa29f0dcc225514d8a32146c16d8322a29712cc52449ab8c3e26aa8a4c72b0e99451e28c851b13d6256418589fca28b0c8c15c5143809a44aa8a0c19d227f015489ec58f032544ee28c851b064506160268184a2730df42d0513780a2030289ac5170a3218ea899c5d5037944c6325912f8afa1682896c04f047e44aa4c0c055004525364c0898b0616253287ec00321f944ae2c08182a253190487851278c02153a892c5170a3244862f19120a247023c31e503d895a40f2890c58f0c7d447e4cc8995082a264a88ec08b04421d6e3ad8244a237163c7915119811e016c0604d3f85320a7469f5117898601fa88ac033068a3bac04d511380563a32888c06100b61022887c573040a184a886c5dd04023d5a771c55f22123b8c2fd50898afa4222885c089220942262ac908922113ebe2eb858f0cbe3eba884c0311d19441e1c78f00a20b175411182490eb71d6c0de5101809e4402881c2491e420272880c57f21ff089c12490fd9e2a060a87dc52b0a5e17ea87cc089043a06f287bc6230ded43d61b1841907dd2a1e310841d07e12a065408a7f08322a1a879c29d050e347a53ec423083a109453e4a81882a107c54050f18bae182a877c0c708a9433602990cca1db18b41b58406a1d7141c1d6842d0c060d4c1ed50e9872a15ac01f835ca1cf159c2b786c4a1cb12cc28649cd8dae2732871c50b025d1fb620e861d0fda1bcc24084850a3e3f841f647ed8fda1fbc3c3808307da11fc28f50e1984634840fc8de0a1bf086c0e550dd807e15ac1ca835aa1b717742b982050c1d436610290b0a1af074410850d586e6171a869d0d31bce34b40fa8c2ea1a7434c6a081eb1881434e0f481ef180543468688d3b187607ac6ef50d1a1a230a40f48bfaa1a307d40f78d26a19f18bc226867aa19b00ec03f50cba196347460f81f51b61432e86581e303ba300a865d0c31a8142fe86590bf182207845f950bf83ce42fa865cc3d1a7a077c6d550c9a192078c0fa8d18a193306c0ee8bfc827b079c718408d827a023405c4035806a00e40188be0a18f0b146db4717895a1c5a862c42b0a51430e62081df1b61430669c8c3903d6377285fc1f91a1d))) (q (q (ReplayFast.packedGroup 6 0x401a43fc47b0d1e3e0c43f8ea714cd1fe63fc8ffb14de120c4fa4ffb89f21f3423d868f1f061bac4fe8a51099a02b487a48cd896a41843ce85a51d7a1e7c39d879b0f0a24948d380f7022e142c09780e9020e019483a92d910d2297c4668f8700863fea96cc44725b204e405280d704be20a47538994a5b30c149438ea714ce0c344f9527f90f229b47538a64a0eb111c83a80d704be260c241899ea0eb0f9c09880a5027204cc26790f520ea418c93f5075a5b20c345289075133d4b664c1907513dd1fe653d848313f5180e098851d02b20bf425a81170a1641843ce85a51d7a1fe4187928725b21acc81f83310c06095c05e92f5126212f43668f930cd619bc097847507bd4bd645882f9192e02b445952f3927e120c47252d9822e142c96c893710223a9c49e52d991d2252c241c30d09051fe625a90610f36045c28588f90ff24b6447847f982621fe430150f788be117413e4a2793ce0d0c51344838da643dc1aa87ef09064bc6041906086ab0d5487b52efa35a46ea1aac7ef015a0d52976c6d30ded132e39b873b124a1e7c26552eb85fa0c4482881170a163a3c09752e586d61022957c50b1d9a117c22c84e520c603cc0e68043255d1e9e30c87a725c94ba64c180ad13294b9e4f280ad142d4b962dd825103694b8e21780d6a58f17d496352e1861a187c96fcb0b0dee1fbc041874309973e8c26587d4a5bb045c92b812f00520bcc96dc5f50dd911ee25e847aa1db27ec1a18a7691ef3e1c5334891a3362242314c8f70686237a301c517075a10b4876862925ae3eec2d986030d8e15d41ed52d99f2e23ec46f86d324d70c3487b46298dc218a493552d7802e007419b80b908114b5607b8138a5a712d4830526b8a2e0eb4216926b0f2d495620a9254a5a30a0c70d52cf8a12495a966c307141d4b2e1d88096a593181c1f083df075e488410c821704a61d52963c41d0cb1410622d9040a58b078c6cd52c38b1a18e2960cd1d1ac6079c60152bf8832243a95ec57507c549d617990e2a00f401c2f5860724ea1bb295dc3ad0815495e08b9256a5733ad43764ea788b2145c1d6842d21da3a9a7ccc5171f313fe61d684291ff14ade28584ed07c54ad62518062a56716841a292b18eee1ed2957c5dd07c54ab61838774898f0eb4214900a87df1d0449287870f36131c1f752ab815a23aa948c4eb07c210fc875c4ef09d64a440974fe18e0a1c1c30b8305215a04dc26584cf0a3e3f841f84ea7a1d64962466c42d075a43b428b8365119a3eec301834d1d4d3eee2a783a71f754aa635d83130e153fe62858ff8a54f1e14952c79b1fdd42b63a089250f0e1e6c856503b875a10b481d52a3887640ea922d24507b94a8613880e6a53f188c4fc529d86d612a294dc5970cad1ae635c8706a53310942118a44a52f15c41af5295822e43fa949c1730eaa03c423e4ff58d763fd2948c3e30ddf010c377528f830e018a945c42525154a36212850ca5171e6c8724fd386c643943cd87851fa54a2602081729ff710bc7fd528782d2059c17352858082290a941c60704b2086a940c5710ade11da93fcfdd018104ee20d8363015a04ea93ec5710c1949ee52f80ad13e949e6528830d13dd49de29e860ca4eb0be401452738bba0ba209dc3070c4204ea351c3630d4549b617c926c88d313f42344ff986960f727afc05d1ebd1dd627c87748e273fe41ee43c187821c4a938c3ad085e0f82929d2530f3949be0e182eea4db17d4264500188264002935c49709e1499e34f84eb09b6403c1a99266a4d3181c1f052678ade0f6a1e0c3c10dd9019e033867ea4bb497427852658d760c5c80652638ae20d5a418c365086a20c2930ce1719e60a446a2525f8e2a1ca2923c4bf248d497636e91c905da496e2f383b8a4b30e9c278525785fe04ba7cfc4b91f3d4956242848aa4a71f7426452518386085a927c30d11c549360938eeca4971aec3825249860e27f2923c4310a5111a60768468946f1b4c36a8a369d9b3b343e3475182ba01343a8523989b648e2922c4ed025d490e12c8216a48329d418689f681fb105c05680fca47f18f4910923d822a13c291dca31061629d291cc4ef025d48de18389f6a02b14d480a520d8a6a483279dc1ab1e7606d28cdc541066e151c19c919a94730cf451c523584021842919c051017148c615e82b50d6e09fa917caf315b60a445914fe3808a3f8a916c35906ae3c0401f856b036948ae32f8704a453038413f5227831e064402f8590a44b12e47cf882f2135488e0c9805f0571488604a81d0a43f3b842784987930e2d5274bc16302ce08422dec1b50b7a3a5a90ec16904e23c4a90dc3010c214866249849505753a5e0da81ab0b123a5a90bd2110ae213c4370860aa42b038415c5213822e1b7417652118ae2176c305520f8bba182a906c53d0c15482e2ee81d0a413010407952078daa11a2902c493092a0ae2901c5370a8a1a72900c54503a147fe2899096a3fb1a0c3718537201d47ee0288078a3f30c4c30d51f7841618428fac2b5057a03ec13f51c5835a47140da42ad855e0ab425451f38d761c2a8f8c7db124a45c28f7c685239d47b62b7857108f9144e29c85450c15134e28984d2a3d7105485451e98ae63c128f2c0ef01e2086c10b8171038a070c8f291ba9ffb02cc7fe51e783860bb28f2cf130d6e18628eec1890365) (ReplayFast.packedGroup 6 0x102c1b680b89f7f1a848c6869c997b080c1688f8304fe00648da4375807a05e201bc5fb06ea1f0201ac04f044e060a017c035005e2f5c01b8bf6805f00bc0198cbc9f7b3ef47df81e903d630f27dfcfbd185607d48704fbd83ee07e40f68c2291e33ef44788bef03f64382478c1f111e13ef66948bfd03de34f24e4c5e503951bee683829d1acd133e22c845d0d410fce35d870c87e30fcc1f88485139112267e386bb03a217943824487827204dc2438489099e13441fa8fc10df53ece36e87049f07002c00482d10406073c2a2827e9e8b009c2a983c91d770dec1a24e7185b618f2699c20523d134be13c827b002614fc0ca4bf38bba3d5a573c2b50a7e1adc9114abd8b7216b47d6447f8e8242b43c3847f07e52a1e18389fa944f005400d80b8941b1a6425e8eba906b13b441a49b38d6e3f92257c3d12421119e25784668bcf179c910428185560b6c7a2828103a1185628b89b282bf057c30a43e587ca1b324eed27d07b9272e1b5840e936f0ebc2f449b589f2475c83049b18d0a1a824d6c4f90f3a1f7419f48698922272a3e8c10f1f2e249436b91948f9b163c7be47a7833e09aa38bc11705fe438a264d147144111ee0568fe087db03b438b43a98f360fbc3c287d086a709cc2dd431186a6142c27c8fa30f3a169475e831102a60ea423d8a6d0d5e1e843e5879f0e761f743cd8785124a12d407b8a6b0992049c17f92dd005213442668b0b24da04cc1828fbd014a4034032861707da29248298eaf04864b1c52f43ed884a0fb48c08a5f04864b8a264c4f91f461e742d28ebd10d21abc3cf873b096a03dc08b86dd0a32410409780e920c6041c0328a19132e0c5c7fa905105da178c07082730f4e3b6223dc4f91f461e742d28ebd0f36249407b86dd14da1abc7f3862f13a20c1493d813887530c440a984f91f461e743ee879b0f0a0d4c36e8519022e142c22c84f107520eb44d689b505e6049c17f87cd13621abc23d868f0dd613245858305201a185c01485f514c60fb452649b58dba142c08b851908b213c41d683af07620ea427c8fa30f361e1482090ff025e46ec4d886af136a1b744db83171fea040415e858f0c7126de9738a17150e27924daca1d13360c5c30c49b19f8e287a4d6c31102a60d4c7e38a1f131a1abc25e86f98b821b32188c3530a3a04c40ac83111f8e274435a92ea826b24947cb86f70df2134409a49898aee1a82498c2171e52084247bc2f925b523c60f98bf291ab1ac436648cd81c24822462c5bb036922462b68e90908b3ecc0834629859a0af2301c56f0d410d4e30184b520c21e6c3ce8f970b4a3af41a981530c5229ac537834313e918a60a984b520c21e743ee879b1f2e13e407b8629108a29ec53c8a21097a1acc36489fd08ea26b447b484582a618a40788127022e142c09886d3108a00a419f85eb234a43b425e8891064a1acc36486cd08ea1a5c1ef83e301aa13ac1d7821b21fe16ec5214891a50e23141a18a1d1122266a462d28713ca260c448c25123c9211636982f918823e0c37681f303f21a3c2fa8de71a8229dc8c4899a8c53045c285925724ea00a43148a7b14f211ec347926c8c53142c3698f8325ba1a3c23d8a7686a712d4830879d0b4a3af43ee879b1f2e13e4301850b0a3a04c40ac82fd1f7e0d4c31488d5131224fc27c86d3144e0c3c359928725e624c41d688cd20c639c41f1804301e6115c13882b88c530be449f86d30dda17d449d4353896a4184098851d02b20bf43cd8353131218a4347829b053e20e442288f108b212d483082fd0f3a1f7427c8117118a17ac37686d105da3cb41028ae6908b18a434784bd096a41843ce87dd09f21b4c37685eb108a0c1415b86a50d9118a6314889111e30c3c47d489181de03c425a80f720c20bf43ce87dd0f36249427c8117250e23142f586090c021b9c26886d102660bb417580a503864aac47d827311223c4a462c50b11f639c446282fd250e23c24d6c785124a02b409984cf150d18a625a90610f3a1f743cd8f9709f21b4c37385eb108a0c3c3144845896a418417e879b1f2e4a1c4d688450686202c31488c311e3093c8f2484591660bf494384bd08b2045c285824f20ae05c44228517075a3fe427883e321d60cd44ee4845a50e21148f288f0935b120c45982fd250e093c3fb91e50c5126267cb88f9061e0cc41278989135a0d0c4d8435381e212d483081310a3a056417e879d0fba13e44da89b711b60d4c7c188dc86a70bf4347829f10720d4c7828d40936f04c428e815905fa12d483080f1136a1e743ee84f9022e26dc5068ffb0da22c2c18282ed16724aba506c0f1022e1b4c7c186ed0d1e0a2414f85eb10720d4c7828abd217e34bc17292ae936f0bf425a90610f3a1f7427c88f9061e389c4a586d3061a1bb42fa8a0c936b12d4830879d0fba1e6c7cb8785124a0be414d8283052e22c446d88dd097a116427c81170a161b4c4db86e70bd626d428b83ad1ff213c41f190eb066a0d4c78289dd02d234ca4eec6df0dc216ec1d386b10d9526d64da834313b93efe2858117026214740ac82fd025d26de1f384f91f06120c17c917f136e10747df4ffb8dda17d44a448cd8bd60cfa43fc27324391fe636986ec8c07180c8d38153096a045c28584f920c21e6c3ce87850b4a1f7475e88cd05e6049c3fc927f10fe29bc52f86d3075a)) (q (ReplayFast.packedGroup 6 0x20048ec80ad06c610641f74c7982a62052639d19d051232e240ad04b100a21c43ff881510be106427c883f0f8a31ca40ad04b10e212d4402886510ea107427c851f0f3a1f7440a933910c5205619a83390a16467a0a8c1510ffe2054639c14b1039211e3cd91ea902b054482581b910e105460a88815029a205a40ac1512096211c0dcc30b25f5054685f86f10a82151c31f82bf003a074440286230612005c0a880c11afa06e464c8c7906560cb464a8c87058a087464682ab18e506e62a382bf003a07440568dcd037208cc110881504aa37b46b8832b0556378c1628dd29afb151c00e81d10a82005c0ca8327193235f41198db4a17f42fc9a9c14d0fe542fe825880906124bea0b5c16b217d3c5e0928f16a097055c0aa87fe8887130422148658892412a402c80510c9274e7e389d30205467665c828723394d462a0801726a10dd60d38374a6a3096c0c9480582a620129a7c4e709c212a21c1c4b307054d36533862113f94d2e8518178a693082478f53478a0614a28e9c49f093204ac0918f188ee718148e947618ee61d82312c5d10c494d1678c87a4a6870a0c71053418aee26c2919c14324654cfe0fe9198a67b174c540533b8416479a99cc2f50f214cde01980a09067418424088328917187424553318d664cc237cc6b30df14cd635b827305714cce0ab8028a663130437c532f897a3bb28f9c31b23e54cb68519064919f234420f88ce9d373a6c178532b834226aa994c6b10b4e1b32993c6b10d5a277e33d89df0cf14c9625e8ef8a36709fc15c4ebb805a3aea081c0170042040c8d95323897a1b32990c6af09862af436650378d5e1c2c81b8706a63f35b463e82331b214c7602183588e731ce42334ea78a0e3a9a98dc43320154a4e78f9292a54f4a9c80053198ace1974306531780960dec035907f0b454ace2ab83770c924aca2ced2b10b391ece2eb86610f451cce2eb86610c1d0706045823907d21ccc0e047358afa16843d98f1d046a0572312c6450b020fa405886250ee61cd298ac1d30a1d4c4e0e990b49f73067c7dc4f758cd63dd28ccc03d23314c4601f9018a61f15142b783030d42142408b8f18a61b128c362530b804e0f1475d53098a8a1a82983c57703a612f4782850921454c169018612a6070f1448d53018ae63a448e152ffa562168a97ec5450c2511b674890650d423efc23690a289631a2c13f4469896211a2821c4bf0862410c805502589861acc81240f981f212a28e3c6af13a1271e17189c6a3831abc4e94137861a04da50ed1c714393f667ec91c0a5f7043c3ba52f98ad61b124c8ce950f39254e1ff863a929f253c183830912a5253e4a7830d13214bde0b4816505693aee2ab8ebaa40f16042ea8235240d1eae78e8759126a14bc3d54ca99952327c1bd8b709b732f24740837b1cd52e566dc837b17294bd61bd8d469d1700b474552f38ace182a338d2af0ce14bc67218db1046a35ea87bd0f71d1e1a2c27852eb850a387a973c5d301120284971cf0303794b7622e827e9bd7024405d49778d2a25da6f4cde91bda190c6f54eeb9dd60282961c37b22294ab61e49114a4ef079c68550718a6a49da536c69514d92a5e34a8a969ed712a42ef92c28773177c1fc83b89d2b169475e4e3b9f8e272485b87049c6716147da838706ba12f42e64d3d8b9617243598f6a9a43348474a8e2f0c8638c2690ce331c76193c71f4d0f9a1e41cc8388d909a1f348469e81db1a1d4a3633292aea3cf069477e5179804604748f350a98cc64aba81fc14322f13d3e01581851e9e3a324f0c11705b23b3249fc209216924f606291fa92770b4413f46f38abe07e4884448b8f0a3e5c24584850de524e635982b8924f17e42f989e0914f229c49e491188463fba479c5350b12239635086ca914f229c47948bfa5e21f8a453c911114e4a348548939122223947c5893f0da626b445f891111ca0c3c854893905fa0c4449385f3207e24ea946d0a925a624e2854c15712213ad675a90a885931b5c087830b0591240608792ac91cb244445388e51202043c18389110eea4a3259ecb3d244e35fa8e0c6d505ee470296dc4650a9d4b6621592baa58f01840c952af9d7e1b647f352ab88ba406a946c15712711f3e25984250cb61f3c041928c914f0534453527f81be03ca93ec5670d8d49ee94386dd0d760bb430c811c9e733ce43d5470b8d5e1c2a93ac5891e4549b61e18379068949a61c68356a4bb174c0df52558c0e0f7a769c5811da5488e207844ea44308148b750c98022002403c50bfa17e43240fd81e517d948763239150a42319148a850f5805a43d4035473381621ccc3af47578eae1d84903c183000606f20a4c4ef029147963178fc32065475e27e9206a36b04440a451a7853a0a14676428ba34e0a2c661828d1a690a2e151828b19d9469e6a08cf1052238528d2cbb706f638b28cac4c309821152360c5690d821a728c0c013003202ea8bfc64b0ca23a1a8b4c009011e24c287ad16902d943b6794821702e543ae8758e070c923802875c64d0c9639ca870c68504f542b628583ad085a49a283ac04b20a7009c03550358aa615fc1be864f0b413ef604781d091e33ef4478500d8dba146492e43f18f0a3e5c1f8500786261aec25e90349ff73e5c3c2862324aa1bca7fcc4c11feb14142944fe58bba17641764fc1880e) (ReplayFast.packedGroup 6 0x13c438086db0db2173c75890430a5202e41fe801b003a0ab42dd901718e518c666b8105173110160a1832d06460c7481f84eb080a492a25fc32d019209ac0d282691ec240fc0a184bf0c623a2c18e8ec90432159c191831d024204a40ac85cf1eca139c9254f658a2e431478d4ec9824204a428b808f03a2179c2f2888d09e13a2e25f812102520cb4064826b04d23d840a1903f0a2e3d941928e8b02ce023c17082db038a02e4820805905763dec71d4e8b82860cb47b28631097e032413581a504d246f481f82190ace3b240ac812102523edc196826b034a09a410c85670a2e13c478d842b1d16220c7e0836b00360e9a764c143065a0c9409080c9237a40fc19c84eb076a0ecc201929505de115c71d80e102b23b240794f65897e048419680c904d60694134903f062e1b747b2821905de3f641d683b325e53f6609081290a2e43da7b2c1430192023c05c832d207e12fc09481210c623d942728eb102b13dee0d28569051d3ac602c805d0b9e3ac27b2c5170dba13c424c8fb28c6312fc0908129065a032413581a504d240fc28b81431dde10142c188831ef63d943808631252a3eec2b385690432023c738828e9ecb18dc7be8f649ef703240a18eef110640fc20284bf024204a4196826b034a09a428b831d06463a8c8918f7b0e0208648ac84f10ace4aaa25fc4bf0fa713a426b812e897f0cb4064814302b20cb406482691ec2050c8de903f0a0a3f6405c80591fea124c26084bf20020c7419182bb0b9e39c42c187d2a0030324282832d24ae09a2660cd3f052e0a6c6604ff5828603248de85051fb202e402c805d065a09a481f85170952495c7514eb19d620fec2944fd98022006c00e8ef49fa7139c9258eef0a513dee24a8ff502b13a2e1968e8b080d3de67fc81589e9702246204f0b863a492c1914ea39d460c720ddc17f1e1606ea799c50321e13c4e2ea82351e253c5635986af06493c4e8a18f0b03793a2e215815885bf0b8416f4625809e08fc04386249c771adc7a54d2f855634ba6f6d1b11849046e08d902a9bcb0d5c80992f8907f10dc7fc47f78fee20fa6e9c5f313591fde0a987f69b6b053405c48418cce411201cc0391081361e04792329afb1aec71d4d718aba49b26b7c1eb2211029e27b80a6911b117c4464885803a22120afc1e702bd20960ed8824997308147994cad8bae4c6264cc0651d151b0634086c091070ce44414c8da336040a643d1a1020520d6272883498e3081c9394095812a496a506c50714192f9e8c881028b7b23142de4bdda5ee3c4a4d9c5e3247d225e26d92909127047c8e4488d89363792442c01b2051057e2e9815e91074b5c08144fd89fa40e242cc1a1135d215e29a853f0d6216bc42ad3230d4121461838fd8909b1b7c4d94849998e077c5ed48438a1614241af48418aca407c0b6483b8abe3a32412c2210116456a411c09d05a71f84379409d80620f1c04e40e585a6039477448218a6e4c2240ccbe705122f7240bc2911c41204e2af9112900b08a41138cb29007200c6c3822f18e1200e114822719591fee6b78e09047e3212295ce8d0a5600d23f9cf150301121e1b9837088ff175437b447b8da60d56186835487e339cc73b86431cf1040e08181550ffe055c081c10310e2054c4044103890e052c081415187e24a92081c7f3102211ec08187fb10862014446841d02a2215c23f90a1111e499442847fb90221fcc23d810302a2201427b841510061fec7f7879b0f0a03f441d47fb90221fcc23d88030ff6040c7c58805082a13dc7f7879b0f0a03f441f48038ff6054442c8f8b10e91fee402841502061fec44b847f10911fee402841509ee040c3fd8fef0f361e1407e884c8ff7209440241039046208440287fb104e040c31088168ff7209441141038ff6201441085190d5e10547e9881f0986040a3fdc5470a82208c402882102a2206431c92650ff511ee24387f3102205444028865110a220c23d8813103221f44018826902720140a888110fe6121c43288851106054c409887d110211fc41f481390ca215c42a84b323d61e6c3c291ab015a20ea23dc8651126321c42084b31fa6204c23d484190ca21f4444847f1081321e4328c86910721944428151100a185c4498883190f20847e9881e9107219464388830966221440285470a8211ec378863e88f7223c35786dd08f6210a643c865110a20142a38541190e3e2c31f4c878c2e219427b92a710bd224e42b8855108f12cc8008785108d121e3f98487102121f63578fb2902711fc42148038c46205a3fdc825104d121e0a8880510061fec27b84150ffe3e2c4098fef0f361b4c7fd87f688ff02b4311830d08fe121a412c4f722c51fce43e8c870fe6224c40287f709062092643c87d029a1ffa412c8251025224e43e81510ff521f60a9887d02a2214a43ec14b10f904de056813690fb054c188881c9097141c8c648258dba146419c845b022e408a408c81102a621f2400c0bb1ef505464008151104a05446438893021e1dd4183884a904b05344124c8782ae200263ccd6318b6077c6e5481581fe46d2405c44724a920060a8887c8a1b426c83391a28277043c09d414986363de407f8148814f12b405343ef8d1e20e20a8c81502a231e4409904b100a4d4c40484b507de202c20e850d0f3624948ec87f687df1abc25a8f9b0fee)))) (q (q (q (ReplayFast.packedGroup 6 0x7cc0ed8c109ad3089c6b453538a9a1adc01182750d194ce621d8408a64f00f48f44c0d93da258a5f6cbed18194c6e0ec8cd9051233926d0c03d033205ca66ac1f31b1d33266648cd5050e3682664c2a1051233226cccd99183a07cc6e44be597ca07640f38ce297cb2f6c0ed8be49d233a4429c9228a4ef3fb47c18f04a3c74cb423b4fcfa3c64b5c15a8edd1f9d478e35986c70d9a3b7424a89389f9f1acc7e782bca34f07540f58c1e9ebb4c6c6964d978bae19747ae4c0d9b2e30340fc9276981b2fbc0f08c0c9a3730040ec8d1a96074c9c5818ab0963b469c8f18cc296072c0c0f6828516392c0e1428b02a64f4c9c576caed03e62b82993c28503f22c72879d0f3053a0a1466c50f3a1e632da98dcd9b03be30ba98cce0d261307e46175303980634b40ec8d1ca5f30a7455846fb8df64bae14f82a119853fb629b85391fda073a96ec0ed1ffd4b5e0cd8efca59b07645f4521f848642ec0f681eb18b5271629a89c4a3670cbc70650c9822e0bb205dc051219202ea79bc53f1e6d22ee46185f311753d461738f5105d9186e8d9861a929f1abc383494d929e25326d9c507097a11da299c4230a6523de27c88f69b2f2fb46948d9703be30aa419cf97010620ca6a1cc351a6a077c6d14d11850a0a246b34c43839a40c40e5811f09e10ba616782e9243d208e0fc882298272794966895c97eb310c6098d1103ce2fd2609c1f903c2304a621cc431a86077c6d952b9a57237541428d2aa5730a7c1448d1ea557407412e93270d994a9e2dd86c68633468c1b08f9e82370c6408d52a580a20ffc0639290a2a3190c8a852958aba00cc1a25291811e02ea939c71d0e4e026a936c5591d1949a6026806aa2cf175411a81bc8ea314d48b345c7804e1d421c3c56b070e12a42e3925b897a0d722f0c5e107c1495625e84a8a497141c7ed523f8ada06942e54f3180b23cc2919c19b223547ae2b9820f1d2147966a282851c2d46ce36c86dd0d7647d4954858f0326004c08091b2a11b312c914828e858f389c1638e148c4f1b6436d862721190b1e1638db0a3c70a1c69a4eb588463ad43c85191a50a46428e4c5f314e146e60c482bca3634a0430551a1897a46828d5c33702062f9c733862f081d46868cf86990d89147e95c851ea33f15ac2b48476a33b1abc26091970ad21b328cdc28719e13fde7fb8d7aa3231d542bb8fbe9bc701040bc4d79846608e46bc4d6d9ada08fc6f149dd93ba18428b1c45f25b944ce10387ae830308a40c050f78ad649a285fc22f04913c867908248a143191c2e883c90bf53f460b3845d08b63f425a5c6e516953f462ee8fd0a137497c811504b8f561c92821c5530bf541060cc89ae8b0314bc54041818b020602552c6e5154940fe7aa9039844644ca815c45d08b22622814c77d0e5a028a79acfc104523cd2811c57f0069407e01f9296a00315642bf85a09feb034c10a4fd981aa11527e9c5670cd2172a7e0c22922853dee3308f798bae18e27b2c04b00d53c3e87d859e9d9306744d54eb188ba117c166827e8e27139422c84d70e260d626f0c04f047605fa69fc50707c130f60eb8c3c99df074c0ed8e9117b133066608cef181a07946114cef83f6079c6c84cc19856365c0f18de097db2fb40f581f303b234625f6c88317fa075460d488383b607b45f6452583d607cc5754405853e4baa05cc56f099d023629a85370c6d006e0a180c9080a40fc28b832d19823bbc1fd801b064a0c7436e8fb309321ad4292808d017213c4047812b110514960a1832d019205640a1832d00360c940648cc11dde0c747d98499207e149408b8eb08037006c81f851719820fec677852502860cb40648eef1e1610dc13481171a7d3a2e22c91e299df0cb406484318286056200dd03f1982050c064832d003633bc135401b8862058c00d814301923304777903f07fa3c3c733832d1d920c8c7458fac9d9310c40b1801b028603246608eef207e0ff47878e67065a0e9c745c17119de09a2733c017003a02e2218d03f19820ff400d84311cce06c415882b3269d399e0a180c919820cb42938158886333040a180c9237a0cb481f805102b210c403d4d3f89e2116492b8143019210148de80f299df10dc0ac4cc1865a03240a181591ff2245a441c27d05dd173e2518703080d0f0e1e18c4d1cc20f1c73445b786f24c0a201c517092e100c27845b59c6e0a6c73d43c3878639dc1e28c5a87870f0c1e48c50855b3af4453401ba07e0ab4337866b003612fe1d6835f8a160f8200dc14301920cb4156866f1ef2050c064903f065a0ab433786650cd6173c25f801b04c646f42db85b506be330417f831d0646492c275931b110533060a180c9207e0cb4156866f0cca19ac2e784bf003646f40bc8405197703cc62545b58cd619bc2da856b1105312e6608d3f19760a7c67748839daa229c441833d1245220e7338e5f078e312a25fc4bf0d3d173e3f381588b6f0cb452d84bf855a19bc19680c902863de200dc8830b8216ac2db869f097e0c74191924b09d646e400d8fc0897f220c2e780b91f8200541d984be8b9f006c0478091074e17a425fd1e50a9e213419242ad81920cb413484bf05fe0ab2202c013003202e2156c32d0192050c18e832302b20ab424684d71fa50ab60a180c9207e0cb413584bf080a0564191831d034a145c09181270256) (ReplayFast.packedGroup 6 0x1e5699888b68f23055448b447f817a325c45188e3015a243a1e0c96d16662cdc52b8a31021e27dc8ec873f0fba310436a84ff0781005600a83bd123e1e440ab864112b6389c193904d02a60cb446086f90b8212f471e922d1c5a24a44f1810f0aae0ccc4bd82c90dae05847c28fcb0e7e1d1435386a90ede1fc43ca847f059525ee54a833d1509247e0ab801512b625ec520810f267245c454e8a090e7e1d1436b876f0fe24db200ac157077a28a40a98f91147228f422688c10b82097400a8d3b219e12f493188a71c5a247c19e8928947b3e44357862f20121c2c36c86db065a23042e08015254e3fcc86784bd0c0528e63578f9a9453055c8f08a4114520c4c7138153060e239a501c21d0442088c7fb49d98bba179c7b681d092f33ddc27843bf98264d9a1dec3bd077e1e460ab91e0877b0efc1de897889a718444ec8e40877b055c0a9894102a6240c0a98b33125213fc2f987911c821f6c26989430d5e46148738571232a38b41de8e3693c728e451e43bf94060efc0aa896c877f280c4bc81551666295c5388a3113c613fc3c88a731c821f6c35784d3230a15c462083bf1c59280e4bc88a302b2243448a8a03060a17cc7208a89150e28d2544c4c11511247648e844f1c6d2a2635790e720f9280e2f98e41140628d435784c126b1280e8f8879092f325e40aa8a02947f39049318e2c9407280c51f88a312320c2c47e47f989fe1fe251fc3231c4d280e0ab8979a53e4e4c0a985eb12f2240c4a288a9272e24a24bcca9b151228fc4bc84ff0fa2280a9c9d29f1c82054c8e44f2f8bce3cba8e4c9290be6250281fc61103a6436c2b98db121e2022481f8e429e073c0c81c49e3a392295a4ecd39313c617cc4ec529f86464a7a7b3c5391ecd4e662f286e2a72f1e443e887daa72b074c13453938bea17e4544447388e63c629c8d28126dd4e3e36984689403187450052fd8a724bf274fc30d026e188c74f4a598bea17e452c4ed59daa39129c6c34311c54a7e4ad8e2694c7298c30f861d13e5298e94f8a62a7170c244f25305874e4c127ebc6b704e63f5a9c4c25706614e1e1ba8bb6a70b29dc2f98a5aa3731af48dc5383830e06ba7fbce431fee325a9c0c17104352f760e181c517b902de08180b712fa32329bfc3c91c814d9e18e8e26a60b415417648978c0e225a1dcc4e50771424668c9090a2a3154c8a8488383e6220a411c087104502760fc809c908303344204e998c923a62936c02b24d94a561e492949b0f030c6c34d71805a35c26b7c5591add22160088884906b137c41a4eef819a3bba479c53f11e538ce29a8e32967b2cfc59e527b862e49ea462d367118919c668c867093c30bfc4f043b989b20ee204ec0870139274e28c89d288db15dc236529d8ade4c1274cc2391d311436287850ca337145c35e929ca1470cdc19c919a9da33e6435545bd9da2428c2de537d8202061c15d4f338d5e13048738f32a6f7040c21d8d18a65b12cc29049b78a0e26dc893932ca6f318bc7f352db88b2283428383a725b511963588fb1074e11929bbcf990dc20e9c7d8929ca6eb1acc7c0537388b24a0478d53718812040a86bc60121ad4dbe78c860ca6db0b2c11186f6a6d70b3c16882b8a6d31ac43568772a58f12a42c892c69e7f1b2479f86cca6cf05940b181aaa4df040422b811d24dd4d960c481aca6c7159c7dc51278c12449a351c41b0d454d862d28466a6bf140c2158fda9f5730f46f34d9198fa3eac6c84d6d9ada31f2959cf91063a189a8d5c57d25653f8605684191fc13e4619c91aa9d673e448304015802a059400681631d6606b412f807a951b14fc5464a999f5a3f9a546c5450c7128161be90728b7b08440e285bc94071f6c3fc45e9876617a24ffca0514062a3430f89fe940b281454c4a038c461874501535d8a86152431c535b8d5e4d668739184a6af06247be535589d613b417546598456090432c46b98b061b32313c6270d714ce66f3832d1c4d4c5e4e48fe6a61b33c484082a1258b3ba4722451f89f21b5417a851ea557136c27583dc8d4702b435151b780ba03028cdc40f02054216357870c9c730c3430f813494ab29546f5c153114d16d62da8e37052e0a646ac928519f1356e0878307210a476269dc5c1255514062808d5b1a7607ec5fd4d5b83ee07e461d450198a6356c0fa8e388633140425c9017233e0c62201c05d092e13c42018deaa16700f47944d35883e4392688cc411c82079c6d844059a2234c40f684049a230a141448d6095df344469a829f1c492b8e1548dd495972b2c571829515dd34c65f88d1f03e634c2840d0810506466a840ce15053233b2686d0b31a1941ce026857f210141a624884930b2936b66d6822f18ed36de61e8de7258a30ba6d4c02d262d25f619c897c9b2b365461481e31bbd34a60ec81ef1b5130f661e8db103de307a112c2251afe087c6b54225843a08946db4d19866e0ce420381029a1f343c8348d2903ae07c468c4d299a52079468550699a1e41cc0fb91b69b570cdc19c8103087636ac2034daf89224c326d5c9bf20621022660d05b02ed30360048a4293db19dc2c1867a838317540e0497d866e4ce4081495b981a27b44ad830912f930768348c1d187e07646d74c1d83de075c60e4c3d83b2306e0eb8c40982333046088c1b03b230f260dcc111b5607bc60d4c1183e2)) (q (ReplayFast.packedGroup 6 0x154c5db83c11c5a3c046a081f910261d3c3cc859e878315f42a9837b0b3a3d1201bc3c7006e246c12f89a0806f0f1c320802706fa0de471e8e2d0cca3c047218d410ba207e42af8036813b001428e809d1fb238da066c1d30c210276620809d0702033471e8bb7000a104453e837d0782108c1e283bd124238b4284857106c204bc27689a30192102c1288f9c87830df40138a7f013619243948e430e961de49858e2d1e0215c46a08f9d03a649b21c0c089010e0e046d840cd976e009c002851d0ace262c7dc8db11af6022402683c11c6e115422580cd07ce325c11980b10e621c9c7a181d303be1d4491f8d408783159c4c58db1000a0f04211841f078a24847168f011a82077c4d1825113ad0f065db85671f7235ec026898b1b620224013800501361ca4392871f06a60f047168f011a82077c3d580c9192d0f065db837900d502765db8c41000a39041dc809d01aa38da04ece41078e027471e864f06fa29fa04ec00514fa1044720809d0782074c0fc81e71a8236c491f91af1dc24b921e0c3c7004e028c394874b0ef235c47168f010782350204ece41078e001415f809d07ee10941bc89db1c5a07e47808d4087ef27542fa8a7e813b39041e3802703a6027405181fd0e5235043a583c18abe44221dcc51d08aa38dc1e383539256109448d42dd878e0f1472093111c590ace1e383c91c6e09561c78e2c813b36c472081d30112086492e8f010ebe38b477883c9266d005672192a5192d00160028155000a00540ab88b6802b001404e801483773c04716409d829e055c23f84371ff21f9c34f8ed4809f36c40f38c40802b00140ab8005029e14142de804f1bce1ffc00a80050a0a045c59a8b39123a02740dd9287122e130435986c90d9a15a42d783a709e20bac1d9835283773f1c48e87ff029e141408b8b351672245c2608ff90d661b2436685690b5e06ec64b8a2707f649620ddc569022e2cd459c81bb09e20b7c37083a71b6218dc0b28d79107906ee08b8b3907660ed41dc8e4325e608bc720864713f1027648e8015000a053c2828117166a2ce426486dd09e20f0448b850504a9013e002814f0a0a055c2de8015000a055c2698fc7029e141408b8b35167206ec7139287009e13c436f86e1013a325c73391bd1d3a0acc71e82dd234a0c6693c896485bb3c044178d41053e3912159c5bb0632405c5368e44813b247413481d31f8e045c59a8b39014a242c6468703013a3c043888ef7242e06c472081890a9e15d43639384813b09a40e98e2d013a35040b687471e3a3784384404f82ae4a1c48e814f0a0a045c9aa8271025e013c64b91bd07f61f9c079404f923a0ed419c826903a602944858703009e46ec98e41bb82ae09a42828117057e2cd459c801b192e242c15984f105be0b746d88e1503760a146a041bb83a6068c0cb820b176e35ec720804b046606ea159c26903a6247400d8703192e141459a8b39009e3c043888e3d1dee2edc0d8837d05660ac471b852707ee12a2388c56b06c204ba027c2691c5a02746a0804f0e1335ec3d3819d12b502760d181a512b5013e0e9816d0e8e1d3478e8ef1009e02740bf4703800e0124080818706da35ec03181a9034638f46a08ff10ea61d240b68e2d053e20bc72244d3800a053c28284c909a616f6923847e89930c9471384c912b9134e48e8015000a053c2828117166a2ce436e84f109a60f0636e83c089a7095450f43c18e1227441fc84930a51027611f82331c8636c41fc82011c6e390404e8c4084ab3fe478a8614800b0f040028255143629cc4cc90250df2407425e9013141238b21dec3c7078a28fa1c0d10d192d095600a800502a6056412a88f5061e0cc21acc2051e1109560ac825d118100164f4801509a6095474b8c4102a6266452b800506b2032c71b83c5078e38b47208a73066a15c4812835706b6142425e83810d2e16f21accfc71bce266464b89f7044e08841178d7b1b624d5c721400584aa27a40a9896d14ae00545008c41064a00140658e37078a0f1c7168e410ae229cc78a918481b70ffc7624005802a379c0a9899909a631040e98b35192e021c4fb8227140608bc0548d7b1b62390c38882db1f921c0c003806d1c2a2edc06b8161004e185421a8f430a1204a41ac872919e238b406d8333000909564f4801509a60954500801b002a27a426982551402094462081d3022e2cd459c8c97010e281c7e383bd191a0f9c06a80cf176e012c01380990e4a1cbc0588a0b1c86103411f8491094a128c9638d7a94173f1c0468a0b1af60594155858f1efa3b02505c1d3046636c410081fd1efa39046a0857b0abe3d3a504ca5714d20cf45254a0789a609545008c9704a2310459a8b39064a282406a8e37140e289411983c71b6208047204a0989a609544fb4a079af6455c91384931f6527a64f480149403389c4b68a011f8e4902500d14714e6471c53a49e982b2134c5008de712863e2c4608331061e27a464b88e7140636c46c38f3b040a472472049e99bce27a41138a03045e35ec6d887cd1c852806269824f1181278e8808d7a92f708a46bd495ba34a38f2310ce2d26fe310200ac015029e188248fc5e51f79188600a83c18296053448943bd877a18ec72183bf877e187c50043bf9526188450543bd95222a6c31d8e430c46281a00ac3bd002a0f041df81550f22) (ReplayFast.packedGroup 6 0xd12115cd4100660dcc159929503f240a204ec33b006e0dcc6208bb7013a379c1dc83bd1c8216dc7d590db0c8208ac2ce83a08b6f310401b8373013a379c5db83bd1c820ee401985b70b7a38f42ab87030e523d0c04c8c97000602240358db10e4608144df87992262390a381c7b70e3e44c40358f651c86013464b8faf1af516f66208037013a379c1b98bb7077216dc1de8e41006619a481f45b786e60ef47208033067638dc1d083c501461ca439287790eb20d1429685271b62436c2cec5c321b1149e0448a81037a35ec110858903363c8c64b43bd806607cc1e4902925290ee662080331a82434c0b690f50e9a000c395409d806e02741de83b90cda47da1dcc20b07710ef604e8bb7188200cc01b83731c8215741e492950ef61df43dc872d0e46028c0e981e71b623bec6bd83b9077a38f42bf90750b42325c32189bf1c850ef633781a501aa099a1dcc33b23ce0e8204ecbb7188200cc01b83731a82159404e8e41070206ec71b866d019a0e0404c83618e521d2c88941bb878a445204ecd41079207e401c4037988200dc6f3809d037638b4780803f21ba35048698e3d006235bc3a68ef11e860ee464b8e3705bb031c74e41bb813a00dc6f38c4103760d841de803d05ba11560e991e885bb00f432082dd1c6e19a432f8e3d1c8611547788769217e325c02885270aeb031c03e45278332134e4bd824888ab15f401e80331e86325c02880c700fa06646bd8229013243f412442dd80660b741dc87290e4a1de43ac84551c7a155c1bb834488ab19749108e43089736c40449038877b0d8432081bb188200cc04e80371bce001428e8b3516723504869856502c21d343a787491de21e643b28f430772325c71b80c70cd2197c2268e3d1c860fec89880a30492442c19e822d1b62229c7658e270a120b7a1b0c1bb1882027401b8de7000a14741de90db1b6230f422583611c6d112e0448033077211fc3928e3d0eb202bc81c8e42877b310401980050a3a3504869816d0e9a3bc47a18c97077243bc71b43b985ba028a0ddcc41013a00dc0dd8e3707720ef406886411c8215746f381f30066001428e844d0896325c7a1872d0e32428472186630c5a38f482089e2889700f402890a5034e01f21dec1bb1c6e310401b809d0436034472083c91bce07cc46843b9837638dc04e80050a3a0d8606884548693066489f40af8b0602ba0ddcc411c820f2401b8de703e600cc04e80a30e521d2c3bc929506ee38f41ba81ba8503089c05841bb9882379c72081f302c305b46a040af834e3a8204ec0af1c5a3c041b08bb7006e02bc7168f011a82434c04e8e37037631040138e4110261d347788f430196325a057c09d1c6e2edc01b8de7188202bc72081610c8208ae334865f1c7a0f047214161988200dc6f38bb7013a02bc7208e37004e001428e844b07ce058486d8db1187a022404c87250eb21cbc81c8e4307fe325c02582210161058619d8c41176e009c6a090d30aca3a343a68ef10e420264001808900d636c48d285dd25e638f206ecc41004e35048698565215e028a057c3331c6e009c002851d03e615741e480a30e521c9439687790eb21cbc38c8ebb0692428471e903d1c861e6c331892508960f9c1ff8c970096021c41280af016236c4113822b1af6389c1408e1502c21c3c06e87d4813b06ec6208bb7006e104406b8153013a0ef47168f0109a60d869318571203214241b0800b025e045c67883b91a81134e6a0864108223104720867704360f1c77189bf0ba636c204ec15318822cd459c809d077a38b478092630ae214241b09239025e045c4ec82110c210ef61bc83c5148902766f38c411c8207cc32983c713b6027453f41bb806e379c6208bb7000a147459a8b3903760ef471b84550cd2197c3208e3d1c86442c6d883c11c5a498c2b8850906c248e4097811713b10f068858db10bba0dec2ab91310f6a1ee43a487211ade41d46a08c97040a3d5a1decc41166a2ce42db8e2d1e02498c2b890d30a120d8446792572472276410843b985524b1414541bb98822edc01380371bce001428e8b35167239040f983b9037638dc22683bd1c5a3c046a0821b10261d347788f430132325c0428089214a36c48e590f6877b00145db83b903e6009c19d83c90aba246c05191a50e5a38f438c86632142390a0ddcc411bce39040f983c7119e246c04ec21b06f206ea01bcc41006e02741de866b0cda0e0471e8e37262211fc71643bd813a00dc6208e41077a38dc06983c11a8207e4040825384a6132612e80288783068c04043bd9c820b741de8259018a325c04383c11c7a11fc7168f011046350223fc37708fd0f0633290dd22de390c7168d41006615740fc8352877b0b7472083bd1c7a246c1bb8e2d1e02350404081f904a623421dec2dd0cca43747218e2d006615741a981d303f245bc6a0435381463bcc908409d806e3104002851d06a638dc16e809c86a7034c22a409d819e0d4a01bcc41166a2ce45db809d006e3904335866d070238f471b837d077a096412f847f1c5a3c0493190191a8222c42848009078111fe1e284378aae44521decbb70cda38dc3358e3d06fa19847218641166a2ce448d83c5077a38b42848f0120323504004908903a60f060ef87c71b6100de3208bb7006e38dc33786670782390a1fbc55307924b0a1e0ce3d0afa))) (q (q (ReplayFast.packedGroup 6 0x35c95d83e911a50d1600283bb07aa38b4620802d01461ca439287150ef21d6475d8e3d068a35ec0268fc11c8616f46d88527043a14bc0c1434598820f5471683bb0b12066c7e98373068a14b429390d91b61061606e8bb71bce00141dd8e411882009c0f980a30e521c943968ef10f6e1c543ac87190ed21c3c6d8855b1c6e0f7c32990fb030a38f42a99138830b31040f98027000a0eec051872d0e321c9439487151de21da43ac870f1b62156c71b865321f61cac0c28d7a8e57066c3aa470f83e6174c2938e3d0ca2410a2adc3bb03e6156c72185bd1c7a194412645bd8cc6160c06d8c97009616f46bd822702fd16f62c1856d1f92066c75785ca8ab748747e091510aba156c6bd8e3d1c5a39140cd80451485158e16f91ae806f469475d92b1006d0926198802881bb2edc6f380050776350401585bd1882434c06e8e2d01460f641ea83d10e523bc471b874b0ed235bc8898e3d0ac6391438782490e4732b472142498c9a442c1248db08e1f0f5471b83d107b20cd46f390d31a823a5c10882491c86160c89386850e070a1470a4249966a2ce432690bf0492325c1168ecb05be389a2decbb71bce35040158005077639040f6883b0e9a3bc40518c408b3b00ac8a4926c8aab2fcc61e43c18c960f021c4c55d25590cce1c68f00815f198c05742b1843a15fc2d087990ead02762c4819b1e4500de321912e800b310401b8373013a38b4002857105620e3c01f90dd1c6e38f41998d331b6202241c48de70caa3eac8828e4306b209243b387630f6e1d640de852d0a5e16821acc221043a325c6bd819922350cce04e8e2d000a15c46208d410666074c0ef8db10bba184a199c09d1c5a0ac486e8e3d0ab231040188037071e38dc002901f0a1200fc2b8833506e62ce41998de70caa35bc844874d0e9e390c77887990bae3d0c04c90010b42325c04280891af615ec02888351b62059431e8eb91f750cce2ac8c4100620e04159d0af01310ac604e8e2d000a0acc02283331bce34cc61e8c41006e001404e8e2d0ae20acc0228d331b6202245db83331bce210c0b18027066a0dcc1588e37071a38f404c87290e3e1c0c0358555009239143678ef485632edc1998de7188200dc1b982b106b21ee471e857d8caa168a1accbb71882027471682b3008a009c002803706e60d64394871f20a60134794819b1af50d6604c808501120d646d84333813a38b415980050416143a159cc41176e009c04e8e2d000a15c401b83730566434c1998d411d1a158c72286cf05161a1476b812f0a121a82158c02705610ace6208bb70ae20dcc1598d41176e074c0ef87331b62390c2ee910d13163dd464b86411c7a15642be907520fe1682159cc410702350401380990e521d2c38f926d1c7a0acc64b8f6124d235ea159d0751881001604e8e2d006e0dcc6208e41000a0e3c01f90dd056638dc71e864f0b3a16f433d892b00ee1d522dec1a30ea9167671e8e411c6e193c6208d4103f216746bd85bd043619ec4ed45bd9046325c062819d23f5167680090870de50016720809d1c5a0cd401b837318822edc013859d02c601142bc8fe3108600146f381f30e1e325c2de8e37071a38f4328855320e635ec02d8ef52376023c10b850e8b7b2edc6208037013a38b4720859d000a379c0f9870f192e15e402288431fc6058c013833506e60f1c05187290e3e143c10b9053011e01248dd8ef4800b00dc04e8e2d1882167498a809d1c5a310401b859d0af201144218bb706e6001428e8b35167216f471b838d1c7a154c3878c971082390c32187111b621cd46bd81970ea91c460fe808f0f8d1c3e6208027006e0dcc384cf430d271ca438f90748b7b02747168c41006e16742bc8045176e009c1b983c701461ca438f8f27032e414c0268d7a8b3b2edc01383731a8207e440983338e9a0ac677887210132056e001806a813b00dc620809d02b600f41998de708a2390422a8037013a0dcc0ad83331882379c2288e410b3a0e6471e8557000a14742db8db1011216f464b80c70562390c81c875d0f6e44c22dec08900663d0c39487250e2a1d6481190391af60d2472145b7807a34ca2cecde7188238dc2ce81d31f5645bc86d8e3d0cf211fc4df8087192d16761e28033046e028c29685570e4a38f43ac92210a4e36c2228c37307790cce0ad809d066639041cbc5730713082c8cc433382b6027401b837318820acc1998e37073238f498992950ef61f042ae80050a3a0ee48a880871c86210464b43338666074c0f3919922de36c429b8e3d1eae325c1a3c08708fd0cce94a877b0f8215741dc92110112021c7218db1192e08ae0fe89be82b702746208033006e0dcc002851d1a8215941158e4102b6379c86982371c6e0e6471e8d6f0e9a1d3c77887991e8644c464b8e43018e0ac632f9044846f00cc1e290270145056e6208037013a08ac7208d410702056c0e981df1b6217747ba8e3d08fe38dc336923482b7310401b809d045639041c08d410aca0dcc002851d07720f1471b80d30cda0e241cc839708a238f491a8db10b3a390c2be815b0baa2cd459c816d0e8e3c743ac9207037a35ec11b819d1e46455471382b10b21056e72185d50aca056c62080330666325c2078f6309b213b43ae812f0ef21eb407483470d261eea2cec8412282325c6bd87ab0e8e05b21dcc0331dd6) (ReplayFast.packedGroup 6 0x8f40278bb71c82005400283bb1df635ec1248e3d0aa6190c01b8c41004e0954125835284ab009c2838eff06e641ca125c015166a2ce43884249a3ce005211ecd411c820204058c1f9188100de5db80371c5902067218e41002a00141dd80811c7a45443de87bf0eb21de4058823d176e09246bd824b1b623d2c8b3424b83464cfc0fe85770af239147168561251233c2124c03d03463bec6d88f63127a325a11ec0b11c8600141dd91510f823bc43df87790f6e1ef478e8015166a2ce475d8e2d049235ec81a815d225a38dc978823d192e0f341e981fd0ac6389a124c015000a0eec77d8db11882022401380a0816302c47214185988205860188f48816300141dd91510f7e1d2c6a086f3188102067208081270e00546208e43000a0eec01380b1034a07f477e40819c82390c00a8005077635046208031010202c66d8808901421c943ac8f6322b6325c7b092f08103001400a8e431c8202c45db8c4103523b246bd8161192e189471b80d3073202020b0c1a9018a014494884c70101037628587c6816335042af8e43188203740588d7a81bb005488987471e3a450c896823d192e006c71340b19a8200ac00a8f61192e0b4c7a140159bce02c400a81611c6e03740c2803d0ae6092471e865504aa074c0bb81991af630f44df8c972046089c78e8763049509566f381611c6e092471e8655030a037400a80b1000a0eec62082551b620d640448f21013d09562b9803d040a26fc0bb8c970332278a124c55b030b434c6a08de7030a38f400283bb078106166a0801501ba06140e98cac830b379c00280b101ba09246bd83bb030a36c4620803101461ca4392874b0eb23a342968a80830b037400a80b11bce00141dd8c410062028c394874b0e2a061464b82490a5635ea124c58310b106160b38b35167201448918d970dba05b47168335007e047479640dd802a02c406e81d3264e434a06ecde71c8600141dd80dd1b62310404481852071037606e80150b6e02c20c2c4d30ebd03766f38005077635042938d4102c238dc6f38e430c9a061464b80dd1da635ea0c2c1611c6e379c721864d000a0eec0c28d7b045231040188f21014506160c280b082c300540588de7000a0eec1ea8e2d188200cc0b0803d0ae609240e98c3d22de05dc71e81991af6095472189bf192e021c16e902284ab02c40b080150ae600f412481d302ee06646bd800518820f547168033077609541a9cc97010e0d1689682dda4be026a12ac0150492074c2aa8de6849300540b080b1007a001462083d51c5a00cc6f383bb0492390c0578e3d0aae09546d8808901420ee439483730e2a0d246bd902305ba325a12ac0b102c2092472180af1c7a00542b9803d000a31041ea8e2d0066379c10292a502ee325c0cc8f43213635ea124c01502c215cc058803d000a31041ea8e2d00660f5c1e78de707762cd459c81a11b62177491082051c7a05dc32581991af6092411482df039e021488141a181123c0c0504161802a00141ea8e2d21a60684394874b02c106860d08e43002a00148698c4107aa38b401980b107763d0c0508c9701124a946d841a1802a00148698d4118820f5471680331bce0eec0d083451c79068600a800521a631041ea8e2d006602c46f383bb02c21d1c3a68f1d1de23d0c0508c97000602246d88d871c4e08b40c2912b1af506160d09274802b02c46f380050776390400a85751c7a19442a982551c6e31040f983531c860d246bd857f2202061464b8db100a2030c25f929086a7154c8a883530f820004269cef1013d11463aa8e2c84ab39042ba8e3d0aa6379c3288015016200141dd8c4103e6095472183491af615fc0c28db1254a440464b42559c82001405880150aea310412a8de703e638f432883bb22a21f0438c8ef10ed6134c01e8005077606642978c97010e027a12ac0b11bce114412a4575802a156e1ba80b08a5f01442ba40af873202ba00ace411bce00141dd8d4103da0054293ce3d0783310401883459ed235ba0c2c5d3043a413c3ab40159c82379c00a8e370ca635040f6855f016200141dd8c4104360f7c01890e901460d4c283872d1c860f8438c83b10bf6174c76c8db0802b39046f38d4103da00141dd8c41043600c400a8d7b01ba38f43288d6f1dc61d342e885d31de2390c6d880a1010a3b6200ac0311bce07b42af80b1000a0eec41d87470e9a1d3c3ac8ef10e324cf400a40dda65602c200acf43243a00546d840b19bce00141dd8bb701ba06141a281d3016238dc6208c3d0bba0f0471e837d08963d5c64b444b804e021c939907487832edc6f380dd030a0d140e98c3d078235ec39180051882009c1dd8fc10ea61c9c04d80851e110f062ee857303363302058c1d3000a0eec1ea8e2d188230f401685dd0782390c32f89bf192e012c043809b0e521c943bc872f1d7638f42de85831af6089c05883e70c710f062ee800518820f5471683c11c7a19a43d24345830a03745db8de7000a0eec1a28e371882009c05187290f6e112c71e837d0af9112e00280dd030a379c5db83451882009c1dd80a30e521c5439287590896156c6d885270a5e16f46bd804d043a060a2dec65d0b06175c919819b12fe3abc31c455b830a001406e8de7176e0d1462080270776028c39287590896197465c444b9882379c721844b1c8638dc1028bf3192e)) (q (ReplayFast.packedGroup 6 0xbfc01485f50a06130409381230a2a0bcc23484b90a1a1bd416c82d51a86358c1488d028d471a8c4e7902e897314543f384b90246049c74583cd08f11c4638888fc8e5745644c0809e8e471b5c1654713956a077c56f471191464e5c486413b8276238a387ca63269911a648c86d308d10c2618583088deb11649c8446988d2229a379c5f30ff1199e29e853f0dc5198e0e9830286130c244ac462586f6397a0e0c04b0381158e015837d22d649b21c0c3810ac517561028bf28ba3175c7b745bd8a6a16f22e7c41314ad16f629e86128827104c20f8415148d16de2638a988b43124425190e68b3f021c2ce457d88ba1b6438385758a321c040bf45639c5e2ecc1bd8e288ac3076461c455b8a1649122aac4bd0d2e1b12297c33706724dc2296c5dd02ce3f0c7d98eca8a57443485185dd02ce3f0c7d99182807f0e5401f85cb0e264334719452797be30dc2318c3e89a7101c2e7836b2065104e525841314c1131e2b7927c897f066c2b6806180c245da1f4c681239d013e0278d9080c316244d4806107d111fe3b08e9888d7074c0e640db8cc6036a228c4a7256902fe1a580be886f0dec97f8eba827b369c09e8c3881b7160c06d405780a6015a0b0c161263d05d6026905282e705d40b9853720b510a625e84c31dfd0ff626d8f2a87f7136c78843f789ba400a1f4c05f1a790f4e2859270878315b47924399853e38d21c0c3811c560df45d8438186ee0de45da43598afe15642cf908722110d4e74586a0868b21f498b42dd88b24952169ce311a7207e461c42678bc63e3a12ac92714a9092e04383f684930f241dc42478afe167a11ec6c3095108ee2c18f7c8457198c1ba80d684471a5c7c041cb83a6072a0cfc8850e2e07420c2c8570d8d05fe16f89b281f3146c07c4147811e051c060416d9afa1bd20b0c16118ee08746364161844235a20aece8b0d3d028e0d6858f2389027e22b82ba8003027c00080a281a71264273870481773f7488b40a1a4ea45dc0c9830f00c2179c207409b8a2e023c1fe809b1e6211ac254409b8a2e0fec16f8fbc810b1b1c7f386af0db2215203ecfc10452091a027cdad0446088464a4037845244aa00ac37306b5001600a8037009e001410586610ae63cf2002cd41009e00dc00a8005077601f45db809b1c6e02146d88c410062077c0b087290e963a340b685591c5a38f40d4839512fd02160278037002a001459a8b3904023c240408c41010a0f646568e2d08fe38f204dc04f006e005400283bb166a2ce41ea83d71c5a31040408db103be022e0b087e102d902062eb866104021ebc62186dd011a183203ecd41002a00141dd806500fa35ec0458db11882077c0b087290e4a1c543d58081192d022e0278037002a08048868c97188232b40c2407d9a82019401b804f0bae005433080050b1e3dec31b83ad00fa44440ca8fc7053e0a741428e4519e21f0c70a407d802a013c01b858f1ef619840028faf0852310464b93630309013e0508005002a00dc720804f1c7a31042a983bb01162edc8a081a3007a35ec2bf809b1c6e0f7c32785791dca4cfc0e98db10ba63ce42fd8c970f7e031402887b700fa0dcc2d0409ba28235ec0d180d30cce026c64b80bb1b6205162e981e71e7102ee0fe82668137034c1ff80ba811739040278e3d1882154c013808b1af6026c71b864f1409026e0278e3d011635ec2bf8005002a00dc7208c41004e02841dd8b351672051464b808707ee026c7168729079a0f4c38a815d126a08ec6d88e2703fa0b7c85b4145802a00dc33380051c82013c71e8c41004e02841dd8b3516723bbc4a9822b1b623b9c39487150ef2057475d82311c5a389c1e683d3028a1c04278408b802a00dc720804f1c7a3104050819722363bec64b8db101160fdc22840a181423502027c005002a00dc0278d7b1882160c3328e41014235042b681a5247e067c6d8817f176e02bc1ca83de82ff00141dd804d004e05fc3948ee6833f07f42f18cc082ff0dcc38f9052814300146208e41077607e40188f690de50206026801b1c4e08c40bf404f806e160c00a8665000a2cd459c819f22ae064c008806100be34f429b856d011a18e47e383ad222218f4217821904cd00de00a80050776390c01b804f072e2edc0408d7b18820e0401380a1192e443497882dd2285028601383448103020471e8015006e013c1cb820b000a0eec0cb8ee5188238b48d28381086d020600a80372676013e01b80151a8202840278c97221a430a027cd41009e35ec01b8e43002a00141dd912d0ea61c9c62083810062026a027cd410142430c0408d41009e00dc7218015221a325c8188c41030a06744d78593081e08f471b83e9019e22f211ec66d01a6099a0c2ce3d000a0eec5db844b06fa46941ea8e36810302846a08081218502866a080050776061471e8559014236c462081bd82c21f8488440a19a82061402780371a8238f42ac800507763c246208085006242bc05041859a8200dc7218015000a0eec0408db10baa06149788c4107024b8c0b04185802a390c00283bb1ec2325c7b1875f1de20612040c015006e19ac6a0804f0bba1e92027c0371c86005400283bb03a608046208db1070217540b087290e4a1d2c3ac81bd1ec64bc464b8f611c7a15648844037802a020401b81d3216a39040588d40806f02040e98e431c82) (ReplayFast.packedGroup 6 0x192c32a8e748b9f1ee42e747c9a2f62bca3dfcaf322ea2b223bec1d717b2118c60a46f983de078c66384631b251bce1d783e08d7307d40f18d1c8d4f07ec70645038d2a140a33fc1e71b35186e28791e28c2b13e436986150dcd0a6625a84f90f8e0a64150840e8c334d8439f44fd882e122c30e87c90cad120e34b884c88f738e4945432780160084070809e8627435c10d4301866a3e1c08140a182a6028217dc5af23b90ab62d781b284af1ac435c42498aba0922120c83511f502860ab80a08217494422b40a184820c9c0a680a102160c049c4830f10aa258a127c4bd0df109061938301021602840a6824127120c3c35984f9096a14843ce85a511423af44da877d114d042e050814d11520c4c12080a1021612d427c83270d660534455889d114a22bc42884230be61b4c30f879d0f4216943ee87cb0de61b9c3df84bd0559042e18982410142053441188ab115e1b4c193814d113a187c25a84f90d660c04290879b0f3a3e5c2d287dd0dee273475e83051142229c38b8a0d01e20cfc07785eb0216461c82b88988217042c30c87e70dbe1f82120c0a1029a22b211cc30f2191042e285881317ba20f2050c0a10216240c1898945064e250c3598239125213fc3e887db120613f43be8f8c847302844738313128a042c481902d0da60d0c9358941215a24ca085c0a106260c9c4a1830f05f625044a286d311ce0d0c3f487ef0b4a1f743a18ebd114e042c49484ff0be60cfa085c4bd0a1211644a288e7061a045c07b8809100e1c5c50680f108f64b541d68763014a115c0e18096815326447d140a181520c4c08584f91f461e742d2879b1f2e249419386b30602474436987e511c23af47d08483061a229c48288ff25aa1bdc25e8257271208e411f8617045e1be499486cd1b3602846ba410b864e0c3c17d831109f23e8c0a6882302161b4c4d68241049e22ea120c5eb064e13e47d1879d0b4a3af4453830f25ee0bec35983010482186496792512375090618888ba821713e47d187a10f961e6c49280f7129223ac49788d5084617cc41740a98626252c27c87e5120e0c444968327061e1b4c7d18301135a17cc4a3825711d213e47d186d3135a17cc4a385ef0bee203c406879f0e761e6c49284b501ee0c347fd87d525aa0adc09a89370216043405280a90d521a9c30b822f048219fc7568f9500d2248a189c32706020c4c198824f0c3511ee4a288e708f624ca193c157029a23d4467830111ca23b450e825727120c9c25a830509f214843cd8f970da61bdc492889f11be4b5411782391bce366c16d82831bad23b627c84b50a421e6c7cb86d3113e3e8446f48e5919e23ea27ec8a709fa240a46ac4f91f4625246e9892e91a72c2c4d648cf91ea23e43578f8b119e3e0434784b5136a23b2467c8f9029a3e2c25a90610f361e7449285a51d7a279c4af91d914212306871860707ed22fe29f85af0d622392458cf2f03a1222e2d788d491072d5c5a1846315b1216614c8d0685d74d541ee411f823e09de1d3811d00460bac13b93048fcf4e043f347a589861e9242bc4f709ea29523bcc53702e21de242ac2f50009214685388a4908b085c0e88c0d21bd21068638e168f2313b426e83dc83230f5410d411f823e00643c8418f8322063c29f8f46907b495c4988041042120ee74a87e8906b237c186889e90670074008800900321f82417c4d11616196409948239cce3232409c27315cd1fe613e828e8fcf4a1c10b821b038607140b7854f08ae46e23f0d28722f11f1e25a80f7108a3e8a2a0cc8d019615023e0c1f31bb90bee17d93888f7f1a3c372929b0d951d4e3a981928a8315042a386371a311ee695f890a8f5b190c6fe47a78bce13c23d2c6b11fd51e5624986b521291e460e18f508efb1a3c7c0477b897a088c99492da8ef3181444542419bb2090463e448b882e122a387c6410e1d06ee1bc81ba830b16bc0c241a183b206823b0c1f30ec11dae0138f42828f01640a3410182024a3a2aac6ad0aa9088e35682228993132445847678a7a26da3b1c51726ed119624c8464880b090c20246e18dc23a6a3b0ccef1105186e189861a8ebf02e498747538d6223ca2a5c54b26a5100e24e84028ea341b468d474f90ae4052351c0ad0d451d2e20c8a528e9342ec90f930923651cd690f931921751c467ae91a7260518563ed88330fc5184660f81f91a3914360f58bd88a0712b420744b9895a452a207c4f91d6504ee27c813a868b42dc1a2436b897a1b12134c50b1da104ee45f908a8137043c42891d8801b055c09d879102aa003428184c1121a09a43578de509724d6c093890b122a229c19e85f301da33d2006c79102aa04ec7fc84b90a06113c260826926b6141409386af08b2468423c8f9f244a185419a8f010d2e0034181901b1fce1c2c54c84eb0db60dac207809b00360852281c79102aa23bc81288b689731e440aa873488d330bc3088e0c84d3055c0aa826888572d0c5a783c9158d09a6281813b05e6053c21582690e222462134c42b02760bcc17f84690a1a09a425c442b88561cd63ca88ee8e632f0c5b483c9178d1c4638889148c230f246fb45038276243225cc0290c2217e490f8e0c885705540ab8916827705540ab8917029e228c07b843d12163fe4215890f0886245425c813b11f912e625c8fc711dd12e648b8443122a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3324150863090230bf489947f5850a0a7c6194767801e0cbc0508f6702da00a40b287f5212e1e8c30184bd0bae17642ee87670e211fd63fa880f824e1bea3ffcaf3159207ac58847f5865e02840b68cb90ae618342ec85db0fe91fde6e78cd708c636f23fac0a100521d848b9850b024613c23b0caff161e076456346f5a5021bd430685dd0f911d2662a8d5d03be371a39ec1d915c11c0e97c8aac8da334348798285050e14ea318d31b1031183e8b189788beb123c24f86c88a9b163c7bd420d87763a2c8718af315922d54103820d00622c040d08b108a8f003c99487728a832acc56e81eb15f914ee65a81d917ad14be00790710c1a15242eb8a98816302c46a08c0303f6358a058c52f01623902297c1f703ea316a287cd5303ea313a27dc4fb0a1e0a1c3b08cc68a1f335460744fb97ca076c0f3828718410ce619c82870a4911862a29203231e1a8221cc4fb05420a1c70f43399ba230c40ec8d9e84ab340c1438e2082db10e490d816d01420bf40938d0305420a1c7448edd1c4105b6197832b0872486c050802905fa049c095833908c247e495486bb0db247d42368da102da470c318825517c90ce61958439014200a417e83391f9e118219cc0a100520cbc17e8339029a048c0958127065610e4287921b0a5e076c0f98ac9158e307c5f48ee104aa13c48fe91c28a5f11a46f7897506162a2a292cbe519a513ee680828919d113ce6988dd103d630c2230c5f514390c3e841918a83f30c3c0fc8e0b03d60c3a22dcf1715da2ac221cd21b003910160508029065e2fb212ac0a101da095219cc5f90bea28ea19bcd31050e330a19acadf0a4a2aba187cc5903da30b2145c4052571085e3af8f7083631d4483d8d2a82d71abc359831e82cb05ac0d8881b10f2213c0b281690d6603fc15d41b1801e05ac14584f910f215342a4816302ca085c0748fa30f8e1e7403287dd109e20a497b88c503620c142e08b0b10e623dc01482510ff9085e25a816302d2085c639884f05e61a3c97b830510690c060938c72851705ac13081550ff909860b5886e84b71a3c997421782c605a414541cd82ce058c74b81cc8427084c687802882d705ac050802902ce058c388416b865e05aa0e6d06f005105ae050802905f2058c0b487031a81040e77089c90fea072205bc535213d02a60078167208d026e858880c80430bfc014401d865e0982007c00f1021005e18287070d76304a007c021002e003c4364017816e026c0108875002e0c044318871096a429c3ce87dd0be60c3a007c021016e005c180886310e20074081800f067211840768fff10be130c27d80c51061007605b802110e212d405480b70136008443a80170602218c43884b5214e1e743ee85a509fe007417f88371d7a05ac43640a9802e0c040108863016e21c404d8875003a0bcc75a8852803b007400b809b0602151c29d860a803b151c00e81cd042e074408b81030a2e116c19c80170136150436e84f109e63a2c01080b710e202a443641cd8a8e007440740218136005c18085470a7602843078029001e007419a935104b61fdc0e6817700422fd441b8dcb0462362219ac09b002e0c042a3853b0142183c00e882c84c302843a48028816f040c26090c50136005c08185470a76003421c84c1190e14bc68c860b0d5e274c06491231019026e081883f01360cd400b87f712fa02945f380b706020984438881d10c60c3427f841f0e7a4b52130c0170602151c29d80a104c236ac309833681370cd408180170fee2f9c05b843b0a8e14ec44a8881104e028401482611b56026c42d830105fa223c309841f23510cd600b87f726f6185c5f380b710ca221c40f8889061a4b7a194c37717790c3e27c816b8206145c19a833910721a3c37386d10daa3a2c08b8852802f005c3ff402181420cdc194882a802f0284014800f0a8e008400e853b002e0c3c4288b2d029a0cbc4118f910c1a3c140b54823865e208a428c30f1f160bf4411c0a1066a003c19c85470a76208c0bb882b0c261834285866d07b9208e0a68822861f02842a3801d061e20b60e68337814200a4007853b1e0a2fb2187c0a10206151c19b801d0a76005c309860d207636d4187482384ba208a415c547003a073410c480f839a2036608842d842e00a2198cd1f1a560a5465b430f82063234216852e860728bc515833d1459086610c816b005104ee4f5915312c100a61988851060600a442889c1029a203c25a90610f362494014895723b226e2014c8510052203c19884f9061e12d4830879d0b4a1f7475e880d097a04ec4e18f8d0d1e493209dc331101e0bcc42a868f027620ac41690071375215625e8fd490a30cc417e8028906b2c2c20747f59d16418a198c83506620c3c407851d10a21fd446e88db1db63e2c0ac48358052215441a8153119521568108028906b203c25a90610f3624948ec8153118d132628487d71dd90cc6014815311910c3e41a830f10a2226a187c029101e13e43f286d310a2232c18882fd1f46234446489ad061e17cc46c84c9066121460a98028906b0534014480fa666235a406cdeb00510ea61b18419096603dc1d490e48f73090c3dc87d0901328c491b896c900f059c82a47e7a1d6384474086551cf11f863d68df91c06191470247ad8f5a193c3248e088f5b1eb46fd47d19cde19343298e7c8f73) (ReplayFast.packedGroup 6 0x18f42444653945219343298e86945339dc3238e7886b3385c1438cf2841f006400980c102964602045cd4506b23952014c08b145200a4107880e831f0aac0c7407f86e601fa51ecbf10512300251dc82d1f651d1e3a39108947337dc1bb8e0086b335fc1ac8c46840f059444482069453049c51449dd81da2772514c20f1639289e0068a72944b083409d43318662289466c829319c928961488ae2942343e459f4a0ba2c6282a506c48d01721b12505cb2115e20a4c5ab413fa1f20c8c59f408b8116083c093813f1639022e1078a0b0115081e3409096811702840108207041e1a7c37d8aef103a04948b192290d1629b42898f2d1b9e359c7368c5f0776022a505c509024e1bec58e91ed1e190f5e0938cd681570f5c0554a098d0a3efa014c60502ca26c43428f0d097a00a2503c0cb02b128164b0878f12d504fe37d84c7136212f409f4a039cba35141548cf29403356467c82911c3527a60068a1a93cf00344cc49e39226107448749df801a295a4eec2f323ad18a631482ba93b73c642b8861293af34340d88295052632da45fc535117d275698a83e2839f11840e749d391a20f8a4e7d349124e1b1a073c0e70045273632e8266939315cc30649c3910e0f8a370c6e1128127062b9897c8fc30f7c1ee8573075e18323e8cd991c16079c61647b98fc21ee432887d0937f21fc16e49bb8cd61b1a4dcc55706f641ca4dbcc3517d20a5462f49a999ce375c14a8e1293474a0430949a19a2a2fe40ec8d2493231d244c5843716d22e2c0ef8b98931736f462681df1a9d260625e9372913f3a4c34a925283a7074c44f439983a60e624bfc1d324ed040e0e9810292fb074c79e454783a64bf2297c1d30a5d00a62a380288137074c04d421783a6085a37ac1d30de925ee0e9929292f3074c83c4845908a00a2403c8070051042e085802886270c4c014461b83a6186a13bc2770051047e08f80288ef31de401448c1918200a24bad077005120f641e8028832306440144833906600a2050c0a1005116f60e985bc868b074c1a2496383a641c20b9c1d302e5257e0e9916c92af074c7b340dd83a603720cfc19f0051223e4478028911322240144887910e00a2440c8810051254e0e9936e9293074c784494783a63fb2448c1d3112125160e98e909283074c621493d83a64b5a174c1d305d124de0e989dc926b3fd4014493383a64d123b9c773005124c60e99288925f074c77e480b901600a2236c1d308d924b60e993008ebf074c3af492b83a64a72494c1d31ee11cce0e987328f67074c3d94897912e00a2493c1d323cd248e0e98f1e9243074c6be491d83a6272248dd0ad005124168b4802891ff074c81848fba50600a247cc1d320c91e8e0e987a291ef4b2401447178e2e00a2479d257005123b6921802891d7074c76648e783a633aa3d7c1d30f5d23960e989be91c3074c76c48df83a642f246ec1d32161236e0e9908e91b3074c83348d783a63d5a46ac1d31dc9148e291802891a3074c77048cf83a63b720bdc1d302f518063008028841f083c014420b841600a20b7c16f0051232e0e98f04841308240144207840e00a2102c2050051080e101802883fb07f40144201840200a20e2c1c5005107fe0ff8028838f071c014417783a605da131c1d304c509960e982648393074c0e445ff8bfe00a212cc2590051181e30380288c27074c30941cf83a6073a10dc21b0051085610a80288c131824014417182e200a2302c6050051084610880288c1b074c306425184a200a20e1c1c30051232646488c702aa2452464c157118f25040a98a70918b20dc77648bb9bfe337c1548d24915f21fc36548ab83e2314a452c2f900090a363be828d198e078c5ed48a1851a2f623bec77d1842075c607477d83de078c6c746f98df207bc0eb8b5e8df32d840f18b8e8a4f307437c8cdb0a4e076466584631b491be637c877d1bd9227e0b9809a899302842648028913b178c2a744c9861e330a007c00f0991201e00788068217003c0854277801e09da08fc00f023d1dee007877a8e57003c39545b7801e16da296c00f0a59134e00784d29137003c855409f801e027a07cc00f01f122560078a98911f003c9824889801e4da2443c00f224d2206007926e88cb003c2324763801e1d8a43fc00f1f61189e007862690f3003c71d4773801e1dca43ac00f264121c6007903690df003c4ef486d801e3ff2432c00f2519218e00792ae90bf003c854485b801e49ea42ac00f1579214e0078fba90a3003c753484f801e21fa41bc00f2375115e00784568b77003c2dd46e9801e1ba208ec00f023920d6007901a8faf003c3eb4831801e3afa416c00f1f8520ae0078fac9053003c77a4827801e3ae21d3c00f074d1afe00786be8c23003c760454f801e153a011c00f0045143e00781650d3e11d497741e198f24b040f0861085a70b4c28781f703f62fe22e5ce031bbe07ec61441f983f235821ccced904310c2618483991a710c2614b829b1aad0bfe1b985ca841b0c249248972827f2c7434b8ed7231e12bc2848165104e0bfc8708ee90d6603ec366820d027e4dca106c00f08b2449c2c18fb509c20832413c6f5005104fe579829d15b5046600784a901f204fc08c48238ade26c2239c0b908e6180a40fcaf3050a2c8a40ecaf3053e2d62286c50d198d1cf639e8ab09037)) (q (ReplayFast.packedGroup 6 0x90405088d9247205ec12e877d04722284050825d005a09040968a7111b248e40bd81ef0519097611c812d1b6108e609680a104ba306c12e812d005a29c412080a111b248e40bd828d184505ee05088cf047205ea12ec12d014200b40f181d91bcd0906050802d025a23ec016812d014229c44968fe30a4e37aa096c02d01420bf42a3812d0ae647ac01288cb001609fc0a9c81b199218c440c81d9050e3752096c0a1005a054c0d8812d024e0904154850c84830a8465a4153814200b40bb85471252054c0928472825b028409681d90482151c17e802d036209746869229054232da12ec02d014204b40ec826d024e275a096c241014200b40bb854705fa2abc12e812d024a48a478c89290fe909760168bef0142054c5eb82a10ea10906050854705fa00b40ef81d50482054c42482a91859090655a8177025a04949148f191a1a24a41498c2c82ef150439e81df03aa2ada0a9c0a10a8e180c2848929125615bc17e816d005a3efc8e986d11f3609fc005835a805b0cbc050814d02a60cb412085bd019a0974865866b0cc219040b18573072e235455681770c4e48e400390c9032615240168c048a9325346228c07046a22ca120c241000a02840f18153019a097435c88d5155a24b43fb4241865a02842b78241022e3f94309424181420cb42b787330a9200140f18153029a2b9c35c8aad02ee233c2de800703260902573c0a1065a00140a9814d15ce233c8654ae78ade1ccc2a481e3219623640cb8241856a090466682871b39206640d8819050e30ca54ccc19153230ea016cc1916be00b460a4549913615243094ae595e22bcc2784ae39bba07d46924ae1989603841474adf83d22fda2b0cda70ac2377256ec83901e52b565c281dd172d1fde3fb88a695a303840114abd8bba235c4a04aa18c9e19245504ab3a62a02824eac8ff152a2752470c49b092e117c4704491892212540314ab1989e078c6e04aad8ae601040bb4aa3954630640fd8dc4954707940f18c529543315c71f81f51abd2a762ee8a9b8ae6184a54cc1d7185124760f28c5a8d731ae405041c991fe24747b681c8952b25240048d328d4f379c3538c2e8137026c5384a93925e237433946718cde19a410d4415882a3f7a075c6af0a0a1304075885f0d99134e28487d6880f4de4275862f0ce2134c20345a1a6f213ac317843b254619c4269c5a109a5244627b89108bbf1b6c2ef41bd83be06f2548c16d14b122be0b288ae864f0064193477984a61de23cac6af0f292a2e8768a709513437c10949b98b5e4d92016c02d137110162028218842f085c014475f8ebe00a246bc68b11ad22760b3889c92ff25fc1014a8797da085253fc7a3005124ae4958028925324a40144a71a0de08423ecc1690d0a153a332c1650fb109a689a82688afb1ad42be44d389a6226a115c6650455223e943888e88cb127c23248f1a4c63f8c10dc8f1043528261928f7e8887055c0aa8443122d23ee40688e720dd0d5607b835491c3018c011480b90163bfc47d48df8c0e0f7a34ec37706fa2e4c0ee8b828d031a0434e48d785ca4e620fbc1f715be2bac0f88ae483ef235c0f481f71611235e59581ed160913ee57b8af90dca2bd219cc4e709ca29fc5a58b2885d30144054424f82de086a0cacc4f03e2309a012c8d90aee23e44919315007a13ec17484cf004a23844c4868311be093c19c8b7b15420654545424f99c6093c2a386410b820eec538433991b213ec47093411312151447c800906721e8c543433991be23844c4854526820ba427d8923262a236432085c114120eec2a3833919ea33ec46b8da918c1282617489230b82190446f84fb262a23645048cf5086e33ea504c2e91246170432088df11c2262434180250aee133c98a88d9141210dc5688be103b206546674a0991be23844c48683004a15dc26788d915122b540ca48df850e0414470934111f200f446f8b9a91c34c1c17448df804a15dc26784fb11f200f49a0898917562a8c5b1868303b22e440cacc71032a13c2012c2e9124623e401e802500124c5446c857709b2282423688df049e151c2e083bb079e2a441438105178a2e6c5d48ba716c646ac0ec8bad11c22e42548c92311f200f417488d9262a237c12785c109b211b42a383cf07761904004867911c229c45448a8b086e333c0ec8be095172ddc0ec8b5a951333440ec8be294e333845bc843719b9237e26c857711b24c5450484fb11fe0ce2174c8d923de0ba450f81cf11be2a140ec885199ae0a1c6d142e9a62a236434f8479091e14242bb900f2406473c8f784cf09f623e401e8009000e058c90282e90672093c495832b001a198c08b8fd710a229c2543c46b067113ee27d846191f2002423044fb8bd623642bb84fb11b21a1498a8a80950b30d41438be8950326248c791ce94ff2d245a384f094fb307c0ed8c5a839f23e4004931511b215dc17e81ce88c34c5446c857708c211aa0cac8d9262a093c47c803d000e06544914a7182b20304824484b8a360562127ca71019a255c4258602832b1354285892b042e151c2de91930c06093c0ca489d8b062272538d2030f45298e47f83e08dc30b5c3704a418142266c1288914807f15ac01f4a3d878e0004394872d0f6e1c6478747f58fea28f20bec17d167928fe5748285162928a606782148bbf14642ef8fe68913) (ReplayFast.packedGroup 6 0x1e747cb87dd116e4dd434786990d2e26d420786e711fa0be42f5811711160e9c2a7888f100e0c1418a88e30dee228c93586170bd2243a0a8c1091f4e244a084c91702a220fc48a8109121a17cc27f89190da6053c45188e31c721f6c19f41518616243a084c443122a24640a781091146054416487d482a3228c92789188213053c4518919249e110c48b814f1146245407b85051232042405282c90271042608788fd021213042218151121e1ff496c8ec7094a125c046876282a30544185c14f0616228a0a8c919122a18741f386d31226278c27c8fef02a21fb43cd80a507d61e147cb877111de0c14185881511450c2e48c86d306aa238a164c7450fe24e32162cae10ff10af64168704851f07d4563426b9c420a546814249803a24620bfc50912f504b66b28dcd03be3172075c15702fe465c0b280eb0d5e130400685051ff204b48628249248e467436686e9099e006c147863307f215d491f8218825b465c075812d04d60af413580eb016d0af654686a084d704b48cb8fe70db21b6c3508535057904b628284c102fe05540b280eb0d5e468409682c5112904b6260800d01d61abc0bf815504d604b412b8f791d8a0862162c88b04d50af60b280eb0c72467444a425b83521b320bfc50502fe003412d821a851f3f9c275815502ca03ac35784c1233a1b3443a88950b0e488a12dc4c10d5e1b348cb857704b61304294817f02ca03ac0068871051e16bc44a880d04ce0fe42ba428fa32e15dc0b284c10a5205fc07586af001a4644491842d0a7e225479f826701b63aaa12dd197205605fc006821a82ff05fc124c4c101d643149ad417f801a092415e821104b6130414785290d5e05540b280eb0a321b34374817f089e0f3c2ba82df0b6e16bc7da81411172226445a88bd11661a8c461417f82ca1ba426086af0d9a146421e8855012a05fc7f342bd89821abc8cb8165001a1b3415e86d90db616ec9429238857b130435786cd01d63f9c7c48f78851f03ac26d8f331fcd097617a8a2a84b713048cb86af21ce133a124c4c10d5e439c075852e829b053454441cf8f0e0fd20a6c5e30bae084a075c16501d5007600e82fd024e1b4c0a68916803b007436981ce803b241c00e89170dae073e093814d839e0bcc25a938f081e096c453401d839e053405086d309f20924453850904ba12f430d8fa3135a17ac00e425d839e241c0dc88ac84931b4c0e782f30a05073e00681cf0142244a0e7c00d039e240c17e8912839f003409382f3057e198c0a6832b065e22a4164830b04da23d485c8943163a48140e78f92847305ec22c8eff049208e427284d707c629540bd84591dfe10aa124c25d09d2135c124812e84bb47ac05c8ad905422d5a11cc23904ba02e422c817b1dfe220a13fc0d52729097611c824991ce082a11cc45908be48243e98b4f047211640bd8eff08ba117c24c849b041224ec758827d15fe0af40f38197157e2aac4918463158908e65a7845902f63bfc11c81971df62bfc124835b04fe4a1412e828f164a0a0c58b428f832e4a1477d8aff00660f241628397162509fe77d8aff032e1f4c124c20912624d240f38388847308e4093834108e640ac12e81fd08b205ec77f8aff0492022419684fb051e09fc789802709ae13a40fe8aff02f60dec1bc82c506722c9c59781a50cde0f02239c23908e6236412e81fb072f0a2459843418472139426b845902f63bfc1f181a3126224fc0d1850d250a11640bd8eff03fa2bfc1248341067a0e5c162825c872f4a1422c817b1dfe0dd41cb42c581123b9c392875924ba0b143728b1e8a1b4a1422c817b1dfe09fa11cc4d709d208e427284d708b205ec77f83e30a1a08243e9450d8932126c15d89270a1a03b422c817b1dfe2b3c5698a9f07920dec511450d81da2aaa239cb1303f62ae20bdc17b08e61d521adc35b1656079c55d448da62a0822239c17b156611640bd857908ba12643508f5914da2d5a147caa5154d09261478b2504922aea147c6e516820a3c5624397893212343658b2515760f244d2435b83ca078c560432d84ba0f2413fcb410dca2c9212ecabb0dca2b120bdc25d051a05ec01e827f11f21154286847315560a84562427f851a0dcc22e845f09ae0e5c815802904062bfc479827f065a0e24124835a8a4f025c0114397851a1f4a0bdc48d092e0e8c146817b09d2126424d84d7025e0e5c497893d0b8617140b68a1f0c522232286cad705422d32239c1f3159a0a84586439789ae13a4146812f091a125c1d1856d06e6117422c845f11e600a4101827f0d422bfc196835b0aba0e2404492ac87132aac562829515710d6e56b8b4d052a2c6a196cb41159e0a5458b428f81120e22146c45908be482212ec45908be482424b848d04ba0e8c1cf866f124e069405080d504d50926044824884bb13a426b8239927e04ba0bdc23902f610fc272849709ae12341f18455007a0e8c493824199721d8211cc4e909ca135c1f1802921c601042748fb721c505ee27284d707b904b60d286cc805b0284066817b005a02843d782fd1292002433091db0bba04b428489a3091e08e2096c0a1005a1ebc17e89490032002409685dd0c2615bc65d417b805a02840bd82fd0f5d08e62ee86130ae615bc6258ae101e60a3c22c8abc82f704b486980a0825b00b42ee8a9b014100b6096802d14e2))) (q (q (ReplayFast.packedGroup 6 0x5dc408810302ee177433182d105b205cc49480b914fe142c335866d059e252454a848f093e0044366850f245d05de0bb824108c223fc0bb82d905ae0b443df8e8b104211ac831854902560b3a0bbc3f5020705dc08181cb03aa17747b9892901720b6428582ce83ab05dc0128734839705dc01287fe82ef040c0b9866282072044081412582ca088c25e82488207072c17e88d102061b1c13582a90515040e081802505fa234476f90e1128e1a1407284c912424e641a9829d15da1c0a081c02505fa05dc58181250205072e0ea82fd2406072a0eac12703b607540fc426b9122076a120c2fd02e7049c13d820302e62a5418f82d104d626a429d825f048114ee13d82d104062a5418f826b135208e4006812b1096278218fc2d1136d09ee168830084af2c744d886fa824714ec2a88e1d05223572045c02101164c9418f408b897a3be40108555005209ec12b8e591caa022c3288def04124792045ca1d04ae12f409182530412022a12bc02114424e2c50741238042048c09fc51b027d048e09180290ce61b1c0b28509097a095c3eb4551a2fe383432186511c2115265908af105222b622a0cb531f6914ee6818d050c8633f215ac323056a133e34291f521c1131e2ee860c83cb0cc4353413d827a2ac40fd81e5182d126e87084ce842f4bd45e240bb897a02ea0bec02105fa099401082fd022e1acc320817d093619ac26389bb141a1b342478495097a085c314936b0d420eec285853f0d0611cc4d78990893700840f0812b0935070615f8af318d635645c58d6513c2070468e417d939e0822045c17d011514be1318734852b302c29282948a53049c58e452598b6194462a43299cd2194473141f783ee2eec723837b1c9907de0fb8bb906fa39220fbc3790651037658381f701b9145640187fa8a1b07bc5b3444f83e207ec5b0435b953234a46ca41db804a0d6c22781da89b713e47d1879d0b4a3af426d89f48a0b1a5c99744399bd210e432886471ca510e621c8e508a071a5c34c8837038e153a27ec2f313ce227c4cb44fb8a160332185d163061513ce29181d089b7240451744cf98264982260c98f130624044a8449ba6d6126c25089e0892f052c24b449981de4cba24bc8a7003a1e3c484448d946e1bda239cf2d13b5118e46b87a688bb3af452a445b94661e3c535444f85a225fa21cc64b1cad0fe61fc864f0c92357a1fccd530c86355219ac5d306690c8628c851b22be0c8451f43f3824e1bec58e85691e190cd62ae83c90bf63bcc00042a983f20754914868b053e0cd20eac2a90542075465b430f801a28c43c78a6885530aa418743eb9eee07421cbc82d0e190e261918a2515d20a7c59d4099804e02621adc439136e07cc4d4417782ee43ca1a0c50b07c50cde18b9265109a227490943318486487c198826b848607cc0f781d91c82372c0128e89066e01047c1826a866f07cc0f78e410486009474481d91b96232c29c8cbd05123882198ca7d18b607c4620802518be0cc44658539197a0a2461a433180823e0c4db429597aa440462a42938a1226ca0f6c6d30be613f20bbc33703da0a14279416d82da05dc13f87348483049c0b686fa83ab462c0f98cbe82db05dc13f824102da0a5498a8025024e0a4c0ea87d105422f94663429584fe05dc14a8a7d185d0a56120816d262a05dc149c2fd0256274a120c27f02ee049c09581db0482275454842418cc609fc0bb8127004a076c168843883b700940ed87d104820a4c1508524852700940ed87d103ce0a846634241804a076c3e882a117b5076e01281d504822f940ed82a118b1090601281d51b320a845ec41d583b207cc1f9417784fe1d9c3318177022e04ac0d8ccb9139245cc1208f1882ef03341dd827f0cc6045c093812b06b605dc1c481b1068224cc4a985510ae247b414982d50156075445d829517de349c6858d2301120ddc88a4295855221220eac127052a07ac0ea82a917b10a56093827f13420a545eb8bf717f6118c32a8a6a852b076465a8d171a26118c32a834706ee229c6328a8301860e82149c1b10662343414982950a750e2613f8663022e04ac1ad812705a20cc41cb8acb03d60e221cbc663024e09fc08b812b05b223ac0bbc66302ee0b44917435b819a0e5c2b78a7f12a617740bb427f865e049c095827f07d60d6c1fc843d8ebe29fa1fcc12707d61bea1adc663022e123c26f84e115ca2b6c1ad82a916b10fae1fc827f019a0cbc0958663022e15cc98a82390fc2254c06a83ea87f30cbc1fc427f865e09fc1fcc14b272909fe1fc827f065e04ac331812703c20b449178c73072e27821fcd315065e003413f83df01aa056213fc32f0256049c13f8a5b13be0334548866305e6340c44f8a55097a186c1fc427f819a2a441978663024e09fc68183c3091a0fe66b181e105a2205a1fac32f0cc50fce6e482a1024e334a1f5c51502b10cd619a845a8783194c7068e110c8a38021cbc4e5099e02e495e435b8ade255c37a86a086832bfc38981d503b22aba167c2cf05a21b8219fc32520ba3c1a19cc5d90dc50cb60b286970d3226fc1b7854e86570c141f98c12842308444ec821a862b000c87a421382c6059c109430b91ae13c2164cae3184d0926994854e82a33aa438385d7105904264778109122612d40a888a7122e12f448c82490ffa1b4c27c90610f36) (ReplayFast.packedGroup 6 0x6c7d2847d091e4c5463982d500f5006e284845901d2008408b808b02da006c282869908da1f240f08f190289006e010850905fa006c0bf861b004a47bc1f48197092a0aec50f401b8042142408b816d08b200b4045807903c2198484c90970cda350c341829105e2006c0e0407b88e60782028c08b02a500b601680510116307c03d893f007a0dd461781db18aa00a462d8525024a302c0cc8a430d8e2672092c5530ba608742bf87570f32091a03dc051159200b40458c03053e0a741428c5f17d230d40708ee900f60784010407b8ebe15bc092843c805b0144045816501422b2403d8c03080a0a7c14e8285005a317c5f48d4301c20394774909910461dec3b3407b814224fc01e81da80f3022c388817280a30144294816b028604fc342812700423ba48708013001601e403d90250d3e12ec8ef416b80a2203a0a1c05101161c441978142824b426409289b0828b095c58e81252131050e028808b03c21c443e4813f04c6050c3af856f0e9e1f64294414380a2022c388813f04c606740f081450cc204b44dd814303be342411a88e8828b014404581e10f92051421e880e828b0144045876703c104fe09f802900a2022c514413f827e0144045871103c20cbc0d4866b04c904fe028808b028a05ac09f8051011600a410a89351ac639fc0628e770ab232c40ea8e87228236243d5874683ab11fc7b14173805208520b5c13f00a2022c6e58029028b033c38841438116347414f8dce827f014404585eb03c228a2028c051007a290c1ba86c7007a014449f81db01422672028c93f007a076c01483750116066409f8dc71b96366c6b586510aa6440463d80510186049c66b82a1050e373c6d18145028628f46e141458d0a049c5404143871e3bda09fc93f033200f40ed802906ea05cc0ea8e071aea38342bf85d3027e154c0a2816b191617ec38c87570462050c6f741db88aa024a0eac641033224fc0b98d7506ea381c2bf8089001a00a470681cb0aa605143278c8b1c02031c1ff904508a60eec1b9838f077237da0b9c37503b205cc10e81d50afe1fcc12241d5843a076401480891cfe174c3ad417383b200a4044893f03320dd40458d851b1219442a985d3027e05ac2fd87bd0eb2456c412822518ea050e050800d0286030c0ac416b8ba6079c1dd83c71e02441c1b98e731b060ac4700413f86ea066409f8df71cc636042a9933d0eba1edc123413f83ce0cd2081ce6d054233da05fc2a117d1024e04583311c1a19fc617401d803a252a045c1030042022c08180a1146a04fc0b9808b0482024c081802903fe0284179816b017e075452d84b51d690756081802903aa179c1a041d582060284014816b10f621dc36a84f9040607fc179833b0696293c87284b30f3a1e7c28f87dd0efe17c42f686eb0d2207543288599185e34b43d4874683ab0dfc1b18917085e299205fce011cee194c32893851ce60f7c2c180be82d71044211841d14b6492c532413f8116024c08180a114ed048e04380308117090409181030142022c0ea813f0e16448c0a484db140904fe08180a10126022c22d81d5024600a40ff813f03961f3435983e4827f049c045810304061bec2b482568117048c04981030142076c045816b020607fc050813f044628946f7413f8a12116408182030142179c09f891f1f7a289478b860f24c1088e0818029014208ec5128e5b1cb2326c323822f13f1076e28484590246040c28c894f09de076c11142418246040c0508165001a286c187850904821acc25e91a1049221c477c424982060284006830f1462024c4638123005207fc0db82f314ea05ac4b6810f24761c8c6f78e590ede191c3f4848c82d7142422c851b0222049c231816a8483040c0508a268447049c0b541d593d2286450784ad13b9048e09181738206080c09386fb1042095c58e853909e505ae08182031639048e28484590206080c05085e7227605ac091808b064604440938e8b03b605ca091c16b0206028489d85e70a1211642ba8123022247cc74586ff2646040c0508a1e8247049c09141cb8aa23a0473f86471c0d048e04981030142072c22c85092276179c2ba8f0b09de076c0b58203005207fc0918a768397040c0508ea3264605ae08180a12276179c28484590406072c0b581d50aea1c1427781db0a51075608180a12276179c1918111024e3a2c28293988397040c10183f2806300c41594173a3fa31ca049c1d508b2072c0818203005207fc05083f30ce6178c04982930a36146424f838902e6449415a83248127040c0ff80290396080c1f986730c7a024c0ea850908b213840ed822323fa2bba111c10303fe00a40e5820307e619cc89181d50a1211642f380a10afa15d41118127212a125490291b50935088e0818203060107560e5869f03aa04ac0fc81030406282c40e81da83f3024c1f541db8bce0c2c45884f10db2148a0eac1030406072c34f83008397049c081820303961164284932f0a0a2c7408180a101ca148c458914d1421072e0818203005207fc0e586730b66095a0e5c63d0bce040c10181cb02562c742be8522839718f400c84970206080c0508323144a280c774926082ef218c3394173893e12842478103040602840b985f50d9a4ca42b487d905720c820b9c517093e14640818203005207fc1f9881d103e19cc89084ce8207)) (q (ReplayFast.packedGroup 6 0xc7e005880a8627002c550430f801623c2185c00b1411026e005809a8613002c4ad43018016432217ec00b11ed074e00581d285e7002c1cc42d380160b4a178c00b0b950bbe0058308839b002c0e642ed801625e2175c00b10890b9e005908c8217002c08542d980160c4a16bc00b242509de0058276823f002c08f42d580161de2168c00b05d50b3e00588c0859b002c4ba42c9801620f20c8c00b03210b1e0058832809f002c02742b9801640320cfc00b033d0ad6005888e8567002c44042b180164d52154c00b08590a86005930c853f002c280429d801616d2149c00b21010a460058a8a8517002c163416180160582144c00b112d0a1e005885a850b002c690427f80163f9213dc00b120909ae005923884bf002c871425780164a1a12ac00b21fd093600588ec8493002c449424780164342120c00b212508e60059050846b002c442423180163f12112c00b1051088e0058610843f002c61d421b801630da10cc00b192108560058e2c8413002c5d842038016376a0ffc00b192507ce0058d3683cf002c59c41e580162cd2097c00b025d078e00582ec83c3002c6ee41df80160bba0edc00b05cd075e0058b6e83ab002c63e41c9801638da0e0c1ef03e602ea0ddc00b1b6d028600588a5014106a62278ba2833b07ec73b4195801606543e08c38832b07ec0ca41839bf607bc6274025801600946884181877e231a0bfc3b1247905f60058e2f1b7e07746a84173801629c20b6c00b09c645f4572407b80f62bfa0b5c00b2195057e08a92ca82af0dbc254805f0b29054e00592b721c5054600590d30c0d051609f814306ee381c0eb8dc6828737dc0eb8dbc827f38040eb8dc2825b055c08480eb122d04ae0058bb6800b002c002411b88ae0ae205fc00b038a02fc08d412780162032092c71503010416005821882070dcc37740e58016086a05fc5690fb102ee0058e408133002c04c90c081732e040fa8b608163002c869409d80162364869409980160b240f481ef17f1024e0b2854e8117197c4e5844c80f7002c57881dd166901e62098a450e96295a028c4dd09d2045c0e4402d801602c2012c0251b9607ec60f402583c6247200ec00b03c9003601d80ba8017002c016800b014200341978024801b0034197800a801b003400580a10116024c4738051003a373a028c00b01420a8404c400d801a317c09380be801b0034005802d865e01e2006c00b0142003446c88cf1509002e093800a805315940184021809a08742c0818280170034331800a803b0764709400b8052022c005801d19ae330c68180b917d10076005802d053a04145c5400b805201ec045820900a2002c54282550256040c010801d050e368c044802f0e4a1d6499e90391aee48cc711401d82060824014808b19ae027400e40218052095404580e5050e335c0108c6281cb022c6d18c8f0043174c88e400b80f6014409286c10ada0824014800d005a022c0b291631e1a26c48708ee901ca1a148c786c30a124d2c009800b01c61d3c2dd819b204a3adc2ef812d09c22c045648aa916a22bec0138020825b12a41b883d3021104960168d07020a2f2a028c20900520034016808b00a2341c6e78bcb1c26317c7418e89050e022401786511c4a1c9409287591b1a456c697821f1cb901460068051268247bc99290e080a30824014808b150a014412a812b0ca2040c12687650e4e00bc4284103805a040c5be412b99ce0a1c6eb405180a233f205cc55f011200c203dc00d0cc601ea04cc09919ce076405f4099801a022c150829f0512335c68e89451b4501ee045807b05420f5a03dc02d00f60a840938b7c80f700a4006812725d602fc104808900f60a841448ced19ce340c01787250eb2456c10f8d2f19e501ee975820900520a8400ecce71a060074662402f81120262010c3bb1f324b9c10e8233041e322a00ec027267a02247aa401b9e5a4a5a006c127001a00840458cd70036330c0ef8be88037006c0068021022e00b40459315124e049c66b8b7d19ee33f42ab8be915b608e40f380891a0606ec2b98cf90cda13ec4a9401b804201e400d91eb0125006e00680210116335c9668ce6801b0084006801b004a01e200dc01b001a03a4010801d005e4c549a08989124e014403d80b90c82040c21b837b0776168c2a387b50eee0a1c5428f451c41040e0168287175d02e601082fd272901ee1438e1880a30a1c70e402f8042006c006882101d2045c04580511046180c05c89290f461ecc9178683077602ac796866b1402262c0178749235604b2028c0210116078200ec01b001a1a7c17e801d02fa263200ec02104be09fa006c00d02960074028802105fa098c03d9189143d01ee07486fa803b0144006802105fa3f1c0a5816d04c6407400e4051801a146c03d80e90042045c04587610e2201440ed857305aa001c004812b02963c643098f99100201ec08b802101d2014416a808b0ec2003428d87110ae6076c005812b1e32184c0558f99029605b40b282cd02a2237413e853f23aa170400e400d80f6008404581030e2215cc074805105aa076c8b98761022e0bf4016800d025605b40ac8f190c263e645619048820701ec2f5801b00420bf4006816d02b2097c27e407b8042022c0f0931501d20afc0b686410542040c6e78e8902be317a00dc0e90042045c04584590a12) (ReplayFast.packedGroup 6 0xc2e050830a8a53028450845258142266a291c0a1140914160508a06841b028410640178142005a09dc0a1027514060508a5a89fb028440444fb81421c3a279c0a1223d13860508a5889b7028460944cf81424512266c0a11e1513260508ea28973028497444ab814228da24dc0a1228d125e0508872892b0284435448d8142219a242c0a11331098e050826288ff0284510447d81422972239c0a1132511b60508a5288d702844b3446381422852230c0a114ad116e050886088ab028448b4453814223ba226c0a1122510f60508a64886f02845334431814227ca216c0a11329107605089688833028450b441381422982203c0a114dd10160508a2e87ff028453443f5814225421f9c0a1132d0fb6050899e87d7028451a43e98142263a1f2c0a1141d0f660508a2c87af0284518432381420c8a1e9c0a113d50f1e05089f0877f02844fa43b9814227da1dac0a113f10dc605089e486ab02844b84345814225b2192c0a112dd0c7e050895c863b02844b5431981422582187c0a112b10c0e050897285fb028419242eb814229ea172c0a1143d0b560508a768553028453942a1814229aa147c0a113f90a260508a7884b7028453a405f814228ca029c05300be06ca0f3ce4b06f2393a0f2c0a103be078c139832482871be41bd814280a31a7c2a5402583ce079427180510049079e0f285fd262a138c27484ef09ba25040b541e5a62a00b40f2802d07b217f42b883d503ce4c5414780b105420aa41b8887f074e04bc021829304b60a22154c7af02d50a860168571262a02c433082a10a5605aa150c02d07aa4c540b588d724ce2bba147c66b016100b698a802c83cf028446a81e7088e0f5429741e791aa0a8401681e583ca2b2457981f503cd07961e8802d07b23cb4572828f03c90a8646a816b07fa15c446a816712921ebc00483a70dbe0b9415083fd0ae223548078aee85430a4c7e68b1d053b11d435042938986496a144cfcd1e9a1bba0bdc45902f63bfa13dcee90525073e1d0814c826f0d5426880ad06aa04dc74f84cd0e8212140e7425d875a0936805814c837b02844fd41b98b3606f20bbc5730c1504b60aa812c82b303a438b414d814205340a5890a829b028448580a112ca0934528814d145605dc0dc8158829b02844b2824d063227bc0508a51014205dc0ac8311148a13dc97080f71f462c2c526879b06aa249409a814d0272185c21d80a50816103426c83b506da02840bb81590622291427b8fa30f3a169442e8ebd135a29242fc883711e509360508965149e003c4f780a1149a02840bb8159049a0c444808a2a849b02840bb8159148a4a642f989110f361e8449287cb135a03dc41741778142055448541598142292a0a6c0a1148d034e33480d2828f00f4072412b8fb2088a073cd8506f63602069c21502560de40e440bf85362162045c82701cd01e60dd8a9d0161003e03c86af017e17043628ef902ee1464045862b0c5e034c8e086dd13a2045c00781df029a44640a3808f226e03040d7805d205612a20a6c0eb00f205dc05f85c11df21abc045862f01a6470428c86c50c56274400781170dba077c0a0815901ae412422480951d1605320acc0d300f205940bb80bf0b823be435786c5011618ac8e0862f01d6034403b886f0d2e05320a0c0a102b1003e08b816520ba003c12640d3814201e405f85c11df2034c16a88ef00f202fc2e08ef90771034e0bb81408117028403c86af017e17043628ef902ee0594075851910fa1c2c7f380d30ce619e418e86d90db6439c2a7808b02830d140dd408b8142052c2758289086205043d2808a845709ec8db41d38142260a05fc16500f23fcc431865d02ee0394050816500f23fcc431885f080e20c42a2865d0d5e1b24994817701d6074c52182a905d6001c00480bf02b20304115414d8142053425c816c849b0b6c9a08823150d05de03c86af02ca21943664079898612f425586af01d601e47e391c10dba4de40a6c0a102da0534509416d8142286a0a6c0a10dba053452f89f51fc225aa0a6c0a10d2a0fb420c8a1680f301e4042c2f9000901e603c814d010a142c17e40858142059403c814d080e130c07585cf053901e605080eb097a130c0b285a1063e05b430280850cbe01e414e408582ca218c042416d8986096425e831f02ca09340bb80eb097a130c31e801920c60a84050825d02da0efa0a6c0a102ca217c26186af01d60c3c0a686050c0e48ac313882b09d610c4045414d898603ac33990cf029a10a41a085e7024d0a7625e829d0606208c96881c8860712f40e48e7b0d2a0efa14ec303098603ac18790cf0b820a72187c0a104a622da181c0a1098612f412c830f0392398417a830282db028417a8a3102da28b21dfc0a105ea28ba1dcc1650296028495942ad8d321a5c0e18807106e062c15643998a1204ba132c0a104c90cbe050894f065e45720cac0a11319060e0ca818301750e3e28c80d30e0a3c64416438982ca0044004906304490e06276812e86ff028418e416d814e0a9c7ff407b80f605b4278437182ce05aa005c00b1ad90d8e005838086b7002c2ad43538016188206ec00b01b90cde0058336867f002c1ad42138016084a108c00b04210b1600582c4829b002c0a6413d801604f219ac00b0ac10cc6005833e865f002c7834321801619c2127c00b049d)))) (q (q (q (ReplayFast.packedGroup 6 0x2841128389097a116408a8171025a0f5c261801508ee1a5c3e183d9083e001414180930a060edc09380971e32032c58c400f801e0286284850b0265003e1f48085086a05bc0b283e5001e094409383eb0d6607e414683d30026044c25680a111610f4e0b283e507d60fa4359802326fa480491441f987d20214128800f024e10d40b783eb07ca1acc0b2812f044a07e49be413387d204b41eb84c307b24b74202400f8bd60fa409683d7098612dc0a583eb063203dc830879b0f4226b449287cb09a212ac5858133001e017c1e984250cb110d61f4808504a205cc072920b010a0fa412880e502e617741f584350712142c0da85c125e510d604283e904a205cc04780d70012004407285dd02ca0fac28484bd07ca08944dc8503036a11dc2e084348987130c1f582170592135c3c6868f1eb60f9226bc077010a09441f582170592135c1f28f5b036606d42bb8189030e10140b285090d2e04bc0498475106e140c0e783b70196025a26bc077010a09440b283eb0592137427484e309de08440b7882705b20f943598f5f020113161cd805e85ab0e2c16a438189b20e0223cc75508f24a1484e44c3825a0f5a25dc3ad03c50c9602f839b064910361b283db081912b601184572429125e007813a863710bc18d80d6891305040e744478282017a21ac19125e5100626b84e9025d0ed6007805e864b10cc1b2839c85ab0b441ce42af86ca1032150c45908a50a26164836502990926157868904f9017e0a582d5086a231c27c8fa30f3a169402f8ebd0541078e1b2840880bf287428484bd08b210d419288c709f23e8c3cd892505121abc24b8519076a476402f86dd022e0c5c9328e8b03c6092447f8311057223cc20080f108ae12a221ac28901d60b5207fc43501fd0f6e1ed80fe80eb01d407f4141828203fa03bc07701fd01be03780fe888b111c07f443b888a03fa217c42f01fd096621d80fe8197032c07f40d581aa03fa067c0cf01fd031e06380fe81a3034407f407380e603fa128c25101fd01b603680fe816b02d407f40b3816603fa061c0c301fd031606280fe8297052c07f41eb84b203fa014c1eb0051055616d8154865f0c1419740dd92920372104c5450411079636f81e488ab095c313444fa68602ea20acfc70911076625684f4805f0764017417f8a1605fa193c6b306d50b8e27b8414802f005c09d401f803e0c9a0f9c4d703e507e617181f888830284294437386e613121abc37306ad0d761b9835c874b0dcc2e6414d874a05321cec39d02990e7e1cf814c886710cc0a6438d871a05321a5c34b02990d3e1a7814c886b11040a643db886a05321c8c391029901d603a814c870b0e140a643a18b8605321cdc5bf029901de03b814c872b16c40a643938b5205321a8c35102990d361a6814c871716b40a64379871605321b4c39b02990d9e2dc814c866b0e540a642f987260532037c06f02990bb625d814c85b30da40a642d186ce0532164c4c30299084e89a86aa8217084c085409b81360b2214cc2ed05b108c611882d085130a2428e88c885130b541928165118e13e414486d30fca3e8c14c8a1d00be1e744d680650d6616942f580051d7a0be41508509097a23cc2928a410d920ab409342f185ae151c18b8e8e84cb09945e2421b89d613b404a81e281f703ec95042178b8a053209bc623026d035e06b80fe8407138c097413f827e0cd20f9c4e502f60f6a0f7cb9506ee0df45c941e99b7e36ec1bc8b9683bb0e840a681dd03d211545cf41e986ee0df45ce41dd874207740a640b983e60dec05c800503d207bc5ae41f383e6155456f8c2483e7086c0f981eb040507766fc8ba106f237ca0d4c1a9000905f6002817d074205345ca81dd042d0996739837b1cc107ee73f8bc706f639a20f8c00503e207ec1bc8d4903ba36ea0fdcad5000907c634e8004838307c40fd81c10405087e17881c11156087a0d4c1a9089e14320fdc1f1038207ec6fa426384c6096413241f1984a31240f8821a845b08bc11692d484eb31bc1148c80807b1adc01e801904ea027a195c32b0275156e5fd8bcd20462faa2aac1ef03ea348a2a9c0b1153a00722a8ca950409152e17a83ea8a931f141aa427784ae09da0f3c1e7177d151e08b81de83ef07dc0e7454596ca07ec5e04259810a0962106c50b004a1f7a09dc20d027513d627a89bc81571464055453b96ea328c1bd8caa81cf039c5c645399c2232cc62e8d8b006a126692f800088ab37c41bd8df888a712f47af8836843b370c7008c511b06000410e82459de21da412241a18d3e366c6e18dcf0342371a226c69f18a230bc62a8c5f0343195454b4027804e0004394871f02ea35ac0d08d8a87470e8c0a64449955a0d6a055c6dd022e02aa21fc43f0299032606480fe88074a141b1c0e50ade042218dc86d01fd0b761bf84c9013d053e62e8cb302463592069c0d3061105261d0836302990506224814c82130394907817280e301c40a640ff88aa0424075814108a6053c25a8109063641843ce85a50d76052407f81110a363af445384590a12115425e82dd1272100c75286db230212648cd86990fb1053e0a7844c86cb0d940a6452f804a181a0aac1c50386213a05ec155029e4d7c05e42b3856600ec58e40a1814244ea260c0a109810cae050832a82130284084433181420cc2295c0a11339) (ReplayFast.packedGroup 6 0x11442788101033616442f288af0d7d014619181ac804f006407a8fdd069615e4022835d0c0e1d5412981271236110c00c8013108605ec237802705d2052c28289ed06be137c1d782ab0c7e19da013c75504a60064036844501ad00662bc80451086058c112802706ba20dc1d880190c0e11141af4019808a15e44218163044a009c1ae88370206209c0bd8051003208140af86010416058c05980bd02ff21fc7c040bd80be025c10990d50fcd014602285791086058c112802706ba11bc41b810302f60f5406880510942129425380bd024e070c7c081198a96001205ec3b102c607f40af8119017a1412028c163008a15e44218225004e0d7441b83d500a2058c022857910860894013835d106e049c0e181c700be03bc237882702f60c6c220817f034218ec9cc866703961a1c24383868343017c416882b1ed63ed40e5405183fa057c05e814b0a09009e07f82b107761d54028820b040a180416081a1091e146424e8517029a2b245888aa9033618d401341a1808a15e44218163044a0d2c41382b100a2082c16080d7029603cc06c88cd0eaa05ec796820f0416180410283bb07ce0d943cb800502661c0479b86370672365c2e8898908720afc10e81a1089a022400087290e4a1cb43b687590f1206fc2138531062209bc4bb8e24858301dc3aa4051808a15e4421834b05620e243aa81f304463f6c1fe82c1042e014417242c184a20ad60938ec503f10ac63aa82530c0e10fc1d0867a8557088c06b86b51ebd088e0f983e1075e024a0c4c18703120474403822305560ad214fc14102990a2e0f5805e84af13340d6415982b205a20fbce111792009c62e41f1862e003a0f4c1e9039d07be0e781e9029207dc180832083d307bc0f4405584ae035c02a913d135607e40f8820484af446c2ea927503f106b61458133835a04ca0ecc5710c1906e61cd8433051106b60dc884082d327fc0ec818082cf05a40b38257001e0a2c0d681b985860b046d141ad82d2059c12b800f10820a2a0c5c5bb072a0dcc7da41458d3e2bba07cc2d1070a4752071c25302e2039204bc1f30a7a14d4306805f010211bc1a583bb268e025c2c4858f0b261f9c3cb820b0402079c7398c511ab206e46e14097810211bc9a381f30a7a14d4306805f06960eec04b85870b061e5c07c81e71b06038c73c412580ae3d7c06b40e39c02314400081250e51025e040846f03e60f44078845902ca038c413883703e614f429a860d0a5609440d981ad0186081404b40e382ca00441b780e30b1644d4254845705c9038e16985948103038c078850708b207cc29f853d0a6a05941ee91a3235a4aac23b84df075a20dc24982ed053e062c83481450562183431d82c50102082c17882e6858b1c1c162855113b20b6c57742c580da0a42158c1f30c0e198446d81ba828b41a48d681f302920ac4303866111b60512158c05f031b079c132418b8a7e062c0c68f2905890a7e0b291ad106e012428380e308ee0bb48d183dd075a36cc0f9853d0a6a0eec2c4858301f20a4c2c1860702a216ac549429381f2017c30681e71c02360c6288e79093200da0f3c4250836104a07cc66b07a5038e078850708b207cc29f853d0a6a059484b847108ea1ac41ee82d5235a4aac26f84ed106e0dbc02b832d01f2038c22b82930b060e3c19782fd03cd0a4e0f9853f212e1ac423886cc83e714fc29a81f30d42141c1fb83df08ea04ba0f9c3df03e60a74072808504a107ce149853f053a059429e85bb072a14d498a81f302de0d741fb835f05ca097c26f83b108de115c7da4293853e4c5414e816f03e6142c1fb83e104be137c1d882930562163c2c5858d05e611bc466921905c90bce0b284a901f2115c835825100a50ac614f829d03e6142c1fb83e109be0ec412f816503f2065c83482f305610a4e29e8535052622ba179c53d0a6a059443f82d38d7a0b9214fc535095a017c255850b07ee04bc169829f00320bcc18944ab853a0944072429d87be1d5408283f706be0a7412f42b1808614d42ca815709550a761d8853d03a21d5415882db05390ac602183b10a7e14f429a82b1109e3a3a256c1eb13d912ae168883706b900661ef801100320ec469f8664853b14fc29a8b1d053a2bba21cc2c9073a0d2c45f443586fe136c31e843881c7059407184571ea51016334858905fd07c62b9895e82fb05f40f881ce87d70b440a643e9857e0b3213cc01300b248c413c43e5839619cc02f43d9829a073c0d782ed1fc50f5e2c182fe87a70e9486a896304a10ede16b800e86430b0c007431985b2015c0a642fb840a069c0fc42cf85ea003a141c3a100bd0966932800e8407096402f41f98f72076e33a805e8267076c007411581ca0c842b382fe81eb111416740a186ca0f6c1cf409d89aa080a007c14b07d60fa426184b7025a0f5c0b283e50d66003c032807300da02842848115044a1a5c3e180e9019e02740cc91f505760c1407a810709960c6204ec09d02e626e428140a1801e033c1f4800f00da01cc0b280a1044a0fa4007807302ca01b441383eb07ca1acc0a5906301e6028422b845f003e038426781990a3222c40b9411587d64dd41f2400f87d60fa41f286b302ca0214128843502de003c00880a10712089417d811507623e0434b8475138504561f583e907ca021412882fb086a05bc007801102ca)) (q (ReplayFast.packedGroup 6 0x17402c8293137e3f72092c057039a017c1e08609032201c405e801902760e947ee8459097a049209dc87f0b0a172208dc50b07ba0eb427292ab025a017c03880bd0032073408d850f027614fc34690d50926128c03b839e8277062c2a7411b90fe16bc2dd8217200a121c11e40bd8a1604bc11a835b022e0fdc08d852f017a004414c40df9292298a054c2c905a900a6043802880eb0d7422c803e80af04b400c805700be09740e6850b078201c42b380bd03220544102819f01d2048403a833b069e0d2c1e883350722035c296820f01520b340b480590a82214a03ac01900ae017c1e08567017a06440a8819f00e209740e6814b0a160f748d692ab09ca179c15e813b038601bc03a837906d2008c07080df04623ed469e82fc8387052c06b8ac3041e08ac07982ed073d04ee0a8801900ae017c1e08567017a081412e814b00ee04ec88c81aa82a3006402b805f0782159c05e807104ba073428583bb02e600443c883dd25560e3c27284bf06ea13ec0fb40bd898e06ea02bc3a10cee054429784490c0d014e0e1800e807f010c297805f0ae2052c029835d1fba418c00b825d018201c400c80d7027600fa029c01102e6010c090852f00be0f442b881cd0a160d2c237805308ea071c0e18023016a02f4232836b139a01c402b82a101ad02d61b680b50811071e23a8043039a142c02980110242110479684b115dd06fe01283d10ae2024609080430036005c89a8090804b039498a8010803711140f5801b0a5e0094099c01101c9006e28588df07ba23fc0dd401781fe142c0e3801706b60f741ef91ad2556048427283ad04d22a3405b82d10b060e740e782c905da00ec03b806f0d36008c0708f2715dd005e1a7834b002e117c0798400802f081c2eb834d06960d3c89a80ff0266005c00d81bf03a218ec31b84bb01860faa0e8c207069644d41a7801700360d3412f8133038e142c36c86fd106a49fc7b541cb801e074c18383f4802f052c00b4133829604cc00bc4ef022e005c0e8413385f2081c164800507220d344be801107a20d2c1a781c7226a03fc285825f003608440648201039612ec0af83050a9a04cc2488ad0842344d44be80110bae05cc06b82cd10a6271c4e28aee840f03fc28583e107fa0fdc272820683a3071c89a80ff069a0d3c28581d1104e13bc1fb806f12fa004410880c909763de42a6858309220faa0e8c0ff03a20ff4103c1f304d1074689a834d06960d3c4be801b037e00441a5850b03960e2414c41cb81fe032406784bb01ea1c0431d41c781fe07349ae80c9097506fe6cb85830e02059c41541a185ea0012028c2bf0a9e20ac3458050832f095c00741918a161804379417f854a32920bdc11d0a4d053633c805e82830e4c02f40198cf2006209dc07701ad046e2b8856b03f104062b8810082332bbc23a8b1c822304bc3d886cf115d03e609d8d4480b703e40a080ff0022016a080c45920b2100207cc0d50022064407281730ae2177400a83570012010c28488f303a103d66a28c47193639542cf8bbe81233a2c1ae405b81aa03942b88108804f0a1c0e18155062e046a00cc7e700bd00462bc8045003200543aa80110416016c1d0838d00be43c40138071968a2c443268b5480b704b4008820b0032443c0b180450af2210c7f18053002a0bb43aa817b00b6144c8d884af0bb2024407a82d900e2040413e85470296003c1bf81ac81eb209c2934091a1e2017c04888271e36146c28287e681230bb416c80710196053202dc01100323f8c2bc8045002a0bb4421875502f6058c048805b0f26089410381410631024624e8077053d016e0908019002217fc1058163008a15e44218fe300a60054176875500b60504022857902f6058c0a683eb01ae0b641b28023012213c441580f880b7005403b40278af2011400a8fe310861d540bd8eb7074247fc78d8121238500463aa8251024e009c0b180450af2210c00c8fe300a6005400880a9016a0b6402d80f5072a0e841c68ec50782017a07ac0cb07b100462bc804500320054013875504a2035c0a0805f07b60e1419981270296058c4218fe300a605ec07a80950022008c08084348023058c0bd8579008a1d5442180191fc6005417680270296094409380d706660e141ed814101ea025428c8011038e3b3c112882d269e1b3c83583270231025628c8095022e0b7c15c40f582fe017a029c01301de0892013c0190af2011400a82c080331d5400c806d00a6097c2768717004e00640098579008a210c3aa816301ea06841af80ff04a20c6c1ae8111265e0462088c197024e09ac38b8011022218f438241118e2e004c774825f022209ac00b832306b1065e3ca81968343082c1ea80d6832f017c22886c1032e05fe31d81ca81eb0064029825f0222027438b817b01960fdc10280f50852046207ac05b001e3d7c26482790359014e00c8fdd069611d401380130af20114421875502f6058c090825100da0c6c02980d700ba016405e80f50c0205fa07ac579008a210c0bd835f03e6088c15a84df0d5a0e1a029c1630eaa09440368013008a0c6c7ee834b08de11d402f857902f60f541e680cb00a6128428c849d00c618ec0cd81ca80a701b4128812701ea13c42f281a10a7e0dbc254810100a6058c2dd82e48343017c0b1882b1d863e0486a81ca81eb058c253849f0946) (ReplayFast.packedGroup 6 0x179c7e48ea880af0c142f58cb905ae13f4259851f001d010631d8016804b009400080d501a200240d94025860a052c01282d70395009600f83050002016c2178445040a054c1a080410bce3aa405b8f26803f000402d814b01aa0344004842f088a03fc07281730c02182400f80190396000406a81cd105a0c144e840198c76006200fc305039a06bc7e4889b0033017c00bc4fb1b71002e1fa92fb090900260a5850b0002021402d844500be10ec217801702c615b400480cb0032049c1f1815320220fec27284df075e179c02084bf04ce007c28a800b0c8e20146c5400b824e052c005829b004a1b0401f82bd066100fe0aa809e804b383c644823f1ae5007e1dc8311061d006600080cb01a2021400b814b0a16111465c815f003204bc0128de30a1604bc020815f0c020f3c2b681630336238405581e50616221c43c801f08ae161c031817a804b010465c816300b6378c0cd80250082058c0708ee9119a008c248909c804b003c16e81ac803304840898117000a09ec05f40178002035400080d10196005c000808500b610bc0b980e5139a00942228567039a03fc0d5858921aa225400c40259aca053c2b28e6a803313ec02f401780020214065842f02e603944e6856701fe0eec08a84050af614e400b8d7518ea08bc0e94017802e322c11481d2802f08fc0e9400981aa0002003c1c5001d000600381eb00be142c0008009002e3f6c0968019004a09441f8841b084a269a012c2850a160f841ef88ff154604f498a83128033142c00b83e107be002400381eb0ad607cc17f8251034a23fc08240178012000400381eb00be090c1dd85eb002e00642cb933b004a04b406492bb00ae0644128820105fe150c2c487cf1476060462e8cb31b9a00fc6c54057898e05aa012c007001e0094128802985ee0012012c0070032005c004800103d6017c0a582ff0b0e1e5c096801a8033005c004800703d6017c0a5850b004a139426f84ed075a254c0968251003600941e88019000e13b4272801703d6142c26f8953040213ac0f78251070203241d783b1000209542a380291046151c07081ef0492063c02b854f109a065202bc5951b5e14aa014c50b010220dc0c7812b092211da012c0170012000400381eb00be052c28583dd025a032495d808503220944100815f004a040c021812106ba11bc0b288c50052261c0b2850b07ba11bc22c885302ae119404b40298036017a012c7170037003c2608413068a1a8c1dc4019819e001a00bc0070a1615c42b985670c120f7447f80cf02f900260038009069a0f7c2b380cf039d0026004850b07c20f7c1a580070702005c1a783b107ee0ff40f980f31fba03840ef80df04a2064c00483df000e09441fb83fd0a160f841a58381002e09541a783af076200040a5829d01e63f7413b8a3b05fa14ac359801e802f0f7c2f3808500220412004c12d0002001c0f5814b0a160eec00483dd2556139426f84ed075e254c1058017065613340b383971c9600e407c4017800e07ac285812d00120f7427284ed09be254c1288201075e4aac000814b04aa0e3c0f28093015214aa004c3d1000e07ac2858009022e005c263860d0bb24c5403d40178a16001c0f5800104ba0d3c1a58009022e0324067812f06760eec10080e9002e1b740b48c5d1966112c5e44017a0be151a004c1a1001d000600381eb002e001c0f5850b00023f6c1d685d7126e094405a913d040204b41dd80c900be015c21284848003001c0f5850b26ba02dc546812d0002160c7bd85e10a9d000600380cf0012001c0f580b700be0eec0028019178a39cc628859b000225f40ce4001802200041b08d588033001c0f581e700bd002600381eb016e017c1ef897d0402153406480cf04a207a413280e70a76106c1198984800f142c09680070036017c012835b07ba4aac09084e5075a005c13485830012030c0c64009804a0d6c28583dd075a001c00d84e502424aac134858f002e04b4004801900be0eec014820503ce015a014c02506b6142c1ee83ad000e006c2728121255609a42c5863b0e0e00a40b980070036142c01283dd09ca0d6c09092ab04d20eb4546800900321824738835b01021a84577405d9472381a02cc583034e0bfa02bcd8318a2370c653803fa0960002012c0070036002400c85d7002205cc0cf80070036002400c8025037d00a6003801b0012006430491ad076208d4048802589ce00fa004c0190bae00240ec91ac803300941ef4009938203740b940078a1602f40908007003a02c40dd81b1041a236a003c0bd0032017c00383c1001246b4304807500ad00663038676800f064405e805f078218240038011040a010401482910022017c1e0860900e2064405e8019039a01b406b8fdd00ba016404089bf21aa015a014c0bd0082073441b8291119a49fc08d400780be0f0430480bd0032052c02b800700520bfc2c387970182035c01d807e8053073405e8299000e20dc0b9805f078218240388191024200640a5850b005216bc1d38fd11f323cb406080d70076008c93f80e1023500a60e6812d017a0a64003883700ae017c1e08609032228ec00c814b077643542bd85870b121e5c06081e70a72329c6288d591c0200a40ac400782e6015c096805f078218240388191017a00640e6814b0776001c0098049024a01b406b831b2232))) (q (q (ReplayFast.packedGroup 6 0x14ac0a890b3039a05cc04b801903022c7415d8fdd001a1d4a027c0290516007400780250026073428480f5013600ec0778053040a055422b809d02a21caa01ec1f102c5004e0ca800f0296004c00e80d1051600a40368073004a0bf400d81cd023e00f4102815f017a03d201ec05701460532009c3b505c9003e000800f009e007414580e50022051c068814b007a01fc00980b507024a1456e83c30a0100f6007801d00520a2c0938053028e0394068805f039a01b4071819905f6008c03a8063012604f401e82fc801f013c00e80290516049c02980e5028e03440e680510296015403780e303320bec30b8847083210f4359800e80df014402a806f0f3e34d2037c05100aa0344032828b0efe10b442383830c2e165c0ed4055800211ac1e3846d015a0ea2027c01d00520a2c0938053028e039406180d100be0734028806f00ee02fc011804f00f2052c02a8095000211cc27b8fef0f361e1408340958002117c07d81791e4e04a40fc8535012a18fa083c31f06e210640568275151d013e03b801d05160394008804f0a5501e600080510a3a13ca00ec01d0516000403c40d38ada093c0cd800e8087004407281730022006c083804322ca034a083c001004a4a5c0aa8118813b0a2c0e68029013a05ca059c0ef0289027600d80b300760274069c26b0702057437d40b380a6009422b815515de2c74340869f01de1caa040c4bd08f1017e0038081024d0076145801c80a3052c02f8051025a0aa202fc12d068901460968051076a096a028c001005204b400d83b901ee0a2c18681370da6104c101805f0a221fac3f7873b0e864b5405280b307fe116428484bd0732014425b84c506ca013c1a88110816704b41dc830d0da604dc209805f1076144202fc0010406118413080290d4a1204069861701660ffc02f810709b2102c05292d51d2a1cfa02fc20301ee0a2c074810f014a030c96a861900bd043e07480510e721032059c509020e03bc05980f1212102ce22c85170166114a083c01b025d034e24082030da600a400d80f705161bdc09a87ef0e6e1e2c3a192d5014a3af41ff8509025e0146074810700ca035a027c2c9064900a6096814b009e0d149698083009e0a2c0a580290fc60bd427c86d506aa1bb437585eb0d1e0394008883902ad013e145814b025a014406980c30daa476439f876f05ea0c1c08782cb036e05cc0b08349009d034e18783b9021e034a028c14b00a20c3c09680510772043c0a5805101a71dd40c981bc80a304b40a581ad068a052c36a82f5051600a40d481cd021e0c1c8b88d5b0e7e09b43b782cb036e049c0c18081004a034c03d814100a2065a0d6c2f5005206bc0d641b1898a06320d7c1af0daa0a2c0d4814b096a103c1f78156835f052c0c992fa8353016c00881a8835b052c4808354835736246c083c9181506a61f480d6830706340698126827f3d6c00686fa8133000409f8099221e060a01fc64104cd003e01f800e834b19041eb40598c8201620cbc2bf032d009e013800e812b025400741898312003a0cfc2bf059d0676320914e80bf06e402f419380be0afc24b41918436003a0c7c2f1001d038e071805e831b122402f418b8a8e003a0c0c2b3001d05f6320840282f719041b1415582aa003a084c6410211034e069805e82ef0ab4007416b83ca003a0b4c64102ed059e19b800e82cb190411d416380be115400740fb81f6003a0afc30b001d0566320898082af0afc29141538906003a0a8c88900bd033632080cc829f4cd40074143900e003a085c10b001d04f613b800e823f047c007409b8136003a09dc813001d04ae163800e80c3190403041258c82138208ec64126e50236320808c8237190479b41178c82473208ac6411e35044e426800e82071dcc02f40ff8c824bca07cc27f001d03d6479800e81cf190490640df8c8241f206ec641095d03063208512817f047400740bd8482003a05cc239001d02de7d4800e81633f1c00740ab8c823df2054c3a7001d027e3208fc8812f0b8400740918dba003a040c5ff00bd01ee32e805e80eb18bc02f40718b82017a031c62d00bd015e2d5805e8083169c02f40358c8218e2012c60500bd007e334805e8037045c007401985b6003a00bc273001d002e138800e80132db463f837b19050006005800101aa034400480ff000a005c072824707aa02e200bc001088a03540688005001203fc00b801907aa32e40a14019802e06a41bd93150381005e19f8cb9043d002e000801f0032032c068800901ea000406a801f01a200240da80010032052c21d80170016003a00bc001032a006c02d80d10012111402f842f01fe0c5c00b401b8002035400f817301a20024222842f1f9206bc0ca800101aa002400f80d1085e05cc2228fc9035e052c02f843b01fe18ec012831700350096000800901a2006400f80cb01e9007e00080d5003e049c02d834101fe111400480d101960ebc02f842f004a18e47e4857b03f614ec073804106520a5401a925f22c101067038df7185e092c5d240258002035400f800907c9007e000801f0e2e009414680aa804b000402d80d10012111402f842f008203fa00fc00100b6034400480ff059e0c2200cc00100b6052c0688009085e111407f843b0822007c00c8057000203fc222842f0012034406a805b003200941828341024e) (ReplayFast.packedGroup 6 0x9e70080990012035c73b812701ca041c031808f002239cc06683c3082a013a004c0d1019e02647008c51001203940838e770022018c7308e73077a15b402c40098012030c65340098392002414b8d58801331447008099002215447308dc322c208841224003804e034405f802700b600242a882010196000c077802906f608641528ca08053009c05f82010196154407780090062075a001c0bf000601a4004802700b6032c014855104020f6c036802b03ae03bc018c2a516e500ae2ac926d00561d34390807500d601345e740298b2e2dc464f8ca917a60c542ce40278bba165c0188029001202fc1008551004e165c01a814901de2f141528624806b177403e4031801202fc2a88201004e030c0ff80ef02fd00260138009005b154405f820101de0bba004c0d1017e1544004802d00b62e2c1bd8d4e805b00242a885dd004e2f141bd807d1a8d00262ee8597001200a603e81ce8013000c05f855100b60f6c065800900da00a45b58b8316ba2dfc019909b1e8500a62cb8c9918d63d9438d871d1e3a1c9c7a1855a801301a46a68b8918d22ffc0198708800702fc2a882011a5a02fc0018201004e309c00480d116c1002605f82010006009c613805b184a0dec87a804b01962f42001c0bf0bba08042cb802d005202fc01880bf0402016c0438003019631fa001c0870006165c05f8201005a016c01a80cb001100d605f820121ea032c5b6402d817e08042a880ef0ab202fc09180bf0402009c01681d5018e0782016c027017e080401680d1190100b605f8201018e0a946ff4027806a00e401380bf0402177403e8df6805301f40ee4027806a00e401480271bea00b40994027807200b40fe8029004e31246a58559008a03140918c9c808b00a42088597017a2f02013c02d04a200e40fe8027005201145fe80cf16ce158c024804d227a3022022c02d008a021c03780318ab200c2037c045019e00b40fe8029170e0df4349876a808b00b40fe8029008a03246334045805202ec15182a5019231840378cae804f009c01484111cca037405d82a3054a33fc0378e84805b011401480bb007210442cb8263005a31240fa8d4b0346082405ec37d039d011601c80350052104405e8df511ca03942bc804511aa035c00a8076807300d401484110072042c08680bd11ca32141a38c2a821b165c19d841106ee073c085807704c5042e2cb833b08220ddc0e780cf007200a401a855706ee08dc6154039817e15441008377006a30bc69683c5007101f62b8805680eb056c018403f8ae201f403a824c801700fc0054109834a002a02cc059001504061f8800a8003000408041078782002a00ac0010029040e0058001033903fe000835681fb00040c840fb801600040be40ef801600040bd40e788f6002a071c00b0002042206fc00b000205a206ec3f900150366194800a81a707b400540cd82ca002a060c00b0002056205fc001019a002a05ec7ad001502d6000850081674b8400540ad8916002a030c061001502ae0058001024902a671c800a8147002c000811c813f1964005409d8a66002a046c08d0015026e08d800a812f002c0008116812b002c00081148127000407f800a8117002c00080e6810303f4005407f8016000406f407d81ba002a03dc0010182002a03ccfe9001501d60058001225101ce1a1800a80e302ac005406f80021b3a036c09f001501a6325800a80cf187c00540638ca2002a02fc647001501762f9800a80af00047a0800a80ab000423e4053800211ca028c00108d5013e0008462808f000423040438002116a020c417001500f6210800a806b195400540298c9e002a013c64900150096211800a804700d4005401f8cae002a00ec4250015006632d800a802f00041e3400fa0ba062a006c0010aa606ea005c00b02960c7c000828b001a005c06b80a5001e0ed4005805108c611fc8df879b124a126c96a40178002014400783b50016080c2238463083211fc423862306e1003e172800b801a002c007852b0002007400880510362020425988570a421e742d2801325ba0fca009c00108b9003e00e800b02de05c4014828b039a003c35d8026801f0074005816f02e200a400d814b001a0a2c0e68013024e05542278017001e050a00bc001003a05bc0b880290516049c0aa8053021600440a5800d039a014433e814f02261adc182868f01a64df40c68023011612cc06c80e901de1eec42b8a55080e0c7424684950bee17bc15b87750f8e1aa4086806900cd004e0b78171040a05ac081800f8312015c0d9400b801a0a2c014801d00a203942f58025007a003c0da80710015003e000847307da46fc36989ac80170004014805105160074072800b02e6014c0e6800d0a02003c011801f00ae035c0218103008e044c078869e801f4e0c0c3801f00f60a0c20f8bc51c0239e403e8d828017006c07d800b01650036000801d001e0094006807300ee00541458013018603440288017013a14040d3819900ba107c7398ca72202360a00bc01d001e0094006807300a201b4014828b002600f400d814b039a00641828017030a040a00bc5eb02d6044c0a98017040a1a3c58e80e90f7618542034019804a0614054812b02790036014828b003a003c00981cd001a42cc09d8103009e02743018041027d0036014828b003a003c00981cd009e)) (q (ReplayFast.packedGroup 5 0xc0c07484f70f8e019400b800b001a0b241ed803f0141005e0098005086e052c18191bf0f361e14040828e802b0b24011400b8026002c06a8078801b004c096802e800b004c378812d02960014208803d004a01041548261068a104c16480f70772019c054830d0fb6017427f86d30dce4bb434787ef0e8604e405282af03c6023404d83b310fe153c1c586c4800b00540068015025a00240a58035000a005c01040158026001409680350592002402e801d08260f6c050803f1ced00360968009006a00140598017003a10c2002c12d029600cc0188005033e004c096800d0a1203d4078814b006a017427f86d3002a1a3c37387db0fc63e5c04190e5068a01cc1dc4015897a142441c86c7233e005201ac02f002500c618e83ff01ce0efa006c03101aa0032019c0ed00260cf40a5812d08ce25543c5834501520ee2008c01101fe14d42b58571020a01c40804031817e02ac73b402790d20e8a010c41d003b004c36984ff00ba0b241d580d3015a165c3c087db07961b9c19d868f1b5e0e8a00bc01305920f6c050803f00f1004e027812d003a034400b801d0206145c02384f91f461e742d28043010a004c02d8509016a035425e918d107200e4090802701f605dc093401d808e005c00e8053010a09440104017802e01dc0294017825a011c27c814b00a23e8c3ce85a5016a00c401980170036010c28c8259006e18cc144801309a60d9c0b34033808e13e40a580511f461e6c4928032806304b4023814b09f201447d1879d0b4a10441ed8035006200da01cc04709f23e8c3ce87dd0b4a3e34009868f213900de28c801b012207c407e8e8b002500d609680470296014400bc0550166005a019d1d9002d00c63e28016805f0aa4018802f004a13fc0988549037900c617280b105d600bc8df879b015206f2017c14b06a900b603d8201031d00ae1ed824c804702841d182d1004500a62b78056804f028c03d86028017003409380e5002211a41e1802701b23134734856d00be39ac06d80af0016328c39883e707b6021c3b5804b02121c940cd872f050206aa013c02700ba316a013c00d01ca004421583c308d200cc1e480270196034465887310ed6012c39487150e3e00a40fd806a80532d442b6802900c23622014c03702ea0424743402787920034072801107860d4c234812701a21cc4013800d01ca00441e180d10e620f2423481271cfe0f940fd83db00da362406585c7044e32c2013c56d0336113c6c4829b1e6a3a2474386851139008600480d718a202647008027004200b40b94021978a00442a88dc3011200bc39487250e2a1d6401090391b0639e49198265039d) (q (ReplayFast.packedGroup 4 0x6c006800b017e000404886af0006002400381f104b202e41db807f01f200b407085510ace15c441c80f3007606d41f992dd0029001e0058001000602fc048800701be024c016808b238a0652003c00b00f6000c05f80010122001c0c74009812202fc0148097000e07c400740038026006c005812f0a1213dc004932d0f421f2c00080910bd600940068017077e0044182809f210a0edc00186170139004600d800b025e14240048017029617ac0084017a5ba004a008c01309ee4cb4469831c8013002c0048093001a0b2400086af00521b2a004c013001a0b2400580bf00021abc0488519003614dc2eb800701f2176c05b818b060a3a2c004802b237e1e6c492801104a20fd425c92d480231abc07193410d950026009800d042e165c00086af0016175c05b85eb004a46fc3cd87a1124a1f2c00c801f07ea08b40e9400180260094006800500220004004821707d9002600682c90012009a000c0130022002c05f85eb004a006c002833b00b60004203903d0f3a00fc3c182e3086d000605f805b0ae200042848b45012900460098017001602fc012801b003a016c1cc8010803b004c00b800d000a463c2038fff067a029c1538214802f004c005801b001a00140748129002e46fc28b879d0b4a007423380c1080d007600980050296) (ReplayFast.packedGroup 1 0x6840008005000e02c400140078002003400380eb02d9001e0008005000704b412d40018026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29168 : (runProg 6 (evenMask 217) (s29168,get4 s29168 0) p29168).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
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
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h26 h28 h62 h64 h70 h76 h78 h80 h87 h90 h126 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u92 := (R u28 Z1413 28)
  have u27 := (R u28 (R u26 (R u12 Z1416 12) 26) 28)
  have u32 := (R u28 (R u26 (R u12 Z1425 12) 26) 28)
  have u20 := (R u28 (R u26 (R u12 Z1427 12) 26) 28)
  have u60 := (R u28 (R u26 (R u12 Z1429 12) 26) 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29168 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4016 u8 8),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1125,(R Z5567 u87 87),Z1125,Z1125⟩,⟨Z2034,(R Z6944 u70 70),Z2034,Z2034⟩,⟨Z2770,(R (R Z7677 u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨(R Z192 u76 76),(R Z4588 u32 32),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1306,Z5798,Z1306,Z1306⟩,⟨(R u43 Z2213 43),Z7112,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2921 113),(R (R Z7847 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4853 u8 8),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u78 Z1559 78),(R (R Z6448 u64 64) u128 128),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2356 109),Z7288,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3252⟩,⟨⟨(R (R Z958 u20 20) u27 27),(R (R Z5329 u20 20) u87 87),(R (R Z958 u20 20) u27 27),(R (R Z958 u20 20) u27 27)⟩,⟨Z1859,Z6781,Z1859,Z1859⟩,⟨(R u49 Z2588 49),(R (R Z7551 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4224,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1151,(R (R Z5671 u27 27) u32 32),Z1151,Z1151⟩,⟨Z2061,(R Z6971 u70 70),Z2061,Z2061⟩,⟨Z2797,(R (R Z7729 u64 64) u128 128),Z2797,Z2797⟩⟩,⟨⟨(R Z272 u14 14),(R Z4773 u8 8),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u28 (R u26 Z1323 26) 28),Z5964,(R u28 (R u26 Z1323 26) 28),(R u28 (R u26 Z1323 26) 28)⟩,⟨(R u107 Z2237 107),Z7156,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R Z4872 u8 8),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1621,(R (R Z6530 u64 64) u128 128),Z1621,Z1621⟩,⟨(R (R Z2458 u16 16) u64 64),Z7425,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3357⟩,⟨⟨Z1025,(R Z5382 u20 20),Z1025,Z1025⟩,⟨Z1886,Z6824,Z1886,Z1886⟩,⟨(R Z2651 u20 20),Z7586,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4388 u87 87),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1168,(R Z5744 u60 60),Z1168,Z1168⟩,⟨Z2088,(R (R (R Z7008 u64 64) u70 70) u128 128),Z2088,Z2088⟩,⟨Z2840,(R (R Z7793 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4794 u8 8) u20 20),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1467,(R Z6086 u70 70),Z1467,Z1467⟩,⟨(R u107 Z2274 107),Z7200,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3080⟩,⟨⟨(R u80 Z756 80),(R Z4894 u8 8),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1746,Z6646,Z1746,Z1746⟩,⟨(R u113 Z2513 113),(R (R Z7460 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3464⟩,⟨⟨Z1068,(R Z5461 u60 60),Z1068,Z1068⟩,⟨Z1953,Z6865,Z1953,Z1953⟩,⟨Z2672,Z7619,Z2672,Z2672⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4558 u32 32),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1247,(R Z5769 u32 32),Z1247,Z1247⟩,⟨Z2155,Z7049,Z2155,Z2155⟩,⟨Z2870,(R (R Z7822 u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4815 u8 8) u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1507,Z6304,Z1507,Z1507⟩,⟨(R u109 Z2320 109),Z7233,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5258 u32 32),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1784,(R Z6719 u70 70),Z1784,Z1784⟩,⟨(R u49 Z2530 49),Z7484,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3525⟩,⟨⟨Z1102,Z5495,Z1102,Z1102⟩,⟨(R Z1993 u70 70),(R Z6910 u70 70),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u113 Z2719 113),Z7656,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4032 u8 8),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1132,(R (R Z5578 u60 60) u87 87),Z1132,Z1132⟩,⟨Z2044,(R Z6955 u70 70),Z2044,Z2044⟩,⟨Z2779,Z7682,Z2779,Z2779⟩⟩,⟨⟨(R u1 Z200 1),Z4620,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u28 (R u26 Z1311 26) 28),Z5828,(R u28 (R u26 Z1311 26) 28),(R u28 (R u26 Z1311 26) 28)⟩,⟨(R u43 Z2224 43),Z7116,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2934 113),(R (R Z7851 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z618,(R Z4858 u8 8),Z618,Z618⟩,⟨Z1587,Z6478,Z1587,Z1587⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z7410 u64 64) u128 128),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R Z3261 u128 128)⟩,⟨⟨Z971,(R (R (R Z5337 u20 20) u60 60) u87 87),Z971,Z971⟩,⟨Z1870,Z6790,Z1870,Z1870⟩,⟨(R u113 Z2605 113),(R (R Z7563 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4274 u20 20) u32 32),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1155,(R (R Z5699 u27 27) u60 60),Z1155,Z1155⟩,⟨Z2076,(R Z6977 u70 70),Z2076,Z2076⟩,⟨Z2816,Z7776,Z2816,Z2816⟩⟩,⟨⟨Z317,(R Z4779 u8 8),Z317,Z317⟩,⟨(R u26 Z1327 26),(R (R Z6028 u64 64) u128 128),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2241 107),Z7164,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u43 Z3016 43)⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4878 u8 8),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1653,Z6582,Z1653,Z1653⟩,⟨(R Z2482 u128 128),Z7430,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3375⟩,⟨⟨Z1034,(R Z5399 u20 20),Z1034,Z1034⟩,⟨Z1890,Z6834,Z1890,Z1890⟩,⟨Z2660,Z7600,Z2660,Z2660⟩,Z3765⟩⟩,⟨⟨⟨Z88,(R Z4408 u87 87),Z88,Z88⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z5755 u32 32),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2094,(R Z7018 u70 70),Z2094,Z2094⟩,⟨Z2846,Z7798,Z2846,Z2846⟩⟩,⟨⟨(R u80 Z387 80),(R (R Z4801 u8 8) u27 27),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1489,(R (R (R Z6100 u64 64) u70 70) u128 128),Z1489,Z1489⟩,⟨(R u45 Z2300 45),Z7216,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨Z776,(R Z4900 u8 8),Z776,Z776⟩,⟨Z1756,Z6676,Z1756,Z1756⟩,⟨(R u113 Z2517 113),Z7469,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3489⟩,⟨⟨(R Z1089 u87 87),(R Z5466 u32 32),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1962,(R (R Z6882 u64 64) u128 128),Z1962,Z1962⟩,⟨Z2676,Z7628,Z2676,Z2676⟩,Z3826⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4566 u32 32),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R Z1251 u87 87),(R Z5774 u32 32),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2178,Z7079,Z2178,Z2178⟩,⟨Z2878,(R (R Z7829 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z459,(R (R (R Z4823 u8 8) u60 60) u87 87),Z459,Z459⟩,⟨Z1514,Z6320,Z1514,Z1514⟩,⟨(R u109 Z2324 109),Z7244,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R (R u62 Z3180 62) u64 64)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5270 u32 32),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1819 107),(R (R (R Z6730 u64 64) u70 70) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2550 113),Z7492,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3550⟩,⟨⟨Z1106,(R (R Z5527 u27 27) u87 87),Z1106,Z1106⟩,⟨Z2006,(R (R (R Z6916 u64 64) u70 70) u128 128),Z2006,Z2006⟩,⟨Z2731,Z7662,Z2731,Z2731⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4040 u8 8) u60 60),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1142 u70 70),(R Z5657 u27 27),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z2049,(R Z6962 u70 70),Z2049,Z2049⟩,⟨(R Z2784 u126 126),(R (R Z7686 u64 64) u128 128),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u65 Z233 65),Z4672,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1315 26),Z5843,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2228 107),Z7138,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u62 (R u26 Z2953 26) 62)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4862 u8 8) u32 32),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1602,(R (R Z6492 u64 64) u128 128),Z1602,Z1602⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7415,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3319⟩,⟨⟨(R Z984 u87 87),(R Z5372 u20 20),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1877,Z6807,Z1877,Z1877⟩,⟨(R u113 Z2616 113),Z7569,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4330 u32 32),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1159,(R Z5712 u32 32),Z1159,Z1159⟩,⟨Z2080,(R Z6988 u70 70),Z2080,Z2080⟩,⟨Z2827,Z7783,Z2827,Z2827⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4784 u8 8) u20 20),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1403,(R Z6044 u70 70),Z1403,Z1403⟩,⟨(R u43 (R u12 Z2246 12) 43),(R (R Z7169 u64 64) u128 128),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,(R u107 Z3033 107)⟩,⟨⟨Z724,(R Z4883 u8 8),Z724,Z724⟩,⟨(R (R Z1673 u92 92) u128 128),Z6594,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u49 Z2499 49),Z7440,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3384⟩,⟨⟨(R Z1039 u92 92),(R (R Z5416 u20 20) u60 60),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u109 Z1925 109),Z6849,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2664,(R (R Z7604 u64 64) u128 128),Z2664,Z2664⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4484 u27 27),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1239,(R Z5760 u32 32),Z1239,Z1239⟩,⟨Z2099,(R (R (R Z7026 u64 64) u70 70) u128 128),Z2099,Z2099⟩,⟨Z2853,Z7808,Z2853,Z2853⟩⟩,⟨⟨(R u80 Z397 80),(R Z4805 u8 8),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1497,Z6208,Z1497,Z1497⟩,⟨(R u45 Z2311 45),Z7222,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3105⟩,⟨⟨(R u80 Z811 80),(R (R Z5198 u20 20) u32 32),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1771,(R (R Z6700 u64 64) u128 128),Z1771,Z1771⟩,⟨Z2522,Z7474,Z2522,Z2522⟩,Z3498⟩,⟨⟨(R Z1094 u87 87),(R (R Z5470 u32 32) u60 60),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1975,(R Z6889 u70 70),Z1975,Z1975⟩,⟨(R u49 Z2682 49),Z7639,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3854⟩⟩,⟨⟨⟨Z177,(R Z4572 u32 32),Z177,Z177⟩,⟨Z1292,(R Z5779 u32 32),Z1292,Z1292⟩,⟨Z2197,Z7091,Z2197,Z2197⟩,⟨(R Z2887 u128 128),Z7834,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4842 u8 8) u27 27),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1518,(R (R Z6346 u64 64) u128 128),Z1518,Z1518⟩,⟨(R u109 Z2328 109),(R (R Z7264 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3211⟩,⟨⟨Z922,(R (R Z5274 u32 32) u60 60),Z922,Z922⟩,⟨Z1833,Z6745,Z1833,Z1833⟩,⟨(R u113 Z2554 113),Z7509,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3595⟩,⟨⟨Z1110,(R (R Z5543 u32 32) u87 87),Z1110,Z1110⟩,⟨Z2020,(R Z6935 u70 70),Z2020,Z2020⟩,⟨(R u62 Z2745 62),Z7667,(R u62 Z2745 62),(R u62 Z2745 62)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4212,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1146 u70 70),(R (R Z5666 u27 27) u32 32),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2054,(R Z6966 u70 70),Z2054,Z2054⟩,⟨Z2790,(R (R Z7717 u64 64) u128 128),Z2790,Z2790⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R (R Z4768 u8 8) u20 20),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R u28 (R u26 Z1319 26) 28),Z5859,(R u28 (R u26 Z1319 26) 28),(R u28 (R u26 Z1319 26) 28)⟩,⟨(R u107 Z2233 107),Z7149,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2986⟩,⟨⟨(R u109 Z659 109),(R (R Z4867 u8 8) u32 32),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1614,Z6512,Z1614,Z1614⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7419,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3328⟩,⟨⟨Z1018,(R (R Z5377 u20 20) u32 32),Z1018,Z1018⟩,⟨Z1882,(R (R Z6817 u64 64) u128 128),Z1882,Z1882⟩,⟨Z2634,Z7576,Z2634,Z2634⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4356,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1164,Z5720,Z1164,Z1164⟩,⟨Z2084,(R Z7003 u70 70),Z2084,Z2084⟩,⟨(R Z2836 u87 87),Z7787,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z4790 u8 8) u20 20),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R Z1409 u92 92),(R Z6058 u70 70),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2269 107),Z7191,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z749 u16 16),(R Z4889 u8 8),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6600 u64 64) u128 128),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2508 113),Z7455,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3433⟩,⟨⟨Z1044,(R (R Z5428 u60 60) u87 87),Z1044,Z1044⟩,⟨Z1939,Z6856,Z1939,Z1939⟩,⟨Z2668,Z7612,Z2668,Z2668⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4540,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1243,(R Z5764 u32 32),Z1243,Z1243⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7032 u70 70),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2864 u64 64),(R (R Z7814 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z406,(R Z4809 u8 8),Z406,Z406⟩,⟨Z1501,(R (R Z6230 u64 64) u128 128),Z1501,Z1501⟩,⟨(R u109 Z2315 109),Z7227,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R (R Z5225 u32 32) u87 87),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨Z1779,(R (R Z6712 u64 64) u128 128),Z1779,Z1779⟩,⟨(R u49 Z2526 49),(R (R Z7478 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3517⟩,⟨⟨Z1098,Z5483,Z1098,Z1098⟩,⟨Z1986,(R Z6904 u70 70),Z1986,Z1986⟩,⟨(R u113 Z2712 113),Z7652,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3868⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4578 u32 32) u60 60),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1301 u90 90),(R Z5785 u32 32),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2203,Z7104,Z2203,Z2203⟩,⟨(R Z2891 u128 128),(R (R Z7841 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u107 Z551 107),(R (R (R Z4846 u8 8) u27 27) u60 60),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u62 (R u26 Z1537 26) 62),Z6394,(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z7282 u64 64) u128 128),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,(R Z3236 u64 64)⟩,⟨⟨(R Z933 u90 90),Z5303,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1850,Z6752,Z1850,Z1850⟩,⟨(R u113 Z2558 113),Z7536,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3635⟩,⟨⟨Z1114,(R (R Z5547 u32 32) u87 87),Z1114,Z1114⟩,⟨Z2025,(R Z6940 u70 70),Z2025,Z2025⟩,⟨(R u62 Z2754 62),Z7673,(R u62 Z2754 62),(R u62 Z2754 62)⟩,(R (R Z4002 u8 8) u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4020 u8 8),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1126,(R Z5573 u87 87),Z1126,Z1126⟩,⟨Z2035,(R (R (R Z6945 u64 64) u70 70) u128 128),Z2035,Z2035⟩,⟨Z2772,Z7678,Z2772,Z2772⟩⟩,⟨⟨(R Z193 u76 76),Z4592,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u28 (R u26 Z1308 26) 28),Z5803,(R u28 (R u26 Z1308 26) 28),(R u28 (R u26 Z1308 26) 28)⟩,⟨(R u43 Z2214 43),Z7113,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2924 113),(R (R Z7848 u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4854 u8 8),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R (R Z1567 u90 90) u126 126),Z6452,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u109 Z2357 109),(R (R Z7289 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3255⟩,⟨⟨(R Z959 u20 20),(R (R (R Z5330 u20 20) u32 32) u87 87),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1862,Z6786,Z1862,Z1862⟩,⟨(R u113 Z2602 113),(R (R Z7556 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4240,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1152,(R Z5672 u27 27),Z1152,Z1152⟩,⟨Z2063,(R Z6973 u70 70),Z2063,Z2063⟩,⟨Z2807,(R (R Z7731 u64 64) u128 128),Z2807,Z2807⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R (R Z4774 u8 8) u32 32),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R u26 Z1324 26),Z5988,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2238 107),(R (R Z7157 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R (R Z2998 u90 90) u126 126)⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(R (R Z4873 u8 8) u60 60),(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨(R Z1622 u87 87),(R (R Z6532 u64 64) u128 128),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7427,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3359⟩,⟨⟨Z1027,(R Z5386 u20 20),Z1027,Z1027⟩,⟨Z1887,Z6825,Z1887,Z1887⟩,⟨(R (R Z2653 u20 20) u60 60),(R (R Z7587 u64 64) u128 128),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4392 u87 87),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1201,Z5746,Z1201,Z1201⟩,⟨Z2089,(R Z7012 u70 70),Z2089,Z2089⟩,⟨Z2841,(R (R Z7795 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u80 Z384 80),(R (R Z4795 u8 8) u20 20),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1468,(R Z6088 u70 70),Z1468,Z1468⟩,⟨(R u107 Z2276 107),(R (R Z7201 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3092⟩,⟨⟨(R u80 Z758 80),(R (R Z4895 u8 8) u60 60),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1748,(R (R Z6650 u64 64) u128 128),Z1748,Z1748⟩,⟨(R u113 Z2514 113),Z7464,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3465⟩,⟨⟨Z1076,Z5463,Z1076,Z1076⟩,⟨Z1955,(R (R Z6868 u64 64) u128 128),Z1955,Z1955⟩,⟨Z2673,(R (R Z7622 u64 64) u128 128),Z2673,Z2673⟩,Z3817⟩⟩,⟨⟨⟨Z139,(R Z4560 u32 32),Z139,Z139⟩,⟨(R Z1248 u87 87),(R Z5770 u32 32),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2175,(R (R Z7052 u64 64) u128 128),Z2175,Z2175⟩,⟨Z2872,(R (R Z7826 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4816 u8 8) u32 32) u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1509,Z6306,Z1509,Z1509⟩,⟨(R u109 Z2321 109),Z7234,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3153 u126 126)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5263,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u43 Z1789 43),(R Z6720 u70 70),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2531 49),(R (R Z7485 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3545⟩,⟨⟨Z1103,Z5499,Z1103,Z1103⟩,⟨(R Z1994 u70 70),(R Z6912 u70 70),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u113 Z2720 113),Z7657,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4036 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1134,(R Z5580 u87 87),Z1134,Z1134⟩,⟨Z2046,(R (R (R Z6958 u64 64) u70 70) u128 128),Z2046,Z2046⟩,⟨(R Z2781 u126 126),Z7683,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u1 Z206 1),Z4624,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1312 26),(R Z5836 u60 60),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u43 Z2225 43),(R (R Z7117 u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u45 Z631 45),(R (R Z4859 u8 8) u32 32),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1588,Z6480,Z1588,Z1588⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7411,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R Z3262 u128 128)⟩,⟨⟨Z972,(R (R Z5339 u20 20) u87 87),Z972,Z972⟩,⟨Z1873,(R (R Z6792 u64 64) u128 128),Z1873,Z1873⟩,⟨(R u113 Z2612 113),(R (R Z7565 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4326,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1156,(R Z5708 u32 32),Z1156,Z1156⟩,⟨Z2077,(R Z6978 u70 70),Z2077,Z2077⟩,⟨Z2818,Z7777,Z2818,Z2818⟩⟩,⟨⟨Z318,(R Z4780 u8 8),Z318,Z318⟩,⟨Z1397,(R Z6034 u70 70),Z1397,Z1397⟩,⟨Z2242,(R (R Z7166 u64 64) u128 128),Z2242,Z2242⟩,(R (R Z3021 u27 27) u60 60)⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R Z4879 u8 8),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨(R u80 Z1654 80),Z6586,(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨(R u49 Z2490 49),Z7432,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3378⟩,⟨⟨(R Z1036 u92 92),(R Z5402 u20 20),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u45 Z1892 45),Z6835,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2661,Z7601,Z2661,Z2661⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4412 u60 60) u87 87),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u32 32),(R Z5756 u32 32),(R (R (R Z1226 u8 8) u20 20) u32 32),(R (R (R Z1226 u8 8) u20 20) u32 32)⟩,⟨Z2096,(R Z7020 u70 70),Z2096,Z2096⟩,⟨Z2847,(R (R Z7802 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R u80 Z388 80),(R Z4802 u8 8),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1490,Z6174,Z1490,Z1490⟩,⟨(R u45 Z2301 45),Z7218,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3102 u92 92)⟩,⟨⟨(R u80 (R u78 Z805 78) 80),(R (R Z4902 u8 8) u60 60),(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨Z1768,Z6682,Z1768,Z1768⟩,⟨(R u113 Z2518 113),Z7470,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3491⟩,⟨⟨(R Z1090 u87 87),(R Z5467 u32 32),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1964,(R (R Z6883 u64 64) u128 128),Z1964,Z1964⟩,⟨Z2677,(R (R Z7629 u64 64) u128 128),Z2677,Z2677⟩,Z3829⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4567 u32 32),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1252 u87 87),(R Z5775 u32 32),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2193,(R (R Z7081 u64 64) u128 128),Z2193,Z2193⟩,⟨Z2879,(R (R Z7831 u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨(R u12 Z463 12),(R (R Z4825 u8 8) u87 87),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1515,Z6334,Z1515,Z1515⟩,⟨(R u109 Z2325 109),Z7246,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R (R u62 Z3181 62) u64 64)⟩,⟨⟨Z883,(R Z5271 u32 32),Z883,Z883⟩,⟨(R u107 Z1827 107),Z6733,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2551 113),(R (R Z7500 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3551⟩,⟨⟨Z1107,(R (R Z5532 u32 32) u87 87),Z1107,Z1107⟩,⟨Z2009,(R Z6932 u70 70),Z2009,Z2009⟩,⟨Z2734,Z7663,Z2734,Z2734⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4048 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1143,(R (R Z5663 u27 27) u32 32),Z1143,Z1143⟩,⟨Z2050,(R Z6963 u70 70),Z2050,Z2050⟩,⟨(R Z2785 u126 126),(R (R Z7687 u64 64) u128 128),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4700 u60 60),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1316 26),Z5846,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2229 107),Z7139,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u26 Z2956 26)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4863 u8 8) u32 32),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1605,Z6498,Z1605,Z1605⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7416,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3321⟩,⟨⟨(R Z985 u87 87),(R (R Z5374 u20 20) u32 32),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1878,Z6811,Z1878,Z1878⟩,⟨(R u113 Z2617 113),Z7571,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4331 u32 32),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1160,(R Z5713 u32 32),Z1160,Z1160⟩,⟨Z2081,(R Z6990 u70 70),Z2081,Z2081⟩,⟨Z2830,Z7784,Z2830,Z2830⟩⟩,⟨⟨Z330,(R (R (R Z4785 u8 8) u20 20) u87 87),Z330,Z330⟩,⟨Z1404,(R Z6052 u70 70),Z1404,Z1404⟩,⟨(R u43 Z2247 43),(R (R Z7171 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u107 Z3035 107)⟩,⟨⟨(R Z746 u16 16),(R Z4884 u8 8),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6597 u64 64) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2505 49),Z7442,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3388⟩,⟨⟨(R Z1040 u92 92),(R (R Z5421 u32 32) u87 87),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u109 Z1930 109),Z6850,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2665,Z7608,Z2665,Z2665⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4516 u32 32),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1240,(R Z5761 u32 32),Z1240,Z1240⟩,⟨Z2100,(R Z7027 u70 70),Z2100,Z2100⟩,⟨Z2856,Z7809,Z2856,Z2856⟩⟩,⟨⟨Z398,(R Z4806 u8 8),Z398,Z398⟩,⟨Z1498,Z6214,Z1498,Z1498⟩,⟨(R u45 Z2312 45),Z7223,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨(R u80 (R u78 Z817 78) 80),(R Z5207 u20 20),(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨Z1774,(R (R Z6706 u64 64) u128 128),Z1774,Z1774⟩,⟨(R u49 Z2523 49),Z7475,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3500⟩,⟨⟨Z1095,(R Z5472 u32 32),Z1095,Z1095⟩,⟨Z1980,(R Z6898 u70 70),Z1980,Z1980⟩,⟨(R u49 Z2688 49),Z7640,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3855⟩⟩,⟨⟨⟨Z179,(R Z4574 u32 32),Z179,Z179⟩,⟨Z1293,(R (R Z5780 u32 32) u60 60),Z1293,Z1293⟩,⟨Z2200,Z7092,Z2200,Z2200⟩,⟨(R Z2888 u128 128),(R (R Z7836 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4843 u8 8) u27 27),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1519,(R (R Z6348 u64 64) u128 128),Z1519,Z1519⟩,⟨Z2329,(R (R Z7271 u64 64) u128 128),Z2329,Z2329⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z930 u90 90),(R Z5276 u32 32),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1837,Z6746,Z1837,Z1837⟩,⟨(R u113 Z2555 113),Z7510,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3613⟩,⟨⟨Z1111,(R (R Z5544 u32 32) u87 87),Z1111,Z1111⟩,⟨Z2021,(R Z6937 u70 70),Z2021,Z2021⟩,⟨(R u62 Z2748 62),Z7668,(R u62 Z2748 62),(R u62 Z2748 62)⟩,(R Z3984 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4214 u32 32),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1147 u70 70),(R (R Z5667 u27 27) u32 32),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z2055,(R Z6967 u70 70),Z2055,Z2055⟩,⟨Z2793,(R (R Z7722 u64 64) u128 128),Z2793,Z2793⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z4769 u8 8),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u28 (R u26 Z1320 26) 28),Z5865,(R u28 (R u26 Z1320 26) 28),(R u28 (R u26 Z1320 26) 28)⟩,⟨(R u107 Z2234 107),(R (R Z7151 u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z2993 u126 126)⟩,⟨⟨(R u109 Z660 109),(R Z4868 u8 8),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1617,Z6518,Z1617,Z1617⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7421,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3351⟩,⟨⟨Z1019,(R (R Z5378 u20 20) u32 32),Z1019,Z1019⟩,⟨Z1883,Z6818,Z1883,Z1883⟩,⟨Z2640,(R (R Z7577 u64 64) u128 128),Z2640,Z2640⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4380 u87 87),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1165,Z5728,Z1165,Z1165⟩,⟨Z2085,(R Z7004 u70 70),Z2085,Z2085⟩,⟨(R Z2837 u87 87),Z7788,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4791 u8 8) u20 20),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1410 u92 92),(R Z6066 u70 70),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2270 107),Z7193,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u107 Z3044 107)⟩,⟨⟨Z750,(R Z4890 u8 8),Z750,Z750⟩,⟨Z1731,Z6624,Z1731,Z1731⟩,⟨(R u113 Z2509 113),Z7456,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3434⟩,⟨⟨Z1064,(R Z5443 u27 27),Z1064,Z1064⟩,⟨Z1943,Z6857,Z1943,Z1943⟩,⟨Z2669,Z7613,Z2669,Z2669⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4552,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1244,(R (R Z5765 u32 32) u60 60),Z1244,Z1244⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z7033 u64 64) u70 70) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2866 u64 64),(R (R Z7816 u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4810 u8 8) u60 60),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1503,(R (R Z6232 u64 64) u128 128),Z1503,Z1503⟩,⟨(R u109 Z2316 109),Z7229,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5230 u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1780,(R Z6714 u70 70),Z1780,Z1780⟩,⟨(R u49 Z2527 49),Z7479,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3519⟩,⟨⟨Z1099,Z5484,Z1099,Z1099⟩,⟨Z1990,(R Z6905 u70 70),Z1990,Z1990⟩,⟨(R u113 Z2713 113),Z7653,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3873⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4579 u32 32) u60 60),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1302 u90 90),(R (R Z5787 u32 32) u60 60),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2204,(R (R Z7106 u64 64) u128 128),Z2204,Z2204⟩,⟨(R Z2892 u128 128),(R (R Z7842 u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4848 u8 8) u27 27),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1547,(R (R Z6400 u64 64) u128 128),Z1547,Z1547⟩,⟨(R u45 Z2334 45),Z7283,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3237⟩,⟨⟨(R Z934 u90 90),(R Z5304 u60 60),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1853,Z6760,Z1853,Z1853⟩,⟨Z2575,(R (R Z7538 u64 64) u128 128),Z2575,Z2575⟩,Z3639⟩,⟨⟨Z1115,(R (R (R Z5548 u32 32) u60 60) u87 87),Z1115,Z1115⟩,⟨Z2026,(R Z6941 u70 70),Z2026,Z2026⟩,⟨Z2757,Z7674,Z2757,Z2757⟩,(R Z4008 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4024 u8 8),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1128,(R Z5576 u87 87),Z1128,Z1128⟩,⟨Z2038,(R Z6946 u70 70),Z2038,Z2038⟩,⟨Z2773,Z7679,Z2773,Z2773⟩⟩,⟨⟨Z194,Z4596,Z194,Z194⟩,⟨(R u28 (R u26 Z1309 26) 28),Z5810,(R u28 (R u26 Z1309 26) 28),(R u28 (R u26 Z1309 26) 28)⟩,⟨(R u43 Z2222 43),Z7114,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2928 113),Z7849,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R Z4855 u8 8),(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨Z1572,Z6458,Z1572,Z1572⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z7291 u64 64) u128 128),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(R Z3258 u128 128)⟩,⟨⟨(R (R Z960 u20 20) u27 27),(R (R Z5333 u20 20) u87 87),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z1864,Z6788,Z1864,Z1864⟩,⟨(R u113 Z2603 113),(R (R Z7560 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3680⟩⟩,⟨⟨⟨Z35,(R Z4244 u60 60),Z35,Z35⟩,⟨Z1153,(R Z5682 u27 27),Z1153,Z1153⟩,⟨Z2066,(R Z6975 u70 70),Z2066,Z2066⟩,⟨Z2810,(R (R Z7732 u64 64) u128 128),Z2810,Z2810⟩⟩,⟨⟨Z300,(R Z4776 u8 8),Z300,Z300⟩,⟨(R u26 Z1325 26),Z5994,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2239 107),Z7161,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2999⟩,⟨⟨(R u78 Z703 78),(R Z4876 u8 8),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R Z1623 u87 87),Z6574,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u80 Z2476 80),Z7428,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3372⟩,⟨⟨Z1028,(R (R Z5394 u20 20) u60 60),Z1028,Z1028⟩,⟨Z1888,(R (R Z6828 u64 64) u128 128),Z1888,Z1888⟩,⟨(R (R Z2654 u20 20) u60 60),Z7598,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4396 u87 87),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1222 u8 8) u20 20) u32 32),(R Z5753 u32 32),(R (R (R Z1222 u8 8) u20 20) u32 32),(R (R (R Z1222 u8 8) u20 20) u32 32)⟩,⟨Z2090,(R Z7013 u70 70),Z2090,Z2090⟩,⟨Z2843,(R (R Z7796 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨Z385,(R (R Z4798 u8 8) u20 20),Z385,Z385⟩,⟨Z1471,(R Z6094 u70 70),Z1471,Z1471⟩,⟨(R Z2294 u76 76),(R (R Z7214 u64 64) u128 128),(R Z2294 u76 76),(R Z2294 u76 76)⟩,(R Z3099 u128 128)⟩,⟨⟨Z764,(R Z4897 u8 8),Z764,Z764⟩,⟨Z1754,(R (R Z6672 u64 64) u128 128),Z1754,Z1754⟩,⟨(R u113 Z2515 113),(R (R Z7467 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3467⟩,⟨⟨Z1077,(R Z5464 u32 32),Z1077,Z1077⟩,⟨Z1956,(R (R Z6873 u64 64) u128 128),Z1956,Z1956⟩,⟨Z2674,Z7623,Z2674,Z2674⟩,Z3823⟩⟩,⟨⟨⟨Z141,(R Z4564 u32 32),Z141,Z141⟩,⟨(R Z1249 u87 87),(R (R Z5771 u32 32) u60 60),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2176,Z7069,Z2176,Z2176⟩,⟨Z2873,Z7827,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4820 u8 8) u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1510,Z6314,Z1510,Z1510⟩,⟨(R u109 Z2322 109),Z7236,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u62 Z3176 62)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5268 u32 32),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1815 107),(R Z6724 u70 70),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2532 49),(R (R Z7487 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3546⟩,⟨⟨Z1104,(R (R (R Z5522 u27 27) u32 32) u87 87),Z1104,Z1104⟩,⟨(R Z1995 u70 70),(R Z6913 u70 70),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u113 Z2725 113),Z7658,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4037 u8 8) u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1136,(R (R Z5581 u60 60) u87 87),Z1136,Z1136⟩,⟨Z2047,(R Z6959 u70 70),Z2047,Z2047⟩,⟨(R Z2782 u126 126),(R (R Z7684 u64 64) u128 128),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u65 Z231 65),Z4636,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u26 Z1313 26),Z5839,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u107 Z2226 107),Z7125,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2942⟩,⟨⟨(R u45 Z633 45),(R (R Z4860 u8 8) u32 32),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1592,Z6486,Z1592,Z1592⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7412,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3263⟩,⟨⟨Z982,(R (R (R Z5353 u20 20) u27 27) u32 32),Z982,Z982⟩,⟨Z1875,(R (R Z6805 u64 64) u128 128),Z1875,Z1875⟩,⟨(R u113 Z2613 113),(R (R Z7566 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4328,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1157,(R Z5709 u32 32),Z1157,Z1157⟩,⟨Z2078,(R Z6980 u70 70),Z2078,Z2078⟩,⟨Z2819,(R (R Z7781 u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨Z320,(R (R Z4781 u8 8) u60 60),Z320,Z320⟩,⟨Z1398,(R Z6036 u70 70),Z1398,Z1398⟩,⟨(R u43 Z2243 43),Z7167,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u78 Z716 78),(R (R Z4880 u8 8) u60 60),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u80 Z1659 80),Z6588,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u49 Z2491 49),(R (R Z7433 u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3380⟩,⟨⟨(R Z1037 u92 92),(R (R Z5412 u20 20) u60 60),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u109 Z1918 109),Z6836,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2662,Z7602,Z2662,Z2662⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4420 u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u32 32),(R Z5757 u32 32),(R (R (R Z1227 u8 8) u20 20) u32 32),(R (R (R Z1227 u8 8) u20 20) u32 32)⟩,⟨Z2097,(R (R (R Z7021 u64 64) u70 70) u128 128),Z2097,Z2097⟩,⟨Z2850,Z7803,Z2850,Z2850⟩⟩,⟨⟨Z389,(R (R Z4803 u8 8) u32 32),Z389,Z389⟩,⟨Z1493,Z6186,Z1493,Z1493⟩,⟨(R u45 Z2309 45),Z7219,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R (R Z5194 u20 20) u87 87),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1769,Z6694,Z1769,Z1769⟩,⟨(R u113 Z2519 113),Z7471,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3495⟩,⟨⟨(R Z1091 u87 87),(R Z5468 u32 32),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1970,(R Z6886 u70 70),Z1970,Z1970⟩,⟨Z2679,(R (R Z7631 u64 64) u128 128),Z2679,Z2679⟩,Z3830⟩⟩,⟨⟨⟨Z173,(R Z4568 u32 32),Z173,Z173⟩,⟨Z1254,(R (R Z5776 u32 32) u60 60),Z1254,Z1254⟩,⟨Z2195,Z7086,Z2195,Z2195⟩,⟨Z2882,(R (R Z7832 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u26 (R u12 Z475 12) 26),(R (R Z4838 u8 8) u27 27),(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨Z1516,Z6336,Z1516,Z1516⟩,⟨(R u109 Z2326 109),(R (R Z7247 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R (R u62 Z3182 62) u64 64)⟩,⟨⟨(R Z906 u20 20),(R Z5272 u32 32),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u107 Z1828 107),Z6736,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2552 113),Z7503,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3557⟩,⟨⟨Z1108,(R Z5537 u87 87),Z1108,Z1108⟩,⟨Z2017,(R Z6933 u70 70),Z2017,Z2017⟩,⟨(R u62 Z2736 62),Z7664,(R u62 Z2736 62),(R u62 Z2736 62)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4196,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1144 u70 70),(R (R Z5664 u27 27) u32 32),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z2051,(R Z6964 u70 70),Z2051,Z2051⟩,⟨(R Z2786 u126 126),(R (R Z7704 u64 64) u128 128),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u65 Z239 65),Z4708,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1317 26),Z5856,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2230 107),Z7142,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u62 (R u26 Z2965 26) 62)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4864 u8 8) u32 32),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1610,Z6504,Z1610,Z1610⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7417,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3322⟩,⟨⟨(R Z988 u87 87),(R (R Z5375 u20 20) u32 32),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1879,Z6812,Z1879,Z1879⟩,⟨Z2626,Z7573,Z2626,Z2626⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4332 u32 32),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1161,(R (R Z5714 u32 32) u60 60),Z1161,Z1161⟩,⟨Z2082,(R (R (R Z6991 u64 64) u70 70) u128 128),Z2082,Z2082⟩,⟨Z2834,Z7785,Z2834,Z2834⟩⟩,⟨⟨Z333,(R (R Z4788 u8 8) u20 20),Z333,Z333⟩,⟨(R Z1407 u92 92),(R Z6054 u70 70),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z7189,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,(R u107 Z3037 107)⟩,⟨⟨(R Z747 u16 16),(R Z4885 u8 8),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6598 u64 64) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2506 113),(R (R Z7443 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3390⟩,⟨⟨(R Z1041 u92 92),(R Z5424 u87 87),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u109 Z1931 109),Z6851,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2666,Z7609,Z2666,Z2666⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4520,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1241,(R Z5762 u32 32),Z1241,Z1241⟩,⟨Z2101,(R (R (R Z7030 u64 64) u70 70) u128 128),Z2101,Z2101⟩,⟨Z2859,(R (R Z7811 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u80 Z399 80),(R Z4807 u8 8),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1499,Z6216,Z1499,Z1499⟩,⟨(R u109 Z2313 109),Z7225,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨(R u80 (R u78 Z818 78) 80),(R Z5212 u32 32),(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨Z1775,(R (R Z6708 u64 64) u128 128),Z1775,Z1775⟩,⟨(R u49 Z2524 49),Z7476,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3501⟩,⟨⟨Z1096,Z5473,Z1096,Z1096⟩,⟨Z1981,(R (R (R Z6900 u64 64) u70 70) u128 128),Z1981,Z1981⟩,⟨(R u49 Z2694 49),Z7641,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3861⟩⟩,⟨⟨⟨Z180,(R Z4576 u32 32),Z180,Z180⟩,⟨Z1296,(R Z5782 u32 32),Z1296,Z1296⟩,⟨Z2201,(R (R Z7094 u64 64) u128 128),Z2201,Z2201⟩,⟨Z2889,Z7837,Z2889,Z2889⟩⟩,⟨⟨Z512,(R (R Z4844 u8 8) u27 27),Z512,Z512⟩,⟨(R u62 (R u26 Z1526 26) 62),Z6366,(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R u45 Z2330 45),Z7274,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z931 u90 90),(R Z5289 u60 60),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1841,(R (R Z6747 u64 64) u128 128),Z1841,Z1841⟩,⟨(R u113 Z2556 113),(R (R Z7511 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3620⟩,⟨⟨Z1112,(R (R Z5545 u32 32) u87 87),Z1112,Z1112⟩,⟨Z2022,(R Z6938 u70 70),Z2022,Z2022⟩,⟨(R u62 Z2749 62),Z7669,(R u62 Z2749 62),(R u62 Z2749 62)⟩,(R Z3990 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4216 u32 32),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1149,(R (R Z5668 u27 27) u32 32),Z1149,Z1149⟩,⟨Z2057,(R Z6969 u70 70),Z2057,Z2057⟩,⟨Z2795,(R (R Z7726 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4770 u8 8) u87 87),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u28 (R u26 Z1321 26) 28),(R Z5867 u60 60),(R u28 (R u26 Z1321 26) 28),(R u28 (R u26 Z1321 26) 28)⟩,⟨(R u107 Z2235 107),Z7154,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R (R Z2994 u90 90) u126 126)⟩,⟨⟨(R u109 Z663 109),(R Z4869 u8 8),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1619 u87 87),Z6520,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨Z2435,(R (R Z7422 u64 64) u128 128),Z2435,Z2435⟩,Z3352⟩,⟨⟨Z1021,(R (R (R Z5379 u20 20) u32 32) u60 60),Z1021,Z1021⟩,⟨Z1884,Z6822,Z1884,Z1884⟩,⟨(R Z2649 u60 60),Z7580,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4382 u32 32) u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1166,Z5738,Z1166,Z1166⟩,⟨Z2086,(R Z7005 u70 70),Z2086,Z2086⟩,⟨(R Z2838 u87 87),(R (R Z7790 u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4792 u8 8) u20 20),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R Z1411 u92 92),(R Z6068 u70 70),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2271 107),Z7195,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u80 Z752 80),(R (R Z4891 u8 8) u60 60),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1742,(R (R Z6626 u64 64) u128 128),Z1742,Z1742⟩,⟨(R u113 Z2511 113),Z7457,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3460⟩,⟨⟨Z1065,(R (R Z5444 u27 27) u32 32),Z1065,Z1065⟩,⟨Z1944,Z6858,Z1944,Z1944⟩,⟨Z2670,(R (R Z7617 u64 64) u128 128),Z2670,Z2670⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4554 u32 32),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1245,(R Z5767 u32 32),Z1245,Z1245⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z7035 u64 64) u70 70) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2867,(R (R Z7817 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u1 Z423 1),(R Z4812 u8 8),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1505,Z6300,Z1505,Z1505⟩,⟨(R u109 Z2317 109),Z7231,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5248 u27 27) u32 32),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1781,(R Z6716 u70 70),Z1781,Z1781⟩,⟨(R u49 Z2528 49),(R (R Z7482 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3521⟩,⟨⟨Z1100,Z5490,Z1100,Z1100⟩,⟨(R Z1991 u70 70),(R Z6906 u70 70),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u113 Z2714 113),Z7654,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3874⟩⟩,⟨⟨⟨Z190,(R (R Z4580 u32 32) u60 60),Z190,Z190⟩,⟨(R Z1304 u90 90),Z5789,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2206,Z7109,Z2206,Z2206⟩,⟨Z2893,Z7843,Z2893,Z2893⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4849 u8 8) u32 32),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u78 Z1548 78),Z6404,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7286 u64 64) u128 128),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3248⟩,⟨⟨Z936,Z5306,Z936,Z936⟩,⟨Z1856,(R (R Z6763 u64 64) u128 128),Z1856,Z1856⟩,⟨(R u49 Z2576 49),Z7543,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3641⟩,⟨⟨Z1122,(R (R Z5550 u32 32) u87 87),Z1122,Z1122⟩,⟨Z2029,(R Z6942 u70 70),Z2029,Z2029⟩,⟨Z2763,Z7675,Z2763,Z2763⟩,(R (R Z4010 u8 8) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4030 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1130,(R Z5577 u87 87),Z1130,Z1130⟩,⟨Z2043,(R Z6951 u70 70),Z2043,Z2043⟩,⟨Z2776,(R (R Z7681 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R u1 Z195 1),Z4604,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u28 (R u26 Z1310 26) 28),Z5819,(R u28 (R u26 Z1310 26) 28),(R u28 (R u26 Z1310 26) 28)⟩,⟨(R u43 Z2223 43),Z7115,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2930 113),(R (R Z7850 u64 64) u128 128),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z4856 u8 8) u60 60),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1586,Z6460,Z1586,Z1586⟩,⟨(R u109 Z2360 109),(R (R Z7292 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3260 u128 128)⟩,⟨⟨Z970,(R (R Z5336 u20 20) u87 87),Z970,Z970⟩,⟨Z1866,Z6789,Z1866,Z1866⟩,⟨(R u113 Z2604 113),Z7561,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4252,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1154,(R Z5694 u27 27),Z1154,Z1154⟩,⟨(R Z2071 u8 8),(R Z6976 u70 70),(R Z2071 u8 8),(R Z2071 u8 8)⟩,⟨Z2815,(R (R Z7775 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨Z315,(R Z4778 u8 8),Z315,Z315⟩,⟨(R u26 Z1326 26),Z6022,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u107 Z2240 107),(R (R Z7162 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u43 Z3011 43)⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z4877 u8 8),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R Z1624 u87 87),Z6578,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u80 Z2479 80),Z7429,(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3373⟩,⟨⟨Z1031,(R Z5398 u20 20),Z1031,Z1031⟩,⟨Z1889,Z6832,Z1889,Z1889⟩,⟨Z2659,Z7599,Z2659,Z2659⟩,Z3764⟩⟩,⟨⟨⟨(R Z87 u70 70),(R Z4404 u87 87),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R (R Z1223 u20 20) u32 32),(R Z5754 u32 32),(R (R Z1223 u20 20) u32 32),(R (R Z1223 u20 20) u32 32)⟩,⟨Z2091,(R (R (R Z7015 u64 64) u70 70) u128 128),Z2091,Z2091⟩,⟨Z2844,Z7797,Z2844,Z2844⟩⟩,⟨⟨Z386,(R (R Z4799 u8 8) u87 87),Z386,Z386⟩,⟨Z1477,(R (R (R Z6098 u64 64) u70 70) u128 128),Z1477,Z1477⟩,⟨(R u45 Z2299 45),Z7215,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨Z767,(R (R Z4898 u8 8) u60 60),Z767,Z767⟩,⟨Z1755,Z6674,Z1755,Z1755⟩,⟨(R u113 Z2516 113),Z7468,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3488⟩,⟨⟨Z1078,(R Z5465 u32 32),Z1078,Z1078⟩,⟨Z1959,(R (R Z6880 u64 64) u128 128),Z1959,Z1959⟩,⟨Z2675,(R (R Z7626 u64 64) u128 128),Z2675,Z2675⟩,Z3825⟩⟩,⟨⟨⟨(R u12 Z150 12),(R Z4565 u32 32),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R Z1250 u87 87),(R Z5773 u32 32),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2177,Z7078,Z2177,Z2177⟩,⟨Z2876,Z7828,Z2876,Z2876⟩⟩,⟨⟨Z455,(R (R Z4821 u8 8) u87 87),Z455,Z455⟩,⟨Z1513,Z6316,Z1513,Z1513⟩,⟨(R u109 Z2323 109),(R (R Z7237 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R (R u62 Z3179 62) u64 64)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5269 u32 32),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1818 107),(R Z6727 u70 70),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2549 113),(R (R Z7488 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3547⟩,⟨⟨Z1105,(R (R Z5526 u27 27) u87 87),Z1105,Z1105⟩,⟨Z1996,(R Z6915 u70 70),Z1996,Z1996⟩,⟨(R u113 Z2726 113),(R (R Z7659 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4039 u8 8) u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1139,(R (R Z5653 u27 27) u32 32),Z1139,Z1139⟩,⟨Z2048,(R Z6960 u70 70),Z2048,Z2048⟩,⟨Z2783,Z7685,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z232 65),Z4648,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1314 26),Z5842,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u107 Z2227 107),(R (R Z7127 u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2946⟩,⟨⟨(R u45 Z634 45),(R (R Z4861 u8 8) u32 32),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1599,(R (R Z6490 u64 64) u128 128),Z1599,Z1599⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7414,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3317⟩,⟨⟨(R Z983 u87 87),(R (R Z5363 u20 20) u32 32),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1876,Z6806,Z1876,Z1876⟩,⟨(R u113 Z2614 113),Z7567,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4329 u32 32),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1158,(R Z5711 u32 32),Z1158,Z1158⟩,⟨Z2079,(R (R (R Z6981 u64 64) u70 70) u128 128),Z2079,Z2079⟩,⟨Z2821,Z7782,Z2821,Z2821⟩⟩,⟨⟨(R Z322 u8 8),(R Z4783 u8 8),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1399,(R Z6042 u70 70),Z1399,Z1399⟩,⟨(R u43 Z2244 43),Z7168,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R Z4882 u8 8),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨(R u80 Z1665 80),Z6590,(R u80 Z1665 80),(R u80 Z1665 80)⟩,⟨(R u49 Z2495 49),Z7435,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3382⟩,⟨⟨Z1038,(R Z5414 u20 20),Z1038,Z1038⟩,⟨(R u109 Z1924 109),(R (R Z6838 u64 64) u128 128),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2663,Z7603,Z2663,Z2663⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4474 u27 27) u32 32),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1238,(R (R Z5758 u32 32) u60 60),Z1238,Z1238⟩,⟨Z2098,(R Z7023 u70 70),Z2098,Z2098⟩,⟨Z2852,(R (R Z7807 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u80 Z396 80),(R Z4804 u8 8),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1494,Z6206,Z1494,Z1494⟩,⟨(R u45 Z2310 45),Z7220,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R Z5197 u20 20),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1770,(R (R Z6698 u64 64) u128 128),Z1770,Z1770⟩,⟨(R u113 Z2521 113),(R (R Z7473 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3496⟩,⟨⟨Z1093,(R Z5469 u32 32),Z1093,Z1093⟩,⟨Z1972,(R Z6887 u70 70),Z1972,Z1972⟩,⟨Z2680,(R (R Z7632 u64 64) u128 128),Z2680,Z2680⟩,Z3831⟩⟩,⟨⟨⟨Z174,(R Z4570 u32 32),Z174,Z174⟩,⟨(R Z1280 u27 27),(R Z5778 u32 32),(R Z1280 u27 27),(R Z1280 u27 27)⟩,⟨Z2196,Z7089,Z2196,Z2196⟩,⟨Z2885,Z7833,Z2885,Z2885⟩⟩,⟨⟨(R u78 Z492 78),(R (R (R Z4839 u8 8) u27 27) u32 32),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1517,Z6342,Z1517,Z1517⟩,⟨(R u109 Z2327 109),Z7263,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R (R u62 Z3184 62) u64 64)⟩,⟨⟨Z921,(R Z5273 u32 32),Z921,Z921⟩,⟨(R u107 Z1830 107),Z6739,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2553 113),Z7508,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3591⟩,⟨⟨Z1109,(R (R Z5542 u32 32) u87 87),Z1109,Z1109⟩,⟨Z2018,(R Z6934 u70 70),Z2018,Z2018⟩,⟨(R u62 Z2742 62),(R (R Z7666 u64 64) u128 128),(R u62 Z2742 62),(R u62 Z2742 62)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4200 u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1145 u70 70),(R (R Z5665 u27 27) u32 32),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z2052,(R Z6965 u70 70),Z2052,Z2052⟩,⟨Z2787,(R (R Z7711 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R Z244 u70 70),Z4720,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u28 (R u26 Z1318 26) 28),(R Z5857 u60 60),(R u28 (R u26 Z1318 26) 28),(R u28 (R u26 Z1318 26) 28)⟩,⟨(R u107 Z2232 107),(R (R Z7144 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2975⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (R Z4865 u8 8) u32 32) u60 60),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1611,Z6506,Z1611,Z1611⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7418,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3325⟩,⟨⟨Z1016,(R (R Z5376 u20 20) u32 32),Z1016,Z1016⟩,⟨Z1881,Z6813,Z1881,Z1881⟩,⟨Z2628,Z7574,Z2628,Z2628⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4340,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1163,(R Z5716 u32 32),Z1163,Z1163⟩,⟨Z2083,(R Z7002 u70 70),Z2083,Z2083⟩,⟨(R Z2835 u87 87),(R (R Z7786 u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z335,(R (R (R Z4789 u8 8) u20 20) u32 32),Z335,Z335⟩,⟨(R Z1408 u92 92),(R Z6056 u70 70),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z7190,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,(R u107 Z3041 107)⟩,⟨⟨(R Z748 u16 16),(R (R Z4886 u8 8) u60 60),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6599 u64 64) u128 128),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2507 113),Z7454,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3432⟩,⟨⟨Z1042,(R Z5427 u87 87),Z1042,Z1042⟩,⟨(R u109 Z1936 109),(R (R Z6855 u64 64) u128 128),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2667,(R (R Z7611 u64 64) u128 128),Z2667,Z2667⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4524,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1242,(R Z5763 u32 32),Z1242,Z1242⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7031 u70 70),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2861 u64 64),Z7812,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z402 u70 70),(R Z4808 u8 8),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1500,Z6218,Z1500,Z1500⟩,⟨(R u109 Z2314 109),(R (R Z7226 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z5219 u60 60),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1778,(R (R Z6710 u64 64) u128 128),Z1778,Z1778⟩,⟨(R u49 Z2525 49),Z7477,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3506⟩,⟨⟨Z1097,Z5477,Z1097,Z1097⟩,⟨Z1983,(R Z6902 u70 70),Z1983,Z1983⟩,⟨(R u113 Z2708 113),(R (R Z7642 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3866⟩⟩,⟨⟨⟨Z186,(R (R Z4577 u32 32) u60 60),Z186,Z186⟩,⟨Z1299,(R (R Z5783 u32 32) u60 60),Z1299,Z1299⟩,⟨Z2202,Z7098,Z2202,Z2202⟩,⟨(R Z2890 u128 128),(R (R Z7839 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R (R Z4845 u8 8) u27 27),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R u62 Z1528 62),Z6386,(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u45 Z2331 45),(R (R Z7277 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3235 u64 64)⟩,⟨⟨Z932,(R Z5300 u60 60),Z932,Z932⟩,⟨Z1849,Z6751,Z1849,Z1849⟩,⟨(R u113 Z2557 113),(R (R Z7521 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3633⟩,⟨⟨Z1113,(R (R Z5546 u32 32) u87 87),Z1113,Z1113⟩,⟨Z2023,(R Z6939 u70 70),Z2023,Z2023⟩,⟨(R u62 Z2751 62),(R (R Z7672 u64 64) u128 128),(R u62 Z2751 62),(R u62 Z2751 62)⟩,(R (R Z3996 u8 8) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4220,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1150,(R (R (R Z5669 u27 27) u32 32) u60 60),Z1150,Z1150⟩,⟨Z2060,(R (R (R Z6970 u64 64) u70 70) u128 128),Z2060,Z2060⟩,⟨Z2796,Z7728,Z2796,Z2796⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R (R Z4772 u8 8) u27 27),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨(R u28 (R u26 Z1322 26) 28),Z5962,(R u28 (R u26 Z1322 26) 28),(R u28 (R u26 Z1322 26) 28)⟩,⟨(R u107 Z2236 107),Z7155,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R (R Z2995 u90 90) u126 126)⟩,⟨⟨(R u109 Z664 109),(R Z4871 u8 8),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1620 u87 87),Z6526,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R Z2457 u16 16),Z7423,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3353⟩,⟨⟨Z1022,(R (R Z5381 u20 20) u32 32),Z1022,Z1022⟩,⟨Z1885,Z6823,Z1885,Z1885⟩,⟨(R (R Z2650 u20 20) u60 60),Z7584,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4384 u32 32) u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1167,Z5743,Z1167,Z1167⟩,⟨Z2087,(R Z7007 u70 70),Z2087,Z2087⟩,⟨(R Z2839 u87 87),Z7791,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4793 u8 8) u20 20),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1466,(R Z6074 u70 70),Z1466,Z1466⟩,⟨(R u107 Z2273 107),Z7198,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3047⟩,⟨⟨(R u80 Z755 80),(R Z4893 u8 8),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1745,(R (R Z6628 u64 64) u128 128),Z1745,Z1745⟩,⟨(R u113 Z2512 113),Z7459,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3462⟩,⟨⟨Z1067,(R Z5454 u32 32),Z1067,Z1067⟩,⟨Z1950,(R (R Z6862 u64 64) u128 128),Z1950,Z1950⟩,⟨Z2671,Z7618,Z2671,Z2671⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4556 u32 32),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1246,(R Z5768 u32 32),Z1246,Z1246⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z7036 u64 64) u70 70) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2869,Z7821,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4814 u8 8) u27 27) u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1506,Z6302,Z1506,Z1506⟩,⟨(R u109 Z2319 109),Z7232,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5252 u27 27),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1782,(R Z6718 u70 70),Z1782,Z1782⟩,⟨(R u49 Z2529 49),Z7483,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3524⟩,⟨⟨Z1101,Z5494,Z1101,Z1101⟩,⟨(R Z1992 u70 70),(R Z6908 u70 70),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u113 Z2718 113),Z7655,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3875⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z4586 u32 32),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1305 u90 90),Z5792,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u43 Z2212 43),Z7111,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u49 Z2895 49),(R (R Z7845 u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4852 u8 8),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u78 Z1553 78),(R (R Z6446 u64 64) u128 128),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7287,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3250⟩,⟨⟨(R (R Z957 u20 20) u27 27),(R (R Z5317 u20 20) u32 32),(R (R Z957 u20 20) u27 27),(R (R Z957 u20 20) u27 27)⟩,⟨Z1858,Z6779,Z1858,Z1858⟩,⟨(R u49 Z2579 49),(R (R Z7545 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3654⟩,⟨⟨Z1123,(R Z5566 u87 87),Z1123,Z1123⟩,⟨Z2032,(R Z6943 u70 70),Z2032,Z2032⟩,⟨Z2764,Z7676,Z2764,Z2764⟩,(R (R Z4012 u8 8) u32 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29168 ok29168)
