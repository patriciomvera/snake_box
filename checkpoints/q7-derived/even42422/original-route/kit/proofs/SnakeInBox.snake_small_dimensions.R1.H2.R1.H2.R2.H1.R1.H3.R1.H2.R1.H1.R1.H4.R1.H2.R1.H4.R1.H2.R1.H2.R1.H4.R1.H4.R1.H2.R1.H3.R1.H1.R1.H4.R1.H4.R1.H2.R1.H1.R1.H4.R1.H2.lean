import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s24472 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 17484863044704) (lf 3589) (lf 3589)) (node (lf 48064147) (lf 14525355555882) (lf 48064147) (lf 48064147)) (node (lf 6165082517612825622) (lf 16240655521834) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 13096848487663700)) (node (node (lf 53811845) (lf 17481623703592) (lf 53811845) (lf 53811845)) (node (lf 50691771) (lf 12116138418184) (lf 50691771) (lf 50691771)) (node (lf 59095757) (lf 8316590553594916) (lf 59095757) (lf 59095757)) (lf 9024756338244798)) (node (node (lf 79499) (lf 15420593586252) (lf 79499) (lf 79499)) (node (lf 14112033289) (lf 12116139466764) (lf 14112033289) (lf 14112033289)) (node (lf 60132005) (lf 6908804953305136) (lf 60132005) (lf 60132005)) (lf 206149)) (node (node (lf 14107824679) (lf 14523468636172) (lf 14107824679) (lf 14107824679)) (node (lf 28105873039) (lf 13490529536014) (lf 28105873039) (lf 28105873039)) (lf 17075330639) (lf 13770109259806))) (node (node (node (lf 99987) (lf 15418168754206) (lf 99987) (lf 99987)) (node (lf 93751) (lf 14526162438192) (lf 93751) (lf 93751)) (node (lf 25473621) (lf 16243339876414) (lf 25473621) (lf 25473621)) (lf 65400503)) (node (node (lf 21258767) (lf 15418175045686) (lf 21258767) (lf 21258767)) (node (lf 8950050334534814) (lf 6485350165793800) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 24202299619416) (lf 6908253855309862) (lf 24202299619416) (lf 24202299619416)) (lf 17695059853504)) (node (node (lf 8463857167) (lf 17074692878448) (lf 8463857167) (lf 8463857167)) (node (lf 8177644761352328) (lf 17614234470412) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 16270021161) (lf 17623370747952) (lf 16270021161) (lf 16270021161)) (lf 214359)) (node (node (lf 16105366963338) (lf 16385203297294) (lf 16105366963338) (lf 16105366963338)) (node (lf 25469519) (lf 8317824551395342) (lf 25469519) (lf 25469519)) (lf 8953355324476622) (lf 16517144830006))) (node (node (node (lf 13491065917573) (lf 7895476791712798) (lf 13491065917573) (lf 13491065917573)) (node (lf 8668436843023510) (lf 34418290744) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 47691) (lf 34423783540) (lf 47691) (lf 47691)) (lf 34559355577)) (node (node (lf 18977855382532) (lf 8459666921144374) (lf 18977855382532) (lf 18977855382532)) (node (lf 35395) (lf 8385993467518984) (lf 35395) (lf 35395)) (node (lf 124645) (lf 17624978745382) (lf 124645) (lf 124645)) (lf 205077)) (node (node (lf 59081377) (lf 8459669873934412) (lf 59081377) (lf 59081377)) (node (lf 14649952781) (lf 6908250365648908) (lf 14649952781) (lf 14649952781)) (node (lf 16524007557320) (lf 8601366751665208) (lf 16524007557320) (lf 16524007557320)) (lf 203119)) (node (node (lf 62743211) (lf 31197053032) (lf 62743211) (lf 62743211)) (node (lf 32405562063) (lf 34404324372) (lf 32405562063) (lf 32405562063)) (lf 34557255405) (lf 26893960776))) (node (node (node (lf 52761223) (lf 26892341288) (lf 52761223) (lf 52761223)) (node (lf 25684698795) (lf 34423809652) (lf 25684698795) (lf 25684698795)) (node (lf 114331) (lf 6486041118662692) (lf 114331) (lf 114331)) (lf 60013)) (node (node (lf 42282633) (lf 15421665755220) (lf 42282633) (lf 42282633)) (node (lf 8036632260609156) (lf 17624970881032) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 27576901) (lf 17617732009002) (lf 27576901) (lf 27576901)) (lf 208167)) (node (node (lf 10351222039006754) (lf 15347295998984) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 29715958413) (lf 17618529454092) (lf 29715958413) (lf 29715958413)) (node (lf 121453) (lf 17623916009552) (lf 121453) (lf 121453)) (lf 199555)) (node (node (lf 16378902432910) (lf 16385209064484) (lf 16378902432910) (lf 16378902432910)) (node (lf 109141) (lf 13078754262052) (lf 109141) (lf 109141)) (lf 34557239985) (lf 33337213048)))) (node (node (node (node (lf 69253) (lf 17488084270200) (lf 69253) (lf 69253)) (node (lf 32664022707) (lf 15352405205034) (lf 32664022707) (lf 32664022707)) (node (lf 126681) (lf 12668048011312) (lf 126681) (lf 126681)) (lf 65399509)) (node (node (lf 20725263) (lf 16520352668712) (lf 20725263) (lf 20725263)) (node (lf 34276212407) (lf 5851894024521736) (lf 34276212407) (lf 34276212407)) (node (lf 113357) (lf 8177090014781476) (lf 113357) (lf 113357)) (lf 34560930529)) (node (node (lf 49102491) (lf 14596228294734) (lf 49102491) (lf 49102491)) (node (lf 5912387943877872648) (lf 15964430192652) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 27577895) (lf 8316592164207664) (lf 27577895) (lf 27577895)) (lf 212301)) (node (node (lf 14105727525) (lf 21512103438) (lf 14105727525) (lf 14105727525)) (node (lf 8389164252632206) (lf 16376747580430) (lf 8389164252632206) (lf 8389164252632206)) (lf 32409245391) (lf 16514593382430))) (node (node (node (lf 5509637) (lf 14044584515614) (lf 5509637) (lf 5509637)) (node (lf 8470160935) (lf 15971284734000) (lf 8470160935) (lf 8470160935)) (node (lf 31769177) (lf 16244145182788) (lf 31769177) (lf 31769177)) (lf 64868023)) (node (node (lf 21258761) (lf 14182029761590) (lf 21258761) (lf 21258761)) (node (lf 34544647857) (lf 17614501858312) (lf 34544647857) (lf 34544647857)) (node (lf 34553049809) (lf 17615851905062) (lf 34553049809) (lf 34553049809)) (lf 199555)) (node (node (lf 10069198377856014) (lf 7895344989902920) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 20748875) (lf 6204150601765900) (lf 20748875) (lf 20748875)) (node (lf 6489413298765219880) (lf 17624176057392) (lf 6489413298765219880) (lf 6489413298765219880)) (lf 211297)) (node (node (lf 22029) (lf 31730751508) (lf 22029) (lf 22029)) (node (lf 15192072781) (lf 17624167144462) (lf 15192072781) (lf 15192072781)) (lf 15195757105) (lf 50426915))) (node (node (node (lf 10231303) (lf 8459663699918878) (lf 10231303) (lf 10231303)) (node (lf 21456597838888) (lf 34415148094) (lf 21456597838888) (lf 21456597838888)) (node (lf 42523) (lf 7329778860313636) (lf 42523) (lf 42523)) (lf 8777846451450040)) (node (node (lf 8138259) (lf 27430843468) (lf 8138259) (lf 8138259)) (node (lf 100933) (lf 8175436989231112) (lf 100933) (lf 100933)) (node (lf 124647) (lf 8174891796815914) (lf 124647) (lf 124647)) (lf 215327)) (node (node (lf 26147) (lf 8459670142369870) (lf 26147) (lf 26147)) (node (lf 5984586550283113484) (lf 8385994004389900) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 120427) (lf 17624985036862) (lf 120427) (lf 120427)) (lf 215409)) (node (node (lf 50160271) (lf 15346766466084) (lf 50160271) (lf 50160271)) (node (lf 32405562057) (lf 16242520911892) (lf 32405562057) (lf 32405562057)) (lf 34557255377) (lf 27431632972))) (node (node (node (lf 37558923) (lf 27430787112) (lf 37558923) (lf 37558923)) (node (lf 33738815147) (lf 5990982246471688) (lf 33738815147) (lf 33738815147)) (node (lf 128715) (lf 8174890991509540) (lf 128715) (lf 128715)) (lf 13449173917023294)) (node (node (lf 56967817) (lf 17484860685408) (lf 56967817) (lf 56967817)) (node (lf 54366919) (lf 8313288797461516) (lf 54366919) (lf 54366919)) (node (lf 30722629) (lf 17618537318442) (lf 30722629) (lf 30722629)) (lf 199987)) (node (node (lf 60649127) (lf 14527762571272) (lf 60649127) (lf 60649127)) (node (lf 7754883078391948) (lf 8319473550413836) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 57965) (lf 8601235755161704) (lf 57965) (lf 57965)) (lf 210303)) (node (node (lf 90673) (lf 15347303863334) (lf 90673) (lf 90673)) (node (lf 6128983214411523092) (lf 16239850215460) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 9023792654426288) (lf 15420057501768)))) (node (node (node (node (lf 99973) (lf 17063668109342) (lf 99973) (lf 99973)) (node (lf 64317093) (lf 16247771682858) (lf 64317093) (lf 64317093)) (node (lf 108183) (lf 16241460828208) (lf 108183) (lf 108183)) (lf 31780467)) (node (node (lf 54337159) (lf 16522768597032) (lf 54337159) (lf 54337159)) (node (lf 25684700831) (lf 7329637663262728) (lf 25684700831) (lf 25684700831)) (node (lf 48671) (lf 17623367602212) (lf 48671) (lf 48671)) (lf 34560918209)) (node (node (lf 58016397) (lf 17482446339150) (lf 58016397) (lf 58016397)) (node (lf 31327621829) (lf 5851894561392652) (lf 31327621829) (lf 31327621829)) (node (lf 61197991) (lf 17618538891312) (lf 61197991) (lf 61197991)) (lf 213327)) (node (node (lf 7663276553) (lf 14522663851022) (lf 7663276553) (lf 7663276553)) (node (lf 10892384841) (lf 8174063404992526) (lf 10892384841) (lf 10892384841)) (lf 63299303) (lf 50415144))) (node (node (node (lf 18098693) (lf 16518485696542) (lf 18098693) (lf 18098693)) (node (lf 25684176551) (lf 16385212210224) (lf 25684176551) (lf 25684176551)) (node (lf 65385173) (lf 16383194750032) (lf 65385173) (lf 65385173)) (lf 13237654830239832)) (node (node (lf 18702447680520) (lf 17068247806006) (lf 18702447680520) (lf 18702447680520)) (node (lf 34544644769) (lf 8174474916549640) (lf 34544644769) (lf 34544644769)) (node (lf 9022690991124640) (lf 8598478117701670) (lf 9022690991124640) (lf 9022690991124640)) (lf 206089)) (node (node (lf 7824008820894862) (lf 8951013599386696) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 61710027) (lf 6907838048785420) (lf 61710027) (lf 61710027)) (node (lf 32407670473) (lf 8316593237949496) (lf 32407670473) (lf 32407670473)) (lf 218465)) (node (node (lf 25101) (lf 28364587050) (lf 25101) (lf 25101)) (node (lf 25469513) (lf 67190804) (lf 25469513) (lf 25469513)) (lf 15195230801) (lf 26894758984))) (node (node (node (lf 39657095) (lf 25817541672) (lf 39657095) (lf 39657095)) (node (lf 65368759) (lf 34418303056) (lf 65368759) (lf 65368759)) (node (lf 6237280849675981850) (lf 6204153822991396) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 65147)) (node (node (lf 81559) (lf 32262681712) (lf 81559) (lf 81559)) (node (lf 5840189336935760900) (lf 8316999112361992) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 120515) (lf 17615852953642) (lf 120515) (lf 120515)) (lf 198949)) (node (node (lf 91811) (lf 8459670947676244) (lf 91811) (lf 91811)) (node (lf 27567950477) (lf 7331012589678604) (lf 27567950477) (lf 27567950477)) (node (lf 62248651) (lf 17623912863812) (lf 62248651) (lf 62248651)) (lf 212339)) (node (node (lf 44912271) (lf 15348108648484) (lf 44912271) (lf 44912271)) (node (lf 16522794081480) (lf 16245742149652) (lf 16522794081480) (lf 16522794081480)) (lf 32408720081) (lf 28505374804))) (node (node (node (lf 44906123) (lf 32262643752) (lf 44906123) (lf 44906123)) (node (lf 17205419664554) (lf 17611012184072) (lf 17205419664554) (lf 17205419664554)) (node (lf 113245) (lf 17615851380772) (lf 113245) (lf 113245)) (lf 34560931567)) (node (node (lf 29033049224) (lf 14183106124872) (lf 29033049224) (lf 29033049224)) (node (lf 54365831) (lf 12113430980620) (lf 54365831) (lf 54365831)) (node (lf 64344805) (lf 17620147937322) (lf 64344805) (lf 64344805)) (lf 202041)) (node (node (lf 6587436581) (lf 16385201724424) (lf 6587436581) (lf 6587436581)) (node (lf 8318658068973708) (lf 17623898183692) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 32408718029) (lf 17624191786092) (lf 32408718029) (lf 32408718029)) (lf 217471)) (node (node (lf 29647401) (lf 15972892725286) (lf 29647401) (lf 29647401)) (node (lf 16796599297220) (lf 12666705834022) (lf 16796599297220) (lf 16796599297220)) (lf 6669628066400871474) (lf 16520106008652)))) (node (node (node (node (lf 99975) (lf 8456777481874462) (lf 99975) (lf 99975)) (node (lf 64057522) (lf 34415137834) (lf 64057522) (lf 64057522)) (node (lf 126663) (lf 15967656661048) (lf 126663) (lf 126663)) (lf 33353271)) (node (node (lf 12852749) (lf 17486992433192) (lf 12852749) (lf 12852749)) (node (lf 50163359) (lf 8596275067897864) (lf 50163359) (lf 50163359)) (node (lf 114335) (lf 17624172911652) (lf 114335) (lf 114335)) (lf 34557248193)) (node (node (lf 29569922188) (lf 17483251645524) (lf 29569922188) (lf 29569922188)) (node (lf 31327621769) (lf 6696319497816076) (lf 31327621769) (lf 31327621769)) (node (lf 60657319) (lf 17620149510192) (lf 60657319) (lf 60657319)) (lf 211285)) (node (node (lf 87595) (lf 15349981936654) (lf 87595) (lf 87595)) (node (lf 13040393801) (lf 7330463102296078) (lf 13040393801) (lf 13040393801)) (lf 66969323) (lf 25817597494))) (node (node (node (lf 51712645) (lf 8739489411272734) (lf 51712645) (lf 51712645)) (node (lf 8668436978558118) (lf 16246163167282) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 115417) (lf 16386952846444) (lf 115417) (lf 115417)) (lf 34559356661)) (node (node (lf 47003283) (lf 8458292531599414) (lf 47003283) (lf 47003283)) (node (lf 17618139967648) (lf 6908249828777992) (lf 17618139967648) (lf 17618139967648)) (node (lf 58983) (lf 17620146888742) (lf 58983) (lf 58983)) (lf 216337)) (node (node (lf 50676383) (lf 7895895282591820) (lf 50676383) (lf 50676383)) (node (lf 14649955909) (lf 8385581687526412) (lf 14649955909) (lf 14649955909)) (node (lf 33481411273) (lf 8317830188539960) (lf 33481411273) (lf 33481411273)) (lf 207203)) (node (node (lf 55821) (lf 29978869816) (lf 55821) (lf 55821)) (node (lf 30253883085) (lf 14315952294932) (lf 30253883085) (lf 30253883085)) (lf 12955629021863984) (lf 30115984480))) (node (node (node (lf 6977933276680327) (lf 16517131430952) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 99001) (lf 16799283079276) (lf 99001) (lf 99001)) (node (lf 128733) (lf 8174478674646052) (lf 128733) (lf 128733)) (lf 65922747)) (node (node (lf 48049811) (lf 14595958286412) (lf 48049811) (lf 48049811)) (node (lf 30791801541) (lf 8599298724896776) (lf 30791801541) (lf 30791801541)) (node (lf 100003) (lf 8316179042037802) (lf 100003) (lf 100003)) (lf 208165)) (node (node (lf 60115589) (lf 29972566024) (lf 60115589) (lf 60115589)) (node (lf 31867642573) (lf 7331424906542092) (lf 31867642573) (lf 31867642573)) (node (lf 62772907) (lf 8600957656027216) (lf 62772907) (lf 62772907)) (lf 213369)) (node (node (lf 62740111) (lf 15352403632164) (lf 62740111) (lf 62740111)) (node (lf 109267) (lf 11429486808100) (lf 109267) (lf 109267)) (lf 32408707761) (lf 30115987552))) (node (node (node (lf 20191755) (lf 14183076237352) (lf 20191755) (lf 20191755)) (node (lf 8809174868251802) (lf 7328125834763272) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 24422989) (lf 8175440747327524) (lf 24422989) (lf 24422989)) (lf 34560925375)) (node (node (lf 29039345800) (lf 17069324169288) (lf 29039345800) (lf 29039345800)) (node (lf 14112034373) (lf 34396448780) (lf 14112034373) (lf 14112034373)) (node (lf 62245573) (lf 17623906048042) (lf 62245573) (lf 62245573)) (lf 222127)) (node (node (lf 7663276583) (lf 14521858017292) (lf 7663276583) (lf 7663276583)) (node (lf 6020121941324106766) (lf 11428945218574) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 32274502860) (lf 13424767036446)) (node (node (lf 21035421025298) (lf 15348110221354) (lf 21035421025298) (lf 21035421025298)) (node (lf 45591) (lf 16377557605414) (lf 45591) (lf 45591)) (lf 65922739) (lf 17070935568468))))) (node (node (node (node (node (lf 5639) (lf 17074693664880) (lf 5639) (lf 5639)) (node (lf 49112723) (lf 15349989276714) (lf 49112723) (lf 49112723)) (node (lf 111315) (lf 16790411339818) (lf 111315) (lf 111315)) (lf 65399539)) (node (node (lf 27417449604) (lf 15420568410152) (lf 27417449604) (lf 27417449604)) (node (lf 25954186911) (lf 14315161690120) (lf 25954186911) (lf 25954186911)) (node (lf 115421) (lf 17617730436132) (lf 115421) (lf 115421)) (lf 9024755801373886)) (node (node (lf 95899) (lf 16520105222220) (lf 95899) (lf 95899)) (node (lf 14114132489) (lf 12665895284748) (lf 14114132489) (lf 14114132489)) (node (lf 8601235784829092) (lf 7331017421516848) (lf 8601235784829092) (lf 8601235784829092)) (lf 209221)) (node (node (lf 14103629321) (lf 15348102357004) (lf 14103629321) (lf 14103629321)) (node (lf 32132931271) (lf 14315163262990) (lf 32132931271) (lf 32132931271)) (lf 12886153900119142) (lf 14044987168798))) (node (node (node (lf 6836920372497540) (lf 16517680390174) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 7664854567) (lf 15350796159024) (lf 7664854567) (lf 7664854567)) (node (lf 23374409) (lf 16793095694398) (lf 23374409) (lf 23374409)) (lf 66973427)) (node (node (lf 12851721) (lf 16517686681654) (lf 12851721) (lf 12851721)) (node (lf 25954185905) (lf 7329775102217224) (lf 25954185905) (lf 25954185905)) (node (lf 24202299619408) (lf 7330466323521574) (lf 24202299619408) (lf 24202299619408)) (lf 9059871722946752)) (node (node (lf 10069194215795726) (lf 17487009741936) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 8177645701663880) (lf 7329775639088140) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 15194165801) (lf 8390122004863024) (lf 15194165801) (lf 15194165801)) (lf 217431)) (node (node (lf 25131) (lf 34418269198) (lf 25131) (lf 25131)) (node (lf 29663823) (lf 8388193296097294) (lf 29663823) (lf 29663823)) (lf 123505) (lf 16518894641206))) (node (node (node (lf 69127) (lf 7895889108576286) (lf 69127) (lf 69127)) (node (lf 94777) (lf 15352410447934) (lf 94777) (lf 94777)) (node (lf 63069) (lf 5992772710976548) (lf 63069) (lf 63069)) (lf 9024343486091480)) (node (node (lf 18977855382532) (lf 8952248134058038) (lf 18977855382532) (lf 18977855382532)) (node (lf 101059) (lf 17615844040712) (lf 101059) (lf 101059)) (node (lf 117443) (lf 6274935689863210) (lf 117443) (lf 117443)) (lf 206101)) (node (node (lf 18979) (lf 8952251086848076) (lf 18979) (lf 18979)) (node (lf 5984586550283113540) (lf 7330462833860620) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 17073763371208) (lf 17618542561342) (lf 17073763371208) (lf 17073763371208)) (lf 205711)) (node (node (lf 50160295) (lf 31733923948) (lf 50160295) (lf 50160295)) (node (lf 30253882057) (lf 16241447165972) (lf 30253882057) (lf 30253882057)) (lf 32409246417) (lf 26894762056))) (node (node (node (lf 52761221) (lf 28502960168) (lf 52761221) (lf 52761221)) (node (lf 25684698779) (lf 34423815796) (lf 25684698779) (lf 25684698779)) (node (lf 108235) (lf 6697147352768548) (lf 108235) (lf 108235)) (lf 26129806186588)) (node (node (lf 48579223) (lf 16521177391188) (lf 48579223) (lf 48579223)) (node (lf 8036632797480068) (lf 5780013988191244) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 27576869) (lf 7331841249937450) (lf 27576869) (lf 27576869)) (lf 197931)) (node (node (lf 10351220159693830) (lf 15348101308424) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 31863442061) (lf 8177086793555980) (lf 31863442061) (lf 31863442061)) (node (lf 55915) (lf 8601369972890704) (lf 55915) (lf 55915)) (lf 201607)) (node (node (lf 16380783056014) (lf 34415134756) (lf 16380783056014) (lf 16380783056014)) (node (lf 15725791765) (lf 13491071125540) (lf 15725791765) (lf 15725791765)) (lf 9023792654438608) (lf 34141718142)))) (node (node (node (node (lf 71301) (lf 25811243038) (lf 71301) (lf 71301)) (node (lf 8527424342803602) (lf 15971283161130) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 111255) (lf 13492681738288) (lf 111255) (lf 111255)) (lf 64342741)) (node (node (lf 41754251) (lf 17070110579752) (lf 41754251) (lf 41754251)) (node (lf 50691743) (lf 5992631513925640) (lf 50691743) (lf 50691743)) (node (lf 49759) (lf 8317827504185380) (lf 49759) (lf 49759)) (lf 34560930497)) (node (node (lf 49100435) (lf 15420862021710) (lf 49100435) (lf 49100435)) (node (lf 5912387943877871624) (lf 16239308101644) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 29150759) (lf 7331842055243824) (lf 29150759) (lf 29150759)) (lf 216397)) (node (node (lf 7661177353) (lf 29972569102) (lf 7661177353) (lf 7661177353)) (node (lf 8389164252630158) (lf 34401754126) (lf 8389164252630158) (lf 8389164252630158)) (lf 63299307) (lf 16518888349726))) (node (node (node (lf 9703941) (lf 14182023470110) (lf 9703941) (lf 9703941)) (node (lf 5588619561848556566) (lf 15972895346736) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 31765065) (lf 34411200580) (lf 31765065) (lf 31765065)) (lf 8953906156129462)) (node (node (lf 18702438766600) (lf 14594346625078) (lf 18702438766600) (lf 18702438766600)) (node (lf 34544647841) (lf 6204150064894984) (lf 34544647841) (lf 34544647841)) (node (lf 34553045665) (lf 8175441015762982) (lf 34553045665) (lf 34553045665)) (lf 201607)) (node (node (lf 7821947101064334) (lf 8458294947518536) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 54368971) (lf 6274519346467852) (lf 54368971) (lf 54368971)) (node (lf 6489131342348980264) (lf 17624981366832) (lf 6489131342348980264) (lf 6489131342348980264)) (lf 213345)) (node (node (lf 55851) (lf 67216916) (lf 55851) (lf 55851)) (node (lf 25469517) (lf 17624972453902) (lf 25469517) (lf 25469517)) (lf 15195755089) (lf 50427043))) (node (node (node (lf 37556871) (lf 8952244912832542) (lf 37556871) (lf 37556871)) (node (lf 41907417654) (lf 34418293822) (lf 41907417654) (lf 41907417654)) (node (lf 63051) (lf 8174203796737060) (lf 63051) (lf 63051)) (lf 9024343482937528)) (node (node (lf 8138247) (lf 27699278926) (lf 8138247) (lf 8138247)) (node (lf 11428729413) (lf 8316174478635016) (lf 11428729413) (lf 11428729413)) (node (lf 118467) (lf 8315629286219818) (lf 118467) (lf 118467)) (lf 217375)) (node (node (lf 84643) (lf 8741145121177678) (lf 84643) (lf 84643)) (node (lf 5984586550283110412) (lf 8597100238495756) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 29153899) (lf 17620154753092) (lf 29153899) (lf 29153899)) (lf 216433)) (node (node (lf 62750385) (lf 14522669618212) (lf 62750385) (lf 62750385)) (node (lf 15421268400328) (lf 16792278822932) (lf 15421268400328) (lf 15421268400328)) (lf 34557255345) (lf 27699267150))) (node (node (node (lf 40704651) (lf 27699223592) (lf 40704651) (lf 40704651)) (node (lf 25145726619) (lf 6202088480577544) (lf 25145726619) (lf 25145726619)) (node (lf 104091) (lf 8315628480913444) (lf 104091) (lf 104091)) (lf 13449173914926142)) (node (node (lf 56980129) (lf 17074691305584) (lf 56980129) (lf 56980129)) (node (lf 60658375) (lf 17611281669132) (lf 60658375) (lf 60658375)) (node (lf 30722597) (lf 8177090820087850) (lf 30722597) (lf 30722597)) (lf 207155)) (node (node (lf 60640903) (lf 15352396292104) (lf 60640903) (lf 60640903)) (node (lf 8317833031813260) (lf 17623361310732) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 29678157) (lf 17623922301032) (lf 29678157) (lf 29678157)) (lf 211867)) (node (node (lf 25129) (lf 15348109172774) (lf 25129) (lf 25129)) (node (lf 32941386437) (lf 16377289169956) (lf 32941386437) (lf 32941386437)) (lf 9023792653377712) (lf 16519569137736)))) (node (node (node (node (lf 71303) (lf 13218608606238) (lf 71303) (lf 71303)) (node (lf 64320165) (lf 16383600024618) (lf 64320165) (lf 64320165)) (node (lf 114375) (lf 16791216646192) (lf 114375) (lf 114375)) (lf 33354359)) (node (node (lf 54345359) (lf 17072526508072) (lf 54345359) (lf 54345359)) (node (lf 34275686071) (lf 8174062599686152) (lf 34275686071) (lf 34275686071)) (node (lf 115423) (lf 8390120394250276) (lf 115423) (lf 115423)) (lf 34559353569)) (node (node (lf 42022028) (lf 15421667328084) (lf 42022028) (lf 42022028)) (node (lf 28104297097) (lf 5992632050796556) (lf 28104297097) (lf 28104297097)) (node (lf 64872167) (lf 8177091625394224) (lf 64872167) (lf 64872167)) (lf 215375)) (node (node (lf 14107828777) (lf 15347297571854) (lf 14107828777) (lf 14107828777)) (node (lf 13040393805) (lf 8314800894396430) (lf 13040393805) (lf 13040393805)) (lf 34288819919) (lf 51216424))) (node (node (node (lf 18106885) (lf 17068241514526) (lf 18106885) (lf 18106885)) (node (lf 33201943223) (lf 16797529073712) (lf 33201943223) (lf 33201943223)) (node (lf 111317) (lf 16795511613520) (lf 111317) (lf 111317)) (lf 13237654830231608)) (node (node (lf 18702447679496) (lf 17480564669494) (lf 18702447679496) (lf 18702447679496)) (node (lf 34544640673) (lf 8315212405953544) (lf 34544640673) (lf 34544640673)) (node (lf 9022690991120544) (lf 8177090283216934) (lf 9022690991120544) (lf 9022690991120544)) (lf 208137)) (node (node (lf 7824008685366414) (lf 8459669337063496) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 54367883) (lf 7330050516997132) (lf 54367883) (lf 54367883)) (node (lf 33481412297) (lf 7331843128985656) (lf 33481412297) (lf 33481412297)) (lf 220075)) (node (node (lf 55857) (lf 29975199786) (lf 55857) (lf 55857)) (node (lf 29663817) (lf 12116652214292) (lf 29663817) (lf 29663817)) (lf 15195230769) (lf 27431629900))) (node (node (node (lf 43851399) (lf 13768341875752) (lf 43851399) (lf 43851399)) (node (lf 50688695) (lf 16248990390376) (lf 50688695) (lf 50688695)) (node (lf 114397) (lf 6485628801799204) (lf 114397) (lf 114397)) (lf 66975475)) (node (node (lf 77447) (lf 33336423544) (lf 77447) (lf 77447)) (node (lf 28642218693) (lf 8177086256685064) (lf 28642218693) (lf 28642218693)) (node (lf 120483) (lf 6908804147998762) (lf 120483) (lf 120483)) (lf 199973)) (node (node (lf 84517) (lf 8741145926484052) (lf 84517) (lf 84517)) (node (lf 31863445133) (lf 8175437526102028) (lf 31863445133) (lf 31863445133)) (node (lf 62248619) (lf 17624986609732) (lf 62248619) (lf 62248619)) (lf 205173)) (node (node (lf 62740135) (lf 15349182394404) (lf 62740135) (lf 62740135)) (node (lf 16522794080456) (lf 16248963387412) (lf 16522794080456) (lf 16522794080456)) (lf 32408720049) (lf 30115151907))) (node (node (node (lf 53302923) (lf 33336389672) (lf 53302923) (lf 53302923)) (node (lf 17205419664538) (lf 11014210853896) (lf 17205419664538) (lf 17205419664538)) (node (lf 25475669) (lf 7330603494040612) (lf 25475669) (lf 25475669)) (lf 34560931519)) (node (node (lf 29039345814) (lf 14595422988360) (lf 29039345814) (lf 29039345814)) (node (lf 60657287) (lf 12663188891660) (lf 60657287) (lf 60657287)) (node (lf 61196997) (lf 8319477576945706) (lf 61196997) (lf 61196997)) (lf 205113)) (node (node (lf 7661178405) (lf 34418266120) (lf 7661178405) (lf 7661178405)) (node (lf 106063) (lf 17624166620172) (lf 106063) (lf 106063)) (node (lf 16524545476812) (lf 17624997095532) (lf 16524545476812) (lf 16524545476812)) (lf 219519)) (node (node (lf 63275697) (lf 16385209588774) (lf 63275697) (lf 63275697)) (node (lf 16797136168132) (lf 14315973287974) (lf 16797136168132) (lf 16797136168132)) (lf 64875251) (lf 17482178690124)))) (node (node (node (node (lf 75403) (lf 8949358694788126) (lf 75403) (lf 75403)) (node (lf 32797451428) (lf 34418283562) (lf 32797451428) (lf 32797451428)) (node (lf 102039) (lf 16242534570040) (lf 102039) (lf 102039)) (lf 65400563)) (node (node (lf 21241357) (lf 17488066179112) (lf 21241357) (lf 21241357)) (node (lf 66944695) (lf 17614233421832) (lf 66944695) (lf 66944695)) (node (lf 115297) (lf 17624978221092) (lf 115297) (lf 115297)) (lf 17695061958880)) (node (node (lf 57750668) (lf 16522789576800) (lf 57750668) (lf 57750668)) (node (lf 8177645701663940) (lf 7329638200133644) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 8671741968485542) (lf 8319478382252080) (lf 8671741968485542) (lf 8671741968485542)) (lf 212309)) (node (node (lf 20492642436106) (lf 15352397864974) (lf 20492642436106) (lf 20492642436106)) (node (lf 15187877449) (lf 17615845613582) (lf 15187877449) (lf 15187877449)) (lf 62772943) (lf 25817548342))) (node (node (node (lf 43326085) (lf 8950595645378590) (lf 43326085) (lf 43326085)) (node (lf 8668436978558102) (lf 15349992946744) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 65385161) (lf 16799269709932) (lf 65385161) (lf 65385161)) (lf 34559356601)) (node (node (lf 14455021317267) (lf 7895480012938294) (lf 14455021317267) (lf 14455021317267)) (node (lf 17618139963552) (lf 7330462296989704) (lf 17618139963552) (lf 17618139963552)) (node (lf 6381115388755739682) (lf 8319477040074790) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 218385)) (node (node (lf 98977) (lf 8458845240207436) (lf 98977) (lf 98977)) (node (lf 14651005509) (lf 8596687921632268) (lf 14651005509) (lf 14651005509)) (node (lf 33483510473) (lf 8599305167347768) (lf 33483510473) (lf 33483510473)) (lf 199017)) (node (node (lf 46487207) (lf 29980442686) (lf 46487207) (lf 46487207)) (node (lf 32401366733) (lf 16240104983572) (lf 32401366733) (lf 32401366733)) (lf 12955629020815408) (lf 32263468144))) (node (node (node (lf 70153) (lf 17066889341992) (lf 70153) (lf 70153)) (node (lf 65372857) (lf 34421712492) (lf 65372857) (lf 65372857)) (node (lf 113307) (lf 8315216164049956) (lf 113307) (lf 113307)) (lf 65918651)) (node (node (lf 41758343) (lf 15420860448846) (lf 41758343) (lf 41758343)) (node (lf 28642216581) (lf 17620139024392) (lf 28642216581) (lf 28642216581)) (node (lf 8530729332999330) (lf 8386547786739754) (lf 8530729332999330) (lf 8530729332999330)) (lf 197927)) (node (node (lf 30644978820) (lf 15346490689544) (lf 30644978820) (lf 30644978820)) (node (lf 29717011085) (lf 8316587332369420) (lf 29717011085) (lf 29717011085)) (node (lf 65918635) (lf 17623379136592) (lf 65918635) (lf 65918635)) (lf 214393)) (node (node (lf 62738063) (lf 15972892200996) (lf 62738063) (lf 62738063)) (node (lf 108227) (lf 11704364717092) (lf 108227) (lf 108227)) (lf 34557252305) (lf 32262669936))) (node (node (node (lf 20191749) (lf 15420031537192) (lf 20191749) (lf 20191749)) (node (lf 97855) (lf 14311925753864) (lf 97855) (lf 97855)) (node (lf 47701) (lf 8316178236731428) (lf 47701) (lf 47701)) (lf 34291445487)) (node (node (lf 79387) (lf 17481641032776) (lf 79387) (lf 79387)) (node (lf 14112034313) (lf 11291505739788) (lf 14112034313) (lf 14112034313)) (node (lf 62245541) (lf 17624979793962) (lf 62245541) (lf 62245541)) (lf 198981)) (node (node (lf 6587436553) (lf 15346491738124) (lf 6587436553) (lf 6587436553)) (node (lf 6020685853485732878) (lf 12116139991054) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 31871060172) (lf 26221296670)) (node (node (lf 21043474884130) (lf 14523744937002) (lf 21043474884130) (lf 21043474884130)) (node (lf 60999) (lf 16789874468902) (lf 60999) (lf 60999)) (lf 8813030826419378) (lf 16522781974624))))) (node (node (node (node (node (lf 17939) (lf 17487010528368) (lf 17939) (lf 17939)) (node (lf 63796915) (lf 14526160865322) (lf 63796915) (lf 63796915)) (node (lf 114393) (lf 34404384810) (lf 114393) (lf 114393)) (lf 64349909)) (node (node (lf 73231) (lf 16520084232232) (lf 73231) (lf 73231)) (node (lf 34276212411) (lf 15964429144072) (lf 34276212411) (lf 34276212411)) (node (lf 58043085) (lf 8317002870458404) (lf 58043085) (lf 58043085)) (lf 8989227831901374)) (node (node (lf 41760403) (lf 17069861040204) (lf 41760403) (lf 41760403)) (node (lf 5912387943877872708) (lf 13490529011724) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 29151847) (lf 8175442357940272) (lf 29151847) (lf 29151847)) (lf 214345)) (node (node (lf 7663276581) (lf 15349981412364) (lf 7663276581) (lf 7663276581)) (node (lf 8389164252632262) (lf 15964430716942) (lf 8389164252632262) (lf 8389164252632262)) (lf 12885191691914318) (lf 14594742986782))) (node (node (node (lf 68101) (lf 17479753071646) (lf 68101) (lf 68101)) (node (lf 8470687271) (lf 14527773057072) (lf 8470687271) (lf 8470687271)) (node (lf 31765077) (lf 34409627710) (lf 31765077) (lf 31765077)) (lf 66973415)) (node (node (lf 21240329) (lf 13769712898102) (lf 21240329) (lf 21240329)) (node (lf 34544647865) (lf 8174200038640648) (lf 34544647865) (lf 34544647865)) (node (lf 24202299617360) (lf 8174891259944998) (lf 24202299617360) (lf 24202299617360)) (lf 17694254547136)) (node (node (lf 10069198377858070) (lf 17488083483768) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 8177645701662856) (lf 8314938064915468) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 16267907625) (lf 8601228238968880) (lf 16267907625) (lf 16267907625)) (lf 212315)) (node (node (lf 22053) (lf 28364526612) (lf 22053) (lf 22053)) (node (lf 13040392777) (lf 17620140597262) (lf 13040392777) (lf 13040392777)) (lf 15195757161) (lf 17068650459190))) (node (node (node (lf 3936775) (lf 8458839066191902) (lf 3936775) (lf 3936775)) (node (lf 16255315497) (lf 15972899016766) (lf 16255315497) (lf 16255315497)) (node (lf 47643) (lf 6203878945082404) (lf 47643) (lf 47643)) (lf 9024343486091448)) (node (node (lf 37066123780) (lf 8742241411588150) (lf 37066123780) (lf 37066123780)) (node (lf 102083) (lf 7330599735944200) (lf 102083) (lf 102083)) (node (lf 117411) (lf 6908254392180778) (lf 117411) (lf 117411)) (lf 208149)) (node (node (lf 20003) (lf 7895895551027278) (lf 20003) (lf 20003)) (node (lf 5984022775292528652) (lf 8174887770284044) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 17074703682760) (lf 8317830993846334) (lf 17074703682760) (lf 17074703682760)) (lf 209263)) (node (node (lf 46485135) (lf 32002359406) (lf 46485135) (lf 46485135)) (node (lf 32401365705) (lf 34405900308) (lf 32401365705) (lf 32401365705)) (lf 32409246385) (lf 27430787107))) (node (node (node (lf 26879528068) (lf 32261070888) (lf 26879528068) (lf 26879528068)) (node (lf 33738815155) (lf 5005819820644360) (lf 33738815155) (lf 33738815155)) (node (lf 128723) (lf 6908253586874404) (lf 128723) (lf 128723)) (lf 130687)) (node (node (lf 48574089) (lf 17070933209172) (lf 48574089) (lf 48574089)) (node (lf 101959) (lf 6202226456402956) (lf 101959) (lf 101959)) (node (lf 28625477) (lf 8176266186360874) (lf 28625477) (lf 28625477)) (lf 199979)) (node (node (lf 5299825683971458054) (lf 15349175054344) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 31867640461) (lf 8317824282959884) (lf 31867640461) (lf 31867640461)) (node (lf 29678181) (lf 17624184446032) (lf 29678181) (lf 29678181)) (lf 212349)) (node (node (lf 16380783053966) (lf 34418280484) (lf 16380783053966) (lf 16380783053966)) (node (lf 6128983214411523140) (lf 14315704852516) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 9023792654438576) (lf 34142519422)))) (node (node (node (node (lf 75397) (lf 13765120643102) (lf 75397) (lf 75397)) (node (lf 48588453) (lf 15972893773866) (lf 48588453) (lf 48588453)) (node (lf 108231) (lf 14317315465264) (lf 108231) (lf 108231)) (lf 17075377129684)) (node (node (lf 54337163) (lf 16521157978152) (lf 54337163) (lf 54337163)) (node (lf 66945727) (lf 6203737748031496) (lf 66945727) (lf 66945727)) (node (lf 48719) (lf 17620146364452) (lf 48719) (lf 48719)) (lf 34560926433)) (node (node (lf 49100427) (lf 16520373657678) (lf 49100427) (lf 49100427)) (node (lf 28104298121) (lf 16789063919628) (lf 28104298121) (lf 28104298121)) (node (lf 62771943) (lf 8176266991667248) (lf 62771943) (lf 62771943)) (lf 221517)) (node (node (lf 14107824677) (lf 15346492262414) (lf 14107824677) (lf 14107824677)) (node (lf 8389164117101710) (lf 5851894829828110) (lf 8389164117101710) (lf 8389164117101710)) (lf 34288819943) (lf 17068644167710))) (node (node (node (lf 18092549) (lf 14594340333598) (lf 18092549) (lf 18092549)) (node (lf 25684176563) (lf 16246162642992) (lf 25684176563) (lf 25684176563)) (node (lf 59093717) (lf 15970877886544) (lf 59093717) (lf 59093717)) (lf 127609)) (node (node (lf 9575653212428296) (lf 15418980352054) (lf 9575653212428296) (lf 9575653212428296)) (node (lf 25952608929) (lf 6907837511914504) (lf 25952608929) (lf 25952608929)) (node (lf 9022690991124688) (lf 8316178505166886) (lf 9022690991124688) (lf 9022690991124688)) (lf 204035)) (node (node (lf 7824008820896918) (lf 7473269960645704) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 61709003) (lf 6485625580573708) (lf 61709003) (lf 61709003)) (node (lf 6489412817325690920) (lf 8317829383233586) (lf 6489412817325690920) (lf 6489412817325690920)) (lf 215393)) (node (node (lf 25125) (lf 29973626916) (lf 25125) (lf 25125)) (node (lf 29663821) (lf 23664287764) (lf 29663821) (lf 29663821)) (lf 15195755057) (lf 50426947))) (node (node (node (lf 43848327) (lf 8742238190362654) (lf 43848327) (lf 43848327)) (node (lf 50688695) (lf 16246167885892) (lf 50688695) (lf 50688695)) (node (lf 38427) (lf 8314941286140964) (lf 38427) (lf 38427)) (lf 9024343214502072)) (node (node (lf 14433815) (lf 28504585300) (lf 14433815) (lf 14433815)) (node (lf 5840188786643076100) (lf 7331424369671176) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 118435) (lf 8385998030921770) (lf 118435) (lf 118435)) (lf 218399)) (node (node (lf 85667) (lf 8952251355283534) (lf 85667) (lf 85667)) (node (lf 28105348749) (lf 17615845089292) (lf 28105348749) (lf 28105348749)) (node (lf 62773995) (lf 8319481066606660) (lf 62773995) (lf 62773995)) (lf 218023)) (node (node (lf 62743183) (lf 15347303339044) (lf 62743183) (lf 62743183)) (node (lf 16520780028104) (lf 34409577492) (lf 16520780028104) (lf 16520780028104)) (lf 32409232049) (lf 27700068430))) (node (node (node (lf 44898955) (lf 28504533032) (lf 44898955) (lf 44898955)) (node (lf 33737762475) (lf 7327988395808776) (lf 33737762475) (lf 33737762475)) (node (lf 128667) (lf 8385997225615396) (lf 128667) (lf 128667)) (lf 13449173378055230)) (node (node (lf 56980105) (lf 17487008169072) (lf 56980105) (lf 56980105)) (node (lf 52792967) (lf 21511546892) (lf 52792967) (lf 52792967)) (node (lf 26511909) (lf 8317828309491754) (lf 26511909) (lf 26511909)) (lf 214327)) (node (node (lf 31052353159) (lf 15972884860936) (lf 31052353159) (lf 31052353159)) (node (lf 8318658068976780) (lf 8390117173024780) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 55885) (lf 17624190737512) (lf 55885) (lf 55885)) (lf 213375)) (node (node (lf 29647401) (lf 15349182918694) (lf 29647401) (lf 29647401)) (node (lf 15147331855556) (lf 34402811940) (lf 15147331855556) (lf 15147331855556)) (lf 9023792384942256) (lf 15420594372684)))) (node (node (node (node (lf 75399) (lf 7260508821941278) (lf 75399) (lf 75399)) (node (lf 48325796) (lf 16385210637354) (lf 48325796) (lf 48325796)) (node (lf 126687) (lf 13080633310258) (lf 126687) (lf 126687)) (lf 31780455)) (node (node (lf 14177456166022) (lf 17484844941352) (lf 14177456166022) (lf 14177456166022)) (node (lf 50165407) (lf 8314800089090056) (lf 50165407) (lf 50165407)) (node (lf 114383) (lf 8601226628356132) (lf 114383) (lf 114383)) (lf 34559353537)) (node (node (lf 29569922188) (lf 16521178964052) (lf 29569922188) (lf 29569922188)) (node (lf 31325522569) (lf 6203738284902412) (lf 31325522569) (lf 31325522569)) (node (lf 62770855) (lf 8317829114798128) (lf 62770855) (lf 62770855)) (lf 216399)) (node (node (lf 14105727497) (lf 15348102881294) (lf 14105727497) (lf 14105727497)) (node (lf 15187877453) (lf 17614234994702) (lf 15187877453) (lf 15187877453)) (lf 66970351) (lf 26221308982))) (node (node (node (lf 37032581) (lf 17480558378014) (lf 37032581) (lf 37032581)) (node (lf 33200369319) (lf 34415140912) (lf 33200369319) (lf 33200369319)) (node (lf 59093705) (lf 34414346320) (lf 59093705) (lf 59093705)) (lf 6777679273082794040)) (node (node (lf 13380115) (lf 8458017653690422) (lf 13380115) (lf 13380115)) (node (lf 13288408703136) (lf 17615038731272) (lf 13288408703136) (lf 13288408703136)) (node (lf 52837) (lf 8317827772620838) (lf 52837) (lf 52837)) (lf 211217)) (node (node (lf 82591) (lf 7895482965728332) (lf 82591) (lf 82591)) (node (lf 8247326714725514) (lf 8174475453420556) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 33483510501) (lf 8317005554812984) (lf 33483510501) (lf 33483510501)) (lf 221537)) (node (node (lf 18957) (lf 28366159920) (lf 18957) (lf 18957)) (node (lf 29672017) (lf 14315683858452) (lf 29672017) (lf 29672017)) (lf 15195218481) (lf 27700065358))) (node (node (node (lf 52240007) (lf 14180660309032) (lf 52240007) (lf 52240007)) (node (lf 33470902967) (lf 16386432490600) (lf 33470902967) (lf 33470902967)) (node (lf 113363) (lf 6696735035905060) (lf 113363) (lf 113363)) (lf 66975467)) (node (node (lf 93847) (lf 34141729918) (lf 93847) (lf 93847)) (node (lf 30789702341) (lf 8317823746088968) (lf 30789702341) (lf 30789702341)) (node (lf 124611) (lf 7331016616210474) (lf 124611) (lf 124611)) (lf 204069)) (node (node (lf 10766853) (lf 8953353282838624) (lf 10766853) (lf 10766853)) (node (lf 31864494789) (lf 8316175015505932) (lf 31864494789) (lf 31864494789)) (node (lf 65920747) (lf 8319482677219408) (lf 65920747) (lf 65920747)) (lf 203659)) (node (node (lf 50157199) (lf 15349987703844) (lf 50157199) (lf 50157199)) (node (lf 43603) (lf 34420609044) (lf 43603) (lf 43603)) (lf 34557254353) (lf 30115186272))) (node (node (node (lf 7118946179815563) (lf 34141699112) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 17205419660442) (lf 5780013451320328) (lf 17205419660442) (lf 17205419660442)) (node (lf 25475661) (lf 6697697108586532) (lf 25475661) (lf 25475661)) (lf 34560929519)) (node (node (lf 29039340680) (lf 15420056715336) (lf 29039340680) (lf 29039340680)) (node (lf 8106588688450694) (lf 13487825758220) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 61196965) (lf 17623369175082) (lf 61196965) (lf 61196965)) (lf 207161)) (node (node (lf 5513169417) (lf 15343538936844) (lf 5513169417) (lf 5513169417)) (node (lf 14919441935) (lf 17624971929612) (lf 14919441935) (lf 14919441935)) (lf 32274502884) (lf 26213896222)) (node (node (lf 63013041) (lf 34418281510) (lf 63013041) (lf 63013041)) (node (lf 45639) (lf 15965240741926) (lf 45639) (lf 45639)) (lf 65923827) (lf 15421668114516)))) (node (node (node (node (lf 83595) (lf 25818643486) (lf 83595) (lf 83595)) (node (lf 64054436) (lf 15349185540144) (lf 64054436) (lf 64054436)) (node (lf 126615) (lf 16379973524536) (lf 126615) (lf 126615)) (lf 66974455)) (node (node (lf 12852745) (lf 25818655798) (lf 12852745) (lf 12852745)) (node (lf 34275683999) (lf 5992768952880136) (lf 34275683999) (lf 34275683999)) (node (lf 12391577405141072) (lf 17615046595622) (lf 12391577405141072) (lf 12391577405141072)) (lf 17695061958848)) (node (node (lf 57753740) (lf 17072545394784) (lf 57753740) (lf 57753740)) (node (lf 7614145052117128) (lf 8174063136557068) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 119401) (lf 8389847126954032) (lf 119401) (lf 119401)) (lf 217429)) (node (node (lf 49108619) (lf 16246153730062) (lf 49108619) (lf 49108619)) (node (lf 21274185) (lf 8316175283941390) (lf 21274185) (lf 21274185)) (lf 66969319) (lf 26222881846))) (node (node (node (lf 51714693) (lf 7473126884546590) (lf 51714693) (lf 51714693)) (node (lf 8668024526163094) (lf 15972897443896) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 111305) (lf 34421686380) (lf 111305) (lf 111305)) (lf 33485083321)) (node (node (lf 37049607172) (lf 8951011183467574) (lf 37049607172) (lf 37049607172)) (node (lf 9020487663444128) (lf 8174887233413128) (lf 9020487663444128) (lf 9020487663444128)) (node (lf 118501) (lf 17623904999462) (lf 118501) (lf 118501)) (lf 220433)) (node (node (lf 115361) (lf 8740320219015244) (lf 115361) (lf 115361)) (node (lf 10891856397) (lf 17615039779852) (lf 10891856397) (lf 10891856397)) (node (lf 8742248285587656) (lf 8319479455993912) (lf 8742248285587656) (lf 8742248285587656)) (lf 201065)) (node (node (lf 50160299) (lf 28374548560) (lf 50160299) (lf 50160299)) (node (lf 30253883081) (lf 16789862894612) (lf 30253883081) (lf 30253883081)) (lf 12955628752379952) (lf 33337209976))) (node (node (node (lf 19157513) (lf 17479207775272) (lf 19157513) (lf 19157513)) (node (lf 127673) (lf 34421718636) (lf 127673) (lf 127673)) (node (lf 114379) (lf 8385584908751908) (lf 114379) (lf 114379)) (lf 17488499299514)) (node (node (lf 48053911) (lf 16520372084814) (lf 48053911) (lf 48053911)) (node (lf 7473132551373956) (lf 8319473013542920) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 117349) (lf 17616926699562) (lf 117349) (lf 117349)) (lf 200999)) (node (node (lf 85543) (lf 15346759126024) (lf 85543) (lf 85543)) (node (lf 31864494733) (lf 7331837223405580) (lf 31864494733) (lf 31864494733)) (node (lf 61707947) (lf 8390126299830352) (lf 61707947) (lf 61707947)) (lf 215971)) (node (node (lf 62750351) (lf 16246159497252) (lf 62750351) (lf 62750351)) (node (lf 124627) (lf 12116681580580) (lf 124627) (lf 124627)) (lf 34557252273) (lf 32263471216))) (node (node (node (lf 39437) (lf 16519547359272) (lf 39437) (lf 39437)) (node (lf 17062194719) (lf 11291504691208) (lf 17062194719) (lf 17062194719)) (node (lf 47693) (lf 17616925126692) (lf 47693) (lf 47693)) (lf 9024756340350174)) (node (node (lf 81563) (lf 14183642995788) (lf 81563) (lf 81563)) (node (lf 14114132549) (lf 11428944694284) (lf 14114132549) (lf 14114132549)) (node (lf 64342725) (lf 8315767530480688) (lf 64342725) (lf 64342725)) (lf 200005)) (node (node (lf 14105727527) (lf 14522663326732) (lf 14105727527) (lf 14105727527)) (node (lf 6020685853485730830) (lf 12253578945550) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 32274499788) (lf 25812614174)) (node (node (lf 21043474088978) (lf 14524550246442) (lf 21043474088978) (lf 21043474088978)) (node (lf 36375) (lf 12117486886954) (lf 36375) (lf 36375)) (lf 125557) (lf 16522790363232))))) (node (node (node (node (node (lf 4650039322884967428) (lf 17488075881592) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 25146779283) (lf 14527771484202) (lf 25146779283) (lf 25146779283)) (node (lf 111303) (lf 12255731147824) (lf 111303) (lf 111303)) (lf 65399525)) (node (node (lf 8134155) (lf 15420836846632) (lf 8134155) (lf 8134155)) (node (lf 50691767) (lf 16239307053064) (lf 50691767) (lf 50691767)) (node (lf 113365) (lf 17618535745572) (lf 113365) (lf 113365)) (lf 34560930545)) (node (node (lf 41760395) (lf 17482177903692) (lf 41760395) (lf 41760395)) (node (lf 5911824443228325896) (lf 14315162738700) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 27577927) (lf 6909217270168624) (lf 27577927) (lf 27577927)) (lf 216393)) (node (node (lf 6587435529) (lf 34418268172) (lf 6587435529) (lf 6587435529)) (node (lf 7825252091006094) (lf 16239308625934) (lf 7825252091006094) (lf 7825252091006094)) (lf 34288819947) (lf 15419376713758))) (node (node (node (lf 3412485) (lf 13769706606622) (lf 3412485) (lf 3412485)) (node (lf 8470687255) (lf 15352406777904) (lf 8470687255) (lf 8470687255)) (node (lf 25473609) (lf 14319999819844) (lf 25473609) (lf 25473609)) (lf 66973367)) (node (node (lf 21258765) (lf 14044590807094) (lf 21258765) (lf 21258765)) (node (lf 25954181793) (lf 8314937528044552) (lf 25954181793) (lf 25954181793)) (node (lf 34553051857) (lf 8315628749348902) (lf 34553051857) (lf 34553051857)) (lf 197891)) (node (node (lf 10069198377858062) (lf 7473132521691208) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 104011) (lf 17614502906892) (lf 104011) (lf 104011)) (node (lf 6489413298765219912) (lf 17623907620912) (lf 6489413298765219912) (lf 6489413298765219912)) (lf 207763)) (node (node (lf 28595749) (lf 29976715284) (lf 28595749) (lf 28595749)) (node (lf 21273161) (lf 17623898707982) (lf 21273161) (lf 21273161)) (lf 15195757137) (lf 17480967322678))) (node (node (node (lf 10228231) (lf 8740314044999710) (lf 10228231) (lf 10228231)) (node (lf 41890901032) (lf 16247776925758) (lf 41890901032) (lf 41890901032)) (node (lf 42571) (lf 6485353923890212) (lf 42571) (lf 42571)) (lf 9024343486083256)) (node (node (lf 77335) (lf 26893972552) (lf 77335) (lf 77335)) (node (lf 104131) (lf 7331012052807688) (lf 104131) (lf 104131)) (node (lf 120551) (lf 7330466860392490) (lf 120551) (lf 120551)) (lf 210207)) (node (node (lf 22051) (lf 8740320487450702) (lf 22051) (lf 22051)) (node (lf 5984585725245949964) (lf 8315625259687948) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 17074703681736) (lf 17623911290942) (lf 17074703681736) (lf 17074703681736)) (lf 211313)) (node (node (lf 62743207) (lf 67223200) (lf 62743207) (lf 62743207)) (node (lf 32405562061) (lf 14318368223252) (lf 32405562061) (lf 32405562061)) (lf 32409244337) (lf 27430831692))) (node (node (node (lf 11279883) (lf 26893914152) (lf 11279883) (lf 11279883)) (node (lf 25684694683) (lf 5779876012365832) (lf 25684694683) (lf 25684694683)) (node (lf 108187) (lf 7330466055086116) (lf 108187) (lf 108187)) (lf 13449173917031518)) (node (node (lf 48579209) (lf 16522788003936) (lf 48579209) (lf 48579209)) (node (lf 20746823) (lf 7328126371634188) (lf 20746823) (lf 20746823)) (node (lf 28625445) (lf 8317003675764778) (lf 28625445) (lf 28625445)) (lf 197939)) (node (node (lf 48057991) (lf 15349980363784) (lf 48057991) (lf 48057991)) (node (lf 8318658068976836) (lf 17620140072972) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 29678157) (lf 8390129521055848) (lf 29678157) (lf 29678157)) (lf 213919)) (node (node (lf 16380781481102) (lf 14522670142502) (lf 16380781481102) (lf 16380781481102)) (node (lf 6128138514200037396) (lf 15964972306468) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 8495820645179568) (lf 14595423774792)))) (node (node (node (node (lf 83589) (lf 16513910198302) (lf 83589) (lf 83589)) (node (lf 64320179) (lf 16246161070122) (lf 64320179) (lf 64320179)) (node (lf 126675) (lf 15966582919216) (lf 126675) (lf 126675)) (lf 126583)) (node (node (lf 41754247) (lf 17070915889192) (lf 41754247) (lf 41754247)) (node (lf 50165431) (lf 6485212726839304) (lf 50165431) (lf 50165431)) (node (lf 65119) (lf 8319476771639332) (lf 65119) (lf 65119)) (lf 34560926401)) (node (node (lf 42284685) (lf 17070129475662) (lf 42284685) (lf 42284685)) (node (lf 31325523593) (lf 34401753100) (lf 31325523593) (lf 31325523593)) (node (lf 64869095) (lf 8317004481071152) (lf 64869095) (lf 64869095)) (lf 210255)) (node (node (lf 14103628297) (lf 15346760698894) (lf 14103628297) (lf 14103628297)) (node (lf 107089) (lf 5992632319232014) (lf 107089) (lf 107089)) (lf 32409243343) (lf 17480961031198))) (node (node (node (lf 9710085) (lf 15418974060574) (lf 9710085) (lf 9710085)) (node (lf 24878343847) (lf 16247773255728) (lf 24878343847) (lf 24878343847)) (node (lf 56994505) (lf 16245755795536) (lf 56994505) (lf 56994505)) (lf 16271069753)) (node (node (lf 18702447680524) (lf 16518491988022) (lf 18702447680524) (lf 18702447680524)) (node (lf 34544644785) (lf 7330049980126216) (lf 34544644785) (lf 34544644785)) (node (lf 7931769028452512) (lf 8317003138893862) (lf 7931769028452512) (lf 7931769028452512)) (lf 207763)) (node (node (lf 7824008820896910) (lf 8739907365280840) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 53843595) (lf 6696731814679564) (lf 53843595) (lf 53843595)) (node (lf 33483510503) (lf 17623371272242) (lf 33483510503) (lf 33483510503)) (lf 217441)) (node (node (lf 12864013) (lf 29974151206) (lf 12864013) (lf 12864013)) (node (lf 15192072777) (lf 31717382164) (lf 15192072777) (lf 15192072777)) (lf 15195742769) (lf 51216570))) (node (node (node (lf 52236935) (lf 8953344424468510) (lf 52236935) (lf 52236935)) (node (lf 94903) (lf 34415151172) (lf 94903) (lf 94903)) (node (lf 63003) (lf 17614509198372) (lf 63003) (lf 63003)) (lf 128635)) (node (node (lf 77459) (lf 30115198048) (lf 77459) (lf 77459)) (node (lf 5840189336398889988) (lf 7331836686534664) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 124651) (lf 8597104265027626) (lf 124651) (lf 124651)) (lf 220447)) (node (node (lf 87715) (lf 8953900622737486) (lf 87715) (lf 87715)) (node (lf 31863445189) (lf 6908800121466892) (lf 31863445189) (lf 31863445189)) (node (lf 65919723) (lf 17623375990852) (lf 65919723) (lf 65919723)) (lf 219505)) (node (node (lf 50157223) (lf 14523474927652) (lf 50157223) (lf 50157223)) (node (lf 16522794081484) (lf 34411153428) (lf 16522794081484) (lf 16522794081484)) (lf 34557254377) (lf 28504573524))) (node (node (node (lf 53287563) (lf 30115151912) (lf 53287563) (lf 53287563)) (node (lf 13081846043802) (lf 8313150821636104) (lf 13081846043802) (lf 13081846043802)) (node (lf 8811378329097370) (lf 8597103459721252) (lf 8811378329097370) (lf 8811378329097370)) (lf 34560931575)) (node (node (lf 24738081928) (lf 14045667170376) (lf 24738081928) (lf 24738081928)) (node (lf 60661447) (lf 11701112547340) (lf 60661447) (lf 60661447)) (node (lf 62247653) (lf 8599303288299562) (lf 62247653) (lf 62247653)) (lf 198969)) (node (node (lf 15829951136902) (lf 16246152157192) (lf 15829951136902) (lf 15829951136902)) (node (lf 8318657665534092) (lf 8601223407130636) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 32408721101) (lf 17624996046952) (lf 32408721101) (lf 32408721101)) (lf 215423)) (node (node (lf 57905) (lf 15349988228134) (lf 57905) (lf 57905)) (node (lf 16797136956114) (lf 12116950016038) (lf 16797136956114) (lf 16797136956114)) (lf 30729779) (lf 16520097620044)))) (node (node (node (node (lf 83591) (lf 7893827524258846) (lf 83591) (lf 83591)) (node (lf 32797451428) (lf 16795916888106) (lf 32797451428) (lf 32797451428)) (node (lf 114327) (lf 14317583900722) (lf 114327) (lf 114327)) (lf 31780407)) (node (node (lf 3938825) (lf 17074673999912) (lf 3938825) (lf 3938825)) (node (lf 66944699) (lf 8385168833792008) (lf 66944699) (lf 66944699)) (node (lf 130783) (lf 17623904475172) (lf 130783) (lf 130783)) (lf 34559345345)) (node (node (lf 57753754) (lf 17070934782036) (lf 57753754) (lf 57753754)) (node (lf 29180138121) (lf 6485213263710220) (lf 29180138121) (lf 29180138121)) (node (lf 64868007) (lf 8388197859500080) (lf 64868007) (lf 64868007)) (lf 221519)) (node (node (lf 14107824649) (lf 15349176627214) (lf 14107824649) (lf 14107824649)) (node (lf 21274189) (lf 8315213211259918) (lf 21274189) (lf 21274189)) (lf 63299279) (lf 25817541667))) (node (node (node (lf 43324037) (lf 8458014432464926) (lf 43324037) (lf 43324037)) (node (lf 6697699689188502) (lf 34418286640) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 65389273) (lf 16248977021032) (lf 65389273) (lf 65389273)) (lf 13237654827085880)) (node (node (lf 47001235) (lf 7473130105772086) (lf 47001235) (lf 47001235)) (node (lf 17618139967664) (lf 6486037360566280) (lf 17618139967664) (lf 17618139967664)) (node (lf 54887) (lf 8599302751428646) (lf 54887) (lf 54887)) (lf 215313)) (node (node (lf 59064991) (lf 8458432923343948) (lf 59064991) (lf 59064991)) (node (lf 105037) (lf 8315212942824460) (lf 105037) (lf 105037)) (node (lf 32407669449) (lf 8598480533620792) (lf 32407669449) (lf 32407669449)) (lf 197987)) (node (node (lf 55845) (lf 29976772656) (lf 55845) (lf 55845)) (node (lf 28105874121) (lf 34402748436) (lf 28105874121) (lf 28105874121)) (lf 15194169905) (lf 28505371732))) (node (node (node (lf 52252295) (lf 14592978742312) (lf 52252295) (lf 52252295)) (node (lf 65368759) (lf 34420670056) (lf 65368759) (lf 65368759)) (node (lf 113355) (lf 7330053738222628) (lf 113355) (lf 113355)) (lf 66975419)) (node (node (lf 41758355) (lf 16519566778440) (lf 41758355) (lf 41758355)) (node (lf 28641168005) (lf 8388192490790920) (lf 28641168005) (lf 28641168005)) (node (lf 124579) (lf 8175441552633898) (lf 124579) (lf 124579)) (lf 207141)) (node (node (lf 10280713976038404) (lf 8953903038656608) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 28105345677) (lf 8597649994313740) (lf 28105345677) (lf 28105345677)) (node (lf 62772939) (lf 8389851421921360) (lf 62772939) (lf 62772939)) (lf 211321)) (node (node (lf 62750379) (lf 15350793013284) (lf 62750379) (lf 62750379)) (node (lf 58963) (lf 34421659668) (lf 58963) (lf 58963)) (lf 34557254321) (lf 30115151939))) (node (node (node (lf 72205) (lf 14045636759592) (lf 72205) (lf 72205)) (node (lf 17205014647962) (lf 6202225919532040) (lf 17205014647962) (lf 17205014647962)) (node (lf 49757) (lf 7331015810904100) (lf 49757) (lf 49757)) (lf 34560929471)) (node (node (lf 14868145056904) (lf 16519568351304) (lf 14868145056904) (lf 14868145056904)) (node (lf 102985) (lf 16236615313420) (lf 102985) (lf 102985)) (node (lf 64346853) (lf 8390121199556650) (lf 64346853) (lf 64346853)) (lf 209815)) (node (node (lf 14103629349) (lf 29972568076) (lf 14103629349) (lf 14103629349)) (node (lf 6020685853485732934) (lf 11291506264078) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 16524545476812) (lf 12528863702046)) (node (node (lf 91699) (lf 14523476500522) (lf 91699) (lf 91699)) (node (lf 61017) (lf 16240118650918) (lf 61017) (lf 61017)) (lf 64349875) (lf 16521179750484)))) (node (node (node (node (lf 99979) (lf 14181218163742) (lf 99979) (lf 99979)) (node (lf 64057508) (lf 15349990849584) (lf 64057508) (lf 64057508)) (node (lf 8670640303869078) (lf 14319194513470) (lf 8670640303869078) (lf 8670640303869078)) (lf 65400551)) (node (node (lf 21241353) (lf 14181224455222) (lf 21241353) (lf 21241353)) (node (lf 66944671) (lf 6203875186985992) (lf 66944671) (lf 66944671)) (node (lf 12391577405141072) (lf 6486041387098150) (lf 12391577405141072) (lf 12391577405141072)) (lf 17695061950656)) (node (node (lf 81439) (lf 17484862258272) (lf 81439) (lf 81439)) (node (lf 8177095005538440) (lf 8314800625960972) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 16270021193) (lf 8600953361059888) (lf 16270021193) (lf 16270021193)) (lf 210263)) (node (node (lf 61699755) (lf 16247764342798) (lf 61699755) (lf 61699755)) (node (lf 15192072783) (lf 17618529978382) (lf 15192072783) (lf 15192072783)) (lf 66969295) (lf 14044993460278))) (node (node (node (lf 51726981) (lf 8458289310373918) (lf 51726981) (lf 51726981)) (node (lf 8668436978551958) (lf 16385214307384) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 127705) (lf 16799538145390) (lf 127705) (lf 127705)) (lf 34559355625)) (node (node (lf 37066123794) (lf 8458842287417398) (lf 37066123794) (lf 37066123794)) (node (lf 17618138390688) (lf 8315624722817032) (lf 17618138390688) (lf 17618138390688)) (node (lf 120549) (lf 8601364335746086) (lf 120549) (lf 120549)) (lf 198933)) (node (node (lf 59081377) (lf 8951426453121100) (lf 59081377) (lf 59081377)) (node (lf 14651005453) (lf 6274931663331340) (lf 14651005453) (lf 14651005453)) (node (lf 17074703682788) (lf 17623909718072) (lf 17074703682788) (lf 17074703682788)) (lf 209257)) (node (node (lf 46487183) (lf 29985161296) (lf 46487183) (lf 46487183)) (node (lf 32401366729) (lf 12117457523732) (lf 32401366729) (lf 32401366729)) (lf 32409246441) (lf 34142516350))) (node (node (node (lf 9293627404848132) (lf 50426920) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 65372857) (lf 34422242926) (lf 65372857) (lf 65372857)) (node (lf 128735) (lf 17615046071332) (lf 128735) (lf 128735)) (lf 63093)) (node (node (lf 48049799) (lf 17482444766286) (lf 48049799) (lf 48049799)) (node (lf 8036082504795268) (lf 17623897135112) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 28627557) (lf 8316591358901290) (lf 28627557) (lf 28627557)) (lf 204071)) (node (node (lf 10347921624810502) (lf 14522662278152) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 31867640517) (lf 8316999649232908) (lf 31867640517) (lf 31867640517)) (node (lf 8812479994762410) (lf 8601232533936208) (lf 8812479994762410) (lf 8812479994762410)) (lf 219513)) (node (node (lf 13080367549582) (lf 16247770109988) (lf 13080367549582) (lf 13080367549582)) (node (lf 108179) (lf 12666437398564) (lf 108179) (lf 108179)) (lf 32407659185) (lf 33336411768))) (node (node (node (lf 53811851) (lf 17069305270312) (lf 53811851) (lf 53811851)) (node (lf 25954186935) (lf 11703821554696) (lf 25954186935) (lf 25954186935)) (node (lf 59095765) (lf 7331428127767588) (lf 59095765) (lf 59095765)) (lf 9024756340341950)) (node (node (lf 79507) (lf 14595959859276) (lf 79507) (lf 79507)) (node (lf 10890807817) (lf 11703822603276) (lf 10890807817) (lf 10890807817)) (node (lf 64342693) (lf 17616122962992) (lf 64342693) (lf 64342693)) (lf 204101)) (node (node (lf 7661178377) (lf 15347297047564) (lf 7661178377) (lf 7661178377)) (node (lf 32132931275) (lf 12665895809038) (lf 32132931275) (lf 32132931275)) (lf 122479) (lf 26222869534)) (node (node (lf 49114803) (lf 15349183967274) (lf 49114803) (lf 49114803)) (node (lf 60951) (lf 14316510158890) (lf 60951) (lf 60951)) (lf 31779413) (lf 17072546181216))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x71bcc4631289b56ddc7b26dd5c6b2279bdd719c7b221987dd38ace9a38a41f324884fa07c5c6312c81dd717ccd26f98941716c4fe15a493b213875e24e5c571479589714c7ba2375c4f0358045712c7f61845c473289bdd710c9021e3895970fc5ca1845c3b165984d141c93214141f332881f26bb5b03213876224f45071419b01367cdf23675c370ff8c421478475376ceba3765c332b39ae570bcc3e30d89b570ac90670541f307c9bdd6bec932068852a6be554724c852a5515bf72c98709363dbf63635c2732a8ca626d5c231ee8ca62fd4a832778a816e1c7b26e15c1b1ec9c19707c5ca20f5c1b24287dd705c7b21f75c132778ae9398ce6639855af29a95ad703cb322ce89b5702cc0630389b5701c3fe1375c030ff84e56ffcb0e2c689b56fec87e0795bf73b58e5156ac87e56a5bf309e890608b5bef14784e56f2c87629d8c9538ddbca38d5bd7249886e6f55beb3289af66f79be73949be33b58ed16f7c91e30c84fa3345bd709f9bd56f6cece3b25bd72418d2e2585bcf6cb9af56f2cece3b65bbf14b8cfd6edccae30e892e345850a33f55b706881e556bcc3a24b8a5e26d8caa2c38cf956ac1aa079559b149958b0ff8475366ce6636655470689b012bec9262be54f7217890e1f654f324285a61f64a3328c8a2e20f52d732b8c4e33f40af0a68a3202b42af0fe95220ab95b5354c9de29f464b0a795ad0abc3fa54882ae26e89ce27195aa5698ba66e29bcd0abc2ae56a83fa0db95210abd4f64b5864a56942870a182ad192dbb65668d5256283fa54882860d2955e0df837653c954602484520bb864a6f482ad4b5cba64b583e96eddbce0fe95220de95b70d6957556bc0da0d040e303888dd567ca9e6f152d7541856656d52d320e81e936dc87e30e8c910b0c2863778de63b08e8636d8daa0b082be25a80020ab4d530fe9522354836e56a4d536ef92d20818d514b4dbbe0fe95221369bc9354d2d24b58d526f1959e5364e033938e01567c3fa0da9521354dbce2a99bb60fe95220a183760e0837e55195ae53c8a160248d522bb89ba27c89de56795a601982ee0ab82c66f4d5b23685bcf0fe95226f2c34a5575bc71a986ca2375bc31a888dd6efc2a20fe95220da834a0db94da55795aa6e5c0da6e55bbb176804553dc3fa548805e53d5bb755d83fa0d69521326c85e20f40af02b82dd322cc8a2048c996ecca9a2ba421b08682160114d4f353800d6ebc2161395bab27d8ae96e9c6c62bd5b932ad88dd171c5861b185c51afc58227487c6168469f1af869e23743fb0fe95760a59b920ad80760d894d96e4c3fa55d89f60d995a9373cec23735b8323486d902ac0aa20f5b7316185c56d8c0ae20f4ea73a18ea556ccec236d4dcb2a78aa223742db26d80460b689b60118c5206f847d0fec3fa56c829637280760ad89f66dc4dcb6e49b810fec3fa0a589fe0ad807653683520dd955d0fcc16a0fc43fb372955e0fe95b227f9b62536837256a95b62a98bae2ba5b8f08184e56d8c3fa56c958f27f8d570a58d55372c3fa56c89fe0a583525368d5701d82b5354cbae56d43fb55183fa5638296354844a5668d5656989ea0ad8076536837a6e34d570fe958e112959a0a28a120c08cc256a95b627d8bae2ba8a922a9955e0e494f20339b6236e8d5637283356e8c58601f8a0216f5b9f2678ae96e6c58601f8a021705b972a98341354cd525515b8721887e1354d4f60fe958e6db959e16089d201887c66e195a63178a120c09b9636d8d5237d8e761688a5219b8b462b38af256a5b9756383022848d870a282c1357cd5e3615b9353689f656d8bae6e45b870a589ea0ad80766e19b836e094d96e1c9ea0a582b601d94da6e19b936e29b8f0d4955d371cec23715b8b2a98ae96e1d4da2e99b830dc95a9374cec637446e3205847d1b5c6e222b86d56dfdb3608d5b7b2179b7724387dd0fedb6e5679b7601294f6106842656295b20a4816a2f787c606183fa35f5b770a582b610989f656c9b7333095a90fecd5237383f96dbc29601f8a020ad5b6b2ae80e60d05b6701d82352bec8fe216895d2bccaf225f8af96d8c28e02482c56d7ced63635b5b0238a120b1512f44b8bfe4465b5703988dd41ccbee2788c192a3ca8e4069072290906d383ce9a3834a8f2a3902228f901d2a3ca4629290992a2ca8e25e8a896d4c2fa0b895256d3c1fa0955b1b24a9b196d2d8d619d98cd6d1d446510883d6d0c4ee6cfccb632c89b5083c20e011464b28482c918fc64a203863d2aacaae2aa88dd6cec87a07a5b3707f82020115b3321e81ed6cbce566cacece38d5b2719486896c8c6661c64cdf24b883e33788dd6c7c92a17486561db870d6c6c5d21c55b1732b8d016c4c6561b35b0f54f956e0c095796c2c87e07b44e333481f33668e663b941df07c881607744df13888da1375b072788a796c0c2120965aff160875e1d485996bec26a6bc5af7245884223989416bcc1fa0965aef06682496bac8ea1d58689035c0d603788dd) (ReplayFast.packedGroup 6 0x13a5e3f044815578ec1120915e3724488dd567c65a24486d21b3821e5675e3317a883d759c1127595d4b23c9b2675287c9775ddd60915e2f06980c978accae3425e277718235788c5d21c25db322586911a1cace76c8685787c81220e81e1786c07a16e5e1720e81e5784c1020115e0f27e85c1782c5c227c86d9047c266045c1160478045781ca4a73a5e031dd86567545dff2449b3608b5dfb1739dad6c4c7766c45df71498d09712c0ba2929c4977ccc3a33e5def203883607a5d1b30c9d1977ac6561c64a032809b71779d85a5f982ee5f25de310a907210f5ddf20e81ed776ce2a3975dd71fe86f13b1c7263b15d330699d31774cb02773c6fa1bd87fa772c89a0915d5b7569b3914ec4ba077425b14e8259771c07a16f5dc3034810576fc79276ec90621a895d76dc69276cc8963315d5b21d883620e86427568c9176bc1123a25dab38a8d95769c642768c8323255d9f01c806a1b55d9b01e85c1765c8963335d930ce84e971ac0d60415aef6d79be271a9aed763c6622c48709762c0da1375d873288c263335d8313688dd75fc9923065d7b2cf8711720c1b2720465f03f865d755cd923898e896f7c4fa7559bdd75dcac22dc5d731659d4d75bc87620d883a18d8c9227e9b71756cbfa756465f19786d175acc267175d6717386f1758c07216e5d5f27b8ae9756c5921f24e9b19688dd06fc1be3a65d573b98d9a0945d532cb8711753c8e62ff9af66cbdb2e1f25d4b3858e3908ac90608a5d4706b8045750cc26746cca22475d0302d860d737ca3a3245c8310081756fdc9fa16f5b5b19587096d4c9062575b0322686f11f4c8e62ff893e6cb87d156bc9e616f460b1828c613b3cab20d0460b1fd86093b1c6521bb4ec30ff846d3aec5d218d4eb72fe8cc53aac0721f64ea3027883d3a6c1b20114e8b2469d193a1c87e7404e7f1ce9cdd39ccd0e56b4e6f09d9c81399c77e6fd49172459b01393ca9e2ba43f30bd9b510a4c2920fc4cd30c19b59093c92209342bf0a282bd252c91625243f70a483f50b1c28a0b143370a38335166c582166459f160859d168c58216846f324686f11f4c7aa1f447cb1ea87c9251c916251491f2478cd1091c92209142532488251335c91e3354ccf2478ccd1bec91a1be46ef24686ed1bdc91a1bd4d773998d75378ceaa3784dfb3b18df9369cec63694e173a68e1535cce9a35c4d5b3ae8d59392ceba3ad4be33b38be1228cece2284e133b38e1137bcdee3a24e4737b8e7d381cdee3814d633938d61379ce863794d833a18d8125dcec225d4d4f3b08d4d2f8cea22f8497739b8975390ce7225d48a339288a1200ce462004d5b3908801003cd5a0035d3f28482cb0a282c924ec91624e5d3b066824b248824924fc91624f5d3707e826a0688259336c91e3365cf321f9cf1727c27a72755ab12b95a953dc7b253d46bf01886bd6d3c9326d35b1724b9b156c8c92a6c845c316185c12fdc7ba2fd41771ef81750adc2960ad42df0a682dd259c92625949632498961257c926257495b24989591f9c7b21f947db1ec87d91f8c7b21f8466b163866916ec58616e45bf16185bd1c3c92a1c345eb16285e90d0c29e0d0471324a87111c2c92a1c2471724a87151c6c92a1c64d0b24b8d0933ec92e33e4d0324b8d01548c3fa54844170a88415098c9320985af324c9af1095c932095425b24c8259097c9320974cff24b8cfd341c92e3415d0f21a9d0d708cc467085b970a79b956dac29e6da5d330119d2f06781e174ac87629d8c91099c93209947df218890e1ec87dd749c5d620f5d23165860d747c7522b39ac1746c24622686f11f7cc121f75d1719586d971cdc723195d132788c1a2648a7d287ca1e2a15bbf24b8c3a6ef5d0f24989021e1895d742c3e22dd5c432499c41741cc3a3439cfd70dc4ba06a9c35740cc3a12e8c8e3258c0656b5cff24b9bbf32b9bbd250c9162505cfb1228c2e3195cf724087721b34ed71279cad382ceba3824ed33b5891e3b48cd173ccc4212b8c9573bc4ba3225cdf02e9cdd73ac48a30b8c6d739c15e0c881551f3c7aa1f35ce302e8165737dcca0588e0a3ae8d6d736c5ce1844e932de8eb63ae8e9110bc29610b5cd730e8c8d72fc52672f5aef24884fa6bb52d724b92d56fdc5d26fd5cd320d81e1733c7666894df30598d7b37c8d79387ced638754f31ec94f1732ca4a21580ba173873a1844e973a68e956c3d94a0cb9b0d72cc77e6c64ecb72c8ec972fccae72f44e324784e1723dc8e3195cc719588dd730c8d61b75cbf0819c0172ecb2a3525cb70408235717c91623b8ca27175cb33b38eb111cc3fe137837611bc46e20e8471712dc4a31844e3138824972bc1aa72ac8660795ca722c88b61395ca31ea8bfe1f452d714992d5727c8727255c9b081822d725c1aa12781e5724c3fe127843108adb3608a5c8f6ca8eb16dec7b26de5c8b05983d21468569721c7aa16587c9720c90671fc1fa08b5c7b243822d71dcb3271b5c736f88ead38fced638f8801)) (q (ReplayFast.packedGroup 6 0x24c880a412904640f90420d583521cf8b022dc8e9e35d84b24bd856607b80b605952f724a892652894ba7bd930d351c8c222f84f60cc84ea20a882e7ed90be808847e12084a21068d460f3834a0d583524ef92f67f69f2e4ad4d4724b89260d283564ef8b8a351602323088be13d833213a838a7f892e9807c92a24b893241a81124885fe324a893240e933f04491954bac34a0d583524c6933e7bb92e97f4c54e4e25bd34c2837252354230a8829e13b53e30d2836e5084cd34db835a4d6428b0a28cd14e4dbd20a152db23088be10692bb7f884e54add2ba4e493b60c192b54aed3e24ae82ee4b653e30ba831e4f85fcb7f4936d7e9dfa67f2601b23088be139839e13b60170d6944d804d46e0d693c952bd3ea51b82e20bd82fa4b9d3ca4b99fea52b600f0a783422688045802d3660d2935951ed4360d293c94f6d4360d594b94e9d3a64f693b60b993e14f6c3020c693914e9d3da51e82ee4e9600727f82b5800e0025239b96501834a4ea9eef01d9eed800c3560db94064ea9fff03683427fec07625f82b57fdc9ea3555ff324b892634f5fef7fb93060d692f57fbc36a0d893a17fac9ea7f95f7b20a892e249880a7de5fe701b82b57f8c37a13b5fdf20a892e249880a34f8d422ee8c917f6cba60fa5fa77e992da0c393b57e9c3127e95fd728a82dd7e3dfae7e35fd34d682e20c4935e7eb938150ec92a24986321e847ef1948ca21fb52cb4b2943a4e883164b1543b0c8830a4ad52cb50e93a60c392c97f3c9960b580457f2d3a24b1831e5155fc728882dd7f0c8262028a222e8863a2a15fbf02680960f05fbb04493157edc92e24c9f7f44e9f7e46a5fb37ec943a4e882e64f55fb37ec93920c293d97ecc2f20b893a57ebca227eac09a0b75fa70ca92b57e8c54e154938d7d4c82a20b9f517e7df9e4f592c60ba93a17e7df9e0b882f64ad5f9f4ae830e4e45f9b52585664dd5f972c094be1599389700c8c222f9c017e4d44e2ea946d7e3df620f25f8b6f49f657e1cb0252f5f832139e857dfc4fa40e5f7b3248d3d7ddc92e2498d417cbc92a24c9f2d7dcd3764b381ce51d5f6f2828a557dac4c21505f670249f5d44fc92a24b91be13e913d7d8ca1a24a892e2a68b7e2d04d4735193c97d7ca160b15f5b03481297d5c09228482c57d4c49a11f51131d0876a4445f4f23088a608d5f2f0349f2d7d2cc963238a5e7025f472109e61363cd8e0945f433289c5e1fc88426f790ad7cfc11242a5f3b0b19f372959f333918dc17cbc09604a5f237c8947a50e83124e95f2b21c89617c9c87e3255f237c894560c693a17c8c30a0c993b57c7c3120c7956d7c6c9f62bd5f1709d82257c4c5ce1cc86f12c7cb1e177870916cc90a19587762b885b21b35f0f2bf87197b0c62a27980721705e3f09e9dbd776c72e78f4ee3213894931acc2e2928c691fbc73e2c08ee233387ee1fd893e77686ed3b8cee23b98e2a39886ee1fa893d549dec263c98960bf95257b0dec20b983165525ec356482ea6554e7f0448e7d622c8522529ec2397553f54f83120be832a544553f622831e0bb953d7c2df0a7c3588b62295197c3d8e20da96997c2c35a0d896417c1df060d1835a62c5f07634834a6645f037c098be0da96797c0c3520d296417bfdefe0d4836a62d5eff59b834a58f5efb67a834a648565f59799be0d496b5597c3560dc965d3f4cffe28f8fd17bdc6ba1e758c7631835a0d99901631d8c60db9a117bcc06e7bbc9f60ad5eeb35e8e697b9d5fe0d295f5622c3066225ee3007802271b5edf220893d7b6cd023418c4a7095ed723a893d7b4c07e1f65ecf2b698797b2c4f62bf9b1579fc19a30b885213e9e7e7a1de862505ec708182357b0ce962dc5e9b7a68e55364c90e726488f3658e2a364892204485ce356888e1bc5ebf08182317aec8961bb5eb722c88b613a4667199804553cc85e53c5b9301e87d9083c3426da9b9106ddaf2098825e06d820d08edc6e341422708988b608e5c7733f9c763405db333180fa76c5eb30a18a563918db17abc8d21b35eab20588361905af306b9af1751c1b67515ea714085757a8c5160985c8f2ff9c8e1f2451b1468d057a7de9e0d6834a0da96517a7de9e58a83526285e9f0d18362589599f5a583526675be76f9893d7a6ce121a45e970d2835a6684ed33b4893d71cd4ba33094c51f3c5961f3491f3289c722475d4b1659d4979fc88a22184e1795c86a25854f70819e5516bc5ae53d5bcb29d84b66f28c8a20c8c0e1919e7e18d4ed33b48e517a4c87629d86357a3cace1a45e8b2a99ba97a1daee3945e831dd871179fc0726dc5e7b16388dd79dc42a32c9e7327f8c1979bcb2a3415e6b2ca9b1512acd2a12a9e656f2cd2a6f25e670f9850215b5e63239893d797cb261c25e5b7098cf9562c81620484fe5625cd73459cd5390ce423808599794c0167945e5732b84e5794c91203f9b7d793cca23098cc63188b4a3335e4b03b8235772c11277286f5791c15609180ee07d8235790c33e) (ReplayFast.packedGroup 6 0x43790a23be8c320449e7e43987de7d045470cc854624a892e4e8834a0db93f251788be0e783aa0eb93d64ca9462285809240a92c67e7805643a90d60b18b021ba8dba4388d463698ba20a189c6515502b0cc85464e8834a4fc88be0ea932a24a893240a901604490d540ac33215193a20d293f222f839e7ec81ce3344efb24b893235bd04243a48bf0cc854635d903e3be88be23084e67fb93a20db945e24c8d6e40a9f2e7e3932a7c8a01e410d01613e90a135bd34e209882a20b88a6202841e12e9c165198d6e1f19b46171c07a27c85c540fc3321519fee41093a20d2836e4fc903e51750430cc85467fb835a0d183664e693be40fdb961479c0140dc74e47a502b20b880a07a4efb24b89321509fb635dd3aa0d6943d351e0164ec4b172c88b1626d45470a583321518d461068d760ad897e26189f63be81ce4db83664e14efb20b88c205d8efa0369f4d3bec8c222f882620b80460d084e680683aa02c4d6f24b892624c9232489905a4559e7e48b4d4735b89f627f89ea7de9c71151cd4635d82b627f89ea7de854535dc0767d34d4723088be24b892610684ee3518efa7ed84a234f854635bc8c22299b660ad4d472029b6e22987da22f842610688c213b892e249893215084621288d3e0cc94ae5318c134398bfe436454727d93d90cccd7635b83960e189320cc93e6304854651f91b64e2854e405454724c85464b69039304cd6e0e583327f490290cccd6e7e88d6e0e4837a24a8932351902a41586ea24c892640a905e35d9b6e3048332229880a7d387da01d905a0ad884279889f627f8e526f89d4271c906612e9fdd40acd6e0de83923518d766db8c1224a8926229880a04492161f692126fa9152147919535dcd6e0de8d76153a00935dcd76249892e35b837a350947935dcd6e0de8d764f88bae51e4d7735b837a0e5902a0e4838624a939a4c683560d493be0fa8bb22e993b21ba90d64ad93a60738d7540ad42a0d293c135bcd6e0cc8efa0df933240a90362ec948604f9f7140bcbb20fa502b0cc8d6e51d948e6f4836e80092da4ea4d6f40a833224c8efa40b837e0dd93324f78d6e044901540bd02a0cc892a3be902e435503740a83327dd949540bc37635b93dd40ac3327e64efb23088be50184ea80083524c24c130cc8c123be902a159949540ac3324dd8efb7e88c1135dd3660d5834a4124d6f0c082e60bf948a4ea9fea4b34c130cc8c1235b837a807933135bcc128078d474ba9325304c8c222f892e0e48d6d0ccc8c222f892e13d8d46304833235bc37e13a91a90ccc92e351892a3049222249923e0f488a6202833235b87424cd9f4e03b80da0578d723979f4648c9b921f686ae0414d6f3518c1280743330cc8d46304a01e4c94c13351833213d88c222f8c120e2837613a9fe24c94c1335184f623088be35d902a7ed84e613a84060ce902e24c89264178efe3be892a41583d220b880a07a80b67d380ee01a874205980460418d6e35c80c23828e5e405904e7d19cca41690663049c1940bc932229880a1079c1641684ba4199ff22ff94c540ac4f620a882e40a4d7735184f620a882e35d902b127847d35dc4fa13d892a23088be2499fb6454915a13a83820df8d7645781121d093362f0934535dc4fa24a903e4544d470cc84f635d8d464109f5240a84fa44f90aa15685664c3918540ac4f64109f520f9892a24c90360e09029351cd76351833240b90430dd90374d9856650d502f13d9f5240b90361d090aa15690ba159904142ec3e624b837e50493fe4f4844a42e82fe0c092c250e941942adfba0df936540dc92a24b91bd40bc4f67d4892e24c903535dc4f623088be24b893270084ea0dd902e35d9037450903535dd0aa23088be13d84ea0df8d761599fb935dc8c222f84f613a83760df9c0235d9043410918542ad02e23088be13d84ea0dd9c0224a892e450917940bc8c222f84f613a83760df838270083e624a917613e902e46185667ee90aa4dc935e0bf82e60c092b24d69fea4e051b70bf82e60c092e24f09fea52a518724a93464fa94827cf82fe0b983024b9517724a893240ad176450902945dc9324509f9640c514340b90421599372112935d410d48211293e940bc55e35dc55a4e34d470f984f624a88c222f892624c8d4670084ea0e0837e0dd8d764109092420902e2c093e6112947e15794bd410c92a24984fa460917640fcb02044934135dc92a24b892624c90964a69186044931e112932e1569315351c92e24991d2249893241083e613d892a24984fa47391b64508b020449f520e3838a4d0433313d892a23088be24b89260cc84ea35183e635d91ba47491b613e8112450903e4ba51bb23088be13d833213a8d460f9892e4bb85660d5835246e92f647651bb23088be13d833213a8d460f98d764bb85660d483564c392ea24a811246e92f71da92f54c3c4fa0f984f60e6838a7d4913e7e191454bbc34a0d58352412d35a4bb9eee4e1503f0e29f5135dc3d224a892e249882e))) (q (q (ReplayFast.packedGroup 6 0x1f952a34a88ed952fc8d608b54af6e493414bdd2f679b46e320486e1528dd8a041548707f9c81519c3e615a535f14385694c6c2060ff9ca6137842a08d92d703692d54aad9e20d59ac141bcbfe4aa4ebf2b680fa1a448a31df935d148c8a24c6923674d88ea1d58522457885224f8e5a392906e3af452314891a14c6c66e09a81a26d391227c5806a77052d701d81054aacca2521501f0918c6b0428719228c8a248d8c5a3528c6a457901e491906e328885223a894239592a36f69485407d2d64684c6b228906e48d901e31a4ed33288ed141bcbfe41b886648a4c6b21488ea47b874a24f8e5a3928c6a438501f228887a407906f2fe8bfe6dd9229407c8a248d88ea21489423968e4a3afdcfa43848a323e827622890922148ebe40790321299cae4228bfe52a906e46bc87a7254ebf2148ebe3989465448c276718501f2148f163c4827619b84b27c581de01a94964228bfe73e901d3fdcc4e14481aa12982767c581de079887a3fd48a309d866e31684b27c581de4ea88a206a8ed6725887a4c69e1a3fd851234d87a646b92a2499874e1659a953fdc06a11f8df302680c9228df1609d84b2077806a19b8c5a4488d3615f83d237c8ffa3fd91824aa949671192a23b7884a2ff8e4a2284df307780b603b88fa214894239a875637c512314294a247348a373e912119cdbda6ca88fa2128bfe1f2867222854ab1d285966cb893d528c8527c5827612c81de02d80ee23e894239a8d7a1d59c89525c8664e09c7a4d39b35523c7121c685d21e9548b24b8cae6d584e9521cada33154832ff947d19cc672331547f1d5947551ecbfe51ddbda38488fa2b69db1142c50a0818cae13a827612c93aa15a838278a54671d59ed5471c29610a51af47191ae1d29c39518c8666dd544703e81553a4ce9231b543f69398222559a2950ed83669f895669c4ec31478ec150dcc623b2ceca331542b0a7822a0368045506d8d60d29995504cc2e3099165501d7260d2972d4ffc58a1ed883d4fad3ea6908ba269353eb2ed8baa68d53e70e3838634253e34b088666fd9b754f7c81674c53d70de837611f53d310193b54f0c80620881e14efd6961f195e14edc19e05d53b3632836e68753af201882207953ab2049e154e9d32a0b753a306980b14e6c2a20a684794e3c80e734538b025938701a80c94e0d2c224388666dd89fa16f9b92089537714b9cfe72e9e294dcc1fe0a8841626a9b354d9c962257879234e48a31ea88f2228535f2cb9e214d6c43e10a8bee1054ef30469b213bbceee3bc80454d3c1a603081e14d1c8fa1659c8d4d0c33a0415337203895d31ac48a31a53332139d714cbc19a6f74e873438e854cac29a7f353270c69f1d4c7caa67c64be32109d4d1ebc7ae2f852db24b92d94c6c49a562465f244865d096c1ba0964e6724b8e65141c1a214148ff21688fd1f4c27a1f4530f1029c21335cb027ae8cd54c2c7161c485e2199493b07e826a08b475f24e875e3978e962de450709c85054bdcc4a3119c266ff8d01326c7b232647331cc85ce1bb52ef31395994bac26a56d52e710f842a2fb8c194b8c58642e52db1ed858a21f8c3a20f52cf676834668a52cb2b68ad23f84fd329e8fd26b452c73b69bda33152c3243913d4adc5861639cf54acc58644f529b32e88dd476c4be21f9cd546fdaaa6898b526ab51bb00891b726182b5440c8da08b4fd33f48ff90fcd53e44083f2625830e5525187161858a21e864145edeaa6cc51770a9836e7bf44cf13388dd450c92e1ed858a412cc4e412513f21987d944cc87a18e510354f957a63482ea65250ff161858a7a450bb24387d942ac8621f650a721f87b61628c42412c1aa20f502b12f9bf93aec1125be4e033e485963e84d773439df1334c77e3ae4b7310884dd23fc8fe1f64aef0f788bf2b48b711f4c9067ca473721487d115bc3321519fee3be904240a8d76334856e6e59c0222f8aee429904a2bc93a23be9fee24a892619b86ba1b18d4651189da019828636b8e026bf859a1cd910d429c33215188be3be9fee4109b9640a9c02334856e2bb8aa6209892e24989322028b9e2ea8d2a7e4945642e86c618d90a65114aef0d69fee3be904240a8d762a9892a24b90fe41290aa4f09f622d093b625e8b6e2bb86ba35150ff3be90422a99fee2e78baa34a8d4643f89f26e950ff4ed882624b892624c880a18d93ae429c5fa440901a43f90f679f90a542ecaf642cc9ee10f50ab3be9fee24a89264128b5e7bd8d45412c92e24c90b240784fa44c504341083460d69399410d3a20d293f140ac5026e54cd333483328044cd315183321588cd122fc5460cc88be7ec9f9e126902a1589fc940ac33252b88bf15183327fb8efa22f849a4b29f221439f2e7d89c026e583c522fc3323be9fee151902a7e992ca28884b60b788be40fc012009810540ac5460cc9fae12c9f213becefa0d6836e5174efb4e883664ef48bf28889de35486c67f0454715183d640f892a24b892624c90ea40590d6) (ReplayFast.packedGroup 6 0x8788de19686a271b8a6e18d5e0b24487ca1649e0772086d1777ca6218f440f1038175569d5a664482ea659475f28f875d713c8220699c4d764c49e0775ceb2049ddd3b1c21a76480451ffca4273a424b30787fe1fd8c2e092914e13d8d0a2bf8b3e3b1915177dc5224815d7b081942137bcc4e77d4dc337b8dc1759c2a20a784dd602c34a6025c8f0429d7938bc52e6c54d9f38b8d9e0915c2b27c8ae950dcca230994356f4c98e2ba5b772358231269c9a62ba5a7f02580451a1c8fa1a153472159345511c85678153d308593d14f8de0a1b453672449c994cdc29205a8dd6357817e05e80622f852a343087620594faf313853669f4fa714d9bd13aac6ae089408316d8eaa0204f5b2419c993d4c0d619a40837b480813b8c01e7034ecb21489413acc81a2374eaf3ab925629291093abca4228f90ed3a4c52e53d4e3b24087724cd9b5938cc7722574e271d88ee1388c9b62b78d731968a030cf8abd250c8ee25046672ca9d4d03dcb3e1e6400f03d800e09e866e280938221c827a19b92c2241895e70a89fa16f81e2069858616b9c9a08b8f566cd400f280800e03d827a2419c9a466400f03d8872241827a25787d22808c5a1999c9e7268d7234e94121e08f5a46391963d4800d385c4fa44e4d7303d827a241866621c8a0231693651f3c5961f34c9b09e890672690bd2aecafe14b8d09199caba03d87d23468872241827a257871e2809c9a4688ace212913a19990bd31ac90609e9c992aedc9e03d47cf21288f21f2468b1479319199cc2e0f88a421228e9103dca0246782064f480f61a2915a1f38aba4898bfe21287aa0668c2e21e88fa3ec8faa2488ada437848a73e9c8e3b28eae3ac85922258e3e384947673585ca1c7872e48d863a4858e6603180c21994abb24b887a3ec8faa1ec890e6dd85ae71c919e0818cae7b193d223780d601181a60308c9a6ce9c6e1078aba13b47cf280868a45688fa48f9c463b69bda1f3906e48947cf280868a456923e13e80f621e88fa6dd8bfa4a8468b03d8a0206a849e6ce80c6467860b0ff842a801843117dc3fe6db842903dca0223e8fae3e9892219b91ea215874e182915a30b819a1f392261ea85962ff800e1f280f64858e3238e8a3e6d79be238f8d72385923671185ca17d923e2c9919e1a288ae1c6810a511468b7b180ee791868a1938c691f3c90e21993e26e49ec6467460b28091ea1d388fa19b81aa12790de292860a48985962ff80f5182c90e21993e23aa81e9065cc4e1499e2903dc85618240f306a849e07a400f23c884a1ea872e194892217385967598e223898e126ca8d5a1a287ce064819603d80f20035d330f78b79386c75a03e8e1a7354e0f313853674c460b1f28e3a6ca8e0e3ac8609522ccae5229e6313a9e272ae86696c9c72e6c95e176cf88dd77cce123af5de32bf9e294b1cbfe4b15db7044815d759c74e1949d65762c52e79a5bbb1629bb975cce126f69db5386c15e35e8e195d1d7462559711528c3fe14794a156bc85a6e495ad753cc4e14d8d0974ccd1a79b5cf72cb8bcd735c75a03e9e8d734c10a0575cbb2b38cc572bd21a28f91e1729cca246a400f0038d8205e59bb22c99b9722c43e27b92e5720c8d608d5c733059b7569fccfe72e8d0969ec5e628d510322c910166ec8da08d4a033168276280890621c895e72784b24489c9a0799bf27c5806a06980ca4dc862610c842a4b0829627f9b3626a8c194a6ca320b751d3261899629f51c36479a7a0b9997544ac9aa268858e4a64ed7262899a29f4a0319b84b23b59f1644891d22808c5a66e85222bc8ace69f9ae644a958e1428ff64705a7f69f8bfa317843e7fd9ad544acace23e9f1609d84b23169ae65639de244a59bb3b5827612c99b9519c27612c94656d5c71a2e4870d3b5c4b2280866e31691227c58ed634d850a3fd806a47491c256382b654f8431474c06a00d8105470d2e654f84293b5c66e47085023b551c33478a024748bfe47051d309d94662b684f623e92c64744ed709d81de7c59b466d54a0309d8d9224392b2219866e3b5866e2804ed716b934e71e84b23b594964dc91c5280c2764e0407f01f8a01718c97e2638a7d18cc6322a25b7b25f898232e5aaf24387e66de9aae7895c3b25e8c556fdda4a0d6992956bc85a70a9bf623f45bf1898eaa16f4c9b1768c991a5caa60d0468f1a388821a5462318895ad708cb462bc5c1b2129ca1705c20632b84e944acb463168d3615c9ad613d8a424b1912913fc5da190447313f84727165c032fa8cb96ffc1121bc52c732892c56f7c97e2678c196f4d48631381be01182ce11f5ba72cf879d6d9c97e4b95b577ad9c996d1c06a6525b2f27e807a6dc5b230d6992d4b1d2c67505aff20288dd6b4c92e6da80da2378caa0d05aaf27b89f21f959bb0f9857d3b2ceca319594b0368105625dca672656fb27b8c195a5d9a20d698bd578c5e21c655b724388dd4a8cca24a89d41566d9ba0d59a7d562c122011553f2608415531c90e)) (q (ReplayFast.packedGroup 6 0x331468b12786894cdd15679f9231319d20e79f914d1a4cada1a44c174529e7e47d424b51888664b08c162fe8c0a4cd890e21489423968e4a3958e123948e1e6d78c5a24d942246488ee51f823607d88d623681fe7858fae10591960928e663199ba2121842951fd19216480ee7719aea6c9864e3999195508c90e0818cae7b1852e52b84e94cdc85225094622fe8e564cd947e4645337219890e7b19b92528890e2199ec66e48e5a39285465188c0a2fe8c164ac87b2214941231984861828b1671a8cb62148e5a39294123188a3a3958c5a24d8d3e2bd8bc61c7933679f9cfa43a533751d914d4bbc7b679e52a30d499a1471cb267a04fa72149d69333c49e3339c920ff9e753c9de7210a4ccf08183fe6fb45f712785f64b04ac71d091e125dc7621da91ed1ebc74248446f346581121d086f11eaddca08d410f2259221002c852002810e7dc475f4669cbe48c42db0f7875d043ce5a3828e4a002891209d88520439ec61d8819271290bd064cbfa2ff9462466410f002810e127827606482da182c2a247142db04080fe12781aa0b692ee3d78fa50b6c49e18291a9064c54608780ee12788523099c5e13d82da3c981927598f550b6cca230988ee39a8d7a3968e4a3959bda2148bfe2f88cc6318836617e860205941932148c2671784f6328810203f80ee23b8e6a35e8e5a3928e566f685ee12781aa5218912518886671c92b20648c0a2fe81ea0b68cc631880b632d836629292a1002c852250800a3978e9639a8d7a3968e4a3959bda3949be2043827621487ae23b87a91ebc49e06a89127b1918e1da9b3a42f80b60f8816275d933d1eac49e06a948603f81021eb9cbe724860e2fe9e4d183c97647d80c66ce400b043827639589121ea800a7b1919a468918e1e2860d002c7aa12781aa52180fe040800a25d92ee1ebcf5e3d587ae463497747d8fc63f287af6ce80c2011400b23b8e5a3928e566f69b2a3949be2110866e2148c263288cce3c99c1a2ff8be24cd8c62331858201889ca1eb8a0a2b1859a37d8dfe25d8d8200281793c9df7646647ab12792c253c85f6463460f2399b2a2148bfe782410f183810e09d885272887aa362c76a25247ab72888523968e4a1ff90be08185462449ec604080fe4f488523968e4a1ff8e566f68e527399e7e30b819a2489cae36290da1ea8e3e17288e621e88522ff8be22b48c621648cc628e864232780c25088f260115caf0f788ee2b4875d362cc5a24d8d4a3978e9639491f61da83de2b48cae7ae8b7a362865672b5ce779f885225094622fe94f230b89123968e4a3188a3e46391f60819ec632b892e0645ca379f8c2e066866e24892467289dd648a5ca324b891246882067b18cae064588b3608dfd3cdc8e61f24f2f1ef87ba1054deb1958eb21c6460f04382761839139362c8de207946a33f839633e460f2449ec603b885245788ee250876a2b483de39a875e6228d7a4528afe0579ed6044915117cc74276d410f09d810e30b8c1e316941244e89364dd419324487b26f092c1043c27604388522508e5a3828e4a3948e1e6d78b4619b892244e819a79f9dd646a919a4b0946253c85922fe918e31987621219dfa4659e6e1729d0277b410f09d854624d89127b1820621489423948e1e6d78b4619b8c5a248810e0669e7e775819248c8fa23e78cae4dd881e20c88de79b869a4849e6a1d09dfa479419308185462449ec621489423968e4a31689361ec88664b094624ac9c721ab86a21b18bfa2378c6232b8cb628e8d3e3f19c522c88bc5043c9127b1810203f80ee4f488522508e6a35e8e5a3928e566ca8e5223b866e3ce8f363cb8f320118086069860e4559ca22f88bfe0188c6631889c217c819205e8d7e3628d5e3538e0637a810e166848e1d89ce517ccf323ce82066d78b46244866e24885f20cb8a4a7d3914a7b49151183cf323ce82063828e4a244885221992c251894f216c85922fe914a4548c661d885ce121860e02d81e97dcc7622525e831959e8116cc7b224a86561dd8b1e16c5dd721489423968e4a3959b2a3948bfe7dc5cc724a9cc5225c7420448e1e6d7889e2259dd57ddc3fe2449ec610a8432040a0057dcdcfa17c8c617d8c6562285f5324a86561dd8b1e6c48ae22b79c517d3c7420449e45774c11277440830408081562c6ba1a987091a1c5921a1411b0469589772c912235821e1b74a0f7bd9dc917cc8ee21487aa7288be238f80622708a0e17c9f43295859a39ecdfa39e5f3f0449f117b7dede3405f2f3978e967b75f233978e962bb5dcb1d09dc97c7c1127735d77195876e7b586da2bf9d757bdc7fa1be5d332b49d317b7cafe2bb461302e86117b5c6561db9e21365cd966d78e2a3949ede1bc5e9324a8b1e7145e171d088ea24f8e526d78e1e7a445b316c9e157b4c7761958b1e24a85d27639c522b885aa6c45c5326d9b3e7145ecb222893d7aec1126d78e1e0949eca7725e931949e8f0449dd579bc6561dd9e5d79ac8322078812244892e) (ReplayFast.packedGroup 6 0x22086f5365c1126d78e1e1a484f63418afe773416302e83d60584d8f09d85b200291a522fc69239488bd336c2064dc4ccf2108f3531cc87a4d34c6f21d9bc92c4c856712488f1ce888d2aec73a77e4a0f70a86d1183c84e1d8811218348e32039da1138c19a13848bf04487424cc894a22288821fa824e76a9bfd1bdc7f21bd47af22289451bdc11236786f51bccc3a33445f7731881a37a9b5a042871e28345f32cf8cd116cc8ee16c800a09d85f217d8c3a32b86e61bc88be37b46f309d85b217c800a17d8c3a1bc87ae244820624b8cae23b819a2388b3e7b58dea25d810a283cd8e25147af32b88ee1b98aba1eb48e316c8cae002827617c85f630e88ee1b984f634288bf2bf8b3e1ebc8ee486876a7c889451bcc5b2002827617c85f630e915e33488ee1da9f2e25146e704487424cc894613d8e523429b5e3878afe28345f7081891217d89363528cae4879cc62079cfd17dc8ee24d8d4a32b81121d0933225184f63948d023879eba2bf9ef517cc8ee16c9d0616c8cae09d800a17c866645845f300282763ef891208185b224b8cae4bb893606693763ac881e3118c4a48788de335865a47c89b61e28ae216a9e6a1b545b3002827616c85f209d924623b876a2518e5e3a58fc63f285f61bc922117dc8ee1da894624483de23845f317c85f670d87de3ad88ee1b99af66fa8e5e4578f323ce8e961da86f319589124f49ec603f810201183de22f85e20489f0d1b9d22a336876a31b45f717d88ee49091621da86876bb8c6d17cc68670d85f11a1c5f64cd460f1738d9516cc5b206a85f631084ae71545f717d8ccd16cc60e09d8206244800a16c86e61eb87de48886561bc86851ebd012403929e7d486561dd86f27a48ae22798b2e2f146e7492887e23b8912459819a0448742335894647d8e5239a878a29d9b5e3878d7a76b85ca19180b679145b309d8206244800a1b985b21f78eb619586f231c45b31b98b1208189121f092b216c46e74cd85f31f786e623b89121eb8e5239a9aee35e9ec603b85f14cdc8ee45884fa4cc4f9f1d08691183c27624d8d3e3e7860d4ccc74225186923944f9f12b89127249ec60ff8c0e04082b610a4a032ed8b9e1b5460f09d893634f82062448a022348cb61f7860e1a1cc724888fca48c8fc61dd9af67a49ed239a8ae21a191f531cc8ee3ad93326fa8f9e3e89ed231c53331dd8f324558f3a7a49ed26bd8ae24528e6a1a1c6da1d88d7a03b868675483d2734460f09d893634f87de1b988ee24d8d3e08189121eb8e5239a8cda35e93d212e860a08d80ee03f810217c819a6fa8fca0118cd6069860d17cc5f20f590a1280c27624d8d3e1f78a013adceb64844cdb48c9aee45547af6bd87ae2514a0324482063ac8a0221f820624493d215184ba182843e4bb9ec603f8102713804607a80c27fa8c9220788de1938cda48492223addbea4544cdb23b8eb647d8cda4594eb723b8c726bd9bea394914a3879f3d31cd1567e091e5280cc7231f8c8221f820624493d21518c0e301860a08d92ee2c580fe0409c4e01181ea027809a20f8a362319c0a2b78a013accb2e19c4cdb0668cd71d0811221389161738e523658e1e3a24cd314b9e29327cb2a35d4c6f3948945319c58e16186dd16ccfbe48b85b24874c1f57381465cc47f733687f63354c176c7839a7b54be319595e1138cc321384b13458924a6fa922d238ce6a35e85f203b9ec5226cc921fecad23ad475f32881124cb46f332d8b1219c46933879b5e044825209387fa6c046872cb868619c468b23b89451a1c8d21dd9b5a2c7858a6cf8ae21b389e62f3467324a86561dd8eb26d6424b0d69919091c83611f419301d9dc1043c87a7aa81e9002c276002810e316893635288522509df63958e5e6f68e9609188ee09286862b386723eb81923278cc51a1c8522508e5e3a58e5a392893677d8c5a352824a19c913a1ff90bd19cc93632b852e2bc8d026e99d1d092d1921da8cae14b9edd091c8522508e566f682461a281924649ca623b9cb9091c8522508e566f68e123198752091933651892c22fe8685091cace1d488ea2ff9db1043c276002824a043824624b8cca21489423948e1e395892206a86663139cbe1d788ca32788d2464933219c918e226887a3999c1e1bc42470438276002824a21489423958246464948246642472ca82760028936316937632b852e3408be27b188ae2388c1e20c88522508e563848e526d78b463059482455819a1d580fa1a4889a1948246484810a6d54c17248914e47f819a7754be3081852e32b84ea0cf8b2a34084e631689364dd8c4a307881e20e881224b88522508e5a3928e5638480ee0889342237801201e807601a9ee2193948a07a84861078c6e0b78a3a3348a062eb83f243490ce23a874a1a4410f09d800a09288522508e566f6810e46691aa46488ee41b410f09d800a09288522508e5a3928e566f68e521a2941231993362f88bfe4cc85923188c1628e887a3348bfe23a8ada41b810e)))) (q (q (q (ReplayFast.packedGroup 6 0x69938e74b8d1a528948205e83aa08b85b6235871a1de8eaa1e681028034eab09e887207881a67aa918601e94291dedd1210e83f30d0899e105417b24b827a3b593c224187d203d8ce60359c9e21c81e20688cf20699d2e34694a25208eaa05e8a8a7f1877a0fc4eab04087724e983f304a83c105ec27a5209c9e3b5887274b81e206987d203d8d222419c9a068892e4f08ce60358d1a528817a1e6812a7aa918601e8ea905ec90624d877a56b8af20fc817a36aceae2a343f343983f20b7899210583f20b7897a2648d83306843916fc8fa3af417b6349b0268d40f709e8ed621c938e7879d2e727890672687d234694a2520822e2368d0a05e9b9201e807604085be19080f516fdd12286843a54f8a7d05ec27a3b5890608b88da080887207881a672787d234694a224b8cda16f817a2fe843a0a591b64f7417b727827a21c81e2069890608b8cda077980e5d6981e609950205a8426014817a5ee8d820c78daa3cd504b24b90493b5c90609e822e080827a0898ed60319d0e0414ea30698ea13abc00e3ab4ed709e822609e87d221c806a4e280ca069809e026892e4da8ed620f5b030d39991474c97a6f44ee36f79d5d3b5ccee33a83c93aac7d224b9b1e08a8cf26c045bf4748ed608a45b721c827a1f4892e4b092e23aa8cf26c085be078822a16d85ad16fc90621c9c724b0827a16f94813aac9067198c0a21c827a4b89c724b094823b885bf3aa85bd3b8c27a21c892e78781e23428ee26c7c19e069827a08a942a0a683bd17ac61a02785e908ac90609e81a660282296c0c29a0a783c16bac6ba2bc580b0679c4d5e7caaa1bf866958fc87a07781e6089822e0318d9f20b8d9d476c01a105489b22689e2476562b1d18e15589c1d6071883d38cc90238c44a7129827671655e312c827615c55cf30e8d1273f4e733a689b5258c90609b896135dce723298d7552bc5b24d954a334487d1522c53e74d548321c9b5151fc1a2508c4ba6fe45171459d35504c1a60309b314e6cae226d538330389de3224e431608e414dcc5020d0534f27985c14d0c4d66f1533760297d94ccc34a600529f0db98213c9c62a3c942877e28285486d1ea1ce9215459c02600580c9407defe0dc8356589500f1f199353f1c05e019979d3efc09674d81293cdc9c60a14f330b982853c9c9e62a14ef321e9bba01180c218e42572cb8bd1082c20a09542830a09f293adc1e678b81dd16bd38216b94953acc2763644183060988a1684e9f0ba830e6544e8b00f8022041401f00e801e0414e672d68b666b84e6323e86521c98ace7a68945365deea057430b0c28d9537ecdfa6908b5668c4dfb2d78b5a6ad44774ea847509cc1a209c9ea137bc9c20a28d8f1668dfa36e4c8f3638c8d37acab60d04d9f23681fe713495b2418959365d7ba5ef83265f3425f07e825d363c35a0db836a5a34c8f32383660dc9629323d8d60d8963d0c2cc8e0c4830a60c4c8f607831a604494b28c9e311face1e6d79e8d1ebc8ea1d589451bbce8e3a78e1e398894625288821fa86ed1bdc7423858e521eb86f5093ce520934abb241827e2584a7332b8cf9291c602166489b12f9f251fecb0261c47f33c98431184cb025c44163058827616c8e266bd918e53c919917dc18e20d901d0eec1222f843b706a8c421fc416316c82761a48d8e0ee81624688c3a3968e0a17d81aa12b86120ed918d17dc3ba09d869216c85f62cf9ed6463461312b8b3e1849d4d17dc84e23b85b209d89121a48d8e0ee8162468876a30e887e3968e0a3949b5e24a913a2cf85f6232861207190be20f80ba2919c3d184c8da2328b3e1da8c3a09d8f563d7887e24a89121848ef220f819e0699cb6011461332a884e30e85ca17787fa3248a3a18447fb3d58f5e70245f7066892a34284f674e81f617d416319591c639981610eec5b209d91aa3638e566f68e521a49aee44e889a1fe43b76c79ed60ed83ba11f461318490bd1fed1a212b8c4221f893635088ee72987fa323489b19587762cb88a21c48163463810a1d881611a4c6921d08de91fcc4ae4e6469316c8d9e09d85b21a49f4646694f2389918d1a4c5b209d8f563d7811236387f230e887e2448e523959b5e38786922258e163659b2a6f684f62bf8d0e34291a223288d223688ee2ae94f2466884229c8dee33785ca3a2819a44e84ae2264def07181c27564a7329c8a667094abb30e887e4638aba063819a337913a12b847e0b482ce17a47f31fc8deb16c8d9f09d91951fccd9e7d1827636385b21f79199093c25209387f27b24d9f394869213d8e6a35e8e5a3829b5e0448d8e21f827616c891236781aa31084ae4e6847611f8dea73c8c8e28e81ea10880b6026856e7d3815642987f203b9cda6df80c64634deb16c8d8e09d8e521a48d9e12b8c4213d81aa11f939a39a8d7a044893635082ce37b8dea4634e173879b5e7c74def044816137ac87e244878a43f81ea02d80c60559b36792416339a8d7a05890bd367ce1646a46f7251894a) (ReplayFast.packedGroup 6 0x18446ef3f88d423448fe5184c5163da88ee1d089463958e123af8f9115ec5864b0444f265803212a82dd09cc8ea1fb424f3a38aed063c196093818e16c827206382763bf418f09c8f6a0938022010803e00c818e0449c363bb86123c086ee3c5844e15e8efd1bbc84e3628e523879be21bb8e163c746ef30c8731184cf6a063811209c8032093874270d89a226590123c58eea0b783e23858f1e2d08b021bb97f22dd8302113983915ec3e634a8579113c4be3bf418f00c803e09c812a3da824e4c590a60638e161138f4e4c590a65c586f62c08f3a34a8e6d113c18e00c803e09c812a4c590a63da874226582de5bc88be13e844a3f284be5bf418f00c803e09c812a4c585865c0887e008818e4b693fe11390122588f025c2860203294e5063c03200f827204a931642980420088eee093818e385803200f812a4c48f6a2468f1e30c844e4048f02173884e2008e3e38a8e527c48882245444f3c78f6a26889963c58b4218442736be824f3da824e3dd82723d887421a28e5221d89aa265804200f80321138f7e6cc914204a8ef61058f2a0b781123e786923ae84525bc444f3879b5e77487f644a8ef509ccf763da82723948e2509cc5ce1d08e1e09c86fa3d28f5d09cc10a0448ef609c8f5d093d0123d88f5e3da8742161803e00c84be14592c209d812a3bd8f6e7ee811209388e642996fe335844e3ca50131e290fd3d2cafe2c0851a3df47332c087313c6cbae61a4e1732b892e16387b60819e35129ce561949df1065cf7a3da858652a8f1a58f8ffe1d092c23fc9f463948e163e781963d284fa404850a3f041972bf81964048b0240184a63f0563f31a8f7952acf7a1418fc13facbfe3fa52e304a81125c551772ff8fed412c9aa0108ff658f4f0b666835a62e47ff663835a62b473f1cf885216180221ed8042162803e00c92c23c29f463968e5e3928e0a3a587fe3bb8eaa7328b023c0904a3c7485f26889862ba47e321787e1412c87a412478f1e3917144ac4f674d485b21692e1407c84252a4d133da89a22658b462c08b421e79ac9146cc3a345851931ed176407496321f802200c8c7a29d80ca07b493321b89321ed890607e896234491296cecd261f45b3306892d91e4c79243f5b2721b8d267105b1f161858e24486cd4bbc92624182064bb4f9b08185413dacf9a09d8f6a081822608b89123a24f5b09f8f5958fc41616189aa12c92c21fc53334cc963d08cc91208c5b0322b8719671cbe670e8c19622c8de1a69c69557c8d61b344a70f984a524ec90e24e53c321c8d322ae47f76f88e1e2c087461fd4d5b06893c1224de3e3ac44731268471223c88e356889278e494b6d8894915ec50215e4e7722c8abd183d7ea0c697b1093c1121838f9e0934a470168a452c3cb0e2af4513144847d35dcc3a35d9f25353c3e67a94b7f2788c1a2a1c9922a14a4f2778b7e2ba44377008cba2fc8435272c9c217e8b561668e7a29346231ab862111ac83e11a92990a3ca0a295955e39d40cf01e9bc271a408b0a380ce0228d4d060c7c6272816a2b68181615d3aa7c94fbf2f08d490a2c3060a2439b01a80d24e2839a3ef9ed6041428b284860201689ca37b828a2b59f35462c35646258072f083e9462c36e5ed8ac251f958e33098051afc6be01887c64624fbf0e48fbd57fc2ee28480927ce4e075189ec1359ce0635980bd51fd47e57f8356585563f5ed83565f455af1f198554ccc36e4cc53a728493a5569c3520da97b5557d5b20a2548361b8602614547f0dc835260050e7439918346083620d195fd460d0e65fe8352580517f2678af5439d17e4608346439518b6228189460d17e5fe835a5ed517f7bb917e0d98346600517f5fe8356608517309e948145ac876769515f03e868f2b6868d3afc6523af4c8721f8c3a3438d76321491f2128bfe309891d1ccdd961cc51471359d8140cc87e12e81e93d1c8562ff9d493d0c3d67384d9736589453b1c1a24f0839274d4aaf09a947d19acaae19a4e6f39b915d3acc7d203d8d3939bd5a645c8eb2460955e39b90313acceb245f95a645c8ec645a859624d87a61d582766139e1a03e960d3b1cec614590313b1c87a09d8c7256b88b209d822656991723d08f4646284be07781e601a819e45185023b155af3d08f4609d84b258f4eb33ac9145569c91209d9c9a451518b55789361489189557d1826f5800e462553f21d8645528c9126dd86dd11bc2a20a6846d291c9c2291542b50a98920c195a550ac2a60c795a54f0c26a6d353a70b19f3229451b720c880e12e8c95461d9c6180955d439d7fa0d297b9438c00a0034ed714f812634288d2236871a20d82653abc19e50840e36da8aa603883413aaca42742477b0a8829e13c425b07e825903dc0f61f48d2234683e903dc7d23468d2203d85b70f583de438422b10587f103dc0f605ec27a08940f73b5827a21c81e21f4892e03d8ce605e829601d91b608a417b24b827a3b593c224187d203d8ce60359c9e72688720788cf2)) (q (ReplayFast.packedGroup 6 0xb293fa000939623388c61ec881a20788222019fe67fa9b6e27f9416502942e32487c6317911e0c093ce0e3871a0e1928e099811242342cb0009396109942e7f989f6330941d02fc9c60bb8a12295400300080be0fa943202f8bae34c41471808915000c0be00093fa1569361015c8ce22a8235000c0be0008dd24d8400300093ce0e188ce23284ea208838a099932220688c60e3871a509881e4f9933e405905641a831a2c0941650c8bba418400300087b201589da27389c6502941e50585c67b0835e4be405700080560e480bd015c05602fc35a4fb40570b982ca015940a01993220a194260e58001015c0564be85ba36c8e4600082e61ec80be05192be7b08626758941678386aa284942e5078c5e2948b4a2d994260e593ed051c14600045bb00080720d7d2be051c12e05193220e493ed02fc0564be82e6503835e01c80bd0d7d40e4be8db239188c61ec88aa0d79416284862217b93e216e46232958a5a2d18b622d58c5e507942650b83f727b9bb10d7c7b27b080bf05292bd015cdb23918dae35882e61ec807a0fd940e0d794167b0934e4af85ee015808e02f43f701e87b218886ae5059b2e16e8a1250b85ee3178a590d7c7b2171941e01e8a122d88a5629485ee3179e0e50b42cb0b287b20d740031ec80020d7c9da27389d6271940a507942e50585c64be835e4fb8ba63b88c7e50c40030008dba36982cb3cc805e4d24003500844a0b987b20fd8dce368800274f82ca505896a3cc8066015940a7b092bd000c2e61ec80020238f323cd92be27694167b094090fdd402112881e12188220ae847e0b988ce23287ba1ef84ea10593f636189720fd4dd315994311edc06a1ed87be0349a7d362cd324ee83564e54d330db834a5074d132019afd335ccd60dc83565944cd75a383526654c6f1d8876a4954b771ec95b52c3d9826b7830657048472119c8529cd1ea47c800a413467f1d6876a494467b19e96c26a5867e6a8467b29c9ac219e96e129cc6761a096cd293d6a25aa86765a744d336e8dd20fd44cf13484cd258d3be5a049332419e55246c8ee2149be676147cf2ff87cd167c60216749170168ded08fc8fa08f48bf32a8b0d226cc3a226488323a901d00ec03e00e485b2a68a4d200c4b218240e70399e251fdd2b600c47ef0f78e191e4c8fa41b473f34a8c6d00ec03a79442d30b4847d1ccc9122439b711bec87221f8d49020c90a02046f71bd86fa63382fa64446fb0bb82e268946f765999460c49891129c4a61bd9b0e0c9832255246f7129954264f832a65544a712986f60bd82fa56446f7129956e0c19a09129c2f20c082fe55e423f1cb8ebd07dd05a2ff9065065cb3e3b5403300c819607cc02200f81067c5419707c818f09d936500cc1f2065823e0638c5a3da89aa00f898600c81f63ec92ee2168cae3068fa22ff800e04a8f9204497561e38d3907dc18e0658c5a24d81f208f8f6a00f803223b800a04a8eca044874239597163848d3e3af8e163e441f33d7827606381961298f5e1bd81f23ca8f7e07d8d323dc8fa613d83e6126856907dc6f62688f7e129818e3168f6a2658f7634d8b422c0885a31689aa2618f6e3068bfe61f41f33df858e26889aa1ed9e7e3dc892632e81f207d890623746f70638f5e3169049129c4a61f48f71129c18e065800a065823e3da803e00c92e1065c19614584a51bbc486079461310887e5129c1966be8f5d113c49e3b0424f2ff8fcd065cef60658efe1409465065cf6a065818e3c58f0e1cf8ee9065cefe3d68ef5063c1960639bd609384a63bf424f11386ee184824e3f246ef332818e12981963da89a200f899600c86121bb8d263ee8b422c0812a04487465d146ef18486f63da811200c84a600f812a063819616186ee6c987923e18e025cf46f7216818d1bbccca3da89a22658fba2d08b025d446130659bd6063444f065818e6f58f5d093c18e5738195063c18e3dc819609390026ed8fb1093c18e1298f0e3da844e1848ffa1d1962a0934613065818e3ec8f7234a84be799444f0638fb23dc84a60658f6a00f80322bf8b023fe850211383e604a83c9129c18e1299afa3dc44ab03e96c9129c26e065954624c42730c9831a546418f06381963da803e00c861204a827212a84a51b9cc3a3438a71129c6e623b874212986891b9cf667418fe512ac8ee1b9874232886ee1a2932e3958e123af8f663cf84aa3e446ef26889863c18e8a2bd8ada03e95d11b9c1123c186e63a28ada03e96e234a8efd1b9c9a22618af504ccb862e096ce04c9a31055ce6a35e815509cc27224d879e00c803e04a8f6a1d089a22618ae61be86ee30e8cae1cc97421bd8f163f888ea1b946f71d087ee22f86f613d9de11fbcace3c147330448efd1bbc9862688ae624d879e00c803e04a8f6a1d086ee3509d1e5d281123c5427324d879e00c803e04a8f6a1d086fa6ed87320448f063c582723c7473326189a22b987424b297411bec9862688ae63d98ef63dd81122b39741184c18e) (ReplayFast.packedGroup 2 0x20688222018a3a1808642078855a16e92fa7bb941e10681824fd45bb1ec88c622a80ee03e924e1b4902e1b7435f0b28822201848607a42cb00093960a588c61ec881e22a88060b293fa0d787b64be934a7f99fea6db89f627f9416324940a1b7941e50b8c5e1f1868249e435f4d29322))) (q (ReplayFast.packedGroup 1 0x7a42cb000939623388aa0b2835f56382350b2d42e000939623388aa0b294167fd82350b2d34a00093960d793fa6db940a1f182ca4af8052) (ReplayFast.packedGroup 0 0x5bb2088806))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,28364526629),(2,21640823327),(3,16265550367),(7,53560973),(12,105667),(14,53810822),(21,108172),(31,28507736741),(32,29046971013),(34,7009926146103710212),(42,4439367835568381575),(43,52260007),(47,12674084645129765),(51,4511425704496542861),(53,8811378329066123),(56,4511953608862430379),(57,27702433451),(60,56716936),(61,130785),(67,15969947840648),(69,6836922119429764),(70,7296518382493316),(71,1792762621682012202116),(76,4349895415889436687),(81,7225763712521),(85,24268716382216),(88,27556889119),(93,23931202707),(94,115340),(96,4124071231760900),(99,53838523),(100,27423743629),(101,34290114207),(109,3501489495608204420),(111,6838365632402564),(119,48316552),(124,53577409),(125,8740318618380830),(130,11016496293518),(131,4006951487064061066),(134,6838640511356036),(137,82060),(138,4476100041938922642),(140,27556656268),(142,2365785303046307806370),(143,87072333),(145,8669056259419814),(146,17620146364465),(147,7472856982415944),(148,19662099983374),(149,9023792378650288),(150,34273575071),(151,25543392910),(152,13078217174158),(153,13078081645710),(156,3176313734648058376),(160,34418833601),(161,2003119425784651268),(162,7504533933577),(163,1035020967602978573833),(164,41084806677),(171,27952979976),(173,59853444),(175,20210784423430),(176,21516454481445),(177,20217226874374),(178,28366427178),(180,8671255282675350),(182,4265088844609609),(183,30917873286),(194,8175442373722153),(204,114353),(205,40024692234),(208,31455794826),(215,32941099674),(230,23794096777),(237,65367715),(238,31998188167),(252,6556824223163530),(253,32946380525),(254,14315832778760),(259,12875144440979),(261,16655125669522),(267,32797451427),(269,8954110555025572),(275,49114790),(282,2051487104609277521030),(283,25549696675),(284,25953136288),(285,6697699689185430),(297,8175442374234153),(298,8317824282959949),(307,4006951489216804523),(308,39624141875),(311,25550480554),(312,4476807367376410),(319,8177644760797319),(321,50689695),(322,66945723),(324,4602340263054888086),(325,98975),(326,34290916545),(328,16522770964557),(334,65355912),(337,114368),(347,114340),(350,109251),(358,11406618723912196),(359,5840366359381545476),(360,11406619798702596),(363,14664679900320),(364,14112633700895),(365,63012913),(366,55406728),(367,44581296714),(368,15696547383940),(369,31865277069),(378,15833585258121),(380,34290114235),(381,5160506106352254490),(386,94371),(387,4185192351450550822),(388,15146924730021),(396,17074703671945),(399,15970888681608),(402,31455794829),(407,27971127435),(409,34291180215),(410,16451657373322),(412,4512095445861636762),(414,9023445019990093),(415,7895344994361928),(417,4475093413555743),(418,92324432),(419,22825623914508),(420,14183769096735),(421,31858448010),(423,4511953607518947994),(431,15723432469),(437,16245767637132),(440,14937676148390),(441,17556950080699),(443,29033049145),(444,34290916539),(445,4186670920545378345),(446,34556981952),(450,16383207118022),(451,14321487285390),(452,16383207117966),(453,16383207115918),(454,16383071587470),(460,30659676804),(461,8328098127892),(463,4494079259034358465),(471,17066389023),(478,17205419656858),(483,63292109),(484,26130478574157),(490,8318657663943308),(491,92324429),(498,11970670340647492),(499,23380884757065),(500,131297),(502,29584632516),(503,127701),(504,32805065412),(505,32806906564),(506,14536653853441562),(507,7777669125134),(508,17074966589618),(509,31734471363),(510,4295741369261283407),(511,7330466882428970),(512,98979),(529,11970670339856969),(534,62773993),(535,63036099),(544,7984500742729),(547,1989206343643592788557334),(548,33345082048),(549,28397678140959),(550,17626476956353),(552,32400839881),(559,8988608013636778),(568,17625667178168),(575,59091652),(582,8743642776144),(583,8743636204600),(588,34418823840),(590,109215),(591,24202299093072),(592,92324440),(593,47270115408),(594,2272956331818542517910),(598,34418831568),(599,15491466895520),(600,4402421486683709452),(601,17622442811552),(605,16519568343633),(617,32274499747),(626,1108807944036473145860),(640,9058976347293836),(643,2217886949581218223244),(647,17075643205832),(652,8142874722520726),(657,22279223282185),(659,2180469704387823169548),(668,4475465899406867528),(672,16524545215688),(673,17075106334920),(674,33349030600),(675,8742243837465118),(682,8425243860378778),(683,127647),(686,34418831553),(689,7261750340919880),(699,49421802576),(700,63036108),(702,30254932128),(707,4620286970451519529),(708,6784962644257313321),(709,8531211577296034),(711,16592452820682),(732,16861822276773),(733,17209721459866),(735,17075374762184),(760,16383072345223),(765,17212950832818),(772,17070934780456),(773,27836912305),(775,3753197116437044233),(793,16247378249356),(794,115387),(795,8458294943588940),(796,52772999),(798,31720032396),(801,4602449328529310882),(802,17625670340792),(803,31721605260),(806,59080744),(807,34291184369),(819,23380216818244),(820,34290130107),(821,16241463466032),(822,12531010440324),(823,1216004116748851499054230),(830,17626477227246),(831,17626477227198),(832,17626477223102),(833,17626476174526),(834,17557085609150),(836,17209454072986),(849,15352406820944),(851,17624583206560),(852,17074704732902),(853,59853453),(854,81550),(855,207637),(857,11439874102266884),(859,8950049119174184),(860,8812479994763963),(861,2365785690556779294882),(862,221969),(864,8742385048708260),(865,20217230544935),(866,31730783396),(867,10386271933336068),(868,55932576),(869,3419217034484748),(870,219935),(871,3970004593669905028),(874,2291726912159299719776),(877,17556950864056),(880,188199),(881,199467),(882,8354875116201114),(883,199475),(886,215863),(888,203577),(889,204601),(890,33737496202),(892,26887393924),(894,9023170136826479),(897,32810306185),(898,215881),(899,34288812727),(900,213837),(901,34279360187),(904,605607949624364869939197602),(905,92324425),(907,34426707131),(908,15490927663776),(909,196437),(910,16385488820896),(912,539329297475363698656260),(914,215929),(915,33751685860),(920,7778340739596),(921,9023586195264049),(923,32260022326),(924,310071218169265385156247110810),(925,8390129952855210),(926,185157),(927,4262747671908895),(929,17556950058146),(930,53577357),(932,66942642),(933,217969),(934,4511883240118262426),(935,9019316173556233),(936,8670640303837831),(937,204661),(938,12956179180855337),(939,65355923),(940,33349026496),(941,14870298837124),(945,90783),(947,32126883466),(948,2291987044771078206),(952,17075376610004),(956,1922089187256488760452),(958,31733932196),(962,8385998045109290),(966,8495748153163856),(969,17073763355273),(971,28368792755),(976,18702454247948),(977,2182738399456432652),(980,1182753896725525078054541),(998,8950050333473947),(1001,17077420606),(1003,8989228096651447),(1007,9059456176718001),(1009,34411137541),(1012,157491313198883474298312919668832),(1018,7895894081202784),(1021,66945719),(1027,4620282286637860885),(1034,33470890134),(1036,65350792),(1037,7895069038256717),(1039,53549703),(1040,29976777892),(1052,17075374762163),(1065,33478510263),(1066,33477995204),(1068,31869726884),(1070,56732356),(1080,21640813087),(1081,46224544),(1088,128672),(1092,16520348738088),(1096,98952),(1099,8742245437333544),(1100,14320680929416),(1103,57780932),(1105,4006951489215751851),(1111,44581296708),(1113,52500105),(1114,4620462897025347720),(1116,115408),(1117,8458844034624112),(1118,8176613294424200),(1119,32677152972),(1120,23666966668),(1121,1921998196476869644842),(1122,44646509),(1131,52784800),(1133,34425131207),(1134,100005),(1135,2199422119911302156368),(1136,2180901626505864466473),(1137,17555867409038),(1140,63036135),(1142,16655125669509),(1158,7895482454032465),(1190,4006810749037784198),(1191,16241460797477),(1192,17615852953613),(1194,17623916041296),(1196,57780931),(1198,17205014651546),(1200,109252),(1201,4476744831642174),(1203,8317829131065424),(1204,33208496264),(1205,27425327757),(1209,17073087541412),(1210,56717471),(1213,4620674625356528802),(1218,2198916836179791387780),(1219,34289608379),(1222,14044323737783),(1223,31863166629),(1225,6486037373407781),(1226,15896651830404),(1227,8743762542094),(1228,31720032416),(1229,34404386976),(1232,1182781566489445767403149),(1233,4265429349732920),(1238,12806566529170),(1239,13287603134624),(1241,53835424),(1244,16106311734922),(1245,8989090389262523),(1248,17625668504248),(1249,26880578182),(1250,26881104521),(1251,52248712),(1252,20285677914628),(1254,2236405857767107429538),(1256,13628773830791),(1257,2165675699789123078),(1258,64843936),(1259,55406752),(1260,8317004495751216),(1261,46740627),(1264,63292097),(1268,95891),(1269,8668024525903510),(1270,34421718698),(1271,3500504194537296004),(1273,17557085577895),(1274,8493819694731312),(1281,8315216172996622),(1284,27026079879),(1286,8315629300930608),(1288,65355926),(1290,2143575159334315774473),(1293,2292093905709086808),(1294,8318998419644472),(1295,8318997345902640),(1297,25854782762537),(1304,125141),(1309,55999242317),(1310,28672284467277),(1311,31720030348),(1312,4259574313082982921),(1313,93843),(1314,130719),(1315,4331844943832257678),(1317,7508316108963972),(1320,16245362606220),(1323,27563704863),(1327,57775776),(1329,64072388),(1340,55941833),(1341,34275423922),(1352,14311925762056),(1353,4185825808144715817),(1359,8776879538801800),(1367,8318658068973723),(1378,8390194910039181),(1379,64309901),(1382,17623909749816),(1383,4241209039393228961),(1385,22860087309),(1386,65367712),(1387,9020689777732117),(1388,199463),(1400,67207870),(1407,2021313873752902159),(1417,8670639495410337),(1431,16243342514238),(1445,17615853013034),(1470,17075377134292),(1511,1130697148568806995342474),(1537,34548842673),(1538,2309849959598019910276),(1557,17625667170464),(1570,2309849960703840557700),(1573,25550480544),(1585,16243344099390),(1618,27425315460),(1639,8597104271353904),(1646,128652),(1649,8953906156906678),(1694,8671741968469127),(1707,16799417866394),(1716,4601426637876966541),(1722,32274489997),(1723,55465242143),(1724,25543392915),(1725,92324437),(1726,95903),(1728,16384951946382),(1729,8742592823282888),(1730,17135887789192),(1732,8495681052187332),(1733,17626474052795),(1734,16383207117454),(1735,31730014915),(1736,17623904475185),(1738,213845),(1739,16864779537037),(1741,13353362459780),(1742,65397473),(1743,8847113526539938),(1744,2125489689979423114394),(1745,27425315465),(1746,2180468999317534040100),(1750,16383207119558),(1751,211743),(1753,17074027065508),(1754,53310635),(1755,101029),(1756,15696548432516),(1758,34157218490),(1759,7753915218070660),(1760,8847524773337740),(1761,33484286660),(1762,32274499755),(1763,33604335282),(1764,15147331820165),(1765,31858448013),(1766,28506688165),(1767,32677944036),(1770,32274502821),(1771,17205419664531),(1772,32275028708),(1773,34290893499),(1774,7085755747341444),(1775,34426712763),(1776,2309849960703314965645),(1777,4511953607518925965),(1779,89440853),(1781,65389249),(1782,213885),(1783,33350342356),(1784,211839),(1786,8740414975519),(1788,115354),(1789,8601228251555948),(1793,25550483114),(1794,8777776389260450),(1795,8988677133927586),(1796,32274502889),(1797,34275423914),(1800,62232689),(1801,8989294401258658),(1803,8777913827689634),(1804,9023998512915021),(1805,65369783),(1809,51304492575),(1812,566865534806481813436712090),(1816,33349031657),(1818,4511425704498371204),(1819,8989020060222626),(1821,4620675243831819426),(1822,55918746),(1823,57753759),(1824,57775756),(1826,17074295500964),(1827,17551438222351),(1828,64059063),(1829,56716960),(1830,57767584),(1831,115383),(1833,34141729915),(1834,28636692630),(1836,16593392079502),(1840,8318657663940236),(1843,4186670913416106544),(1845,22830057036362),(1847,8777846447239273),(1850,33200095368),(1851,34425137384),(1852,34425131191),(1853,8495682663063216),(1854,13237654554439209),(1855,34426711227),(1857,34290918075),(1859,30252831392),(1861,8318658069502604),(1862,51304496183),(1864,3026854291336740506632),(1865,4439684908055106198),(1866,8777846453801656),(1868,49421799504),(1869,97439),(1871,10351428197436934),(1872,51304526398),(1873,6836922120737924),(1875,34291178679),(1876,16589365548174),(1877,7568867561991580686),(1879,32946379498),(1881,49903267),(1883,1178012902931971170184836),(1884,7516092999688821260),(1886,65631907),(1887,17075374246100),(1890,34426708667),(1891,16592989691590),(1892,48054408),(1894,15696547383949),(1895,16245767606917),(1902,30253617824),(1903,32405557920),(1904,27417975428),(1905,15695473642125),(1906,16245362606747),(1910,9575588389722120),(1911,8495335842613384),(1913,4186670233081126953),(1914,16383072373902),(1915,52261000),(1919,7226149641981060),(1920,32400841358),(1921,15146256009356),(1924,3699788614817092742),(1927,64831624),(1928,16383207118025),(1936,17211460253338),(1942,2365785584796439774370),(1943,8988604248200390),(1944,2309561166894157608074),(1951,8743639346719),(1953,4475093415652895),(1954,32274470565),(1957,34405962789),(1959,23666968716),(1963,8847524773337796),(1964,1034912775658805414404),(1965,29712021162),(1967,29577003148),(1968,31328406153),(1969,57767564),(1971,34421686349),(1974,4620674419198098594),(1977,11704364767244),(1978,181009),(1979,62212749),(1980,62212745),(1982,17623369205864),(1984,34404386956),(1985,15966585571432),(1986,34405959820),(1989,98956),(1990,31871047845),(1993,17625670865080),(1996,185127),(2000,529875341137587553456132),(2001,47270111824),(2002,1211226879289382419394722),(2004,1140123200426475392943258),(2005,20217629527567),(2006,14177456167558),(2007,20218434833926),(2008,32400841417),(2009,20218434833935),(2010,4582425770744174238),(2011,6489131755068493864),(2015,8950049662385215),(2026,30917873289),(2031,16378902418055),(2033,31320526470),(2037,32125832838),(2039,9059181160132785),(2041,59853449),(2042,61164169),(2043,29976774796),(2045,61164173),(2046,61688461),(2047,25009408653),(2052,34418286756)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s24472,get4 s24472 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s24472 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3088e4125cc02a25c528f1da907d494c1de01b843d365c76a3655003303843d2b1c7622b1442f0a8842d08adcaa077900200a935a7f9898208a5003079887a032801a01b935930fcb4a68b472b30f9d25184db6e184415f1ca815d100c49e1004eeb7fa925126fc9be40048bb22e8ee93a6c81e3a64cff7268cfd067dc96067411704980320454cb732d9e414a1de9e1a58c8d3d0deea3d04f2b462984111dd06a0029249100c1aa100847528aca2a2f54dc322d9cc135ad78668787c6692492330e8f2a3018f311fbc7c660547eb1d8875647742f30c982f25fa46534629879057c3de03e8112194815e1fb8d6a22287e9223c0fa37048575d895ae620447b31081aa12b8479173c5ce21589220668c2e2239d55409c1124094ad7540981e0c797b912ac75a2b584a949fd5026058602607527b050814e532527705295c91d2d1f21d39209189d18a543448f189848d1c9c97a1c947231c892011c9c98e2bd47231c8874a1c991e1167c05a167420b2449e0506bc1ae0824f9b07e8f9949cc37e162829e0de9ed9039c702039472347a87224854e7b71b8e7943ed1121d88c1643e52571d590d1494c9ea0ad801203c9fc5493c09e41151ff22d955d33ddfe67fa89fe3224aab22c9b81099c1a20994a272aa8a2633d8b412f8c7a22f887a5273ca2227351b301a8df119fc76619f517f09d822d45bc60202f5143153933144ac74e1d590f53cdc6023cd504707481c220f44fb13e904543fc296702508f75182653d4c2223d48d8d41ec4da2fc841502ac06219d89c9028c12a02880a941ddb1637a8d0141bc81e2328cf9412c16e105501f2078d8d39eca3679640a30288129166c2ce40741cb026806a07240bf27680661668e7a02f502f1338dad363c22208788dd18bc29e6cf8de9023c9da01982ea02385fe3639f5d186caa6704446b0198285072c1ca032861a18b846931bc75631b501f5218045404c07a65250032d29f6d3f9dec61a54fe307382253f3c44a74f479717b87952c9c27635346e72c986e53f2d202489859647a4f9f48f84fa4564f7f270828d3dcd28600392ad3dbc9be4e94f6b576960a1f196193d9c9826e74f5f2ad8cb93d6d01612290253d3d19a2ff91a50bdc2f66274f4b260917d0b4cc520b44dc32b696e1138c4fa1384b0728582c63708b05060c0620604f475f882ea5ef4f3b3bb86cd3bac8c63ce4d7338a9309345ccb635c4cb33108ee9167c9c2167451331385112c0ccb22c043f72e083f5226cd16226403b0098039020c86602041332e281310a3c3060a34d773438d753cfc82e6024f3b22b979d3cdc9c657f4e231c88f452c5dbba191484f6cf8b16388423b14f82391dedd461de42af50a82ad162c58a163884d08ec23a71d4b3f14d9d4e11b8b3d3ccd30e3cacb3e334477b084852a1de811d39cdb3e39c4e9b30f9c2e6cf8e990efc29a0a783bd2decdca2ba477370b9f49149dcde2de4263240877274541b73138cae1498a51065c53e0659af200c81b5065c53e065812620e82613c7d7de60783065404f171a686b623749cb28289c92cfcb3e00c9c0d3c3c6622af4f075a695d605096cd3c0d48e1e74ef723488d61394d970f78d953bbcade4e6494327a89fe324484f1c680311cfcc3a342450746c91fe1cf850641e473f1cf927a3bd927e3bb927279f8f011cfd1fe3bb92723c18e52250868a213871e493873e1da92753c1c50641e8ef649f9aee3c0d16e11c827647f4ef747f850a46c4eef47f9f16448806a04182026fc4eeb06a84ae4f54ed714784a24c64ecb3b2836e0dc96393b2d6d20da991d3a3c8b613b47ff1ff834a3a34a872608a853b0c34a6624ebb3ae92a25a640eb22b88b603a4ebf5a083526624ebb0d1836259e4e8f1ff83466334e47391834a0d697f9391d7ba0d197b538fd6967a583466384e2b162858e1c28031387ce1e38a83460d998b538ad8d60d598a1387c35a0db9419386c4066eb48f32c88a622f5484723c8845380cb2e00c8b1537bd99e0d8834659d4de737993060d493f1379c3460d892fd335ccd60d183660d8966d374c2de0269ce936fd18a60d41b704581b536ed18a6004db31958b1d36bcdea2374da70f4815204e8c1d368d86e61485fa6174d6325e9d7d34cc20613a4b3b2ce8c4a334460f34c860e5f84d3334c98320b997cd34cc2ee0c097bd067c1e60679359329c76a2de4be73298be63424cff10a935a08b802a3364ca31da8756442496724189652c0c40a2fd43232c083160c898d12c0da0a0c398f129fc95e259886e34e4a5b3968e4a3959b2a2138cce1808c6114cc1a209a81e1055c1567d144f332b84f106ec1ba14c811d295ca5605081525394a57540813e5bd4a533428b9633f4a0f498811241d49d7328932d273c9ea29f423b3298caa703823925cc01a032496b2f0863d245ca0e2bc47b712e8c911b7d35252c87c652646273798dbd188c95634f42cb1179fc5000c2ca4fb862200093967bb836650746230b293ee0d892f9) (ReplayFast.packedGroup 6 0x126c20607f849949ad6020d99615499d26659f834659552670d88352661517745d83620d194d1476d56a0d494e1051d4e25b0964e05196d545dd4d60d49555421d1764219a3545dc3460d999e5258c9620d883665af96de1f195ed450d14237b496335a837225851434af92ca258509b27f909943fc3726a2509b7f981dd423c6e272550870d59991402c0fe166500705c84d64d64fff2ac89b53fecc4206f847d008c0224c44ff300893051dec0221de4c6f0088c6d046c0220464e7b0088e79166c0221664fef00890fd18bc02218b4feb008908d1dcc0221dc4e730088e7108ec02208e4f3b0088f39213c0222134e9b0088e993bbc0223bb4fdb0089c2d06ec02206e411f008811d3f5c0224bd4d770088d753f4c0227514c870088c853cfc0223cf45af00885ad3bcc0223bc4fc30089f513eec0227144fa300893dd06fc02206f421b00882193e4c02277f4e870088e853e1c0227024f7b0089c6d3ddc0227094f630089b7d3bfc0226cd4e8b0089b3d38dc0226d049b700889b5011c0220114e2b23d92c5269c98a2694e1754598860bf98a5319c37263d989a0bf9529309c36e30995960b9954d309c3160ba99592b9cae60db94de0c596a92b9d4ce58882fe58b4a7b29e991e0d299e529ec36e0d598b1296c3025884a3f6aa996a0c09a7126cc3725b1458f163836e0dc963526ac9aa0d6836e68d49ab647836663449a30d59989265d08600392a5261d92a0d998dd246c36e0dc962d228cc7a0e08c8d217d14238747f721f8c911f3c81e20a9bc51e0d9f65e087c6674476f2eb98f9173c5ce590837264b45cf0db836a5b8458f645836a5b2418b0dc960d017c05e062458b1739099161c58a161872e1d09281162c7461d6876a49a45874a4875649b457b664836259a44f3462985d0b6c29e0a8820613c426f32b9d7907cc29e0a59e9d056c90609b9c7d00fc8b27ab403310f843247682b5008c57a00f80321e0898600889a2056803e26889862ba87f5056cae63a289b1010ce361f3403f0108032163815a00f81f23f08fa23e48bfe2208f86228815a0108fc23e88bfe07c8f9226a898630689a22b98d4a70c8fb9093c26a08941f34cb89a22618aea010815a3528032265898607c82da6c7876e29e85860938fc1161d34a6b59a420d5926667a41f3010815a35289aa2618c1a6b9934a69592660d599f500fc04205689aa2618c1a3ff8fea00f8ffa35281f22b49ae507cc85e00fd32e00f415b05681f20108ffe3fa89aa2618c1a00c89a226585864cb8aea6c7876e3f44587056803f07c80423ff8fea26a89863068022268803e3f681062bd80fa5b741f32b48ada3fe932e3f6415b268898638a8aea010802200f81f234d815a0418efd056c9a22618aea26a80423068032161899631980ee6c7871e1db8a7a0569ae66a89ad60b6824e3fc87c65eb424f28f824d0b6c04245d9005056c0422b4900a4018fee3f58c2624691767d18a5a2bf8e6a1628d7a042836605641f3268898638a8aea00c81f26c78e161db82da2b48f750b6cf760108f7a23b82da3d84e2b4cb81f11e0c78238a534f46f92d338791bb1599331126c49a10549b30ad89b1319c91231950a76938fb30db98e1010c042161803216389a22618fb22448c661b487762ba4fb301089a22618af63bfd1ba26ccc7a4998c8d24ac87e4b49f25010c4ba3a28042244803224a90a600891ba33f404300c80423a2887e26c82763ec81623bf534b0f78fb94bfd2fe668835669349b309e8e31010c02201089b20458d594cfc41610c49472b589454cbc0321dd8e2b2cb8e294c8c65a37286cd336c91277f822e26a8cda1fc531b4b0890e1ec892e0818cae03382354c5c94224853134f4891200e9e127b14943303894210f53070898c724c1530f1479c05367c90e21992c212c9f1609d88026e485860798d9e71e530b06982294c1c10277f489b6ed84b609d912221f889a7f9819d149cbfa33085253b4c8ee3b4477b0ce87792d6c3d22d68b5d4bfc3460d999f146fd1be64b835662f51bf0d2836e67c4dfb65d82ea56e4c3f37e9a526b68b6e6b24b6b2da9a2668d8b4e68e4b6b2da8b622d59a452dacc3e68a4b5f46f8b5e2da9acd2d6cb5a2db9ab91c8cac61c852fb414800a48252ef0d5971d4b8d2e257183725c952e30db836a57452db4b6836e0da96154b6d5f60dc97d14b2c34657787c659852bf0d883525df87c666252b719686d94a7d2b60d6929d4add7ba0d997d14acc37269352af580835a57d4b333878c8e036834237a8b3275352a35699ee5499c3820df85891f9c90a1f94c6f4ed8ef1221c886138467f31b867e499874e4a0528f07f9359425c90e4ac94951cac8761ca507f4e283c93dcc3025f741ef203883607b4e9f3dc90952b5c8ea2398505173c52241f430f1d5928d0bdcad60c394fa0ca97cd0b8c2e21738e9e0bd42e317395360b89551173d5863a798e10c4c112173430f2b583120c39509390c97207a4c2b2a68b41308cc2a)) (q (ReplayFast.packedGroup 6 0x56d1ba03783e6154856615789360a086261e6827e0568ad25f497ee50e984211282c2124427f25483e634889360a08d2e0e0856638c8ad209f91361fe91151e6c9360a08ad261746270f989360a08d2e037856615786261e69dba2a2479b2b48a3d189cd2e46e80de0f98566157894e18386327188ae6146c22e08186490b3d1c20db98f1090d4060db825d07bd28a30984e238582fe0d59899037c3e6159855e0dd838e0e282ce09081ee1468c7a4ac8106037948e3c08586162c58a0d5836e62b458b676834a645451b0e281ee09082ce0e383760f985661468566157909a49482b625e82ce0dd8799146c62651f918a5c3813e01d84f204180de3c041ef0b3837615993320e3858a14682420b383760f985661579b6e273909a49482b625e81ee1e6c93246b9fa907bc38a0e381ee73a917a77a93e61e8803d162c2420f98566157858a34d909a21f92523ba82b61bf87f625e8dd1162c2ce0dd91b9138d5160d59529097d2ee50142430b3837615993320f98d2e15989667438a8a0e38e3a15785520b38d22162838a0dd9b6e09794a2563879a090918a61b42432a28a8e3ca862636f918a5c3987632f8242520832e3178a0e13890b5259c5660b3837651f8376241933240f829a01d92a5162c3762598c7a01a8589259c06e162493346c8df201b8c790b3c3e62bc855e15989327bb829a1b281023e49c9a00a82ce4d649331598225217c85e59a8372679485f0d583525b4479b0a6807640246df0d586dd1c6d9ae0d4834a5a99eee63c427f217815b4f08c5a4f793f6056855e1598af2246928a652890601e88fe72693e1056c27e4fd93c224c815a1c6838236a471b4f0896624c879a2ae880e4fd815a241822e235871a0df8dab3168a8a24d8daa7be53fb629836a59653f74f093f54f7d3c24f793f709f8af24a753e36d986494f7d3de159822624193de159848631693e208b994a036820601e834223f9b654fcd9ee0d299254fbd6da0da99254f8d3de4f08af246e53df4f793c22bc53df121827e15c837a46f53cf3d296f94efc3465a2491b24696aa0da98f52cdd67a0d596e1245c37649e4263240826238e86562cd89154eec03600681054e6c35662153970d299c14e2d38a0d5834a640538b62a836e66f53631b29c994acc06a0774c674ac96992b9cae63098c654d2d4fe0d294f94a9cefe08b4ffb61e836e5f6491f26b891d200cb56200446f11b8ff948dc42e4a9477b0a787790c4c73a0c4509b10990993f3c3023f34fff2fc9235286c29a3ff451f0a78a19104c51e7598e8a1398cb610489b54cbc2a22fb89b53a6c82a3a6459b0a685994c4c9f627a8bc54c2ddde18f8a6e3ee4e8f22c8e8d119c8ce3e681aa07881e601a80ca1198ea14c1c0020d1835651643ff0ff9b694bdde9e2eb8c794b2c0c27678045360c9ae3604a2b02c80451b6c6da6da8c79288ca2228a52c70c197194abdb6e781528b4a298a60db99b14a2c34a0d598f548dc4da3d74da7369939e0d993b9369c35a0db9459050db1a25c8d7104bc12e0fe8da605040430109d41247cf862c0414305094ed1bbc6ee247432b48d9a2904bc12e0ca527b549927a30983060cb988d49ecc26549951e0c095110ffc3fe3bd527749d83660db951949dd57e0d6952948dc36e633474f433874e43440bf20085fa02f952d481d2060d892ad481d2ae0da97b9475c9de2bd477312e8771473d6ca0d996853ffc0d20298045369cffe36983f945bd45251588dd22ecbda22e8bc93ffcda649e4a1b2868ffd427c3fe1278429424cd3e5db508b469919e00290391bfcc421fd466b1bf866940dd60e0da97c940ada2217e9a31307c5061d5872e4a241430508136535412f04f812d0cacc1e05492750c8c3220ca831e630482f202882e078432b0ca83213fdc75640d4fdf3de8cd13c4d56a64e99ea45b99d1367cbae2e99cf1265c9961414d7737289f22bd4cdb2ca8d752dac176011412f3698c1e04b96852d7c9f66ec4b5b2da8b5a2d98b5d333cba62eb8c89226cd3e3ae480327085fa2829f41148dbce33345174818522490450b5ae86025b1430f0a8829612e84290a0c19e2419bd6142830e0a0450b067850a003827e2008515217c27e200c226040858b241827e08b88da089887220084b23cf81e5145c19e3f78589142c27e2419bd672691d5067d2364738502578850a0678d3512fdd5e10f419f12f827640a93aa07781a6200819e0819c9a7c584fa22c806a2bc994a13b8d322179fea10887f5067c4be09d81de7c5806a4ea887e06789420ad430f0c385163ac8d490c3cf12418830e424858b7279bd609d8c6a12c91227c5930a6fc806a3bf44fb0408f910c3c93641882763c48d9e4489f16422806a210858a4278d3650895aa3ab81a639b8efe0118f9230c822e036830e22c8ed213d8d3213e458b41891227c5806a12c8d9e09d8f123fd889a142858a4c28cd94afc06227252a73f68c914a4c0020d1834a4e752830569f7d49bd9ce1809565) (ReplayFast.packedGroup 6 0x15e8002233881a22a88067fd864218d9ef208b9bf218682763ef835652d4627015857a7bb930515ec57a4b5461b20788061ed460f1068c9115ec8ce22a82367fd857a1ae80761e282961ef881a2018642183930603680c2011460f56383ea00194b633094c1178d4b60d99469161c0020d483464c0457b206880618e9fea18d45670d485790f1c3c67c5455f0d88ebd155cebe0d19661154d3be59a451b4c0835a4bc450f0da98cd12dd3c60d694690f1c4b20f1448f3a78e2a26543c77bb83c610f444767887823074247314824628d43c727b8af62a68a9e2a984466f787b2243848e00180a601d83c608b88c271a43c71559dc20f1448f27b8af61119bde2a78aa22a99eee1ec856e3639335111ca9e2a88aa62bc8d2a0fd84463639eee4cd4447202882a15b9ff632543f7201881e0008c960d1834a2e99eee4e740df263897a03740a714384b611192d22ea80067a7848e1c986c62668b9e1ff8d1e0fd80a6364855613780fe04090ba101804620388120b5c2d628d42730cb8271029de9e1c986c61b2899a264898e4a4904232e9bc61f6821e0408f92203881228d80a60268a55143d2d21118d2a12c9c8912dc0064b48446123929241084b627b850e2bd890e37244b700184b5143c9ee2b7932e12c842912dde9e08790e5111c0067a792d21238af21ae87fe1b19d5e2a791d211183f612d8ee223f94f21f68d366c1880e2049f065628d0a1448556152819e0c2911112dd2d212380067a7929241084462bc89ee14684b6087810215a850e33f45132db8b561448f09146c4462de45130d298d9123c43e158846f00190e5112c4ca1319bc5111c6ca2bc4337640836a5ad43172d88b564fb42ff27f9fe50b9d54e0d595390a0c602291805a3594263112848e3f3415b0188801037c86248d400715983e6001871e09882fe0e0837e0c5815a0379b6e1b58d56244897e146415b1c785866c6867d037c2620f9815a0a08e6e037855e15482fe0c585664b680da0a7810211b81be1448d350a0c55e159831625480de0f98006098815a0b98282154836e5f0844a5ec43170bf83e6001826205682e603785661578aa670483350bfc3e6001826205682e60378552159855e46282820cd85e24a882fe0e6885a0f342ff4d28f460c586250b9c19e43e8445056cad2098800603783e6159855e0b987461da876605690f6305910d056c55e15983e603780061c78282474815a0bf8d5231f843e178c56611a415b0378566157815a0cdc46a18342ff1839b6e7bc863d0b9c4462bc828360d97ee0cd82fe0b99fea5f442630f982822b483e60a08d2e34880060378566157861a1d9875a1c78a8a178826243b887238c42630cd860e2bc9eee09845e31d987461c78afa496925e43c926223d85e1186c0061c7856676e45e3290884a2ff9435111cca2067875a441412317881221c340071598006111846b27d8491111c44600180de0f98566157860e18c861a27c89ba0e0837e11a9aea2bc820324482327af82021a5446b61897065f297e611a984d18cc0060f99b8a15980060f98619111c0060f985662778446124861b4a89aea02c44930af82b5111c0060f98619056c3e64748a8102cd7fe0d297c9001c56602c8006124855e42692520ad89ea037833618c815a159855e11146330dc961113fd6d25aa8302592449302c8566157909a49482b626080de154908e13f849208b44ff159855e42692520ad89ea26080de154908e44889124ea84326d187f67ad8229124c20607f933d0a0c9360a0415b0c0815911cc34225f899e00c43370cd9835111c37258142ff60d97ee0bf950d0cdd7ee0c0986d0afc076089422b4128229001c0b2159909a157856602c800603783e61549b6e10c82be60d984261497ee61d975e11287c66db94c642b847243142bf6db8ad22b6910a0af911a44b98660dc8f6a43282c31ad9c990afc90a184400702c80de15485661578c5a0018dbe60d97e20e0837e0dc983a5bf96060249ff660c8b4a3db4007001815a112844660a98421088cc2611415b5f997ee462837257e8d564b5897e1ad8519001cc5a1248dde56c8dc600197ee0dc95fa5638cc25fd40070af8d86001809225b8a16056833636e415b0e0837e5c440b315992da02c91ba0a78566157827e4ac887e1fe8eb502cc5664b691ba0b0815a0df838203783e615981021e680b213f80ca2f88a2913fc5ee28a86ae18c84fe5f4970e61c98525fb986e270846913fc36e5f596ee5ec97ce7d99f3226f40b346e837e15982c2056838203783e62598a0e02c8a2a1ab84fe2f84a2b5f2836e6174a0f46e829e0b081021598f91273c82220687be28a40b3203881602c496724483e61599c6214649535ef836e60d494f69c836e63b479b15785660f980de1e6894e5ef836e69c995a18c82ee470494f15785660f980de1e6894e18386325f2494f0db831a0b991c218c99691fed4123e4479b30997be189d7b20bf94f90b0c56615791ba4b6827f4ac9949))) (q (q (ReplayFast.packedGroup 6 0x18d40bb0378d567f984920d383366db83e612e817a1f980fa48091de1fa80ba0fe434f0cd9b6e1f784ba0f9817a5a787e63f287ea5a843376db891208d92ae2ec9dc909fc76e24642670f990de1d087621f690d67d890cd07bd28a2ec98ee0d299a9037c48609f827a0374033121808200c8c79037c48602080de0de80320d38c79037c48602083e60379fe60d3860a10a8c7a0cd8e86401837e09988fe7df40df12180de02083e618682966db8d5600c8e8605e83820df9dee40c81a207b87e61c59f7e1c890fe5ac461b12180de02083e60d38c7a0e0837e1738bc22ee858e77b871654f87210d3c48603793ba4d681ef1218ec61f7827e0378332020820623f837a0e183920e5803231e824210f842a36282226cb84ca71a806a77b81ee05e91be2f08bba162871629e861a17e8606138955a0d395a123fc486182887e09f80de0cc80820f98cb63f687722e58bc22ee8c923e188fe7f981c21ca83766d18a3616385de17587211cacd8a4bd8ea21ca938523fc48603780820f99dee54f8a360dd838a00c87161c8858900cc03235599ba0a5808223f8bba2e387722af87aa72048ff3559fe600c808223f892b40c883a1fd48ff66e8c9e0f984222ab88fe150890b3a39ec523fcb7223ddf7e597417b29d896a45a40337f98d566db827e02083e605e8ec677b88e244c83e602080de09f9b6e3559fe605e8ec623892c223d8bba2df8a8600c9ec67ad92aa476867a0e485061e0813e0d5974d23dc85e23d83720d4956605299d923dc8f653796be5b285fe29c48f70d5966259994d219d85fa0cb90ed238cbbe2f0810e2178a722cd83720d4926d1eac8ae39d427f124808209f92d90cdc3360dc836e58c427f037808209f9331037c08203787aa213c8f63558c060cc83e62448ec604080fe182842a33f8e86087884e7df85424e29b6a3d78f2e237484f3808912101884e0088e9a4ca88e123dc8f631e891210a900608d48f76db9fe61b587e72ef8bc224a47ab037878e02083e61f988f66db87aa42648f71e383e61f38c7a11c8b2a0a7837a2f98d023428c1a2f08f7a24292b51f9c33235584724b9842a1ec890a44f87e608180cd1f9cf2e4b9935a242913e07f9bc111ccbea306886653c842a10b841605b8e4110bccae1368d3e46f40df1e380820f9842e10c84722fc80322138cae13680de34f87e635591bd037c8da22c842e22a8e9a29780de2aa803e74a9d9911cc3f611c48e32979a7911cc47222a80821b59b6e10f48ab2ef8bc2322447302084720fd87e731e9b6e7f981de1eac9121ea447310b878e0f983f61f987ce0ad8012005802211c47e70de838210b8d0a3118c4a21380311f3cd3e17343f7355843d020cbae2e283f60a7837a0dd8aa622a83321f3880e20d88322068d062388af623d80822648d6210c80321f98ffe4d048e30fd829e0dd8aa622a88e11f3c3f60a783762a988aa1f388e327b89f227d94c672247cf0fd829e0dd8aa622a83322e28ba62eb92722bd88f62648a36204883a2078082358843200c87e63ff84d61f3408353c808224281ea0ad913e25c842a401907a1a747e723d89920fd8aa62bd8b8a2eb92720a7837622a83322ec843200c8ffe135869e1f988e123dc3f60a78aa62bd83323bb87ba23d84321028bf224480e123dc3f60a78aa62bd8eee4cb8c0a23d9eee10a48f70fd829e0dd8aa622a8af62ec88e324492ae72248ab2e28ba62eb8cce4e088e23f68a363e143f70fd88aa2eb8ba67c08cf624a48ab0fd8bb222a89127b182364ab928d22acec62eb87d20fd8bb27c09b6e7bc89f64b09dee2bd82b64f39d8e004801604a91da1118352218d6ce04f95d50fdc60a21887264ee9eee2e98bae0cc843e10a935a27b83f64cb8e8a0818aa23638b766159c89218deee2eb8ade2b886ca1b1913e722877321f8771216da620db98e9212d0de0589015202ca5a58e48070dd8803648989e0c195351fecac648647db49590dd142c63e3fd80fa14295211edc39a0f3479b626991e0c1952911dc47648f46df1b783720d596591b7d9b20d496a91a5c0da0de907519fc38246f46336b98c5e6b546274099151146c51a0d8836a4e7461b406811243c457315c800615a45bb12780d24ac81de167c0960114583233857b3a88efd022c08a23388aa45f408b1ec835e6e688c622a857a0158076022958e459810619b86ce601949e4d586be530408b02285b915ec9f615e43f71ee87b22eb83f630641175638431022c7b20d79b9a01580767bb958e0ad841a25f861a19280021b7805622a88ce08b855a0fa841a01d861a7bb88ca1ec835e6e6829623187be20788220228a1a770839204584821b38a522f09f7e524408b0d788aa01588ce08b81ce01d82b625f841a186864a0009ff67bb87b26e68582526935251c94a64ce92de05a8089160c05601d82b625f841a186864a0d58001022c582018859e0228df5186c8ce23292b90d7db6e0d7457b35580550d7c57a23388aa0d7457b1898056) (ReplayFast.packedGroup 6 0x2e5804a02e83e6028814214b8d3d050c01e02e83e63b180bf4228225028cec6017c15a0078c7a00c80de0ad80160048332022812a0f380ae0b78a2e589947d012c15a0078c7a00c80de10684260a583e6012839204984de5979f7e01788d22c78f75017ca523c38f79012dd521c588d219888321778bf626d401f0568d560718b962f08bba45c81d624b805e007903e028837a0e183923398d8a162817e01287aa3c39c6a033806a11c404b3558d8a007804a01a81420a8404b3559172007858a09093ba2d182da72c8d72771804a04f82e629e84e20c1836e0d2912a02f99cd0b6cd8a0a8cf524cc417f2358efe1c4806a01e8471028c1c62e58bc245c81d6017801e028817e40f8ec624b898e32a82de294881e20c9d8e7d683ce6da9b463639e1d05fc1c62e58bc245c81d6017801e028903e3b1892e2ee8d5605683e61928f7a362858a29488d23dd8b1e7d683ce02b801e45c87fa21e8636191807a6dc904642540a314b820632d8fdd017c1c62f091720758b96056805e14b82da186405f04081c62f091720758bba355815a02e83e6017802e0a8829e26b858a10e8c1a53c80ca1fe91c63c884921f9405f24481020718bc245c81d624b8b96355815a0f980a2263899e1968caa3ce88be0de837e0dd8a521c4881e6b48d8e07f8ff210585c21f087fa0ee805e35f8dce1cc836e6a297a205f9a591ccd76a63f98e605fc4520a4405f017976a639816a05f405f0db805e5e843bb624836e65a40a324481c62f091720758bba355815a02e864a16280a200a84fa0ee92c26c492e6073847318f86dd0eec15a0718bc245c81d602881fe00a84fa355864a3628f7a24480fe3b1892e2e580ba0f986a20338ce63dd8b1e04a83ce02b962611c843d028cd561928d8a3de80fe0408ec624b8bc245c8bba2e5804606983ba1cc8772028887a2c540a31a880fe040892e170886607880a22528d8e201cce60f3477301192ca3a88866170473301183ba1628ef21b7471b3a881d208b46df0f987f9186cd163f741d707180ba0f98d3d071c15a35591be0e086960df837a02e83e61f48ec60759f7e081833e0718bbe111807a652873278086a27df91be0a786de0db991a4f286191b7df7e52e9ac2186cfba29887f9111d1be1119b46171c4e656f974e04f9ac1139c36e646972a04f9535111d2c2081866e00f84e641c83f60db8cc264d43f76a89ae60d3c6be5eb41c70568d5646f83820dd837e2d18bc60ab828a6d1866e071428b0a2836e56f974e65e9ad63cd9aa10abc6ae404428b648990e62795360a2992d075d9060db9a8d071d2c20cc8ec60568d5646f83821a583760df837a02e83e6071899e3458c1a7df9a925e686be6a141c71a686b60a7864a4d982060088fba4b981ce171415b02e8bae2e98b8a2ec81c635582ae38b8696075866e2b786ca1b1913e040827e7be8b463f58f7a0e18cfa39e8f7617585e603283f6056976d0abc1c607b8d560f980ba0208bb22e28ba62eb8b460ab8ade1b186ca1a9866e0cc8ec603f81020d393d24d9820607384460fe829e0df80463ee85c717993a1111c29a4ca8fb90fedefa0fd9092056d932643991a20081590fdc34a3c442af3b182ae0d3db961509f7e4e599050abc3320818af62a98a9e2a88cb60e487122dd82ab17182864f38c1e111834a424900e64342876469ab66b289c60d28fc6678837e0dd9b465d299720ab828509fc2a236041d72eb8b8a41b833200793ba2bd8f4a2a78aa21058d8e10e85ae4f341c72eb81c67c08aa62bd891200e8fe5071cbae2e98b8a2ec80820898fe207181d60cc8b466db808a0ad83360048af64a68aa6476827e5b996ce5b0964e5b586063df427f0d4814a67841ef2ec8bae21c895905ecdea29440df4a28d561b740bb0fd80ba0fe82aa09f82a60378c5a0f984ba1f7834e0d2877207b928a4fe8ba62e285c61c699b605e861a669477303783f612e80ba0a983e60a7837a1dc8cda0cf8aa62168ec67df43f70fe80ba0a980de2eb8bba12e83f50fec27e02e82a603782660fe8bc22eb84ba25343fb0f98f2209984ba1dc81ee0cf90bd0d3cbc22ef8bb21c780ba0a980de12e9cee0fe834d0fdc91a4a283f60dd884e6d192791dbd9ea0c79569124c36e0c1837637e831e0bb954d0c1c36e0d282a629e831e559427f0f98c9a349886e1e380ba0a980de12e827e246928a2569b460d3427f2ec895902edb3a0f980ba42887de0f990da09990de7d18e526f890be74190ea7118aae405425f0df838a0c140bb03780ba09f84921db8bae2ee825e0df87e70e284e20c1ca7a1e683064e6425f2ee8bae1f994ea09797220dd92c51f9c4922eb8bba1f9951e54a8c8233095311f9c13e16283760ab476f64695361db813e5ca476f0df838a46f8ba6200461b3fd89c9124cbb22ef8bc220191bd0d3cbbe2ec871e24581ed09fc0ba12e843e09f834d0fec1ee0fe891909fc4ba0378bae09f928a0fec84e6d1434f03780ba12e98f905ec87e29d91b6)) (q (ReplayFast.packedGroup 6 0x7bcf5a00290e248041433b180aa22c83e60508d3242241433b180aa01283e614b908902ec8b20128b2a0079312340837a0889f0102ac0f601240831f18c1d012cec600783e602080a202a89f627f80ba34f81ee518828266e8336012871e4c4838234c8141012cd3e01242830f980a202e801e02a89fe25f808227d8d3e07b946227a808a6db898a260807608783320a393d20aa83820dd833a4b58bc6011866e05f808641e87f20738282330834e6a842832c395c26a982826b742ab13782aa10695990aac2a26a897ae6b986321f1922d0a8c35633099f50a3df7e1929a8e0d599c107bd87a61286520dc9f7e58793664b540bb00780aa27a89fe27d9b6e02880820f9887e02e807612e9cee1fd88aa2e5883a20c863650881ee24a822237c80ea6c4823b0a3823a3309a990a3c7fa6ac423b19b86be33097a507bcb46007808202a89f627f89ea02e84ba22a9cee2e59b6e1fd883221f863601d8c5a26e892a37c80ca03a808619b81ee08e81d60a1828e5de92be65f428f19b86be33097750a1d96e1af977108ec66e08e9a761af978d08ec66e08e86be330979108eda824af979507bc0de69b8cc269a40df075995e330996102ec87e316801e02a89ea27f89f66db80a226e898a25f83e62d180de0ac84ba73b87f622a8b9620c863602e892a22b8df2032870a02181e71c881ee0dc81e65a841ef6aa996a28f93a5079c37226c9646075c3024e940df6db86d62f09ced02ac0aa028801e0f980de1f38c0e071c4ba10f40df02a801e0f98bae2e98bb227b89f27c0837e0dd80de531822672281ce071836a64d880230441c721894e1037c01e2eb8ba627b9ced02ac0aa0078ba627b8bae73b80aa2ec801e27c8ba60208b8a2b8897a40f82de03a863e2eb80a20f98b46071837e037828644a83f9071c3e6028801e02a89f22b889ee5318bb22e980822e2897a40f82de03a863e2eb8ac20a181c61d281d63fd9051075c00a3e7848d071d38e1c5885630740eb6d187b502ac0a2007898a260897e25e83e62d180aa27889fa3e18c5634f80ea46f81e60df837619281ee0a240ab02a80a202083e6075938a0719f7e10e84ba10b41d7007897e192837e02a80a202081d627982ae12e80e9075ca062ee8bbe29a844502ac43e0758bc246f8bc200789fa278898225f897a2d1837e0dd864a02a8c560a281e607bdb461ad877617a83324119c99079d3c60db94b5075c01e27880a230380e9071d38a34c9f7d03ac3e634f867e2f140bf0dc973a04d9a71028c0a245c40bb3d89ec6009834205040ab007898a25f897a3e140a32f087d1020c3e61508c6a0f9801e0de83920e580a202080ba02f89fe7f7808a34f8bba2f0838626e898a2d182b26db8c5a15081c621793d27b180ea011808607583560dc966259c966602a95dd075c85e07583525cb813667641d713f93a659241c710c9b6e6e18542132840635c81c6244822240f81d60328539075c87675b81e5071dc6a72680d63bc884a1fe8a3e0d58cc267740bf0f9801e0de83920e580a202080ba4008d3d02ec0be2ef80ba32289fe46f40bb262898225e8c5646f89fe0ac85424f491be6db808a4f68f9a10c84ca194817e02e80ea238924e011417f088988902fd31246f40a312e801e02f89f20288ae24b093ba07b89f62ec8ba62eb83960e483860de898a0f98b460aa828672c8d7201a83fa44a80df200834a1db40bf02883e615083960e1837a13d801e26e80be6db958e7fd841a53184ba31a8b4634f80de19481ce2c381c63309aa256f860205f41c75ea9a9e6b58182697417f6b8997a0a395bd037d0ea0378fa643740df449902242d9bea44740bf0de83e646f8bc245c84ba34f40bb3e68235028c3e6150837a028841a24240a30de80334bd9f01007c0320a580162f08b9a00780ba0f980a238b823a03d80bd028c0326db80162f0871e007815a02e83e61f48ec608992c20cd804b11d80a24be89460128e56458947a45540a32239201012d2fa2518ad61a18e5607d947500cc0162f080a1005c01e00c829e0de80de0058f7a66e8a51005c0de00c837a32a8a5220c881e20e88120df838205e9b6a75480160128d1a2ee801e05680ba0f9817e6f792c21f586da3378832204858e07f935a3f886461c8417f03780320de8caa2948832204837e056801e0e0817a005858e6da9d520128d1a2ee843e3f886461b7417b0a7833e3f7401700c80de005804a34680ba0f981473b19089005c2b60059fe60de829e4269e1e3cc8179037d1720f980ba34f804b0129b6e028c15a00785cd017c1ce10f404b056801e17380ba056801e00c804a0e08bc67f9842677b92c244c8b7d012c67a01295f25b086be5ba404b0dc83f500cc01e0568c7a6db9fe61b58032037842653180a219e85061e0804a0e38b8e0d48145012c15a0078c7a6db80a20f980ba00c80de7f9817e106804a3b199ba01781423e684ed05fcb2a2f1817e66e8cf905fc81220c863a287414315088f5028d172) (ReplayFast.packedGroup 6 0x3219c9a3b1837e1e382a900dda766b19ab265b8a960c08b05007c0160de838200c9b6e0a583e60288ec608999ba00d801e01289fe27a8c863408a522f0881220c863602a9ec6422403702880362f080820058376113403700580320dd844e06a83760de9b6e12786e24f581ea20c9fe67fa863625f91660d0401702880162e58b8e2ca804a73c83960e383e6701849e051908d005c01600d80be0508082088865102fc03200581420cc803602282960f983d23b18082355958e01d9ff64c49cee422822e2368efe71a8c721dd903a46990be4638e7e46540833b183e608999ba4228032327887e12e8cf603c804900dc7d2005cbc2005917200d83e602f8142051403700c9b6e2ee8bc218f9fe6260806e02f81420a5808200d948607f8c6e1068229020c03201b829676f9b6e7f989fe1f8811a02086d603f92c9020d18a61798765d78082614401702f83e600c8bc200581420cc808a45c8d3e03a9fe601b8932032897226080960f3853633b84163a881da10c41434c38192012411b0468d7103ac3e600c80be0cc808a03a8d5601d81424c3948606e8e0e3eb88da06d41bb34f9b7a1e3890671a41b700c829601d81b60f98e0e3eb88b2422822d06dc1fa06e41433b1804a00c80ea02f8bc200583320229b6e06d81e602a8141079c91252f86cd06dc04a0648d1a0f980be422419314b9c15050cd5625e807640f819271a82de20140eb00c9b6e0f98bc22ee80be0a986d608980ea0128d1a3b18a72142828d03ad9ba02f83e62f080e9005cbc200c83e627f958e00599ba03ac66645c8d3d02fcd0e0128c4200c9b6e12880ea02f893204fc1aa40c40eb2ee8bc274a82fe18f40bf343804a2ee803212886fe108847900ccb4600c80ea06d8b962f08bae2ee858a29e80be3168d0e21f804a11081aa12b83b6310928a324833204f824203c872a3e18a920508a0a1ba8b0a3a08de212541434fc83560db98b902fc03207980be050810203f8599050c03202f813e06d8b9603a80a20f983ce14d8d3d04fc49e0e283920e686e203c40bf079833203a81b62eb8bba29e8bc21628b9602880320f9801e012897a260898a05089fa1a886c216a80be04f81ee1818ec6705843a105802a29c84f904fc24204f83cd02fc01e260804a03a81b62eb8d8a339852e23781fe02f4143007897a03a81b62eb8bc21628246090825e04fdfaa04f8141097c1e609180ea06d8bae2f0804a2e583ce14f852e24486ce235822e0f980a2422424706d8bae2ee8bc2079803e01280ea1628b9602880320f983920e68a5218f88326d687f9079c0ea06d8bae2ee8a7a2f0858a0288032079839a77081ee01e860618f8266124825d079c1e600c903e007897a0b783e606d80a234f93ba2eb80ea2f0858a2e582420f3852e4d6813e0918141079c3e606d80a234f8ec62eb80ea2f0858a2e581aa1278fae3138536234847e440838a1c481e60a341b70a081b60a290b2007428b0cc81b610f842a2fb828227b8d9e06a803230687b24b0890e72a86c60878d7506dc49e0a08b8a00c801e01289822b889ee38b81b50a0c0ea46f4247073933106dd3ba02f40eb0df80ea09181b62ee8bbe17141b709180ea00c83760df83822d181b62f182ae0a241b7028803203681b60a042ab0f98ff60a39e021fe428303a80320dd837e0e0829e007804a25f892e1a5864a2f08cae334881e20c93a21c59e1e0088f51091c0320e083762eb8696012844e6e540eb00c83760de838203a82822e99b962b88206056841212782450a0c032036837a0dd838203a89120a081aa12793d6207882a0aa82820de8376127908d0aac21e11383fe36b428300c82aa0a08ec60df837a0dd838203a9e0202883e6007804a25f8a061a5864a2f08d0e53d8cd220488321078636244820608b82ce48e94ae41942cf0b390a229c90160c490d50b3ca7229291c20b3836e12286265c842ab00c837a0dd838203a89120aa801e012897e24b864a32b8cd2081881e03342ab0e0828200c82ae2f180da02881b732c83e634f8fae06d8de90a0c0320de83760e080ea2ee8bbe1a5804a06a8cb20a089e63c9862a3818a1e0b4841e120428324483fe1b3426743d875643b41ef0df839a050c4e20db834a5594033028803102ed1fa044905100cc0320df82822ec8ba607b837602e826605081360da97290a3d2fa480428317381ef0dd837e2f08bae2ee858e4b8826607b8fe2124879a0dc813e53341ef3b2891a0c0831a626837220241e734387561cb90824389295050d6d659082ee59340bb646836a5b340ab02e8226244804a2ca801e26093ba02a8bae27d8e2e02fc41610e40ab24493ba0128b2a007898202a8a0610e8bba38b841502ac04a02f80ba24480aa0f992d61fe84f102fc8b222b8b2a1c2871220c839229440bb088891200780aa02e8bae2ee8a063b188ae0128b2a2628c8626e83e62d181420de837e0dd9d5242294f60ce841a10182b2011808607981ee02f96ae5a795e629386bd)))) (q (q (q (ReplayFast.packedGroup 6 0x10d413b0019335045c6ba1b1856e56784bd03ac13a00180ea46f9f1604e9ff6077822215680ea001959a04584223229b6e18482a218c9ae65eb9aa21f191c9045df1604e81de1568115077c13a03a800619440eb04e80067c5864a25f8d563fe864a25f837a35583760cc855a03a842a208881e11f8f2d04ec1de09d8139079c1e6097957d079c3560d99555077c32a4bf832a7c59b6a1929ffe2ad856e369820d072c27255f41af06b837247341af68a83625b240a70ca80a610a413b080857d039c3663ec405f15b805d00cc032000408f7c28e3e6e5820606e813a804808e0f19b4665282e201e81ca27b9aae10e84c213681ae2e183ca03984b6363885643641af7c28e3e652807a06b863e1d341cb38f8aa60238af506ece3e2a9808e475413b38f8aa602391d638f83a67c28bd60ab808e7c28e3e0e98bd66d183a22d18ac204e9a224fa98e269481ca56189da019932628281b9072ce3e0e99f0a8048b462b09a224fa946a6389a5227680660728a0a561831e06ec6027ac413b0d6953604e9729023c08e7c28e3e6e586ca1ae86a62b88ade7c28e3e0a7a01212d84ce06e81c72c888f2288907d06fc1de079408f7c28e3e6e586a61b28b261ae86c62b88ade15b820638f829e1e3866e3f08fba4c28b2228881be68895866389a32654808e69441bf0d687fa64641bb0818fb906bc24a68c418f24b901e342417f07f804505ccd8e13680e9054c06e7ea897a0ad41477419375024ca12024845213482c5012c04a0d6836258d40df1ee92920a78aa626d405f3638e4500cc34a4f1402b12e87f5006c01600c8306071817200c818e06e801a3878efa369805e34f843e08180da06f822e0338b2a05e9d4e2818a6e2ed81ce020927603780127f1815202093b200a9b4a19d912a0ba994d037c082387994a19b815200ad3b21af82d1006ce1e00c80da05c805e06381c634f8da63be80be03a8b3210e83f200a801a3e493b9017c0320058e1e3698efa0179d8a0c6405f05180de005805e4a7414700c80163878da63be81720ea81461308439051c0da03a843a10f814606b8321037c0320058e1e3698efa10e831a0058da60818e1e13680323be821e22b843e08b80de05f8bd20ec84e664b835a69340df22b84da08180da0048102037825622e421f0058e1e13680323698efa0c4420f3638ff9063c08a05cc172323800617341734d3821e65280162448da63be80da10e818e19280ea083899e05c418f4d3821e0639949087c0163698efa4d383360b9843a10f80da006832215d8012040822208780ea1368d8e03782572cb82561c082ca0f242e74d3833600582e50cdc32a10f42e73698efa0368bca2f682e62c88ece0ab8d4e281862e363432b15882010c8c45a13083f10c6c0ea4a74313363929d0c1c2224a7403300c8c8d0bfc7b2787938e20b88663e8883d034c06a034859d0b6c2da6b69ad62d49a410b9c69a19a42db3999a4e2d28b6669442d35e1836e5d942cf27b9b890afcb0226d415b0568c650aac3625b542a768883625b0428b2b88fd50a0cef66da427b0d894dd09cc3660dc94d5099c356663425f0d19565091d0860d983562d8998d090d98e0d4968508ec5661544203001846e080823a4a79b964d883c508ec46e080800608e854a355841a25f9896192423b036856a7fe9371080c006460800608a82020f1422b08a98220d8961508ac37249a41ef2e78b8269e8eed029c276029417305c84d6126935e10540a700180a64a783c61b281de08b41e76e584da6f141df23688c223388b613580e106ec1ba6fd41bf32b8de906ec36e26141b712b86fd06ac6862228885016c2062448e71014c05201695e9056c3620d996e1051c45a7da414300583821cf8d49046c21214a8e1a1de84e903cc2720c840eb0369b6a37a8d8d02ac1be12040a300583e9022c08a1f491723ac80a22ea80be02a827a21c8906249822608b93ae4ea81de4ac857902fc2960a78e1d02ac0aa022889209e887203d8906249822e119822502ac0be02a40df79888dd02fc0f631a9c9e4a040ab09e808a3ac889245c87d22e480a221c8906249822e08988ce02a81e2072907d02ac27a241822e23682261f491722ea80a23cf82be631408b09e890608b822612e942218288da4ac8f3d020c32a0d9835a645404b143968500dc4fa089401f1578555005c01600c89f6056801e2bd8aa64c39eee2eb9c9e020401f00580327bb833611a401700c801e355897e00580da0d093d201d82966db808a08192d624483320dd844e0128cae6228ef20de94f610683825638c8600880867268ec60df9e021e389ba7fd83e62d180360aa866e02a823a31780de075828502ad78e1af9a6500dc0320078016355897e03683420de8376113804a53d841a02282064b5891201d833232b988a332829600880867fd958e0e08b4602a80366af40ab00c801e355897e00580da0d093d201d82966db808a08192d624483320dd844e0128cae6228ef20e0958e) (ReplayFast.packedGroup 6 0x1440cb17b80c9142c5ee1e840fb19180f9140c63603e44ff18e80f913ec77e03e44e716980f9133ca7603e44bf29980f9120c61e03e40c303080f9031c0c603e440f17680f90c4c5d603e42df21d80f90b2c08a06782ca0b4c3120b784820028912726821d0b2c2ca06787de0b483126fa8e6e70d821d06cc1b2103449b2d18371111c78603e41170dc84460c8887e12e8116087424309083620d196650d7c3de73340037fa835e00080fa0d188ce232944251285fa45b42170ce8216011449746185fa1819559124d9d667285fe558446f18f80fa11b84921339575124c5fa181957111bc63e12480f90a9c2a6180846d124da2655e85fe68642ab0aa9a4111bd5860d894e1085c2ae1ef821640b8e190d6c35a5f1442b5f3835a607441f5f2835a606427b1ff9f0617e8ec263242736b595be1809aa1072c1ca09c82790afd6ba53696c6099c63e126420f09992cd056c0ea4c7815907ec87a03e41eb3e18fda0af411f7ef8efd037ce1e2a78aa2263897e0379042237405f3879e9e2a78aa2263897e037805d03cc4ba6c240cf255929d029c60217f89aa2ed8081006c4920228da632382ae0298206427929e088811e00680f208384e6033881220e92c207a99c61078e9103cc08a0298e1e4a7811e006833e09a909e124927602f8e8612e8f8610a8a5e13089aa63180f2125411f02f84e2039837211b84ba045411b07e80da0408fd214a811a04784da05d449302982063698e1e32382ae6d1808a02f936600880c2073842a05c84be195849202044d34ec836613444e7113833203944e30c880e5134d3b20d69909133da161809a25132de8a3ae44bf1ad869a05c822d12dc9da4e444b319080f912bc78a03e44a72ea8321128cf7a0cc449f2689a1d126c60203e414f17480f904dc86a03e41333c1813204d814e5cd413304c9749051c01673d40070018145050c00605044970018d6d02ec00602e449300187f9123c0061f6428f001828d122c0064224483001851511fc006226447b0018f4d11dc0063e741f700181f511cc006188446f00186f9119c006304445b0019ca5113c0064dd44470018fb510ec0063e5443700190dd10bc0063ea40a300180a1104c006483440700190d10ffc00641443fb00192090fdc00645343f30018f890fac00648043e70018f8d0f4c00648743cf00192110f1c00648843bb00190d50edc00646543ab00190550e8c006454439b00192150e5c00648c439300191990e3c006455438b00192250e1c00648b43730018d490dbc006405436b00191a50d5c00642f434f00191390d2c0064644343001919d0cdc0063d543330018d3d0cac00634e43230018d410c7c006419431b001905d0c4c006418430f00190590c1c00640e42eb00190690b9c00649242e300191610b7c00649042d700192390b4c00648a42cb00192450b1c00648f42b700191a9087c00646840e3001915900ec03a22d88ce23088da005821e1b19b6e7a78206038421f0059b6e00e8206029403b0ad9b6e00e80167fb8c8e146869d00ec0160ad9b6e7a7878e00e9286136820e092821d06ecb9e06e42b76db82b61b186ae00689fa005801a2fa878e02f8e1e0368dea18b820e3808a5e2f342b700186c60ad82c60288da50b1c7b20d79b990adc6a21b088de0abc00615142a318f80f909fc30e09f428b0018d4a3ae815a7a29f0909fc98a0a5827d09dd4f203e425f1959e2203e4233001878e2408a7d057c30e3a140fb001823247d808a09d815e243891247991de6bd8e566f680fa1e491f103ecaae03e415f0579c7e03e423352280f9057c26a03ec0060228f820a880fa0578e8629c415f001808a09d828a0a880fa05787ea1a28e5647782321b991f2364947a4794233001808a09d815e1fa868a3958e12477823e097415f001808a09d828a08182ae41340fb00182a20a2904e022827647b89761a28e5e3a580fa08c8aee3528afe1bc40fb001808a09d91de1eb8e5638488ea1e991ee0a8904e05780fa735825e365864e723423308185b208c8ad261a86ba61e42a3001828a081904e02282760a882af24485b208b42a300191f6022828a413827647787ea1eb81aa395914a6f682a247c8a72364879247942a33b5828b001918d09dc00647a424f521826a35685ba093408b0018089097c006478425760987ee5d6424b10e8c8210a421f0238c8d083c00632b8d3e03a420317982d5077cefe2da413b0818e35045cc3a4c5410f001811627f842604e8eba3528c7e001823a3ae8d4a3508cd66ea8caa3d991d20ad80127f99b6e07c89222cf82de129810e16d8ebe45d8602430413b0459b6e7a289123708235045de9e0b38c8d03ac08e039d0a60399b21001c27612c85721408005029cc8e3878da63be831900cdbaa7a28a9e2a88de616188dd001c0ea0019eee7c5400700c80067a780a638f403300c80e9001c0ea00180336e59f15001c00615b80ea0f180327c086c61a986ba04e854e156959e3638116182828a)) (q (ReplayFast.packedGroup 6 0x328172029800617c8509029c20603280e61ae80a21ee80a60cc85e1029c206032817203f869a1ad8d1202c80a21ae80be02983ae0339b8e3808183106894105cc81e07140a703f833e1a686b603280a602c9fea04080a21ae80be08582023fb802903fc20603286ba0289306039c2ae3c540cb029810202886ba32b80e607492fe12b8b927ef80c9039c0a602c8cae3ff9fe627f81b24d940d307f80d1033c1160c883de2b49a4d02cc0a21ae8019029c2061ae86ae02880b249d8efa36984d23c58cae03f80a61e381160f780ce42940a703980a613840ff02884ae11184e102cc2c27fd869a1ae80a2355897a25f89fe03f80b2255850e11c814614b818d03fc2ae076810203f80a21ae80be1a686ae0ec83a627381ce05c81e22d084ae2e482720d9978a6889a5606099fd078c7064e88021076c6ba1ab80a2079908606481e212781da1808446074401f33589f61ac801e19b8eba2ea84a6393837200c8b5e0438c5a1cf8dee45089d21688dfe3a98c022f792661318011078ccd61ab83de0d1836604599ce076c4ae18092fe2ed9085074c3224bf41cf24b8cae36341c720a8f15061c1360b78185062c46e0d18189012c04a7a2824106ec52a08483be3fa405f27781ba2ba9b8a01741671b59b6e05941c340a9a41031c2de03141b72f5811504ccb8204c41b30738431069da363309a3d067cfda128418b06282a104ec13a004418b1258491061c1160dc8c3d05bc33a004416b0a589a631e40fb13384fa03e41671638eca2288315055c92200440f370d801102cc2da2f28115024c81620d8501005c09200580b1024c0165ff80f213c83527bc960e7fd80921b18f1a2bc40936169506099984d005c092055811600580f1024c09240d41572d180920629e8a617409303c837e5c180f20dd8382618937a4df97e60558aa6005837a2bc9baa70482ce60f81be6169de6619982e2f78091055d85e28a9ff66168b4a0b440f303c9819051ccae0cc413f2f6811503cc0ae05180f2391929e1078aa61d881566e2813e2bd4157051841e4a780f227789f210a85fa0d640f305180ae03c8226391929e0f7841e0a79b96045848e10d820600e86ca1d08fc20ee414702b82267bb8366617815603c84367bb876a1d09ff604581460ee41577bb9ff66db8da1054c40604fc78e10d40f3241813625740af43980f202b9ff608940f302b929e2a981ba70440af0f5981e02b8f1e5f782ee5ee9ef205980ae60797de0bb97ba1099826330982102bc16603c841a03c816604f80ae0549b6e49f81fa12c413f5d6980e05a84420a48dd66db84263579816095806206140f30a681660bd809a03c845e1188156004833a481806a08681b201140f34da936e7ea899203c813e105816e0768a3104fd36a4db90e613584da481929e6f1872503cdfaa263897a0269fd60a680123f7813e03c92064a7872647481c608c824a0cc4167069816660798120cb819e54041670c2846a05941a706982f260c82fa5f841a76078f72604419f0c29fe627d806e02680be054822a439839e036840201141670d998360c9986d058cb5a2f38115055c4de004413f0e790e503cc4de0dd92064a786ba6d140c712f819d02dc14e13e9e5d015c6560b24013004808a0d040271e38115004c24e24d8012122887e01583061f784ba04f90320e4834e20e88e66bd9bea3948e5639782b66d79bda3a5815e045876a2bb83de2b480262bf85260d28cc61a4889e19585f5009d4760f78525004c0560cd801216b834a0e487ae2108e5a3929d9214e8535004c0560cd8036004802606982fe0e49af63968e4a76480f2078834e0da835651181f9015c336015822603b80b60d2803603083561d88f4238940b70cd805619b85ae0e480b611e815502dc05621f95aa5088eae12e883a4d689427f94057093830601581620d24057093893612287de0e481ce02d830605980c601541671d59af63968e0a21088821658bfa1858a3a06d8db60d381aa0ad4057073824e24d848a1f7866e08b87560e49af639a8d7a07482ae02d8306030835605980ee01581c22fe83b60ad81aa0d38c420c081b50edc1ce30e8db60c0c482411422f01f90026dc41c324d85221649af639a8d7a3968e0a3959bda39488e621081d2070824e12280b60c183361d5888203183563bf816603b868208d805633188a6116889630e83b60c0883d059c16677683e20ed821f04584ce0874157089806a03b9af639a8d7a39580b609383060cd87562209dda05581ee03083b60428ace3bf814e045822e2cb9b01093c93a0e49af63968e4a21083360938aae14dc34e0da847a73e8355146c14e1c583132cb81150c0c5ca748814d0b4c016045421f13e814e140419f0c4850103ec2de05380f9045c21e6be830206781160b442cb053870d045c3020b281166ef821d0c0c0f60b241ef23e9d7100bc02e07b41430de8141098c3020984517230858107fc1fe4ed42472b08245143c4ba24a405330d891d013c04e) (ReplayFast.packedGroup 6 0x382d5000c0a2001800200e891200c8026016801200d81c211b8022027809a00b86ce19688c60068162021803e33a819e0cc89ba27f8c5a31d84320698046012804e127404b0119a0265082626834047001866e17e82860759a0500fc2ae01b871900bc02601680ca0638182067802e28d805201782660cc403700c8006000803a016802600d803e032818e01181b605e833203181e9011c036001800200f806e06380ca00c801224483b2060810e04c946e1a981d900fc03600c8006000803a016801211b8026058813e7678ab200f81720cc80460064037001800200e805a004846e00c89120098036058813e1b39d9e387865a00f804605c8331011c05a001809219782de14088320278f8618381dd00fc02600180fe031833100dc00200e805a001801211b9ef2000818e0328032244803a009800603a90424a482a61a9806e6f181da031814500cc006000803a01680120a5829e09e827609f4013000802600180120a5829e02f842e03a87fe06087621d0825e10e4013244800200e8026016800600482a2062836201b81f200c80361d8873a0e64037001805a04682bd00cc00200e8912001805a004806e07c82a20f5866e0ee81520db873a00f40130f5800200984360048036001800200e865e00c4013001800200e820a00d83d6001800200e865e04083ba1d080120db803f1a4801500cc09600c812900dc006000803a24486560b286d208a810208481220c480d23bf8bf2079403309a8d5a0258035000c0060f7800200c87662b49a2900cc006000803200f9b6e020403f016800200f80322d89b6e26a403f00f80060168002058804a036803201e806e0ec80560eb83a61a886c202f83de5179a2a516994e68482c2237874667e811611480aa0e8403f00080326db8e1d00cc006016800205883de00f91fe0118e1e0919a4e02c880e20c805a029808e33c84221068c9200c404700080060f7805a11b9d9e00f816202f804a03683ae019824a0114067001805a030846d000c04a0f7805a00182361b186a611b80ce0278122000850202c881206181ce06e400300183de016804a1b1846e033809a025800208187660d798ce68597321bd994601984b67d540cf01280060f7805a1b1846e01a8002036820609c80461ef80ce1d98d4606f81fd033c0022a9804a1b182360168006033850202c881206181ce0ec805603940cf01286c6016800602487be000806e20981be05d400301280060f7805a1b1846e01a86ca09c82360008e3e09e90424a487fe7c1851202c840e05381ba33880d605f9bc502cc05a001813614082de126400301280060f7805a1b1846e01a86a61b282720a4829a0ab80020479321012c3de016800602c804a0339e9e08e829a27d8b565a49fe60529581033c00602c82aa27c820902cc05a0018165016c0de016803a03380b204b8201033c91203a80ce7bb81e1033c0ea27a803a00192fe1b380ce147805e0eb8281037c2d2016c1ae01680de02882ee04bdff600640df01682ee1d980061b584e67b080a20f7800632381ca04b814a0ec968e2d39691016c0de05a813a277823208d80a21618de6016413b0288cd5037c0de0289ff638740df02889de09c823607182161a986ca1b18766001806e04e828a0378d120ab82b67fa881a13f41af00183de028944e51281ae1ff820e0a589ea08c823601641af02880060bb82da06b42ef27782a90b6c0060289ff6020413704d850106ecb4630a41872d18185012cb46012401306e8011045cb4628940fb03e811505acb4605a42cf2d1879d0b2cdb20454153054811502dc0b60454147051801107ac1ea004405b01680110b0d146004413304c8115056c15a045411b0468011057c15e045403b00e811503ac0ea04542b7112801100bc02e04542ab2d19b8905ec17a00441930648011014c05200442a74bd81150a6cb462d742932d19ba90a2cd32004426f09b801109ccb4626942673a48011008c02200442574c68011093c5f2004424b3868011090ccb600442372d191d108ccb463d9422b3ce8115086dbbe00442172d19c11084de0204542072d19e89080ca0204541f30458fc200441e719c8115078dec600441db3ee8011074dc9200441cf73f8011071ce8a00441b332b8011063cade04541832e0811505ccb2a045410f2c8811503fcb1a04540e72d18b41033cbd204540cb2b8811502ccb9e04540a713a8011023c4ee004406f0818011017c40a004404f130801100ccb460ca401f2d18321001c006244823600180a20078c8e6db8dc1007c08e0288006029801e2558225007c0a2001808e02986aa24481f20a284a630e887e01780327a2801e01b8515007c0060289176013801d017cc3a0238006028810e0178029029c4ca7c2408f1aa80a200184ae2ea8ae22e8808e0aa9fe60a94007004808a02c820602886ba02f869a1ad80ca34480fe0cf817200184ae04583de029832251b946a3c540a7081892e2ce852e53d844e0608fb9001c206))) (q (q (ReplayFast.packedGroup 5 0x4c046004803700c801e7d18e5e3a58e5a3828e4a3959b2a21088ee00d804a017803a00f87362ff806a01d87ca2c480863188a96018805a308403b2108aae01080f200e9e86086804d01fca3a01f40ab00480a7014806e027c0660289a4d026c05207b409730e824d005c00600540030008105001c00600082cd024c00216b408f000828d021cca6001408312a800501fdd32001407b000807d01dceaa0014073398800501bc002708800501aca4200140670f78005017c3da001405b2b28005015cad200140532b38005013c002104404b0008405011c002141404300083fd00fc0020fe403b00083f500dc0020fc403300083e900bc0020f940271d48005008c75a001401f1da8005004c49a001400f0078005002c006000875a1da808a0fa4007000800a00481fa1d88006356826a02280160498795002c006002800d004c002001853209a822601a9dc2356400f02282d6003801207e92e9004c00202282d624e838a0fa8d5a09a822603b8e220498399003c00224e808a0e283ea74d84f609a848600381fa01093460b18c2e09680e1003c93a022838a10b9d3613d81a209a8532089806a1bb81960b1400b2ab8007022800a0c68006057801211d80e2008808a05782c67468eda3b98d9a1f7838a3b78dda6ca8c3206684ba0038bfa10c83ee11582ba094810a044839a0b483120f2804e0f0400f000808a05782c60fa8846003875e0e64023000808a05782c67468eda3b98d9a1f7838a6ca819a0fa807e12e822e10f80722fe884609480fa0448399004c08a00280f2001400b000800a0ff8022004802e00087ae0ff401300980020ba8c320ff87560c788523b4806e00484f6090402700083fe1d587de0c39f463958e12457823e164859600383a9004c0020b4808a004833203a80767c6810605b92fd008c00200283fe1d588ea057831e214893e395947609581f5002c00200982d2022800a104815e0a380ae101400b00987561eb8e563849476457823e2fe8592518800a05783c60e58596003400b00987561eb8e5638494762fe946216f864e08f915e002839651e82e5002cbfa51882d200c800a008838616580b500cc0ae119402700987561eb81aa00bce56384875651d915e08f8bfa164946207483a20e385962ff800e0b8402700080260fd89d606a810a02e871e1d88519009c0020b4808a10180ae03c828d001c0060c640230ea800a0f44013000847e0cc8159001c00200183e9003c2de0874007) (ReplayFast.packedGroup 3 0x39ecd001c006015809d001c00a00a808200789360038c3a001402b00287ae3958e1200980ee00a85921a3402b08880ee24d800e00790aa00a802e01580660288d6900bc00a0078c3a01c824e0f3402b00280ee1eb8e560098bfa026401f002802a014806e00740070938005008c00a0228cca00380a5007c00a0088066007402b02a8009004c1b20648142073400b002801201b8066015801f028943d004c0121f7804600c88ee00e800e004801e303802e055401f00c801e00487de0119f463978e9600d800e30e807e00a403700487de00d8045004c02e004893a0238091)) (ReplayFast.packedGroup 2 0x601b801e00280f630e826e0048192055801a05b82b2000400701b800600787de00280f60e28c3a09b8012055801a303807a258400b008800602282c5001c06e0018936005801e025800e0024017002800624d8026005400f))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z260:=zu 5 0 [7,1,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z482:=zl 9 0 [8,11,13,25,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z542:=zu 10 1 [11,8,42] (by decide)
  have Z545:=zu 10 1 [11,14,42] (by decide)
  have Z547:=zu 10 1 [11,2,42] (by decide)
  have Z548:=zu 10 1 [11,26,42] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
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
  have Z699:=zu 13 1 [12,15,5] (by decide)
  have Z712:=zu 13 1 [15,5,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z738:=zu 14 0 [12,6,30] (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z804:=zu 15 1 [14,13,11] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z815:=zu 15 1 [13,11,31] (by decide)
  have Z816:=zu 15 1 [13,11,47] (by decide)
  have Z819:=zu 15 1 [13,31,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z895:=zu 17 0 [19,21,1] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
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
  have Z1042:=m.sepC 20 (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1366:=zu 26 0 [27,30,10] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1452:=zu 27 1 [25,31,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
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
  have Z1572:=m.sepC 30 (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1661:=zu 31 1 [30,15,63] (by decide)
  have Z1668:=zu 31 1 [27,23,15] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1670:=zu 31 1 [27,15,63] (by decide)
  have Z1671:=zu 31 1 [23,15,63] (by decide)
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
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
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
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2272:=zu 43 1 [42,41,11] (by decide)
  have Z2275:=zu 43 1 [42,47,11] (by decide)
  have Z2277:=zu 43 1 [42,35,11] (by decide)
  have Z2278:=zu 43 1 [42,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2458:=zl 47 0 [46,45,43,63,15] (by decide)
  have Z2459:=zl 47 0 [46,45,39,63,15] (by decide)
  have Z2460:=zl 47 0 [46,43,39,63,15] (by decide)
  have Z2475:=zu 47 1 [45,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2481:=zu 47 1 [39,63,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2743:=zu 53 0 [52,61,21] (by decide)
  have Z2745:=zu 53 0 [55,49,61] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  intro h8 h16 h22 h30 h62 h64 h76 h78 h84 h87 h90 h94 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u72 := (R u8 (m.sepC 7 (by decide)) 8)
  have u74 := (R u90 (R u78 (R u76 (zu 9 1 [11,13,25] (by decide)) 76) 78) 90)
  have u12 := (R u76 (m.sepC 11 (by decide)) 76)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u29 := (R u62 (R u30 (R u22 (zu 29 0 [28,21,61] (by decide)) 22) 30) 62)
  have u32 := (R u62 (R u30 (R u22 (zu 29 0 [31,21,61] (by decide)) 22) 30) 62)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s24472 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zp true [47,62] [32] 0 1 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u90 Z1283 90),(zp false [20,30] [40] 1 0 (by decide)),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u43 Z2225 43),(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (zl 57 0 [56,59,49,41,25] (by decide)) u26 26)⟩,⟨⟨(R u78 Z291 78),(R (zp true [19,35,62] [] 0 0 (by decide)) u84 84),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u87 Z1600 87),(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨bk109.2.1.2.2.2.2,(zp false [17,30,53] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,(zl 62 1 [63,60,54,46,30] (by decide))⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (zp true [31,37,47] [] 0 0 (by decide)) u32 32),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1853,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),Z1853,Z1853⟩,⟨bk113.1.2.1.2.1,(zp false [23,27,33] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 33 4 (by decide))⟩,⟨⟨Z998,(zp false [5,23] [40] 1 0 (by decide)),Z998,Z998⟩,⟨Z2026,(R (zp false [6,15,33] [] 0 0 (by decide)) u16 16),Z2026,Z2026⟩,(zu 54 0 [55,62,38] (by decide)),(zp true [14,35] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(R (zp true [14,28,47] [] 0 0 (by decide)) u29 29),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1360,(zp false [23,33] [40] 1 0 (by decide)),Z1360,Z1360⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,bk107.2.2.2.1.2.1⟩,⟨⟨(R u8 Z363 8),(R (zp true [26,28,47] [] 0 0 (by decide)) u29 29),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1621,(zp false [3,18,27] [] 0 0 (by decide)),Z1621,Z1621⟩,⟨(R (R Z2458 u16 16) u64 64),(zp false [18,23,33] [] 0 0 (by decide)),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R (zl 63 1 [62,61,55,47,31] (by decide)) u126 126)⟩,⟨⟨Z738,(R (zp true [31,55,59] [] 0 0 (by decide)) u32 32),Z738,Z738⟩,⟨Z1887,(R (zp false [5,17,63] [] 0 0 (by decide)) u64 64),Z1887,Z1887⟩,⟨Z2646,(R (zp false [23,51,63] [] 0 0 (by decide)) u64 64),Z2646,Z2646⟩,(zb 42 2 (by decide))⟩,⟨⟨(R Z1093 u86 86),(zp false [6,54] [46] 0 1 (by decide)),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u8 Z2058 8),(zp false [6,39,53] [] 0 0 (by decide)),(R u8 Z2058 8),(R u8 Z2058 8)⟩,(zl 54 1 [55,52,50,62,38] (by decide)),(zp true [26,55] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨(R Z87 u74 74),(zp true [14,38,47] [] 0 0 (by decide)),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1412,(R (zp false [27,63] [46] 0 1 (by decide)) u64 64),Z1412,Z1412⟩,⟨bk45.1.2.2.2.1,(R (R (zp false [15,57,63] [] 0 0 (by decide)) u16 16) u64 64),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zu 59 1 [57,63,27] (by decide))⟩,⟨⟨(R (R Z483 u12 12) u26 26),(zp true [26,47,55] [] 0 0 (by decide)),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [3,23,54] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [18,57,63] [] 0 0 (by decide)) u64 64),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 9 3 (by decide))⟩,⟨⟨(R u76 Z822 76),(zp true [37,47,55] [] 0 0 (by decide)),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1962,(zp false [5,23,33] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨(R Z2677 u84 84),(zp false [27,54,57] [] 0 0 (by decide)),(R Z2677 u84 84),(R Z2677 u84 84)⟩,(zb 54 2 (by decide))⟩,⟨⟨(R u87 Z1178 87),(R (zp false [15,51] [46] 0 1 (by decide)) u16 16),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2083,(R (R (zp false [9,20,63] [] 0 0 (by decide)) u64 64) u74 74),Z2083,Z2083⟩,(zu 55 1 [54,53,63] (by decide)),(R (zp true [31,35] [16] 1 0 (by decide)) u32 32)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R (zp true [19,28,35] [] 0 0 (by decide)) u29 29) u84 84),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1503,(R (zp false [57,63] [40] 1 0 (by decide)) u64 64),Z1503,Z1503⟩,⟨bk109.2.1.1.1.2,(zp false [17,23,27] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(R u62 (R u30 (zu 61 0 [57,53,29] (by decide)) 30) 62)⟩,⟨⟨(R u76 Z596 76),(R (zp true [28,41,47] [] 0 0 (by decide)) u29 29),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1781,(R (zp false [3,57,63] [] 0 0 (by decide)) u64 64),Z1781,Z1781⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [20,30,63] [] 0 0 (by decide)) u64 64),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 18 5 (by decide))⟩,⟨⟨(R Z958 u23 23),(zp false [3,20] [46] 0 1 (by decide)),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1987,(R (zp false [5,33,63] [] 0 0 (by decide)) u64 64),Z1987,Z1987⟩,⟨Z2734,(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),Z2734,Z2734⟩,(m.conC 0 (by decide))⟩,⟨⟨(R u87 Z1197 87),(zp false [17,54] [46] 0 1 (by decide)),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2155,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),Z2155,Z2155⟩,(zu 55 1 [63,39,23] (by decide)),(R (zp true [31,59] [32] 0 1 (by decide)) u32 32)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zp true [59,62] [32] 0 1 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1293,(zp false [20,39] [46] 0 1 (by decide)),Z1293,Z1293⟩,⟨bk107.2.1.1.1.1,(R (zp false [15,23,27] [] 0 0 (by decide)) u16 16),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(R u90 (zu 57 1 [59,41,25] (by decide)) 90)⟩,⟨⟨(R u8 Z309 8),(R (zp true [19,38,55] [] 0 0 (by decide)) u84 84),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1605,(zp false [3,17,18] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [17,39,51] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(zu 63 1 [62,59,47] (by decide))⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [31,38,41] [] 0 0 (by decide)) u32 32),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1862,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),Z1862,Z1862⟩,⟨bk49.2.1.1.2.2.2,(zp false [23,30,53] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 37 1 (by decide))⟩,⟨⟨Z1002,(R (zp false [6,15] [40] 0 0 (by decide)) u16 16),Z1002,Z1002⟩,⟨Z2046,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),Z2046,Z2046⟩,(zu 54 1 [55,52,38] (by decide)),(zp true [14,55] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(R (zp true [14,31,37] [] 0 0 (by decide)) u32 32),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1371,(zp false [23,51] [40] 1 0 (by decide)),Z1371,Z1371⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,bk107.2.2.1.2.2.1⟩,⟨⟨(R u8 Z372 8),(R (zp true [26,31,38] [] 0 0 (by decide)) u32 32),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1660,(R (zp false [3,18,63] [] 0 0 (by decide)) u64 64),Z1660,Z1660⟩,⟨Z2478,(R (zp false [18,23,63] [] 0 0 (by decide)) u64 64),Z2478,Z2478⟩,(m.conC 0 (by decide))⟩,⟨⟨(R Z749 u16 16),(zp true [35,37,47] [] 0 0 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨bk45.1.1.2.2.1,(zp false [5,20,23] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2650,(R (zp false [23,54,63] [] 0 0 (by decide)) u64 64),Z2650,Z2650⟩,(zb 47 0 (by decide))⟩,⟨⟨(R u30 (R u22 Z1103 22) 30),(R (zp false [9,53] [40] 1 0 (by decide)) u74 74),(R u30 (R u22 Z1103 22) 30),(R u30 (R u22 Z1103 22) 30)⟩,⟨Z2063,(R (zp false [6,54,63] [] 0 0 (by decide)) u64 64),Z2063,Z2063⟩,(zu 55 0 [54,53,23] (by decide)),(R (R (zp true [28,31] [16] 0 0 (by decide)) u29 29) u32 32)⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [14,47,55] [] 0 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R (R Z1435 u26 26) u32 32),(R (zp false [30,63] [40] 1 0 (by decide)) u64 64),(R (R Z1435 u26 26) u32 32),(R (R Z1435 u26 26) u32 32)⟩,⟨bk45.1.2.1.2.2.2,(zp false [17,18,39] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(zl 59 1 [58,57,51,43,27] (by decide))⟩,⟨⟨bk43.1.1.2.1.1,(R (R (zp true [28,31,37] [] 0 0 (by decide)) u29 29) u32 32),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨Z1731,(zp false [3,27,51] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.1.1.2.2.1,(zp false [20,23,51] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 14 2 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [38,47,55] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1967,(zp false [5,23,54] [] 0 0 (by decide)),Z1967,Z1967⟩,⟨Z2681,(R (zp false [30,57,63] [] 0 0 (by decide)) u64 64),Z2681,Z2681⟩,(zb 55 2 (by decide))⟩,⟨⟨(R u87 Z1182 87),(zp false [17,18] [46] 0 1 (by decide)),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2092,(R (zp false [9,27,53] [] 0 0 (by decide)) u74 74),Z2092,Z2092⟩,(zu 55 1 [54,63,39] (by decide)),(R (zp true [31,37] [32] 0 1 (by decide)) u32 32)⟩⟩,⟨⟨⟨bk65.2.2.1.2.1.2,(R (R (zp true [19,31,37] [] 0 0 (by decide)) u32 32) u84 84),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1507,(zp false [3,5,20] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk109.1.2.1.2.1,(zp false [17,23,51] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(R (zl 62 0 [63,60,58,46,30] (by decide)) u64 64)⟩,⟨⟨(R u76 Z609 76),(R (zp true [28,47,62] [] 0 0 (by decide)) u29 29),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨bk107.1.1.2.1.2.2,(zp false [5,6,53] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [20,33,63] [] 0 0 (by decide)) u64 64),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 24 1 (by decide))⟩,⟨⟨(R u87 Z980 87),(zp false [3,39] [40] 1 0 (by decide)),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1991,(zp false [5,51,53] [] 0 0 (by decide)),Z1991,Z1991⟩,⟨(R u62 (R u22 Z2749 22) 62),(zp false [51,53,57] [] 0 0 (by decide)),(R u62 (R u22 Z2749 22) 62),(R u62 (R u22 Z2749 22) 62)⟩,(zb 62 0 (by decide))⟩,⟨⟨Z1201,(zp false [18,20] [46] 0 1 (by decide)),Z1201,Z1201⟩,⟨Z2178,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),Z2178,Z2178⟩,(zl 55 1 [54,53,63,39,23] (by decide)),(zp true [35,47] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (zp true [14,19,59] [] 0 0 (by decide)) u84 84),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u90 Z1342 90),(zp false [20,53] [46] 0 1 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨bk107.1.2.2.1.1,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,bk43.2.2.2.2.1.1⟩,⟨⟨(R u87 Z345 87),(R (zp true [19,47,55] [] 0 0 (by decide)) u84 84),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1610,(zp false [3,17,39] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zu 63 1 [62,47,31] (by decide))⟩,⟨⟨(R u78 Z712 78),(R (zp true [31,38,62] [] 0 0 (by decide)) u32 32),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1875,(zp false [5,17,18] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨bk113.2.1.2.1.1,(R (zp false [23,33,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 38 1 (by decide))⟩,⟨⟨Z1006,(zp false [6,20] [40] 1 0 (by decide)),Z1006,Z1006⟩,⟨Z2050,(zp false [6,17,51] [] 0 0 (by decide)),Z2050,Z2050⟩,(R u87 (zu 54 1 [55,50,22] (by decide)) 87),(R (R (zp true [19,31] [16] 1 0 (by decide)) u32 32) u84 84)⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (zp true [14,31,55] [] 0 0 (by decide)) u32 32),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1391,(zp false [23,54] [46] 0 1 (by decide)),Z1391,Z1391⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [15,39,54] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(R (zl 59 0 [58,57,63,51,43] (by decide)) u64 64)⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (zp true [26,31,59] [] 0 0 (by decide)) u32 32),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1670,(zp false [3,20,51] [] 0 0 (by decide)),Z1670,Z1670⟩,⟨Z2484,(zp false [18,33,57] [] 0 0 (by decide)),Z2484,Z2484⟩,(zb 3 4 (by decide))⟩,⟨⟨Z775,(zp true [35,38,62] [] 0 0 (by decide)),Z775,Z775⟩,⟨bk109.1.1.2.2.2.2,(zp false [5,20,33] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2660,(zp false [27,30,53] [] 0 0 (by decide)),Z2660,Z2660⟩,(zb 47 4 (by decide))⟩,⟨⟨(R u30 (R u22 Z1109 22) 30),(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),(R u30 (R u22 Z1109 22) 30),(R u30 (R u22 Z1109 22) 30)⟩,⟨(R u8 Z2067 8),(R (R (R (zp false [9,15,63] [] 0 0 (by decide)) u16 16) u64 64) u74 74),(R u8 Z2067 8),(R u8 Z2067 8)⟩,(zu 55 0 [53,51,39] (by decide)),(R (zp true [28,35] [32] 0 1 (by decide)) u29 29)⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(R (R (zp true [19,26,31] [] 0 0 (by decide)) u32 32) u84 84),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R u90 Z1443 90),(R (zp false [39,63] [46] 0 1 (by decide)) u64 64),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u45 Z2312 45),(zp false [17,20,23] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u62 bk45.2.2.2.2.1.1 62)⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R (R (zp true [28,31,55] [] 0 0 (by decide)) u29 29) u32 32),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1756,(zp false [3,33,53] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [20,23,63] [] 0 0 (by decide)) u64 64),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 17 0 (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [41,47,55] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1976,(zp false [5,27,39] [] 0 0 (by decide)),Z1976,Z1976⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [33,53,63] [] 0 0 (by decide)) u64 64),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(zb 56 1 (by decide))⟩,⟨⟨(R u87 Z1186 87),(zp false [17,23] [46] 0 1 (by decide)),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R Z2100 u72 72),(R (zp false [9,39,53] [] 0 0 (by decide)) u74 74),(R Z2100 u72 72),(R Z2100 u72 72)⟩,(zu 55 1 [53,51,39] (by decide)),(R (zp true [31,41] [32] 0 1 (by decide)) u32 32)⟩⟩,⟨⟨⟨bk65.2.1.2.2.2.2,(R (R (zp true [19,31,55] [] 0 0 (by decide)) u32 32) u84 84),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R Z1514 u94 94),(R (zp false [3,5,63] [] 0 0 (by decide)) u64 64),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨Z2329,(R (zp false [17,23,63] [] 0 0 (by decide)) u64 64),Z2329,Z2329⟩,(zu 62 1 [63,60,54] (by decide))⟩,⟨⟨(R u76 (R Z613 u74 74) 76),(R (zp true [31,35,38] [] 0 0 (by decide)) u32 32),(R u76 (R Z613 u74 74) 76),(R u76 (R Z613 u74 74) 76)⟩,⟨bk107.1.1.2.2.2.1,(R (zp false [5,9,23] [] 0 0 (by decide)) u74 74),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [20,39,63] [] 0 0 (by decide)) u64 64),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 27 2 (by decide))⟩,⟨⟨Z990,(zp false [3,54] [46] 0 1 (by decide)),Z990,Z990⟩,⟨Z1995,(R (zp false [5,53,63] [] 0 0 (by decide)) u64 64),Z1995,Z1995⟩,⟨Z2772,(R (zp false [53,54,63] [] 0 0 (by decide)) u64 64),Z2772,Z2772⟩,(zb 62 3 (by decide))⟩,⟨⟨(R u8 Z1220 8),(zp false [18,51] [46] 0 1 (by decide)),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R Z2205 u74 74),(R (zp false [15,18,27] [] 0 0 (by decide)) u16 16),(R Z2205 u74 74),(R Z2205 u74 74)⟩,(zl 56 0 [57,58,60,40,24] (by decide)),(zp true [37,55] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zp true [14,26,55] [] 0 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R (R u90 (R Z1356 u74 74) 90) u94 94),(R (zp false [20,63] [40] 1 0 (by decide)) u64 64),(R (R u90 (R Z1356 u74 74) 90) u94 94),(R (R u90 (R Z1356 u74 74) 90) u94 94)⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [15,27,51] [] 0 0 (by decide)) u16 16),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,bk43.2.2.2.2.2.1⟩,⟨⟨(R u8 Z356 8),(R (zp true [19,55,62] [] 0 0 (by decide)) u84 84),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u87 Z1615 87),(zp false [3,17,57] [] 0 0 (by decide)),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [17,54,63] [] 0 0 (by decide)) u64 64),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zu 63 1 [55,47,31] (by decide))⟩,⟨⟨(R (R u78 Z721 78) u94 94),(R (zp true [31,41,62] [] 0 0 (by decide)) u32 32),(R (R u78 Z721 78) u94 94),(R (R u78 Z721 78) u94 94)⟩,⟨Z1882,(zp false [5,17,30] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [23,39,63] [] 0 0 (by decide)) u64 64),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 41 0 (by decide))⟩,⟨⟨Z1042,(zp false [6,30] [46] 0 1 (by decide)),Z1042,Z1042⟩,⟨Z2054,(zp false [6,23,39] [] 0 0 (by decide)),Z2054,Z2054⟩,(R u87 (zu 54 1 [52,62,22] (by decide)) 87),(R (zp true [26,31] [16] 1 0 (by decide)) u32 32)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zp true [14,35,59] [] 0 0 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1408,(zp false [24,53] [40] 1 0 (by decide)),Z1408,Z1408⟩,⟨(R u107 (R u76 Z2275 76) 107),(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,(zu 59 1 [58,57,63] (by decide))⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [26,37,55] [] 0 0 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R Z1674 u94 94),(zp false [3,23,33] [] 0 0 (by decide)),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [18,39,63] [] 0 0 (by decide)) u64 64),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zb 7 3 (by decide))⟩,⟨⟨(R u76 Z809 76),(zp true [37,41,47] [] 0 0 (by decide)),(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1949,(zp false [5,20,54] [] 0 0 (by decide)),Z1949,Z1949⟩,⟨Z2668,(zp false [27,39,53] [] 0 0 (by decide)),Z2668,Z2668⟩,(zb 48 4 (by decide))⟩,⟨⟨(R u30 (R u22 Z1115 22) 30),(R (zp false [15,27] [46] 0 1 (by decide)) u16 16),(R u30 (R u22 Z1115 22) 30),(R u30 (R u22 Z1115 22) 30)⟩,⟨Z2077,(R (zp false [9,18,39] [] 0 0 (by decide)) u74 74),Z2077,Z2077⟩,(R (zl 55 0 [54,53,63,39,23] (by decide)) u64 64),(R (zp true [28,47] [32] 0 1 (by decide)) u29 29)⟩⟩,⟨⟨⟨Z139,(R (zp true [19,26,55] [] 0 0 (by decide)) u84 84),Z139,Z139⟩,⟨(R u90 (R u76 Z1451 76) 90),(zp false [53,57] [40] 1 0 (by decide)),(R u90 (R u76 Z1451 76) 90),(R u90 (R u76 Z1451 76) 90)⟩,⟨bk109.2.1.1.1.1,(zp false [17,20,51] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,bk109.2.2.1.2.2.1⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [28,37,41] [] 0 0 (by decide)) u29 29),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1774,(zp false [3,39,57] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨bk113.1.1.1.1.1,(zp false [20,27,53] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zb 17 5 (by decide))⟩,⟨⟨(R u90 Z929 90),(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1983,(zp false [5,30,39] [] 0 0 (by decide)),Z1983,Z1983⟩,⟨bk113.2.2.1.2.2.1,(zp false [39,51,57] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(zb 59 1 (by decide))⟩,⟨⟨(R u87 Z1190 87),(zp false [17,39] [46] 0 1 (by decide)),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(zu 55 1 [53,39,23] (by decide)),(R (zp true [31,47] [32] 0 1 (by decide)) u32 32)⟩⟩,⟨⟨⟨(R u8 Z251 8),(R (zp true [19,35,38] [] 0 0 (by decide)) u84 84),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1518,(zp false [3,6,39] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨bk45.2.1.2.2.1,(zp false [17,27,51] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zu 62 1 [63,54,30] (by decide))⟩,⟨⟨(R u76 (R Z617 u74 74) 76),(R (zp true [31,35,59] [] 0 0 (by decide)) u32 32),(R u76 (R Z617 u74 74) 76),(R u76 (R Z617 u74 74) 76)⟩,⟨Z1840,(R (R (zp false [5,9,63] [] 0 0 (by decide)) u64 64) u74 74),Z1840,Z1840⟩,⟨bk113.1.2.2.2.1,(R (zp false [20,53,63] [] 0 0 (by decide)) u64 64),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(m.conC 11 (by decide))⟩,⟨⟨Z994,(zp false [5,17] [40] 1 0 (by decide)),Z994,Z994⟩,⟨Z2018,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),Z2018,Z2018⟩,(R (R (zl 53 1 [52,55,61,37,21] (by decide)) u86 86) u126 126),(zp true [14,26] [32] 0 1 (by decide))⟩,⟨⟨(R (R Z1275 u26 26) u29 29),(zp false [20,23] [46] 0 1 (by decide)),(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,bk113.2.2.2.2.2.2,(zp true [41,59] [32] 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zp true [55,59] [32] 0 1 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u90 Z1286 90),(zp false [20,30] [46] 0 1 (by decide)),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(R u90 (zu 57 1 [56,59,25] (by decide)) 90)⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R (zp true [19,37,47] [] 0 0 (by decide)) u84 84),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1601,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),Z1601,Z1601⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (zp false [17,30,63] [] 0 0 (by decide)) u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(zl 62 1 [63,58,54,46,30] (by decide))⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (zp true [31,37,55] [] 0 0 (by decide)) u32 32),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1856,(R (zp false [5,15,27] [] 0 0 (by decide)) u16 16),Z1856,Z1856⟩,⟨Z2574,(zp false [23,27,39] [] 0 0 (by decide)),Z2574,Z2574⟩,(zb 33 5 (by decide))⟩,⟨⟨Z999,(zp false [5,23] [46] 0 1 (by decide)),Z999,Z999⟩,⟨Z2028,(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),Z2028,Z2028⟩,(R (zl 54 0 [55,52,50,62,22] (by decide)) u23 23),(zp true [14,37] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (zp true [14,28,55] [] 0 0 (by decide)) u29 29),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1362,(zp false [23,33] [46] 0 1 (by decide)),Z1362,Z1362⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [15,30,57] [] 0 0 (by decide)) u16 16),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,bk107.2.2.2.1.1⟩,⟨⟨(R u8 Z365 8),(R (zp true [26,28,55] [] 0 0 (by decide)) u29 29),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1656,(zp false [3,18,39] [] 0 0 (by decide)),Z1656,Z1656⟩,⟨(R (R Z2459 u16 16) u64 64),(zp false [18,23,39] [] 0 0 (by decide)),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(zl 63 1 [62,59,55,47,31] (by decide))⟩,⟨⟨(R Z746 u16 16),(R (zp true [31,55,62] [] 0 0 (by decide)) u32 32),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1888,(zp false [5,18,39] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨Z2647,(zp false [23,53,54] [] 0 0 (by decide)),Z2647,Z2647⟩,(zb 42 3 (by decide))⟩,⟨⟨(R u30 (R u22 Z1097 22) 30),(R (zp false [6,63] [46] 0 1 (by decide)) u64 64),(R u30 (R u22 Z1097 22) 30),(R u30 (R u22 Z1097 22) 30)⟩,⟨(R u8 Z2059 8),(zp false [6,39,54] [] 0 0 (by decide)),(R u8 Z2059 8),(R u8 Z2059 8)⟩,(m.sepC 55 (by decide)),(zp true [26,55] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z88,(zp true [14,41,47] [] 0 0 (by decide)),Z88,Z88⟩,⟨Z1413,(zp false [30,39] [46] 0 1 (by decide)),Z1413,Z1413⟩,⟨bk45.2.1.1.1.1,(zp false [17,18,20] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zl 59 1 [58,57,63,51,43] (by decide))⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zp true [26,47,62] [] 0 0 (by decide)),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp false [3,23,63] [] 0 0 (by decide)) u64 64),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.1.1.2.2,(zp false [20,23,24] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 9 4 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [37,47,62] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1964,(zp false [5,23,39] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨(R Z2678 u84 84),(R (zp false [30,33,63] [] 0 0 (by decide)) u64 64),(R Z2678 u84 84),(R Z2678 u84 84)⟩,(m.conC 3 (by decide))⟩,⟨⟨(R u87 Z1179 87),(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2086,(R (zp false [9,23,53] [] 0 0 (by decide)) u74 74),Z2086,Z2086⟩,(zu 55 1 [54,53,39] (by decide)),(R (zp true [31,35] [32] 0 1 (by decide)) u32 32)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R (zp true [19,28,41] [] 0 0 (by decide)) u29 29) u84 84),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1504,(R (zp false [57,63] [46] 0 1 (by decide)) u64 64),Z1504,Z1504⟩,⟨bk109.1.2.1.2.2.2,(zp false [17,23,30] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(R (R u62 (zl 61 0 [60,63,57,53,45] (by decide)) 62) u64 64)⟩,⟨⟨(R u76 Z597 76),(R (zp true [28,41,55] [] 0 0 (by decide)) u29 29),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1782,(zp false [5,6,17] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk49.1.2.1.2.1,(zp false [20,33,39] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 20 0 (by decide))⟩,⟨⟨(R Z959 u23 23),(zp false [3,23] [46] 0 1 (by decide)),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1988,(zp false [5,39,51] [] 0 0 (by decide)),Z1988,Z1988⟩,⟨(R u62 (R u22 Z2743 22) 62),(zp false [39,54,57] [] 0 0 (by decide)),(R u62 (R u22 Z2743 22) 62),(R u62 (R u22 Z2743 22) 62)⟩,(m.conC 1 (by decide))⟩,⟨⟨(R u87 Z1198 87),(R (zp false [17,63] [40] 1 0 (by decide)) u64 64),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2175,(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),Z2175,Z2175⟩,(zl 55 1 [54,53,51,63,39] (by decide)),(R (zp true [31,62] [16] 1 0 (by decide)) u32 32)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R (R (zp true [14,19,31] [] 0 0 (by decide)) u32 32) u84 84),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1306,(zp false [20,51] [40] 1 0 (by decide)),Z1306,Z1306⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(R u90 (zu 57 1 [49,41,25] (by decide)) 90)⟩,⟨⟨(R u87 Z340 87),(R (zp true [19,38,59] [] 0 0 (by decide)) u84 84),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1606 87),(zp false [3,17,20] [] 0 0 (by decide)),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [17,39,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zu 63 1 [62,59,31] (by decide))⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [31,38,47] [] 0 0 (by decide)) u32 32),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1863,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),Z1863,Z1863⟩,⟨bk49.2.1.1.1.2.1,(zp false [23,33,39] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 37 3 (by decide))⟩,⟨⟨Z1003,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),Z1003,Z1003⟩,⟨Z2047,(R (R (zp false [6,15,63] [] 0 0 (by decide)) u16 16) u64 64),Z2047,Z2047⟩,(R u87 (zu 54 1 [55,52,22] (by decide)) 87),(zp true [14,55] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (zp true [14,31,38] [] 0 0 (by decide)) u32 32),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1386,(zp false [23,51] [46] 0 1 (by decide)),Z1386,Z1386⟩,⟨bk43.2.1.1.2.2.2,(R (R (zp false [15,33,63] [] 0 0 (by decide)) u16 16) u64 64),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zl 58 1 [59,56,62,50,26] (by decide))⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (zp true [26,31,41] [] 0 0 (by decide)) u32 32),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1661,(zp false [3,20,23] [] 0 0 (by decide)),Z1661,Z1661⟩,⟨Z2481,(zp false [18,27,51] [] 0 0 (by decide)),Z2481,Z2481⟩,(m.conC 1 (by decide))⟩,⟨⟨Z772,(zp true [35,37,55] [] 0 0 (by decide)),Z772,Z772⟩,⟨bk109.1.1.2.1.1,(zp false [5,20,24] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2651,(R (zp false [23,57,63] [] 0 0 (by decide)) u64 64),Z2651,Z2651⟩,(zb 47 1 (by decide))⟩,⟨⟨(R u30 (R u22 Z1104 22) 30),(R (R (zp false [9,63] [40] 1 0 (by decide)) u64 64) u74 74),(R u30 (R u22 Z1104 22) 30),(R u30 (R u22 Z1104 22) 30)⟩,⟨(R u8 Z2064 8),(R (zp false [6,57,63] [] 0 0 (by decide)) u64 64),(R u8 Z2064 8),(R u8 Z2064 8)⟩,(zu 55 0 [54,51,39] (by decide)),(R (R (zp true [28,31] [16] 1 0 (by decide)) u29 29) u32 32)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [14,47,62] [] 0 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R (R (R Z1436 u12 12) u26 26) u32 32),(R (zp false [30,63] [46] 0 1 (by decide)) u64 64),(R (R (R Z1436 u12 12) u26 26) u32 32),(R (R (R Z1436 u12 12) u26 26) u32 32)⟩,⟨bk45.1.2.1.2.2.1,(zp false [17,18,51] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zl 59 1 [58,63,51,43,27] (by decide))⟩,⟨⟨bk43.1.1.1.2.1.2,(R (R (zp true [28,31,38] [] 0 0 (by decide)) u29 29) u32 32),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨Z1742,(zp false [3,27,53] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk113.1.1.2.1.2.1,(zp false [20,23,53] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 14 3 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [38,47,59] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1969,(zp false [5,23,57] [] 0 0 (by decide)),Z1969,Z1969⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [33,39,63] [] 0 0 (by decide)) u64 64),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zb 55 3 (by decide))⟩,⟨⟨(R u87 Z1183 87),(zp false [17,20] [40] 1 0 (by decide)),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R Z2097 u72 72),(R (zp false [9,27,57] [] 0 0 (by decide)) u74 74),(R Z2097 u72 72),(R Z2097 u72 72)⟩,(zu 55 1 [54,63,23] (by decide)),(R (zp true [31,38] [16] 1 0 (by decide)) u32 32)⟩⟩,⟨⟨⟨bk65.2.2.1.1.2.1,(R (R (zp true [19,31,38] [] 0 0 (by decide)) u32 32) u84 84),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1509,(zp false [3,5,23] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk109.1.2.1.1.2,(zp false [17,23,53] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(R (zl 62 0 [63,60,54,46,30] (by decide)) u64 64)⟩,⟨⟨(R u76 Z610 76),(R (zp true [28,55,59] [] 0 0 (by decide)) u29 29),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨bk107.1.1.2.2.1.2,(R (zp false [5,6,63] [] 0 0 (by decide)) u64 64),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.1.2.2.2.2.1,(zp false [20,39,51] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 24 4 (by decide))⟩,⟨⟨(R u87 Z981 87),(zp false [3,39] [46] 0 1 (by decide)),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1992,(R (zp false [5,51,63] [] 0 0 (by decide)) u64 64),Z1992,Z1992⟩,⟨(R u22 Z2750 22),(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),(R u22 Z2750 22),(R u22 Z2750 22)⟩,(m.conC 6 (by decide))⟩,⟨⟨(R u22 (R u8 Z1213 8) 22),(zp false [18,23] [46] 0 1 (by decide)),(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨Z2198,(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),Z2198,Z2198⟩,(zl 55 1 [54,51,63,39,23] (by decide)),(zp true [35,55] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (zp true [14,26,31] [] 0 0 (by decide)) u32 32),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u90 Z1348 90),(zp false [20,54] [40] 1 0 (by decide)),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,bk43.2.2.2.2.1.2⟩,⟨⟨(R u87 Z346 87),(R (zp true [19,47,59] [] 0 0 (by decide)) u84 84),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1611,(zp false [3,17,51] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [17,53,54] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zu 63 1 [59,55,47] (by decide))⟩,⟨⟨(R (R u78 (R Z718 u74 74) 78) u94 94),(R (zp true [31,41,47] [] 0 0 (by decide)) u32 32),(R (R u78 (R Z718 u74 74) 78) u94 94),(R (R u78 (R Z718 u74 74) 78) u94 94)⟩,⟨Z1876,(zp false [5,17,20] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨bk113.2.1.1.2.2.1,(zp false [23,39,51] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(zb 38 2 (by decide))⟩,⟨⟨Z1007,(zp false [6,20] [46] 0 1 (by decide)),Z1007,Z1007⟩,⟨Z2051,(zp false [6,17,53] [] 0 0 (by decide)),Z2051,Z2051⟩,(zu 54 1 [55,62,38] (by decide)),(R (R (zp true [19,31] [32] 0 1 (by decide)) u32 32) u84 84)⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (zp true [14,31,59] [] 0 0 (by decide)) u32 32),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1393,(zp false [23,57] [46] 0 1 (by decide)),Z1393,Z1393⟩,⟨(R u107 (R u76 Z2272 76) 107),(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,(R (zl 59 0 [58,57,63,43,27] (by decide)) u64 64)⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R (zp true [26,31,62] [] 0 0 (by decide)) u32 32),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1671,(zp false [3,20,53] [] 0 0 (by decide)),Z1671,Z1671⟩,⟨Z2485,(zp false [18,39,51] [] 0 0 (by decide)),Z2485,Z2485⟩,(zb 3 5 (by decide))⟩,⟨⟨Z776,(zp true [35,47,55] [] 0 0 (by decide)),Z776,Z776⟩,⟨bk109.1.1.2.2.2.1,(zp false [5,20,39] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2662,(zp false [27,33,39] [] 0 0 (by decide)),Z2662,Z2662⟩,(m.conC 10 (by decide))⟩,⟨⟨(R u30 (R u22 Z1110 22) 30),(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),(R u30 (R u22 Z1110 22) 30),(R u30 (R u22 Z1110 22) 30)⟩,⟨(R u8 Z2068 8),(R (zp false [9,17,23] [] 0 0 (by decide)) u74 74),(R u8 Z2068 8),(R u8 Z2068 8)⟩,(zu 55 0 [53,51,23] (by decide)),(R (zp true [28,37] [32] 0 1 (by decide)) u29 29)⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (zp true [19,26,35] [] 0 0 (by decide)) u84 84),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u76 Z1445 76),(zp false [51,53] [40] 1 0 (by decide)),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨bk109.1.2.2.2.2.2,(zp false [17,20,27] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,bk109.2.2.2.2.2.2⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (R (zp true [28,31,59] [] 0 0 (by decide)) u29 29) u32 32),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1768,(zp false [3,39,51] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk113.1.1.2.2.2.1,(zp false [20,27,33] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 17 1 (by decide))⟩,⟨⟨Z883,(zp true [41,47,59] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z1979,(zp false [5,27,51] [] 0 0 (by decide)),Z1979,Z1979⟩,⟨bk113.2.2.1.1.1,(R (zp false [33,57,63] [] 0 0 (by decide)) u64 64),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(zb 57 3 (by decide))⟩,⟨⟨(R u87 Z1187 87),(zp false [17,27] [46] 0 1 (by decide)),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R Z2101 u72 72),(R (zp false [9,51,53] [] 0 0 (by decide)) u74 74),(R Z2101 u72 72),(R Z2101 u72 72)⟩,(zu 55 1 [53,51,23] (by decide)),(R (zp true [31,47] [16] 0 0 (by decide)) u32 32)⟩⟩,⟨⟨⟨bk65.2.2.1.1.1,(R (R (zp true [19,31,59] [] 0 0 (by decide)) u32 32) u84 84),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R Z1515 u94 94),(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk45.2.2.1.1.2.1,(zp false [17,24,39] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zu 62 1 [63,60,30] (by decide))⟩,⟨⟨(R u76 (R Z614 u74 74) 76),(R (zp true [31,35,41] [] 0 0 (by decide)) u32 32),(R u76 (R Z614 u74 74) 76),(R u76 (R Z614 u74 74) 76)⟩,⟨bk107.1.2.1.1.1,(R (zp false [5,9,27] [] 0 0 (by decide)) u74 74),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.1.2.1.2.2.2,(zp false [20,51,53] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 27 3 (by decide))⟩,⟨⟨Z991,(R (zp false [3,63] [46] 0 1 (by decide)) u64 64),Z991,Z991⟩,⟨Z1996,(R (zp false [5,54,63] [] 0 0 (by decide)) u64 64),Z1996,Z1996⟩,⟨(R Z2781 u126 126),(R (zp false [53,57,63] [] 0 0 (by decide)) u64 64),(R Z2781 u126 126),(R Z2781 u126 126)⟩,(zb 62 4 (by decide))⟩,⟨⟨(R u87 Z1236 87),(zp false [18,54] [46] 0 1 (by decide)),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R Z2206 u74 74),(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),(R Z2206 u74 74),(R Z2206 u74 74)⟩,bk113.2.2.2.1.2.2,(zp true [37,62] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zp true [14,26,62] [] 0 0 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u90 (R Z1357 u74 74) 90),(R (zp false [20,63] [46] 0 1 (by decide)) u64 64),(R u90 (R Z1357 u74 74) 90),(R u90 (R Z1357 u74 74) 90)⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [15,27,53] [] 0 0 (by decide)) u16 16),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,bk107.2.2.2.2.1.1⟩,⟨⟨(R u8 Z357 8),(R (zp true [19,59,62] [] 0 0 (by decide)) u84 84),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u87 Z1616 87),(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨Z2435,(R (zp false [17,57,63] [] 0 0 (by decide)) u64 64),Z2435,Z2435⟩,(R (zl 63 1 [62,61,59,55,47] (by decide)) u126 126)⟩,⟨⟨(R (R u78 (R Z722 u74 74) 78) u94 94),(R (zp true [31,47,55] [] 0 0 (by decide)) u32 32),(R (R u78 (R Z722 u74 74) 78) u94 94),(R (R u78 (R Z722 u74 74) 78) u94 94)⟩,⟨Z1884,(zp false [5,17,39] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨Z2626,(zp false [23,51,53] [] 0 0 (by decide)),Z2626,Z2626⟩,(zb 41 1 (by decide))⟩,⟨⟨(R (R Z1068 u23 23) u29 29),(zp false [6,39] [46] 0 1 (by decide)),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2055,(R (zp false [6,23,63] [] 0 0 (by decide)) u64 64),Z2055,Z2055⟩,(R u87 (zu 54 1 [52,38,22] (by decide)) 87),(R (zp true [26,31] [32] 0 0 (by decide)) u32 32)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zp true [14,35,62] [] 0 0 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1409,(zp false [27,30] [46] 0 1 (by decide)),Z1409,Z1409⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zu 59 1 [58,63,27] (by decide))⟩,⟨⟨(R Z455 u74 74),(zp true [26,38,47] [] 0 0 (by decide)),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R Z1675 u94 94),(zp false [3,23,39] [] 0 0 (by decide)),(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u49 Z2505 49),(zp false [18,51,53] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 7 4 (by decide))⟩,⟨⟨(R u78 (R u76 Z815 76) 78),(zp true [37,41,55] [] 0 0 (by decide)),(R u78 (R u76 Z815 76) 78),(R u78 (R u76 Z815 76) 78)⟩,⟨Z1955,(zp false [5,20,57] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨Z2671,(zp false [27,39,57] [] 0 0 (by decide)),Z2671,Z2671⟩,(zb 51 0 (by decide))⟩,⟨⟨(R u87 Z1175 87),(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2078,(R (zp false [9,18,53] [] 0 0 (by decide)) u74 74),Z2078,Z2078⟩,(R (zl 55 0 [54,51,63,39,23] (by decide)) u64 64),(R (zp true [28,55] [32] 0 1 (by decide)) u29 29)⟩⟩,⟨⟨⟨Z141,(R (zp true [19,26,59] [] 0 0 (by decide)) u84 84),Z141,Z141⟩,⟨(R u90 Z1452 90),(R (zp false [53,63] [40] 1 0 (by decide)) u64 64),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨bk109.1.2.2.1.2,(zp false [17,20,53] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,bk109.2.2.1.2.1⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [28,38,47] [] 0 0 (by decide)) u29 29),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1775,(R (zp false [3,39,63] [] 0 0 (by decide)) u64 64),Z1775,Z1775⟩,⟨(R u113 Z2521 113),(zp false [20,27,54] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 18 0 (by decide))⟩,⟨⟨(R (R Z932 u84 84) u86 86),(zp false [3,17] [46] 0 1 (by decide)),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1984,(zp false [5,30,53] [] 0 0 (by decide)),Z1984,Z1984⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [39,51,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,(zb 59 2 (by decide))⟩,⟨⟨(R u87 Z1193 87),(zp false [17,51] [46] 0 1 (by decide)),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(zu 55 1 [51,63,39] (by decide)),(R (zp true [31,55] [16] 1 0 (by decide)) u32 32)⟩⟩,⟨⟨⟨(R u8 Z260 8),(R (zp true [19,35,47] [] 0 0 (by decide)) u84 84),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1572,(R (zp false [3,9,39] [] 0 0 (by decide)) u74 74),Z1572,Z1572⟩,⟨(R u62 bk45.2.1.2.2.2.1 62),(zp false [17,27,53] [] 0 0 (by decide)),(R u62 bk45.2.1.2.2.2.1 62),(R u62 bk45.2.1.2.2.2.1 62)⟩,(zu 62 1 [60,58,54] (by decide))⟩,⟨⟨Z618,(R (zp true [31,35,62] [] 0 0 (by decide)) u32 32),Z618,Z618⟩,⟨Z1847,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),Z1847,Z1847⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [20,57,63] [] 0 0 (by decide)) u64 64),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 33 0 (by decide))⟩,⟨⟨Z995,(zp false [5,17] [46] 0 1 (by decide)),Z995,Z995⟩,⟨Z2020,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),Z2020,Z2020⟩,(R (R (zl 53 1 [52,49,61,37,21] (by decide)) u86 86) u126 126),(R (zp true [14,28] [32] 0 1 (by decide)) u29 29)⟩,⟨⟨(R (R Z1276 u26 26) u29 29),(zp false [20,24] [40] 1 0 (by decide)),(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(zl 56 1 [57,58,60,40,24] (by decide)),(zp true [47,55] [16] 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.2.2,(zp true [55,62] [32] 0 1 (by decide)),bk1.1.1.2.2.2.2,bk1.1.1.2.2.2.2⟩,⟨(R u90 Z1287 90),(zp false [20,33] [40] 1 0 (by decide)),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨bk107.1.2.2.2.2.2,(R (R (zp false [15,20,63] [] 0 0 (by decide)) u16 16) u64 64),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(R u90 (zu 57 1 [56,41,25] (by decide)) 90)⟩,⟨⟨Z300,(R (zp true [19,37,55] [] 0 0 (by decide)) u84 84),Z300,Z300⟩,⟨Z1602,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),Z1602,Z1602⟩,⟨bk109.2.1.2.2.1,(zp false [17,33,53] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [31,37,59] [] 0 0 (by decide)) u32 32),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1858,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),Z1858,Z1858⟩,⟨bk49.2.1.2.1.2.1,(zp false [23,27,51] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 35 2 (by decide))⟩,⟨⟨Z1000,(zp false [5,30] [46] 0 1 (by decide)),Z1000,Z1000⟩,⟨Z2043,(R (zp false [6,15,51] [] 0 0 (by decide)) u16 16),Z2043,Z2043⟩,(R (zl 54 0 [55,52,50,38,22] (by decide)) u23 23),(zp true [14,41] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z35,(R (zp true [14,28,62] [] 0 0 (by decide)) u29 29),Z35,Z35⟩,⟨Z1365,(zp false [23,39] [40] 1 0 (by decide)),Z1365,Z1365⟩,⟨bk43.2.1.2.2.1.1,(R (R (zp false [15,30,63] [] 0 0 (by decide)) u16 16) u64 64),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,bk107.2.2.2.2.2.2⟩,⟨⟨(R u8 Z366 8),(R (zp true [26,31,35] [] 0 0 (by decide)) u32 32),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1658,(zp false [3,18,51] [] 0 0 (by decide)),Z1658,Z1658⟩,⟨(R (R Z2460 u16 16) u64 64),(zp false [18,23,51] [] 0 0 (by decide)),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R (zl 63 1 [61,59,55,47,31] (by decide)) u126 126)⟩,⟨⟨(R Z747 u16 16),(R (zp true [31,59,62] [] 0 0 (by decide)) u32 32),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1889,(zp false [5,18,53] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨Z2648,(zp false [23,53,57] [] 0 0 (by decide)),Z2648,Z2648⟩,(zb 44 1 (by decide))⟩,⟨⟨(R u30 (R u22 Z1100 22) 30),(R (zp false [9,20] [40] 1 0 (by decide)) u74 74),(R u30 (R u22 Z1100 22) 30),(R u30 (R u22 Z1100 22) 30)⟩,⟨Z2060,(R (zp false [6,39,63] [] 0 0 (by decide)) u64 64),Z2060,Z2060⟩,(zu 55 0 [54,53,51] (by decide)),(zp true [26,59] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zp true [14,41,55] [] 0 0 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1422,(zp false [30,51] [46] 0 1 (by decide)),Z1422,Z1422⟩,⟨bk45.1.2.2.1.2.2,(zp false [17,18,23] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zl 59 1 [58,57,63,51,27] (by decide))⟩,⟨⟨(R (R (R Z485 u12 12) u14 14) u26 26),(zp true [26,55,59] [] 0 0 (by decide)),(R (R (R Z485 u12 12) u14 14) u26 26),(R (R (R Z485 u12 12) u14 14) u26 26)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [3,24,39] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.1.1.2.1,(zp false [20,23,33] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 9 5 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [38,41,47] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1965,(zp false [5,23,51] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨(R Z2679 u84 84),(zp false [30,39,53] [] 0 0 (by decide)),(R Z2679 u84 84),(R Z2679 u84 84)⟩,(zb 54 5 (by decide))⟩,⟨⟨(R u87 Z1180 87),(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2087,(R (R (zp false [9,23,63] [] 0 0 (by decide)) u64 64) u74 74),Z2087,Z2087⟩,(zu 55 1 [54,53,23] (by decide)),(R (zp true [31,37] [16] 0 0 (by decide)) u32 32)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R (zp true [19,28,55] [] 0 0 (by decide)) u29 29) u84 84),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1505,(zp false [3,5,6] [] 0 0 (by decide)),Z1505,Z1505⟩,⟨bk109.1.2.2.1.1,(zp false [17,23,33] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(m.sepC 62 (by decide))⟩,⟨⟨(R u76 Z599 76),(R (zp true [28,41,59] [] 0 0 (by decide)) u29 29),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1784,(zp false [5,6,23] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨bk49.1.2.2.1.2.2,(zp false [20,33,51] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 20 1 (by decide))⟩,⟨⟨Z960,(zp false [3,27] [46] 0 1 (by decide)),Z960,Z960⟩,⟨Z1989,(zp false [5,39,53] [] 0 0 (by decide)),Z1989,Z1989⟩,⟨(R u62 Z2745 62),(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),(R u62 Z2745 62),(R u62 Z2745 62)⟩,(zb 61 1 (by decide))⟩,⟨⟨(R u87 Z1199 87),(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2176,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),Z2176,Z2176⟩,(zl 55 1 [54,53,51,63,23] (by decide)),(R (zp true [31,62] [32] 0 1 (by decide)) u32 32)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R (zp true [14,19,35] [] 0 0 (by decide)) u84 84),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u90 Z1335 90),(zp false [20,51] [46] 0 1 (by decide)),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(R (zl 57 1 [56,59,61,49,41] (by decide)) u126 126)⟩,⟨⟨(R u87 Z342 87),(R (zp true [19,41,55] [] 0 0 (by decide)) u84 84),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1607 87),(zp false [3,17,23] [] 0 0 (by decide)),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zu 63 1 [62,55,47] (by decide))⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [31,38,55] [] 0 0 (by decide)) u32 32),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1870,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),Z1870,Z1870⟩,⟨bk113.2.1.2.1.2.2,(zp false [23,33,51] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 37 5 (by decide))⟩,⟨⟨Z1004,(zp false [6,17] [46] 0 1 (by decide)),Z1004,Z1004⟩,⟨Z2048,(zp false [6,17,18] [] 0 0 (by decide)),Z2048,Z2048⟩,(zu 54 1 [55,50,62] (by decide)),(zp true [14,59] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (zp true [14,31,41] [] 0 0 (by decide)) u32 32),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1387,(zp false [23,53] [40] 1 0 (by decide)),Z1387,Z1387⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(m.sepC 59 (by decide))⟩,⟨⟨(R u8 Z376 8),(R (zp true [26,31,47] [] 0 0 (by decide)) u32 32),(R u8 Z376 8),(R u8 Z376 8)⟩,⟨Z1668,(zp false [3,20,33] [] 0 0 (by decide)),Z1668,Z1668⟩,⟨Z2482,(zp false [18,27,53] [] 0 0 (by decide)),Z2482,Z2482⟩,(zb 0 3 (by decide))⟩,⟨⟨Z773,(zp true [35,38,41] [] 0 0 (by decide)),Z773,Z773⟩,⟨bk109.1.1.2.2.1,(zp false [5,20,27] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2652,(zp false [24,39,53] [] 0 0 (by decide)),Z2652,Z2652⟩,(zb 47 2 (by decide))⟩,⟨⟨(R u30 (R u22 Z1106 22) 30),(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),(R u30 (R u22 Z1106 22) 30),(R u30 (R u22 Z1106 22) 30)⟩,⟨(R u8 Z2065 8),(R (R (zp false [9,15,23] [] 0 0 (by decide)) u16 16) u74 74),(R u8 Z2065 8),(R u8 Z2065 8)⟩,(zu 55 0 [54,51,23] (by decide)),(R (R (zp true [28,31] [32] 0 0 (by decide)) u29 29) u32 32)⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [14,55,59] [] 0 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u90 Z1440 90),(zp false [33,53] [40] 1 0 (by decide)),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨bk45.1.2.1.2.1,(zp false [17,18,53] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zl 59 1 [57,63,51,43,27] (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [28,31,41] [] 0 0 (by decide)) u29 29) u32 32),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1754,(zp false [3,30,39] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk113.1.1.2.1.1,(zp false [20,23,54] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 14 4 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [38,47,62] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1973,(R (zp false [5,23,63] [] 0 0 (by decide)) u64 64),Z1973,Z1973⟩,⟨bk113.2.2.1.2.1,(zp false [33,51,53] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(m.conC 9 (by decide))⟩,⟨⟨(R u87 Z1184 87),(zp false [17,20] [46] 0 1 (by decide)),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R Z2098 u72 72),(R (R (zp false [9,30,63] [] 0 0 (by decide)) u64 64) u74 74),(R Z2098 u72 72),(R Z2098 u72 72)⟩,(zu 55 1 [54,39,23] (by decide)),(R (zp true [31,38] [32] 0 1 (by decide)) u32 32)⟩⟩,⟨⟨⟨bk65.2.2.1.1.2.2,(R (R (zp true [19,31,41] [] 0 0 (by decide)) u32 32) u84 84),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1510,(zp false [3,5,39] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk109.2.1.2.1.1,(zp false [17,23,54] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(R (zl 62 0 [63,58,54,46,30] (by decide)) u64 64)⟩,⟨⟨(R u76 Z611 76),(R (zp true [28,55,62] [] 0 0 (by decide)) u29 29),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp false [5,9,15] [] 0 0 (by decide)) u16 16) u74 74),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.1.2.1.1.2.2,(zp false [20,39,53] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 26 2 (by decide))⟩,⟨⟨Z982,(zp false [3,51] [46] 0 1 (by decide)),Z982,Z982⟩,⟨Z1993,(zp false [5,53,54] [] 0 0 (by decide)),Z1993,Z1993⟩,⟨(R u62 (R u22 Z2754 22) 62),(R (zp false [51,54,63] [] 0 0 (by decide)) u64 64),(R u62 (R u22 Z2754 22) 62),(R u62 (R u22 Z2754 22) 62)⟩,(zb 62 1 (by decide))⟩,⟨⟨(R u22 Z1214 22),(zp false [18,27] [46] 0 1 (by decide)),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R Z2203 u74 74),(R (R (zp false [15,17,63] [] 0 0 (by decide)) u16 16) u64 64),(R Z2203 u74 74),(R Z2203 u74 74)⟩,(zl 55 1 [53,51,63,39,23] (by decide)),(zp true [37,47] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zp true [14,26,38] [] 0 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R (R u90 (R Z1354 u74 74) 90) u94 94),(zp false [20,54] [46] 0 1 (by decide)),(R (R u90 (R Z1354 u74 74) 90) u94 94),(R (R u90 (R Z1354 u74 74) 90) u94 94)⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,bk43.2.2.2.1.2.2⟩,⟨⟨(R Z348 u72 72),(R (zp true [19,47,62] [] 0 0 (by decide)) u84 84),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u87 Z1612 87),(zp false [3,17,53] [] 0 0 (by decide)),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [17,53,57] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zu 63 1 [59,55,31] (by decide))⟩,⟨⟨(R u78 (R Z719 u74 74) 78),(R (zp true [31,41,55] [] 0 0 (by decide)) u32 32),(R u78 (R Z719 u74 74) 78),(R u78 (R Z719 u74 74) 78)⟩,⟨Z1879,(zp false [5,17,23] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨bk113.2.1.1.1.2.2,(zp false [23,39,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 38 3 (by decide))⟩,⟨⟨Z1008,(zp false [6,23] [46] 0 1 (by decide)),Z1008,Z1008⟩,⟨Z2052,(R (zp false [6,17,63] [] 0 0 (by decide)) u64 64),Z2052,Z2052⟩,(R u87 (zu 54 1 [55,62,22] (by decide)) 87),(R (zp true [26,28] [32] 0 1 (by decide)) u29 29)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R (zp true [14,31,62] [] 0 0 (by decide)) u32 32),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z1395,(R (zp false [23,63] [40] 1 0 (by decide)) u64 64),Z1395,Z1395⟩,⟨bk107.2.1.2.2.2.1,(R (R (zp false [15,39,63] [] 0 0 (by decide)) u16 16) u64 64),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(zl 59 0 [58,57,51,43,27] (by decide))⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [26,35,55] [] 0 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R Z1672 u94 94),(R (zp false [3,20,63] [] 0 0 (by decide)) u64 64),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨bk49.1.1.1.1.2.2,(zp false [18,39,53] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 7 0 (by decide))⟩,⟨⟨(R u78 (R u76 Z804 76) 78),(zp true [37,38,47] [] 0 0 (by decide)),(R u78 (R u76 Z804 76) 78),(R u78 (R u76 Z804 76) 78)⟩,⟨Z1939,(zp false [5,20,51] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨Z2665,(zp false [27,33,53] [] 0 0 (by decide)),Z2665,Z2665⟩,(zb 47 5 (by decide))⟩,⟨⟨(R u30 (R u22 Z1112 22) 30),(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),(R u30 (R u22 Z1112 22) 30),(R u30 (R u22 Z1112 22) 30)⟩,⟨(R u8 Z2069 8),(R (zp false [9,17,39] [] 0 0 (by decide)) u74 74),(R u8 Z2069 8),(R u8 Z2069 8)⟩,(zu 55 0 [53,39,23] (by decide)),(R (zp true [28,38] [32] 0 1 (by decide)) u29 29)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (zp true [19,26,38] [] 0 0 (by decide)) u84 84),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1446,(zp false [51,54] [46] 0 1 (by decide)),Z1446,Z1446⟩,⟨bk109.1.2.2.2.2.1,(zp false [17,20,30] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,bk109.2.2.2.2.2.1⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R (R (zp true [28,31,62] [] 0 0 (by decide)) u29 29) u32 32),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1769,(zp false [3,39,53] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨bk113.1.2.1.1.2.2,(zp false [20,27,39] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 17 3 (by decide))⟩,⟨⟨(R u22 Z895 22),(zp true [47,55,62] [] 0 0 (by decide)),(R u22 Z895 22),(R u22 Z895 22)⟩,⟨Z1981,(zp false [5,27,53] [] 0 0 (by decide)),Z1981,Z1981⟩,⟨bk113.2.2.2.1.1,(zp false [39,51,53] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(m.conC 2 (by decide))⟩,⟨⟨(R u87 Z1188 87),(zp false [17,30] [46] 0 1 (by decide)),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (R (zp false [9,51,63] [] 0 0 (by decide)) u64 64) u74 74),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zu 55 1 [53,63,39] (by decide)),(R (zp true [31,47] [16] 1 0 (by decide)) u32 32)⟩⟩,⟨⟨⟨Z244,(R (R (zp true [19,31,62] [] 0 0 (by decide)) u32 32) u84 84),Z244,Z244⟩,⟨(R Z1516 u94 94),(zp false [3,6,17] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk45.2.2.1.1.1,(zp false [17,27,30] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zu 62 1 [63,58,54] (by decide))⟩,⟨⟨(R u76 (R Z615 u74 74) 76),(R (zp true [31,35,47] [] 0 0 (by decide)) u32 32),(R u76 (R Z615 u74 74) 76),(R u76 (R Z615 u74 74) 76)⟩,⟨Z1833,(R (zp false [5,9,33] [] 0 0 (by decide)) u74 74),Z1833,Z1833⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [20,51,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 27 4 (by decide))⟩,⟨⟨Z992,(zp false [5,6] [46] 0 1 (by decide)),Z992,Z992⟩,⟨Z2006,(R (zp false [5,57,63] [] 0 0 (by decide)) u64 64),Z2006,Z2006⟩,(R (R (zl 53 1 [52,55,49,61,21] (by decide)) u86 86) u126 126),(R (zp true [14,19] [32] 0 1 (by decide)) u84 84)⟩,⟨⟨(R (R (R Z1253 u72 72) u84 84) u86 86),(R (zp false [18,63] [46] 0 1 (by decide)) u64 64),(R (R (R Z1253 u72 72) u84 84) u86 86),(R (R (R Z1253 u72 72) u84 84) u86 86)⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,bk113.2.2.2.2.1.1,(zp true [41,47] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(R (R (zp true [14,28,31] [] 0 0 (by decide)) u29 29) u32 32),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R (R u90 (R Z1358 u74 74) 90) u94 94),(zp false [23,27] [46] 0 1 (by decide)),(R (R u90 (R Z1358 u74 74) 90) u94 94),(R (R u90 (R Z1358 u74 74) 90) u94 94)⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [15,27,54] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,bk107.2.2.2.2.1.2⟩,⟨⟨(R u8 Z359 8),(R (R (zp true [26,28,31] [] 0 0 (by decide)) u29 29) u32 32),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1617,(zp false [3,18,20] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨(R Z2456 u64 64),(R (zp false [18,20,63] [] 0 0 (by decide)) u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R (zl 63 1 [62,61,59,55,31] (by decide)) u126 126)⟩,⟨⟨(R (R u78 (R Z723 u74 74) 78) u94 94),(R (zp true [31,47,59] [] 0 0 (by decide)) u32 32),(R (R u78 (R Z723 u74 74) 78) u94 94),(R (R u78 (R Z723 u74 74) 78) u94 94)⟩,⟨Z1885,(zp false [5,17,51] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨Z2628,(zp false [23,51,54] [] 0 0 (by decide)),Z2628,Z2628⟩,(zb 41 3 (by decide))⟩,⟨⟨(R u87 Z1082 87),(zp false [6,53] [40] 1 0 (by decide)),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u8 Z2056 8),(zp false [6,27,53] [] 0 0 (by decide)),(R u8 Z2056 8),(R u8 Z2056 8)⟩,(R u87 (zu 54 1 [50,62,22] (by decide)) 87),(R (zp true [26,31] [32] 0 1 (by decide)) u32 32)⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zp true [14,37,41] [] 0 0 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1410,(zp false [27,51] [46] 0 1 (by decide)),Z1410,Z1410⟩,⟨(R u107 (R u76 Z2277 76) 107),(R (R (zp false [15,53,63] [] 0 0 (by decide)) u16 16) u64 64),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,(zu 59 1 [58,51,27] (by decide))⟩,⟨⟨(R (R (R Z480 u12 12) u14 14) u26 26),(zp true [26,38,62] [] 0 0 (by decide)),(R (R (R Z480 u12 12) u14 14) u26 26),(R (R (R Z480 u12 12) u14 14) u26 26)⟩,⟨Z1676,(zp false [3,23,51] [] 0 0 (by decide)),Z1676,Z1676⟩,⟨bk113.1.1.1.2.1,(R (zp false [18,53,63] [] 0 0 (by decide)) u64 64),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 7 5 (by decide))⟩,⟨⟨(R u78 (R u76 Z816 76) 78),(zp true [37,41,59] [] 0 0 (by decide)),(R u78 (R u76 Z816 76) 78),(R u78 (R u76 Z816 76) 78)⟩,⟨Z1956,(R (zp false [5,20,63] [] 0 0 (by decide)) u64 64),Z1956,Z1956⟩,⟨Z2675,(zp false [27,51,53] [] 0 0 (by decide)),Z2675,Z2675⟩,(zb 51 1 (by decide))⟩,⟨⟨(R u87 Z1176 87),(R (zp false [15,39] [40] 1 0 (by decide)) u16 16),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2080,(R (zp false [9,18,57] [] 0 0 (by decide)) u74 74),Z2080,Z2080⟩,(R (zl 55 0 [53,51,63,39,23] (by decide)) u64 64),(R (zp true [28,59] [32] 0 1 (by decide)) u29 29)⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (zp true [19,26,62] [] 0 0 (by decide)) u84 84),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u90 (R u76 Z1455 76) 90),(R (zp false [53,63] [46] 0 1 (by decide)) u64 64),(R u90 (R u76 Z1455 76) 90),(R u90 (R u76 Z1455 76) 90)⟩,⟨bk109.2.1.1.2.1,(zp false [17,20,54] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(R (zl 60 1 [61,62,56,52,28] (by decide)) u126 126)⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [28,38,55] [] 0 0 (by decide)) u29 29),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1779,(zp false [3,51,53] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨Z2522,(R (zp false [20,27,63] [] 0 0 (by decide)) u64 64),Z2522,Z2522⟩,(zb 18 1 (by decide))⟩,⟨⟨Z936,(zp false [3,18] [46] 0 1 (by decide)),Z936,Z936⟩,⟨Z1985,(zp false [5,33,39] [] 0 0 (by decide)),Z1985,Z1985⟩,⟨bk113.2.1.2.2.2.1,(zp false [39,53,54] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(m.conC 8 (by decide))⟩,⟨⟨(R u87 Z1194 87),(zp false [17,53] [40] 1 0 (by decide)),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(zu 55 1 [51,63,23] (by decide)),(R (zp true [31,55] [32] 0 1 (by decide)) u32 32)⟩⟩,⟨⟨⟨(R u22 (R u8 Z263 8) 22),(R (zp true [19,35,55] [] 0 0 (by decide)) u84 84),(R u22 (R u8 Z263 8) 22),(R u22 (R u8 Z263 8) 22)⟩,⟨Z1591,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),Z1591,Z1591⟩,⟨(R u62 bk45.2.1.2.1.2.1 62),(R (zp false [17,27,63] [] 0 0 (by decide)) u64 64),(R u62 bk45.2.1.2.1.2.1 62),(R u62 bk45.2.1.2.1.2.1 62)⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (zp true [31,37,38] [] 0 0 (by decide)) u32 32),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1849,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),Z1849,Z1849⟩,⟨bk113.2.1.1.1.1,(zp false [23,24,53] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 33 1 (by decide))⟩,⟨⟨Z996,(zp false [5,20] [40] 1 0 (by decide)),Z996,Z996⟩,⟨Z2021,(R (zp false [6,15,24] [] 0 0 (by decide)) u16 16),Z2021,Z2021⟩,(R (R (zl 53 1 [55,49,61,37,21] (by decide)) u86 86) u126 126),(R (zp true [14,31] [16] 1 0 (by decide)) u32 32)⟩,⟨⟨(R (R Z1279 u26 26) u29 29),(zp false [20,27] [40] 1 0 (by decide)),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(m.sepC 57 (by decide)),(zp true [47,55] [32] 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zp true [59,62] [16] 1 0 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1292,(zp false [20,39] [40] 1 0 (by decide)),Z1292,Z1292⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(R u90 (zu 57 1 [59,49,25] (by decide)) 90)⟩,⟨⟨(R u8 Z302 8),(R (zp true [19,38,47] [] 0 0 (by decide)) u84 84),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u87 Z1603 87),(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (zp false [17,33,63] [] 0 0 (by decide)) u64 64),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(zu 63 1 [62,59,55] (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [31,37,62] [] 0 0 (by decide)) u32 32),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1859,(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),Z1859,Z1859⟩,⟨bk49.2.1.2.1.1,(zp false [23,30,33] [] 0 0 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩,(zb 35 3 (by decide))⟩,⟨⟨Z1001,(R (zp false [5,63] [46] 0 1 (by decide)) u64 64),Z1001,Z1001⟩,⟨Z2044,(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),Z2044,Z2044⟩,(zu 54 1 [55,52,62] (by decide)),(zp true [14,47] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(R (zp true [14,31,35] [] 0 0 (by decide)) u32 32),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1366,(zp false [23,39] [46] 0 1 (by decide)),Z1366,Z1366⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,bk107.2.2.2.2.2.1⟩,⟨⟨(R u8 Z369 8),(R (zp true [26,31,37] [] 0 0 (by decide)) u32 32),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1659,(zp false [3,18,53] [] 0 0 (by decide)),Z1659,Z1659⟩,⟨Z2475,(zp false [18,23,53] [] 0 0 (by decide)),Z2475,Z2475⟩,(zb 0 0 (by decide))⟩,⟨⟨(R Z748 u16 16),(zp true [35,37,41] [] 0 0 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1890,(R (zp false [5,18,63] [] 0 0 (by decide)) u64 64),Z1890,Z1890⟩,⟨Z2649,(R (zp false [23,53,63] [] 0 0 (by decide)) u64 64),Z2649,Z2649⟩,(m.conC 4 (by decide))⟩,⟨⟨(R u22 Z1102 22),(R (zp false [9,23] [46] 0 1 (by decide)) u74 74),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u8 Z2062 8),(R (zp false [6,53,63] [] 0 0 (by decide)) u64 64),(R u8 Z2062 8),(R u8 Z2062 8)⟩,(zu 55 0 [54,53,39] (by decide)),(zp true [26,62] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zp true [14,41,59] [] 0 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R (R (R Z1434 u12 12) u26 26) u32 32),(zp false [30,53] [46] 0 1 (by decide)),(R (R (R Z1434 u12 12) u26 26) u32 32),(R (R (R Z1434 u12 12) u26 26) u32 32)⟩,⟨bk45.1.2.2.1.1,(zp false [17,18,27] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zl 59 1 [58,57,63,43,27] (by decide))⟩,⟨⟨Z512,(R (R (zp true [28,31,35] [] 0 0 (by decide)) u29 29) u32 32),Z512,Z512⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [3,27,39] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.1.2.1.2.2,(zp false [20,23,39] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 14 0 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [38,41,59] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1966,(zp false [5,23,53] [] 0 0 (by decide)),Z1966,Z1966⟩,⟨(R Z2680 u84 84),(R (zp false [30,53,63] [] 0 0 (by decide)) u64 64),(R Z2680 u84 84),(R Z2680 u84 84)⟩,(zb 55 0 (by decide))⟩,⟨⟨(R u87 Z1181 87),(R (R (zp false [15,63] [46] 0 1 (by decide)) u16 16) u64 64),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2089,(R (zp false [9,27,39] [] 0 0 (by decide)) u74 74),Z2089,Z2089⟩,(zu 55 1 [54,51,23] (by decide)),(R (zp true [31,37] [16] 1 0 (by decide)) u32 32)⟩⟩,⟨⟨⟨bk1.2.2.1.2.2.2,(R (R (zp true [19,31,35] [] 0 0 (by decide)) u32 32) u84 84),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1506,(zp false [3,5,17] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk109.1.2.1.2.2.1,(zp false [17,23,39] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(R (zl 62 0 [63,60,58,54,46] (by decide)) u64 64)⟩,⟨⟨(R u76 Z608 76),(R (zp true [28,47,55] [] 0 0 (by decide)) u29 29),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨bk43.1.1.2.1.2.2,(zp false [5,6,39] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.1.2.2.1.2.1,(zp false [20,33,53] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 24 0 (by decide))⟩,⟨⟨(R u87 Z979 87),(zp false [3,30] [46] 0 1 (by decide)),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1990,(R (zp false [5,39,63] [] 0 0 (by decide)) u64 64),Z1990,Z1990⟩,⟨(R u62 Z2748 62),(zp false [51,53,54] [] 0 0 (by decide)),(R u62 Z2748 62),(R u62 Z2748 62)⟩,(m.conC 7 (by decide))⟩,⟨⟨(R u87 Z1200 87),(zp false [18,20] [40] 1 0 (by decide)),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2177,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),Z2177,Z2177⟩,(zl 55 1 [54,53,51,39,23] (by decide)),(zp true [35,41] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R (zp true [14,19,55] [] 0 0 (by decide)) u84 84),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u90 Z1337 90),(zp false [20,53] [40] 1 0 (by decide)),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(m.sepC 58 (by decide))⟩,⟨⟨(R u87 Z343 87),(R (zp true [19,41,59] [] 0 0 (by decide)) u84 84),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1609 87),(zp false [3,17,27] [] 0 0 (by decide)),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [17,51,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zu 63 1 [62,55,31] (by decide))⟩,⟨⟨(R u78 Z699 78),(R (zp true [31,38,59] [] 0 0 (by decide)) u32 32),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1873,(R (R (zp false [5,15,63] [] 0 0 (by decide)) u16 16) u64 64),Z1873,Z1873⟩,⟨bk113.2.1.2.2.1,(zp false [23,33,53] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 38 0 (by decide))⟩,⟨⟨Z1005,(zp false [6,18] [46] 0 1 (by decide)),Z1005,Z1005⟩,⟨Z2049,(zp false [6,17,20] [] 0 0 (by decide)),Z2049,Z2049⟩,(zu 54 1 [55,50,38] (by decide)),(zp true [14,62] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (zp true [14,31,47] [] 0 0 (by decide)) u32 32),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1388,(zp false [23,53] [46] 0 1 (by decide)),Z1388,Z1388⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (zp true [26,31,55] [] 0 0 (by decide)) u32 32),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1669,(zp false [3,20,39] [] 0 0 (by decide)),Z1669,Z1669⟩,⟨Z2483,(zp false [18,33,53] [] 0 0 (by decide)),Z2483,Z2483⟩,(m.conC 4 (by decide))⟩,⟨⟨Z774,(zp true [35,38,59] [] 0 0 (by decide)),Z774,Z774⟩,⟨bk109.1.1.2.1.2,(zp false [5,20,30] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2659,(R (zp false [24,51,63] [] 0 0 (by decide)) u64 64),Z2659,Z2659⟩,(zb 47 3 (by decide))⟩,⟨⟨(R u22 Z1107 22),(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2066,(R (R (zp false [9,15,53] [] 0 0 (by decide)) u16 16) u74 74),Z2066,Z2066⟩,(zu 55 0 [54,39,23] (by decide)),(R (R (zp true [28,31] [32] 0 1 (by decide)) u29 29) u32 32)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [14,55,62] [] 0 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u90 (R u76 Z1442 76) 90),(R (zp false [33,63] [40] 1 0 (by decide)) u64 64),(R u90 (R u76 Z1442 76) 90),(R u90 (R u76 Z1442 76) 90)⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(m.sepC 60 (by decide))⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R (zp true [28,31,47] [] 0 0 (by decide)) u29 29) u32 32),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1755,(zp false [3,33,39] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk113.1.2.1.1.1,(zp false [20,23,57] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 14 5 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [38,59,62] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1975,(zp false [5,27,33] [] 0 0 (by decide)),Z1975,Z1975⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [33,51,63] [] 0 0 (by decide)) u64 64),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(zb 55 4 (by decide))⟩,⟨⟨(R u87 Z1185 87),(zp false [17,23] [40] 1 0 (by decide)),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R Z2099 u72 72),(R (R (zp false [9,33,63] [] 0 0 (by decide)) u64 64) u74 74),(R Z2099 u72 72),(R Z2099 u72 72)⟩,(zu 55 1 [53,51,63] (by decide)),(R (zp true [31,41] [16] 1 0 (by decide)) u32 32)⟩⟩,⟨⟨⟨bk65.2.2.1.2.1.1,(R (R (zp true [19,31,47] [] 0 0 (by decide)) u32 32) u84 84),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R Z1513 u94 94),(zp false [3,5,53] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2328 109),(zp false [17,23,57] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zu 62 1 [63,60,58] (by decide))⟩,⟨⟨(R u76 (R Z612 u74 74) 76),(R (zp true [31,35,37] [] 0 0 (by decide)) u32 32),(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨bk107.1.1.2.2.2.2,(R (zp false [5,9,20] [] 0 0 (by decide)) u74 74),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.1.2.2.1.1,(zp false [20,39,57] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 27 0 (by decide))⟩,⟨⟨(R Z986 u84 84),(zp false [3,53] [40] 1 0 (by decide)),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1994,(zp false [5,53,57] [] 0 0 (by decide)),Z1994,Z1994⟩,⟨Z2763,(R (zp false [51,57,63] [] 0 0 (by decide)) u64 64),Z2763,Z2763⟩,(zb 62 2 (by decide))⟩,⟨⟨(R u22 (R u8 Z1217 8) 22),(zp false [18,30] [46] 0 1 (by decide)),(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨(R Z2204 u74 74),(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),(R Z2204 u74 74),(R Z2204 u74 74)⟩,bk49.2.2.2.1.1,(zp true [37,55] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zp true [14,26,47] [] 0 0 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R (R u90 Z1355 90) u94 94),(zp false [20,57] [40] 1 0 (by decide)),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,bk43.2.2.2.1.2.1⟩,⟨⟨(R u8 Z354 8),(R (zp true [19,55,59] [] 0 0 (by decide)) u84 84),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u87 Z1613 87),(zp false [3,17,54] [] 0 0 (by decide)),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zu 63 1 [59,47,31] (by decide))⟩,⟨⟨(R (R u78 (R Z720 u74 74) 78) u94 94),(R (zp true [31,41,59] [] 0 0 (by decide)) u32 32),(R (R u78 (R Z720 u74 74) 78) u94 94),(R (R u78 (R Z720 u74 74) 78) u94 94)⟩,⟨Z1881,(zp false [5,17,27] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨bk113.2.1.1.2.2.2,(zp false [23,39,54] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 38 5 (by decide))⟩,⟨⟨Z1009,(zp false [6,27] [46] 0 1 (by decide)),Z1009,Z1009⟩,⟨(R u8 Z2053 8),(zp false [6,20,53] [] 0 0 (by decide)),(R u8 Z2053 8),(R u8 Z2053 8)⟩,(R u87 (zu 54 1 [55,38,22] (by decide)) 87),(R (zp true [26,31] [16] 0 0 (by decide)) u32 32)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zp true [14,35,55] [] 0 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1407,(R (zp false [23,63] [46] 0 1 (by decide)) u64 64),Z1407,Z1407⟩,⟨bk107.2.1.2.2.2.2,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,(R (zl 59 0 [58,63,51,43,27] (by decide)) u64 64)⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [26,37,41] [] 0 0 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R Z1673 u94 94),(zp false [3,23,27] [] 0 0 (by decide)),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨bk49.1.1.2.1.2.1,(zp false [18,39,57] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 7 2 (by decide))⟩,⟨⟨(R u78 Z807 78),(zp true [37,38,55] [] 0 0 (by decide)),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1943,(zp false [5,20,53] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨Z2666,(zp false [27,33,57] [] 0 0 (by decide)),Z2666,Z2666⟩,(zb 48 0 (by decide))⟩,⟨⟨(R u30 (R u22 Z1113 22) 30),(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),(R u30 (R u22 Z1113 22) 30),(R u30 (R u22 Z1113 22) 30)⟩,⟨Z2076,(R (R (zp false [9,17,63] [] 0 0 (by decide)) u64 64) u74 74),Z2076,Z2076⟩,(zu 55 0 [51,39,23] (by decide)),(R (zp true [28,41] [32] 0 1 (by decide)) u29 29)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [19,26,41] [] 0 0 (by decide)) u84 84),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u76 Z1449 76),(R (zp false [51,63] [46] 0 1 (by decide)) u64 64),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨bk109.1.2.2.2.1,(zp false [17,20,39] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,bk109.2.2.2.2.1⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [28,35,55] [] 0 0 (by decide)) u29 29),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1772,(zp false [3,39,54] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk113.1.2.1.1.2.1,(zp false [20,27,51] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 17 4 (by decide))⟩,⟨⟨(R Z907 u26 26),(zp true [47,59,62] [] 0 0 (by decide)),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1982,(zp false [5,27,57] [] 0 0 (by decide)),Z1982,Z1982⟩,⟨bk113.2.2.1.2.2.2,(zp false [39,51,54] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(zb 59 0 (by decide))⟩,⟨⟨(R u87 Z1189 87),(zp false [17,33] [46] 0 1 (by decide)),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(R (R (zp false [9,53,63] [] 0 0 (by decide)) u64 64) u74 74),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,(zu 55 1 [53,63,23] (by decide)),(R (zp true [31,47] [32] 0 0 (by decide)) u32 32)⟩⟩,⟨⟨⟨Z247,(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),Z247,Z247⟩,⟨(R Z1517 u94 94),(zp false [3,6,23] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u62 bk45.2.2.1.1.2.2 62),(zp false [17,27,39] [] 0 0 (by decide)),(R u62 bk45.2.2.1.1.2.2 62),(R u62 bk45.2.2.1.1.2.2 62)⟩,(zu 62 1 [63,58,30] (by decide))⟩,⟨⟨(R u76 Z616 76),(R (zp true [31,35,55] [] 0 0 (by decide)) u32 32),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1837,(R (zp false [5,9,53] [] 0 0 (by decide)) u74 74),Z1837,Z1837⟩,⟨bk113.1.2.2.2.2.1,(zp false [20,53,54] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(m.conC 5 (by decide))⟩,⟨⟨Z993,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),Z993,Z993⟩,⟨Z2017,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),Z2017,Z2017⟩,(R (zl 53 1 [52,55,49,37,21] (by decide)) u86 86),(zp true [14,26] [16] 1 0 (by decide))⟩,⟨⟨Z1254,(zp false [20,23] [40] 1 0 (by decide)),Z1254,Z1254⟩,⟨bk43.2.1.1.1.1,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,bk113.2.2.2.1.2.1,(zp true [41,55] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(R (zp true [14,28,38] [] 0 0 (by decide)) u29 29),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R (R u90 (R Z1359 u74 74) 90) u94 94),(zp false [23,30] [46] 0 1 (by decide)),(R (R u90 (R Z1359 u74 74) 90) u94 94),(R (R u90 (R Z1359 u74 74) 90) u94 94)⟩,⟨(R u107 Z2241 107),(R (zp false [15,30,39] [] 0 0 (by decide)) u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,bk107.2.2.2.1.2.2⟩,⟨⟨(R u8 Z360 8),(R (zp true [26,28,38] [] 0 0 (by decide)) u29 29),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u87 Z1618 87),(zp false [3,18,23] [] 0 0 (by decide)),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R Z2457 u16 16),(zp false [18,23,27] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R (zl 63 1 [62,61,59,47,31] (by decide)) u126 126)⟩,⟨⟨Z724,(R (zp true [31,47,62] [] 0 0 (by decide)) u32 32),Z724,Z724⟩,⟨Z1886,(zp false [5,17,53] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨Z2645,(zp false [23,51,57] [] 0 0 (by decide)),Z2645,Z2645⟩,(zb 42 0 (by decide))⟩,⟨⟨(R u87 Z1083 87),(zp false [6,53] [46] 0 1 (by decide)),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2057,(R (zp false [6,33,63] [] 0 0 (by decide)) u64 64),Z2057,Z2057⟩,(R u87 (zu 54 1 [62,38,22] (by decide)) 87),(zp true [26,37] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zp true [14,37,55] [] 0 0 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1411,(zp false [27,54] [46] 0 1 (by decide)),Z1411,Z1411⟩,⟨(R u107 (R u76 Z2278 76) 107),(R (zp false [15,54,57] [] 0 0 (by decide)) u16 16),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,(zu 59 1 [57,63,51] (by decide))⟩,⟨⟨(R (R (R Z482 u12 12) u14 14) u26 26),(zp true [26,41,55] [] 0 0 (by decide)),(R (R (R Z482 u12 12) u14 14) u26 26),(R (R (R Z482 u12 12) u14 14) u26 26)⟩,⟨(R Z1677 u94 94),(zp false [3,23,53] [] 0 0 (by decide)),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨bk113.1.1.1.2.2.1,(zp false [18,54,57] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 9 0 (by decide))⟩,⟨⟨(R u78 Z819 78),(zp true [37,41,62] [] 0 0 (by decide)),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1959,(zp false [5,23,24] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨(R Z2676 u84 84),(R (zp false [27,53,63] [] 0 0 (by decide)) u64 64),(R Z2676 u84 84),(R Z2676 u84 84)⟩,(zb 51 5 (by decide))⟩,⟨⟨(R u87 Z1177 87),(R (zp false [15,39] [46] 0 1 (by decide)) u16 16),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2081,(R (zp false [9,20,23] [] 0 0 (by decide)) u74 74),Z2081,Z2081⟩,(zu 55 1 [54,53,51] (by decide)),(R (zp true [28,62] [32] 0 1 (by decide)) u29 29)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R (zp true [19,28,31] [] 0 0 (by decide)) u29 29) u32 32) u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u76 Z1458 76),(R (zp false [54,63] [46] 0 1 (by decide)) u64 64),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(R u62 (R u30 (zu 61 0 [60,57,29] (by decide)) 30) 62)⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [28,38,62] [] 0 0 (by decide)) u29 29),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1780,(R (zp false [3,53,63] [] 0 0 (by decide)) u64 64),Z1780,Z1780⟩,⟨bk49.1.2.1.2.2.2,(zp false [20,30,53] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 18 3 (by decide))⟩,⟨⟨(R Z957 u23 23),(zp false [3,20] [40] 1 0 (by decide)),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1986,(zp false [5,33,53] [] 0 0 (by decide)),Z1986,Z1986⟩,⟨Z2731,(zp false [39,53,57] [] 0 0 (by decide)),Z2731,Z2731⟩,(zb 59 4 (by decide))⟩,⟨⟨(R u87 Z1195 87),(zp false [17,53] [46] 0 1 (by decide)),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [15,17,27] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(zu 55 1 [51,39,23] (by decide)),(R (zp true [31,59] [16] 1 0 (by decide)) u32 32)⟩⟩,⟨⟨⟨(R u78 Z282 78),(R (zp true [19,35,59] [] 0 0 (by decide)) u84 84),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1599,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),Z1599,Z1599⟩,⟨bk109.2.2.1.1.1,(zp false [17,30,39] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zl 62 1 [63,60,58,46,30] (by decide))⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [31,37,41] [] 0 0 (by decide)) u32 32),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1850,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z1850,Z1850⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [23,24,63] [] 0 0 (by decide)) u64 64),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 33 3 (by decide))⟩,⟨⟨Z997,(zp false [5,20] [46] 0 1 (by decide)),Z997,Z997⟩,⟨Z2025,(R (zp false [6,15,27] [] 0 0 (by decide)) u16 16),Z2025,Z2025⟩,(m.sepC 54 (by decide)),(R (zp true [14,31] [32] 0 1 (by decide)) u32 32)⟩,⟨⟨(R u90 Z1281 90),(zp false [20,27] [46] 0 1 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(R u62 (zu 57 0 [59,61,41] (by decide)) 62),(zp true [47,59] [32] 0 1 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
