import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s35741 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 211273) (lf 31703724080) (lf 3589)) (node (lf 8104935117636742) (lf 14588952197144) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 20746823) (lf 7050091661656108) (lf 20746823) (lf 20746823)) (node (lf 16267907625) (lf 7330049980126216) (lf 16267907625) (lf 16267907625))) (node (node (lf 44372613) (lf 199555) (lf 44372613) (lf 44372613)) (node (lf 14642600461) (lf 8953893374980120) (lf 14642600461) (lf 14642600461)) (node (lf 8389164252630158) (lf 7895892329801782) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 32005804240) (lf 14312462639116) (lf 32005804240) (lf 32005804240))) (node (node (lf 76309) (lf 13425303909406) (lf 76309) (lf 76309)) (node (lf 32795871380) (lf 17481623703580) (lf 32795871380) (lf 32795871380)) (node (lf 25473609) (lf 14525346642952) (lf 25473609) (lf 25473609)) (node (lf 128755) (lf 11704364717092) (lf 128755) (lf 128755))) (node (node (lf 9998691925767180) (lf 13426115510326) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 17062723131) (lf 11842310658088) (lf 17062723131) (lf 17062723131)) (node (lf 30255981217) (lf 28364533802) (lf 30255981217) (lf 30255981217)) (node (lf 220441) (lf 13078728570916) (lf 220441) (lf 220441)))) (node (node (node (lf 83603) (lf 211285) (lf 16248963387440) (lf 83603)) (node (lf 7661177353) (lf 7892864646271000) (lf 7661177353) (lf 7661177353)) (node (lf 14112033289) (lf 8740315924047916) (lf 14112033289) (lf 14112033289)) (node (lf 61182633) (lf 15961199507464) (lf 61182633) (lf 61182633))) (node (node (lf 40705675) (lf 13423423281176) (lf 40705675) (lf 40705675)) (node (lf 14911036971) (lf 13766462820380) (lf 14911036971) (lf 14911036971)) (node (lf 107209) (lf 8739905486232634) (lf 107209) (lf 107209)) (node (lf 65399539) (lf 7331837223405580) (lf 65399539) (lf 65399539))) (node (node (lf 14430743) (lf 11842341328936) (lf 14430743) (lf 14430743)) (node (lf 13081309170838) (lf 11840968480798) (lf 13081309170838) (lf 13081309170838)) (node (lf 8741146621743256) (lf 11701391741966) (lf 8741146621743256) (lf 8741146621743256)) (node (lf 130687) (lf 41973808) (lf 130687) (lf 130687))) (node (node (lf 7824008820896910) (lf 15419384053818) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 17062190623) (lf 17477328722984) (lf 17062190623) (lf 17062190623)) (node (lf 117443) (lf 31733897264) (lf 117443) (lf 117443)) (node (lf 207141) (lf 14315952300070) (lf 207141) (lf 207141)))) (node (node (node (lf 51712645) (lf 217441) (lf 16245742149692) (lf 51712645)) (node (lf 87595) (lf 17062862806040) (lf 87595) (lf 87595)) (node (lf 8177645701662856) (lf 14182002491438) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 65918635) (lf 5991532539160588) (lf 65918635) (lf 65918635))) (node (node (lf 9502945590383622) (lf 17068642594840) (lf 9502945590383622) (lf 9502945590383622)) (node (lf 6589012521) (lf 24441805852) (lf 6589012521) (lf 6589012521)) (node (lf 8600134121530516) (lf 8951012525644864) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 65400563) (lf 11426507803662) (lf 65400563) (lf 65400563))) (node (node (lf 7656974857) (lf 12530072972332) (lf 7656974857) (lf 7656974857)) (node (lf 10981929802813464) (lf 17063668112414) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 113307) (lf 14525349788692) (lf 113307) (lf 113307)) (node (lf 199555) (lf 14319999819844) (lf 199555) (lf 199555))) (node (node (lf 22051) (lf 17480969944128) (lf 22051) (lf 22051)) (node (lf 17480431529118) (lf 7261747114709032) (lf 17480431529118) (lf 17480431529118)) (node (lf 28625477) (lf 31733897276) (lf 28625477) (lf 28625477)) (node (lf 220463) (lf 22832767018) (lf 220463) (lf 220463)))) (node (node (node (lf 39657095) (lf 209261) (lf 39657095) (lf 39657095)) (node (lf 88621) (lf 7894513913724952) (lf 88621) (lf 88621)) (node (lf 11688645606017036) (lf 7894105623393334) (lf 11688645606017036) (lf 11688645606017036)) (node (lf 12886153764576302) (lf 8596275604768780) (lf 12886153764576302) (lf 12886153764576302))) (node (node (lf 54870669) (lf 26886311964) (lf 54870669) (lf 54870669)) (node (lf 49114803) (lf 13219120837660) (lf 49114803) (lf 49114803)) (node (lf 126681) (lf 8951426721556558) (lf 126681) (lf 126681)) (node (lf 31779385) (lf 16236883769358) (lf 31779385) (lf 31779385))) (node (node (lf 8141339) (lf 17480964701228) (lf 8141339) (lf 8141339)) (node (lf 17205419664554) (lf 8738939655454750) (lf 17205419664554) (lf 17205419664554)) (node (lf 24422941) (lf 29973569572) (lf 24422941) (lf 24422941)) (node (lf 203021) (lf 8385584908751908) (lf 203021) (lf 203021))) (node (node (lf 45435525) (lf 17483252431956) (lf 45435525) (lf 45435525)) (node (lf 98976) (lf 17065547160620) (lf 98976) (lf 98976)) (node (lf 118375) (lf 14315161690120) (lf 118375) (lf 118375)) (node (lf 210235) (lf 15965762910250) (lf 210235) (lf 210235))))) (node (node (node (node (lf 4650039322884967428) (lf 221513) (lf 31165806640) (lf 4650039322884967428)) (node (lf 7661178405) (lf 6062590089247768) (lf 7661178405) (lf 7661178405)) (node (lf 60658375) (lf 8738941534502956) (lf 60658375) (lf 60658375)) (node (lf 12674634408300584) (lf 13487288901640) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 52769417) (lf 211867) (lf 52769417) (lf 52769417)) (node (lf 14645746189) (lf 12528165338140) (lf 14645746189) (lf 14645746189)) (node (lf 25469519) (lf 8952248134058038) (lf 25469519) (lf 25469519)) (node (lf 124531) (lf 18806239244) (lf 124531) (lf 124531))) (node (node (lf 9712814068605956) (lf 13770109259806) (lf 9712814068605956) (lf 9712814068605956)) (node (lf 7664854567) (lf 17482429013020) (lf 7664854567) (lf 7664854567)) (node (lf 23368217) (lf 16383591111688) (lf 23368217) (lf 23368217)) (node (lf 66975467) (lf 14315704852516) (lf 66975467) (lf 66975467))) (node (node (lf 10069194215795726) (lf 15417633194038) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 8740691487) (lf 7048716735240232) (lf 8740691487) (lf 8740691487)) (node (lf 15491736379552) (lf 14527771484202) (lf 15491736379552) (lf 15491736379552)) (node (lf 218397) (lf 16239836559396) (lf 218397) (lf 218397)))) (node (node (node (lf 3412485) (lf 221525) (lf 26324531256) (lf 3412485)) (node (lf 14107828777) (lf 6415395885439000) (lf 14107828777) (lf 14107828777)) (node (lf 5912387942937561096) (lf 8953896059334700) (lf 5912387942937561096) (lf 5912387942937561096)) (node (lf 29153899) (lf 7331424369671176) (lf 29153899) (lf 29153899))) (node (node (lf 53302923) (lf 13424765463576) (lf 53302923) (lf 53302923)) (node (lf 14914708015) (lf 17065010286620) (lf 14914708015) (lf 14914708015)) (node (lf 108227) (lf 8951424037201978) (lf 108227) (lf 108227)) (node (lf 65399509) (lf 8599299261767692) (lf 65399509) (lf 65399509))) (node (node (lf 40185479) (lf 13425306530856) (lf 40185479) (lf 40185479)) (node (lf 16930540702870) (lf 7048715393062942) (lf 16930540702870) (lf 16930540702870)) (node (lf 47643) (lf 28357193742) (lf 47643) (lf 47643)) (node (lf 34290392767) (lf 31717382192) (lf 34290392767) (lf 34290392767))) (node (node (lf 25946308249) (lf 17480968371258) (lf 25946308249) (lf 25946308249)) (node (lf 25954184863) (lf 8738253802859560) (lf 25954184863) (lf 25954184863)) (node (lf 118435) (lf 15971285258290) (lf 118435) (lf 118435)) (node (lf 202023) (lf 13078997004326) (lf 202023) (lf 202023)))) (node (node (node (lf 43330181) (lf 197987) (lf 16799258171452) (lf 43330181)) (node (lf 5372024291182269986) (lf 7893826718952472) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 54367883) (lf 17480549957678) (lf 54367883) (lf 54367883)) (node (lf 25028547102764) (lf 11703822603276) (lf 25028547102764) (lf 25028547102764))) (node (node (lf 41754247) (lf 22591328284) (lf 41754247) (lf 41754247)) (node (lf 10700453750265896) (lf 27669322780) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 45639) (lf 8741143242129472) (lf 45639) (lf 45639)) (node (lf 66973427) (lf 8385581955961870) (lf 66973427) (lf 66973427))) (node (node (lf 5047131659050690568) (lf 13217267744812) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 8471737907) (lf 7471615056047134) (lf 8471737907) (lf 8471737907)) (node (lf 108235) (lf 16383594257428) (lf 108235) (lf 108235)) (node (lf 207763) (lf 11429457447972) (lf 207763) (lf 207763))) (node (node (lf 87715) (lf 17069324955720) (lf 87715) (lf 87715)) (node (lf 8740696625) (lf 8739903070313512) (lf 8740696625) (lf 8740696625)) (node (lf 26511909) (lf 5990982246471688) (lf 26511909) (lf 26511909)) (node (lf 207153) (lf 15965762904106) (lf 207153) (lf 207153)))) (node (node (node (lf 52252295) (lf 218023) (lf 52252295) (lf 52252295)) (node (lf 14642600491) (lf 7895063669542936) (lf 14642600491) (lf 14642600491)) (node (lf 14918915655) (lf 7472305472045110) (lf 14918915655) (lf 14918915655)) (node (lf 66969319) (lf 11701116228620) (lf 66969319) (lf 66969319))) (node (node (lf 27954583688) (lf 28496930844) (lf 27954583688) (lf 27954583688)) (node (lf 63796915) (lf 17067426214940) (lf 63796915) (lf 63796915)) (node (lf 108183) (lf 8741145926484052) (lf 108183) (lf 108183)) (node (lf 33485089513) (lf 16789066016788) (lf 33485089513) (lf 33485089513))) (node (node (lf 15482395) (lf 26222821422) (lf 15482395) (lf 15482395)) (node (lf 8809174868251802) (lf 8739489411272734) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 113365) (lf 14522670142502) (lf 113365) (lf 113365)) (node (lf 206095) (lf 13078728564772) (lf 206095) (lf 206095))) (node (node (lf 7394316839) (lf 17484863044704) (lf 7394316839) (lf 7394316839)) (node (lf 102083) (lf 7049404466883628) (lf 102083) (lf 102083)) (node (lf 29150759) (lf 11288263542792) (lf 29150759) (lf 29150759)) (node (lf 199997) (lf 8386960103603242) (lf 199997) (lf 199997))))) (node (node (node (node (lf 83589) (lf 216397) (lf 13494536666160) (lf 83589)) (node (lf 6587436553) (lf 7892177451498520) (lf 6587436553) (lf 6587436553)) (node (lf 8106588688450694) (lf 7895066353897516) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 33481412297) (lf 12250336224264) (lf 33481412297) (lf 33481412297))) (node (node (lf 71179) (lf 219519) (lf 71179) (lf 71179)) (node (lf 31855037069) (lf 15414394371100) (lf 31855037069) (lf 31855037069)) (node (lf 30253883081) (lf 7472306008916026) (lf 30253883081) (lf 30253883081)) (node (lf 64874163) (lf 13075507345420) (lf 64874163) (lf 64874163))) (node (node (lf 40184453) (lf 15415081746462) (lf 40184453) (lf 40184453)) (node (lf 5588619561984091158) (lf 17072526508060) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 65385173) (lf 14521858017292) (lf 65385173) (lf 65385173)) (node (lf 65923821) (lf 22322116646) (lf 65923821) (lf 65923821))) (node (node (lf 5155429569463331854) (lf 17479217511478) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8471211551) (lf 8737566608087080) (lf 8471211551) (lf 8471211551)) (node (lf 58981) (lf 16795916888106) (lf 58981) (lf 58981)) (node (lf 215327) (lf 8317002870458404) (lf 215327) (lf 215327)))) (node (node (node (lf 5511685) (lf 210267) (lf 31972685880) (lf 5511685)) (node (lf 31317118629) (lf 7259820821862424) (lf 31317118629) (lf 31317118629)) (node (lf 28104297097) (lf 15417615608878) (lf 28104297097) (lf 28104297097)) (node (lf 28087851) (lf 8317823746088968) (lf 28087851) (lf 28087851))) (node (node (lf 11803141) (lf 13765812719640) (lf 11803141) (lf 11803141)) (node (lf 14910510607) (lf 12804923349020) (lf 14910510607) (lf 14910510607)) (node (lf 15725791765) (lf 7261750335934528) (lf 15725791765) (lf 15725791765)) (node (lf 64342741) (lf 11703823127566) (lf 64342741) (lf 64342741))) (node (node (lf 41758343) (lf 14182428744744) (lf 41758343) (lf 41758343)) (node (lf 16257413687) (lf 8737565265909790) (lf 16257413687) (lf 16257413687)) (node (lf 63051) (lf 16385203297294) (lf 63051) (lf 63051)) (node (lf 17556546632894) (lf 27959271480) (lf 17556546632894) (lf 17556546632894))) (node (node (lf 30249665183) (lf 14182435036224) (lf 30249665183) (lf 30249665183)) (node (lf 34275686071) (lf 7894103744345128) (lf 34275686071) (lf 34275686071)) (node (lf 124579) (lf 58488888) (lf 124579) (lf 124579)) (node (lf 197931) (lf 13078997006374) (lf 197931) (lf 197931)))) (node (node (node (lf 3936775) (lf 201065) (lf 8600957656027216) (lf 3936775)) (node (lf 25144153739) (lf 7049676660438040) (lf 25144153739) (lf 25144153739)) (node (lf 28615237) (lf 17070110579758) (lf 28615237) (lf 28615237)) (node (lf 121573) (lf 5992632050796556) (lf 121573) (lf 121573))) (node (node (lf 37558921) (lf 42753052) (lf 37558921) (lf 37558921)) (node (lf 20899323730984) (lf 12806265531420) (lf 20899323730984) (lf 20899323730984)) (node (lf 42519) (lf 7895894745720904) (lf 42519) (lf 42519)) (node (lf 64868023) (lf 8386131711779854) (lf 64868023) (lf 64868023))) (node (node (lf 29167530645) (lf 13770112929836) (lf 29167530645) (lf 29167530645)) (node (lf 5658706694147429402) (lf 6768202486936606) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 104091) (lf 58540080) (lf 104091) (lf 104091)) (node (lf 222127) (lf 11704335356964) (lf 222127) (lf 222127))) (node (node (lf 10280714513697314) (lf 17070121873486) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 17070649) (lf 8741140020903976) (lf 17070649) (lf 17070649)) (node (lf 61196965) (lf 7327988395808776) (lf 61196965) (lf 61196965)) (node (lf 202035) (lf 22832771114) (lf 202035) (lf 202035)))) (node (node (node (lf 9804452357) (lf 205173) (lf 9804452357) (lf 9804452357)) (node (lf 8199099917) (lf 7895475986406424) (lf 8199099917) (lf 8199099917)) (node (lf 6020685853485732878) (lf 7472855227863094) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 34288291535) (lf 7330050516997132) (lf 34288291535) (lf 34288291535))) (node (node (lf 75283) (lf 33328787484) (lf 75283) (lf 75283)) (node (lf 8527424342803602) (lf 14594320924700) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 102039) (lf 14519709476872) (lf 102039) (lf 102039)) (node (lf 33484826840) (lf 11702187873300) (lf 33484826840) (lf 33484826840))) (node (node (lf 49100435) (lf 30107549742) (lf 49100435) (lf 49100435)) (node (lf 8740166173) (lf 8739901728136222) (lf 8740166173) (lf 8740166173)) (node (lf 48671) (lf 28363487270) (lf 48671) (lf 48671)) (node (lf 199957) (lf 16239836553252) (lf 199957) (lf 199957))) (node (node (lf 5299825683971458054) (lf 11565283686424) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 22317573) (lf 8949360573836332) (lf 22317573) (lf 22317573)) (node (lf 61198023) (lf 11425699351560) (lf 61198023) (lf 61198023)) (node (lf 211265) (lf 8177090820087850) (lf 211265) (lf 211265))))) (node (node (node (node (lf 99975) (lf 216399) (lf 16244131530800) (lf 99975)) (node (lf 14103629321) (lf 6415121007530008) (lf 14103629321) (lf 14103629321)) (node (lf 10890808841) (lf 7895478670761004) (lf 10890808841) (lf 10890808841)) (node (lf 61196969) (lf 15961199505416) (lf 61196969) (lf 61196969))) (node (node (lf 37558923) (lf 11222520970264) (lf 37558923) (lf 37558923)) (node (lf 31720818828) (lf 22560657436) (lf 31720818828) (lf 31720818828)) (node (lf 59089615) (lf 7472855764734010) (lf 59089615) (lf 59089615)) (node (lf 25579782202468) (lf 16236615333900) (lf 25579782202468) (lf 25579782202468))) (node (node (lf 77335) (lf 17063668123166) (lf 77335) (lf 77335)) (node (lf 25683650199) (lf 6766965536346142) (lf 25683650199) (lf 25683650199)) (node (lf 59093657) (lf 28356665356) (lf 59093657) (lf 59093657)) (node (lf 65661148) (lf 22858981418) (lf 65661148) (lf 65661148))) (node (node (lf 25677872783) (lf 13770116599866) (lf 25677872783) (lf 25677872783)) (node (lf 17062196767) (lf 14178781256744) (lf 17062196767) (lf 17062196767)) (node (lf 58987) (lf 55343152) (lf 58987) (lf 58987)) (node (lf 198949) (lf 11704606938150) (lf 198949) (lf 198949)))) (node (node (node (lf 18106885) (lf 207763) (lf 15969252575292) (lf 18106885)) (node (lf 31182900388) (lf 8948670694709272) (lf 31182900388) (lf 31182900388)) (node (lf 7614145052117128) (lf 15418152481838) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 62248619) (lf 9776968768524) (lf 62248619) (lf 62248619))) (node (node (lf 45423237) (lf 14594741413912) (lf 45423237) (lf 45423237)) (node (lf 5444222897855681574) (lf 14591636559900) (lf 5444222897855681574) (lf 5444222897855681574)) (node (lf 6128982939130169364) (lf 8950600208781376) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 33354359) (lf 16376747580430) (lf 33354359) (lf 33354359))) (node (node (lf 78361) (lf 17068646789160) (lf 78361) (lf 78361)) (node (lf 8739115545) (lf 13215362735134) (lf 8739115545) (lf 8739115545)) (node (lf 114397) (lf 28358762516) (lf 114397) (lf 114397)) (node (lf 33342017) (lf 26348652604) (lf 33342017) (lf 33342017))) (node (node (lf 59081377) (lf 15419385626688) (lf 59081377) (lf 59081377)) (node (lf 17480567059638) (lf 7472303592996904) (lf 17480567059638) (lf 17480567059638)) (node (lf 30724709) (lf 31999188024) (lf 30724709) (lf 30724709)) (node (lf 208171) (lf 16240104994854) (lf 208171) (lf 208171)))) (node (node (node (lf 10231303) (lf 199021) (lf 10231303) (lf 10231303)) (node (lf 16105367230114) (lf 8949632767390744) (lf 16105367230114) (lf 16105367230114)) (node (lf 11688645606020164) (lf 17072526508078) (lf 11688645606020164) (lf 11688645606020164)) (node (lf 122479) (lf 6907425731921932) (lf 122479) (lf 122479))) (node (node (lf 54861449) (lf 25007256604) (lf 54861449) (lf 54861449)) (node (lf 10774259678340642) (lf 14592978742300) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 6165082517612825622) (lf 8952250549977160) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 16271600185) (lf 13075775780878) (lf 16271600185) (lf 16271600185))) (node (node (lf 14863981684872) (lf 15419380383788) (lf 14863981684872) (lf 14863981684872)) (node (lf 25684698795) (lf 8949633572697118) (lf 25684698795) (lf 25684698795)) (node (lf 25475669) (lf 31733923948) (lf 25475669) (lf 25475669)) (node (lf 206089) (lf 6907841270010916) (lf 206089) (lf 206089))) (node (node (lf 45437605) (lf 15421668114516) (lf 45437605) (lf 45437605)) (node (lf 99006) (lf 13217241783340) (lf 99006) (lf 99006)) (node (lf 64342725) (lf 7328125834763272) (lf 64342725) (lf 64342725)) (node (lf 198969) (lf 16790399774762) (lf 198969) (lf 198969)))) (node (node (node (lf 4758337233296296964) (lf 214393) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 6588484109) (lf 8740313239693336) (lf 6588484109) (lf 6588484109)) (node (lf 32132402831) (lf 7473267544726582) (lf 32132402831) (lf 32132402831)) (node (lf 62771921) (lf 18805186572) (lf 62771921) (lf 62771921))) (node (node (lf 40708755) (lf 13423424854046) (lf 40708755) (lf 40708755)) (node (lf 64309909) (lf 14183076237340) (lf 64309909) (lf 64309909)) (node (lf 25473621) (lf 28355616776) (lf 25473621) (lf 25473621)) (node (lf 128635) (lf 14313536385044) (lf 128635) (lf 128635))) (node (node (lf 8194894349) (lf 34134096942) (lf 8194894349) (lf 8194894349)) (node (lf 97855) (lf 8951420279105566) (lf 97855) (lf 97855)) (node (lf 114335) (lf 16795915839526) (lf 114335) (lf 114335)) (node (lf 213273) (lf 22027464740) (lf 213273) (lf 213273))) (node (node (lf 31052353159) (lf 12802238986264) (lf 31052353159) (lf 31052353159)) (node (lf 15694935983236) (lf 7471891813004332) (lf 15694935983236) (lf 15694935983236)) (node (lf 62770855) (lf 8174200038640648) (lf 62770855) (lf 62770855)) (node (lf 220481) (lf 25517649968) (lf 220481) (lf 220481)))))) (node (node (node (node (node (lf 5637) (lf 213321) (lf 25517652016) (lf 5637)) (node (lf 15829951136902) (lf 15413589063704) (lf 15829951136902) (lf 15829951136902)) (node (lf 19172871) (lf 7261197895761964) (lf 19172871) (lf 19172871)) (node (lf 12674634408839208) (lf 8174474916549640) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 52761221) (lf 201607) (lf 52761221) (lf 52761221)) (node (lf 8199096845) (lf 11566088993820) (lf 8199096845) (lf 8199096845)) (node (lf 8389164117101710) (lf 8740317266225206) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 62511312) (lf 15961736372236) (lf 62511312) (lf 62511312))) (node (node (lf 3898878483) (lf 13216058474526) (lf 3898878483) (lf 3898878483)) (node (lf 32795871380) (lf 14596199980060) (lf 32795871380) (lf 32795871380)) (node (lf 31769177) (lf 14527762571272) (lf 31769177) (lf 31769177)) (node (lf 128747) (lf 22053675044) (lf 128747) (lf 128747))) (node (node (lf 5119330265992800268) (lf 14182432414774) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 8740695599) (lf 6415398032922664) (lf 8740695599) (lf 8740695599)) (node (lf 15491736383696) (lf 28364535850) (lf 15491736383696) (lf 15491736383696)) (node (lf 211229) (lf 13491047004196) (lf 211229) (lf 211229)))) (node (node (node (lf 99987) (lf 212309) (lf 14317562916914) (lf 99987)) (node (lf 14107824677) (lf 8737289582694424) (lf 14107824677) (lf 14107824677)) (node (lf 14114132489) (lf 8951422158153772) (lf 14114132489) (lf 14114132489)) (node (lf 33481396905) (lf 16236078462984) (lf 33481396905) (lf 33481396905))) (node (node (lf 44899979) (lf 21917359128) (lf 44899979) (lf 44899979)) (node (lf 6589009423) (lf 14178781253660) (lf 6589009423) (lf 6589009423)) (node (lf 115409) (lf 8951011720338490) (lf 115409) (lf 115409)) (node (lf 64349909) (lf 8316999649232908) (lf 64349909) (lf 64349909))) (node (node (lf 14433815) (lf 13423427475496) (lf 14433815) (lf 14433815)) (node (lf 16930540709030) (lf 6415396690745374) (lf 16930540709030) (lf 16930540709030)) (node (lf 48733) (lf 14522663851022) (lf 48733) (lf 48733)) (node (lf 33355375) (lf 25543343152) (lf 33355375) (lf 33355375))) (node (node (lf 7824008820894862) (lf 17067437518906) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 25954186935) (lf 6556822717099048) (lf 25954186935) (lf 25954186935)) (node (lf 120551) (lf 28366630962) (lf 120551) (lf 120551)) (node (lf 208165) (lf 15965226033190) (lf 208165) (lf 208165)))) (node (node (node (lf 39131781) (lf 218465) (lf 16795500060732) (lf 39131781)) (node (lf 7931189803) (lf 17475181239320) (lf 7931189803) (lf 7931189803)) (node (lf 104011) (lf 14594320924718) (lf 104011) (lf 104011)) (node (lf 61707947) (lf 10189285632012) (lf 61707947) (lf 61707947))) (node (node (lf 9505146761122822) (lf 17476664491032) (lf 9505146761122822) (lf 9505146761122822)) (node (lf 8737021485) (lf 24979725340) (lf 8737021485) (lf 8737021485)) (node (lf 8599858840176788) (lf 7895893671979072) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 66974455) (lf 8385307078052878) (lf 66974455) (lf 66974455))) (node (node (lf 9855475836790792) (lf 13424770706476) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 10985779033828392) (lf 6556821374921758) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 114379) (lf 14526155098132) (lf 114379) (lf 114379)) (node (lf 201607) (lf 15970877886544) (lf 201607) (lf 201607))) (node (node (lf 26147) (lf 14183106911304) (lf 26147) (lf 26147)) (node (lf 98881) (lf 7895065817026600) (lf 98881) (lf 98881)) (node (lf 28625445) (lf 31999188028) (lf 28625445) (lf 28625445)) (node (lf 198961) (lf 13079533871146) (lf 198961) (lf 198961)))) (node (node (node (lf 43851399) (lf 197999) (lf 43851399) (lf 43851399)) (node (lf 6588487205) (lf 8738938850148376) (lf 6588487205) (lf 6588487205)) (node (lf 106063) (lf 8738530559816758) (lf 106063) (lf 106063)) (node (lf 12886153763527726) (lf 11426239368204) (lf 12886153763527726) (lf 12886153763527726))) (node (node (lf 54870665) (lf 26894700572) (lf 54870665) (lf 54870665)) (node (lf 48064147) (lf 13768878748700) (lf 48064147) (lf 48064147)) (node (lf 111255) (lf 8741145121177678) (lf 111255) (lf 111255)) (node (lf 16271069753) (lf 16374323247118) (lf 16271069753) (lf 16271069753))) (node (node (lf 15481371) (lf 26220194862) (lf 15481371) (lf 15481371)) (node (lf 17205419664538) (lf 8950045889560606) (lf 17205419664538) (lf 17205419664538)) (node (lf 47645) (lf 28362962980) (lf 47645) (lf 47645)) (node (lf 206093) (lf 12254091698212) (lf 206093) (lf 206093))) (node (node (lf 60119717) (lf 17072537792608) (lf 60119717) (lf 60119717)) (node (lf 35395) (lf 17477865593900) (lf 35395) (lf 35395)) (node (lf 29151847) (lf 5851894024521736) (lf 29151847) (lf 29151847)) (node (lf 212283) (lf 16240641865770) (lf 212283) (lf 212283))))) (node (node (node (node (lf 69253) (lf 211277) (lf 31703726128) (lf 69253)) (node (lf 5513169417) (lf 6414433812757528) (lf 5513169417) (lf 5513169417)) (node (lf 52792967) (lf 8950047768608812) (lf 52792967) (lf 52792967)) (node (lf 65393383) (lf 14311925768200) (lf 65393383) (lf 65393383))) (node (node (lf 52777609) (lf 213375) (lf 52777609) (lf 52777609)) (node (lf 23264578189) (lf 13215362726940) (lf 23264578189) (lf 23264578189)) (node (lf 13040393801) (lf 8953897401511990) (lf 13040393801) (lf 13040393801)) (node (lf 30729779) (lf 15961736376332) (lf 30729779) (lf 30729779))) (node (node (lf 9716662359303172) (lf 14178131155998) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 8470687271) (lf 15421642156060) (lf 8470687271) (lf 8470687271)) (node (lf 31765017) (lf 14519710525452) (lf 31765017) (lf 31765017)) (node (lf 66975419) (lf 16239850215460) (lf 66975419) (lf 66975419))) (node (node (lf 10069198377858070) (lf 15419383005238) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 17062723119) (lf 7259822969346088) (lf 17062723119) (lf 17062723119)) (node (lf 15491735330976) (lf 15971283161130) (lf 15491735330976) (lf 15491735330976)) (node (lf 220445) (lf 16377276037156) (lf 220445) (lf 220445)))) (node (node (node (lf 5509637) (lf 210263) (lf 27938289720) (lf 5509637)) (node (lf 14105727497) (lf 6556133374842904) (lf 14105727497) (lf 14105727497)) (node (lf 5912387943877872648) (lf 12806265531438) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 28628523) (lf 8175849306094600) (lf 28628523) (lf 28628523))) (node (node (lf 7118946179815563) (lf 13425302336536) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 14911036943) (lf 17477328719900) (lf 14911036943) (lf 14911036943)) (node (lf 124627) (lf 8741142436823098) (lf 124627) (lf 124627)) (node (lf 127733) (lf 8319473550413836) (lf 127733) (lf 127733))) (node (node (lf 48050839) (lf 13216730873896) (lf 48050839) (lf 48050839)) (node (lf 8668436843023510) (lf 7259821627168798) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 42571) (lf 29967806478) (lf 42571) (lf 42571)) (node (lf 17557085609182) (lf 31985818672) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 30241275545) (lf 13769707917376) (lf 30241275545) (lf 30241275545)) (node (lf 34276212407) (lf 6768203829113896) (lf 34276212407) (lf 34276212407)) (node (lf 124651) (lf 16246163167282) (lf 124651) (lf 124651)) (node (lf 204071) (lf 14315952304166) (lf 204071) (lf 204071)))) (node (node (node (lf 51718789) (lf 202083) (lf 7331843934292030) (lf 51718789)) (node (lf 5372023466279846922) (lf 8738251655375896) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 16108059722890) (lf 14595394670638) (lf 16108059722890) (lf 16108059722890)) (node (lf 121579) (lf 21511561228) (lf 121579) (lf 121579))) (node (node (lf 54337159) (lf 26216517660) (lf 54337159) (lf 54337159)) (node (lf 10700453750265896) (lf 30089960476) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 61017) (lf 8952249476235328) (lf 61017) (lf 61017)) (node (lf 64874167) (lf 19073622030) (lf 64874167) (lf 64874167))) (node (node (lf 9857679021583368) (lf 13217242578988) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 8471737899) (lf 7893827524258846) (lf 8471737899) (lf 8471737899)) (node (lf 128723) (lf 16795911120916) (lf 128723) (lf 128723)) (node (lf 208131) (lf 11429459545124) (lf 208131) (lf 208131))) (node (node (lf 91811) (lf 17481641819208) (lf 91811) (lf 91811)) (node (lf 17071673) (lf 7895890450753576) (lf 17071673) (lf 17071673)) (node (lf 62247653) (lf 9638992943112) (lf 62247653) (lf 62247653)) (node (lf 208177) (lf 16240641859626) (lf 208177) (lf 208177)))) (node (node (node (lf 6977933276680327) (lf 199029) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 8199099941) (lf 8739488605966360) (lf 8199099941) (lf 8199099941)) (node (lf 14918913551) (lf 7894517940256822) (lf 14918913551) (lf 14918913551)) (node (lf 62770895) (lf 11701117277196) (lf 62770895) (lf 62770895))) (node (node (lf 27959303308) (lf 28505319452) (lf 27959303308) (lf 27959303308)) (node (lf 63792787) (lf 17479744648220) (lf 63792787) (lf 63792787)) (node (lf 114375) (lf 8952252160589908) (lf 114375) (lf 114375)) (node (lf 33484559065) (lf 5992633124538388) (lf 33484559065) (lf 33484559065))) (node (node (lf 41760403) (lf 26894700590) (lf 41760403) (lf 41760403)) (node (lf 8740173357) (lf 8950595645378590) (lf 8740173357) (lf 8740173357)) (node (lf 49759) (lf 28363481126) (lf 49759) (lf 49759)) (node (lf 208143) (lf 13491046998052) (lf 208143) (lf 208143))) (node (node (lf 5298136284355380230) (lf 17488075881592) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 104131) (lf 7471616935095340) (lf 104131) (lf 104131)) (node (lf 27037223) (lf 7329637663262728) (lf 27037223) (lf 27037223)) (node (lf 203069) (lf 7331841249937450) (lf 203069) (lf 203069))))) (node (node (node (node (lf 99973) (lf 210255) (lf 16380765699120) (lf 99973)) (node (lf 14105727527) (lf 8736602387921944) (lf 14105727527) (lf 14105727527)) (node (lf 102985) (lf 8739491290320940) (lf 102985) (lf 102985)) (node (lf 33481412265) (lf 7330599735944200) (lf 33481412265) (lf 33481412265))) (node (node (lf 3938827) (lf 221567) (lf 3938827) (lf 3938827)) (node (lf 23264315532) (lf 17063668104220) (lf 23264315532) (lf 23264315532)) (node (lf 54894281) (lf 7894518477127738) (lf 54894281) (lf 54894281)) (node (lf 8813030826419378) (lf 13487825778700) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 55915157) (lf 15419376713758) (lf 55915157) (lf 55915157)) (node (lf 5588619149531696150) (lf 17484844941340) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 56994457) (lf 15346491738124) (lf 56994457) (lf 56994457)) (node (lf 64346845) (lf 13079022697510) (lf 64346845) (lf 64346845))) (node (node (lf 21650814607) (lf 17480967322678) (lf 21650814607) (lf 21650814607)) (node (lf 17062196791) (lf 8948672842192936) (lf 17062196791) (lf 17062196791)) (node (lf 51747) (lf 28366627888) (lf 51747) (lf 51747)) (node (lf 217375) (lf 8317827504185380) (lf 217375) (lf 217375)))) (node (node (node (lf 9705989) (lf 212315) (lf 16383181627448) (lf 9705989)) (node (lf 31317118601) (lf 7470927055968280) (lf 31317118601) (lf 31317118601)) (node (lf 31325522569) (lf 17066889341998) (lf 31325522569) (lf 31325522569)) (node (lf 62773995) (lf 8388192490790920) (lf 62773995) (lf 62773995))) (node (node (lf 11811341) (lf 13770107686936) (lf 11811341) (lf 11811341)) (node (lf 14910508559) (lf 13217241782300) (lf 14910508559) (lf 14910508559)) (node (lf 6128983214411523140) (lf 7472856570040384) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 125669) (lf 21512085518) (lf 125669) (lf 125669))) (node (node (lf 48053911) (lf 15415754145832) (lf 48053911) (lf 48053911)) (node (lf 7664849433) (lf 8948671500015646) (lf 7664849433) (lf 7664849433)) (node (lf 38427) (lf 14521860114452) (lf 38427) (lf 38427)) (node (lf 8989227831901374) (lf 31180509240) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 50676377) (lf 14594341644352) (lf 50676377) (lf 50676377)) (node (lf 34275686047) (lf 8738528680768552) (lf 34275686047) (lf 34275686047)) (node (lf 100003) (lf 28369779768) (lf 100003) (lf 100003)) (node (lf 199979) (lf 13491315439654) (lf 199979) (lf 199979)))) (node (node (node (lf 6033927) (lf 202089) (lf 6033927) (lf 6033927)) (node (lf 31590275755) (lf 7471889128649752) (lf 31590275755) (lf 31590275755)) (node (lf 21269005) (lf 15421642156078) (lf 21269005) (lf 21269005)) (node (lf 62245549) (lf 11288797267980) (lf 62245549) (lf 62245549))) (node (node (lf 42278541) (lf 51141660) (lf 42278541) (lf 42278541)) (node (lf 20899323729960) (lf 13218583964700) (lf 20899323729960) (lf 20899323729960)) (node (lf 48711) (lf 8740319682144328) (lf 48711) (lf 48711)) (node (lf 8953906156129462) (lf 19074674702) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 11015690987656) (lf 14591657289772) (lf 11015690987656) (lf 11015690987656)) (node (lf 5660817894048293930) (lf 7471889933956126) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 128667) (lf 41985592) (lf 128667) (lf 128667)) (node (lf 198921) (lf 11704337454116) (lf 198921) (lf 198921))) (node (node (lf 5263725831013024772) (lf 17070130262094) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 17070641) (lf 8952246255009832) (lf 17070641) (lf 17070641)) (node (lf 64346853) (lf 8313150821636104) (lf 64346853) (lf 64346853)) (node (lf 210231) (lf 13079533875242) (lf 210231) (lf 210231)))) (node (node (node (lf 9808654857) (lf 203659) (lf 9808654857) (lf 9808654857)) (node (lf 14645746219) (lf 8739900922829848) (lf 14645746219) (lf 14645746219)) (node (lf 6020685853485730830) (lf 7895067696074806) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 17486886587598) (lf 8174475453420556) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 13380115) (lf 33337176092) (lf 13380115) (lf 13380115)) (node (lf 47008405) (lf 15418957791260) (lf 47008405) (lf 47008405)) (node (lf 126615) (lf 28361953288) (lf 126615) (lf 126615)) (node (lf 17144231350488) (lf 11702191019028) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 49100427) (lf 30115938350) (lf 49100427) (lf 49100427)) (node (lf 11122667829090332) (lf 8951007962242078) (lf 11122667829090332) (lf 11122667829090332)) (node (lf 115423) (lf 14526159816742) (lf 115423) (lf 115423)) (node (lf 202005) (lf 16377276031012) (lf 202005) (lf 202005))) (node (node (lf 24606232199) (lf 11840162641944) (lf 24606232199) (lf 24606232199)) (node (lf 5840189336398889988) (lf 6768204365984812) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 61197991) (lf 11425701448712) (lf 61197991) (lf 61197991)) (node (lf 213313) (lf 23906509872) (lf 213313) (lf 213313))))) (node (node (node (node (lf 75403) (lf 218447) (lf 15970863194160) (lf 75403)) (node (lf 7663276581) (lf 6555858496933912) (lf 7663276581) (lf 7663276581)) (node (lf 14112034313) (lf 8739903607184428) (lf 14112034313) (lf 14112034313)) (node (lf 33481411241) (lf 16785836371976) (lf 33481411241) (lf 33481411241))) (node (node (lf 40704651) (lf 13421544225816) (lf 40704651) (lf 40704651)) (node (lf 6589011495) (lf 12529507520540) (lf 6589011495) (lf 6589011495)) (node (lf 107215) (lf 7895068232945722) (lf 107215) (lf 107215)) (node (lf 25579378755668) (lf 16374054811660) (lf 25579378755668) (lf 25579378755668))) (node (node (lf 6565395) (lf 17068644167710) (lf 6565395) (lf 6565395)) (node (lf 33201942195) (lf 7892865451577374) (lf 33201942195) (lf 33201942195)) (node (lf 65385161) (lf 29967278092) (lf 65385161) (lf 65385161)) (node (lf 65657052) (lf 22858987562) (lf 65657052) (lf 65657052))) (node (node (lf 25677344399) (lf 14182433463354) (lf 25677344399) (lf 25677344399)) (node (lf 8470158879) (lf 14591099690024) (lf 8470158879) (lf 8470158879)) (node (lf 6381115388755739682) (lf 58488880) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 199973) (lf 12254360133670) (lf 199973) (lf 199973)))) (node (node (node (lf 37032581) (lf 211297) (lf 16244131530812) (lf 37032581)) (node (lf 15965644998792) (lf 12527360039960) (lf 15965644998792) (lf 15965644998792)) (node (lf 8177095005538440) (lf 17067426214958) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 65920747) (lf 9776971914252) (lf 65920747) (lf 65920747))) (node (node (lf 23122482308) (lf 15415080173592) (lf 23122482308) (lf 23122482308)) (node (lf 5444222897855681550) (lf 15416273426460) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 32939281045) (lf 7473268886903872) (lf 32939281045) (lf 32939281045)) (node (lf 31780407) (lf 5992632319232014) (lf 31780407) (lf 31780407))) (node (node (lf 3361483273) (lf 17477338463272) (lf 3361483273) (lf 3361483273)) (node (lf 16257413673) (lf 13765120646174) (lf 16257413673) (lf 16257413673)) (node (lf 113363) (lf 14523739169812) (lf 113363) (lf 113363)) (node (lf 31769153) (lf 31180509244) (lf 31769153) (lf 31769153))) (node (node (lf 15418974878872) (lf 17068242825280) (lf 15418974878872) (lf 15418974878872)) (node (lf 8950050334534814) (lf 7894516061208616) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 27576901) (lf 28371355708) (lf 27576901) (lf 27576901)) (node (lf 210223) (lf 16377544472614) (lf 210223) (lf 210223)))) (node (node (node (lf 18619911) (lf 200045) (lf 18619911) (lf 18619911)) (node (lf 16103487915146) (lf 7050088977301528) (lf 16103487915146) (lf 16103487915146)) (node (lf 11687544482203660) (lf 17484844941358) (lf 11687544482203660) (lf 11687544482203660)) (node (lf 17074789935) (lf 7329638200133644) (lf 17074789935) (lf 17074789935))) (node (node (lf 54870671) (lf 26221245468) (lf 54870671) (lf 54870671)) (node (lf 10774259140674578) (lf 15417615608860) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 111315) (lf 8953899817431112) (lf 111315) (lf 111315)) (node (lf 31780409) (lf 13488094214158) (lf 31780409) (lf 31780409))) (node (node (lf 14864921996424) (lf 17065558470700) (lf 14864921996424) (lf 14864921996424)) (node (lf 25684694683) (lf 7050089782607902) (lf 25684694683) (lf 25684694683)) (node (lf 49757) (lf 14522669618212) (lf 49757) (lf 49757)) (node (lf 208137) (lf 7330053738222628) (lf 208137) (lf 208137))) (node (node (lf 23264053893) (lf 17070927179860) (lf 23264053893) (lf 23264053893)) (node (lf 50691232) (lf 13766999694380) (lf 50691232) (lf 50691232)) (node (lf 64342693) (lf 7328538151626760) (lf 64342693) (lf 64342693)) (node (lf 201017) (lf 13079533877290) (lf 201017) (lf 201017)))) (node (node (node (lf 40178311) (lf 215971) (lf 40178311) (lf 40178311)) (node (lf 14642600485) (lf 8951419473799192) (lf 14642600485) (lf 14642600485)) (node (lf 8389164252632262) (lf 7895480012938294) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 62247633) (lf 18806235148) (lf 62247633) (lf 62247633))) (node (node (lf 47000211) (lf 26213899294) (lf 47000211) (lf 47000211)) (node (lf 46745748) (lf 14595394670620) (lf 46745748) (lf 46745748)) (node (lf 23374409) (lf 14523736024072) (lf 23374409) (lf 23374409)) (node (lf 33355371) (lf 13488899520532) (lf 33355371) (lf 33355371))) (node (node (lf 9996488740972556) (lf 34142485550) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 8740697655) (lf 8741138678726686) (lf 8740697655) (lf 8740697655)) (node (lf 115297) (lf 28364529706) (lf 115297) (lf 115297)) (node (lf 214297) (lf 13078728568868) (lf 214297) (lf 214297))) (node (node (lf 12529537205382) (lf 13214557419544) (lf 12529537205382) (lf 12529537205382)) (node (lf 8036632260609156) (lf 7894104281216044) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 64868007) (lf 11700577260552) (lf 64868007) (lf 64868007)) (node (lf 222127) (lf 26324529200) (lf 222127) (lf 222127)))))) (node (node (node (node (node (lf 5639) (lf 214345) (lf 26324531248) (lf 5639)) (node (lf 86569) (lf 17062862796824) (lf 86569) (lf 86569)) (node (lf 5876288089845695494) (lf 7472304129867820) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 12673603213496360) (lf 18268315656) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 22722974341) (lf 213919) (lf 22722974341) (lf 22722974341)) (node (lf 14645746213) (lf 11840967949340) (lf 14645746213) (lf 14645746213)) (node (lf 107089) (lf 8951423500331062) (lf 107089) (lf 107089)) (node (lf 62509264) (lf 16236615327756) (lf 62509264) (lf 62509264))) (node (node (lf 3898878469) (lf 13426109218846) (lf 3898878469) (lf 3898878469)) (node (lf 64047252) (lf 15420836846620) (lf 64047252) (lf 64047252)) (node (lf 25473561) (lf 15352396292104) (lf 25473561) (lf 25473561)) (node (lf 128699) (lf 22053681188) (lf 128699) (lf 128699))) (node (node (lf 9998691925764108) (lf 14592999467062) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 8740695583) (lf 6556135522326568) (lf 8740695583) (lf 8740695583)) (node (lf 7931769028452512) (lf 29975148586) (lf 7931769028452512) (lf 7931769028452512)) (node (lf 212253) (lf 14315683870756) (lf 212253) (lf 212253)))) (node (node (node (lf 6836920372497540) (lf 214357) (lf 16241715607602) (lf 6836920372497540)) (node (lf 14103628297) (lf 8948395816800280) (lf 14103628297) (lf 14103628297)) (node (lf 5912387943877872708) (lf 8741140557774892) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 8741766846058664) (lf 16373517940744) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 53288587) (lf 26212326424) (lf 53288587) (lf 53288587)) (node (lf 14911036967) (lf 14591099686940) (lf 14911036967) (lf 14911036967)) (node (lf 43603) (lf 7895892866672698) (lf 43603) (lf 43603)) (node (lf 125683) (lf 8177086793555980) (lf 125683) (lf 125683))) (node (node (lf 40185491) (lf 22591331368) (lf 40185491) (lf 40185491)) (node (lf 16930540709014) (lf 6556134180149278) (lf 16930540709014) (lf 16930540709014)) (node (lf 47691) (lf 19080699918) (lf 47691) (lf 47691)) (node (lf 33349183) (lf 26348652592) (lf 33349183) (lf 33349183))) (node (node (lf 7824008685366414) (lf 17068651507770) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 25954186911) (lf 6767928951204904) (lf 25954186911) (lf 25954186911)) (node (lf 124647) (lf 28366633010) (lf 124647) (lf 124647)) (node (lf 197927) (lf 16377544466470) (lf 197927) (lf 197927)))) (node (node (node (lf 43326085) (lf 220075) (lf 16248963387452) (lf 43326085)) (node (lf 14376787499) (lf 6767926803721240) (lf 14376787499) (lf 14376787499)) (node (lf 40523) (lf 15418957791278) (lf 40523) (lf 40523)) (node (lf 8812479994762410) (lf 10189288777740) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 41754251) (lf 17480959458328) (lf 41754251) (lf 41754251)) (node (lf 8737021481) (lf 25786604572) (lf 8737021481) (lf 8737021481)) (node (lf 8600133718083732) (lf 8740318608402496) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 65400551) (lf 11701382566926) (lf 65400551) (lf 65400551))) (node (node (lf 9857674860046344) (lf 13425307579436) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 10985779033821208) (lf 6767927609027614) (lf 10985779033821208) (lf 10985779033821208)) (node (lf 128735) (lf 14527765717012) (lf 128735) (lf 128735)) (node (lf 203659) (lf 16798732839016) (lf 203659) (lf 203659))) (node (node (lf 84643) (lf 14595423774792) (lf 84643) (lf 84643)) (node (lf 8740698673) (lf 8950596987555880) (lf 8740698673) (lf 8740698673)) (node (lf 30722629) (lf 32804497468) (lf 30722629) (lf 30722629)) (node (lf 201009) (lf 13491852304426) (lf 201009) (lf 201009)))) (node (node (node (lf 52240007) (lf 205711) (lf 52240007) (lf 52240007)) (node (lf 8200149547) (lf 8950045084254232) (lf 8200149547) (lf 8200149547)) (node (lf 10892383815) (lf 8949636793922614) (lf 10892383815) (lf 10892383815)) (node (lf 66969323) (lf 8385306809617420) (lf 66969323) (lf 66969323))) (node (node (lf 21512132744) (lf 27669317148) (lf 21512132744) (lf 21512132744)) (node (lf 63794867) (lf 14181197181980) (lf 63794867) (lf 63794867)) (node (lf 108231) (lf 8952251355283534) (lf 108231) (lf 108231)) (node (lf 31773241) (lf 8386956345506830) (lf 31773241) (lf 31773241))) (node (node (lf 8140307) (lf 26221245486) (lf 8140307) (lf 8140307)) (node (lf 17205419660442) (lf 7472852006637598) (lf 17205419660442) (lf 17205419660442)) (node (lf 59095765) (lf 29973575716) (lf 59095765) (lf 59095765)) (node (lf 197903) (lf 22026412068) (lf 197903) (lf 197903))) (node (node (lf 8033879178167428) (lf 17072546181216) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 36419) (lf 6556823253969964) (lf 36419) (lf 36419)) (node (lf 27577895) (lf 5992631513925640) (lf 27577895) (lf 27577895)) (node (lf 219451) (lf 16378081343530) (lf 219451) (lf 219451))))) (node (node (node (node (lf 71301) (lf 212301) (lf 31972685872) (lf 71301)) (node (lf 14103629349) (lf 6555171302161432) (lf 14103629349) (lf 14103629349)) (node (lf 60661447) (lf 7261747651579948) (lf 60661447) (lf 60661447)) (node (lf 61198025) (lf 15961199501320) (lf 61198025) (lf 61198025))) (node (node (lf 27022144137) (lf 215423) (lf 27022144137) (lf 27022144137)) (node (lf 31855040165) (lf 13765120637980) (lf 31855040165) (lf 31855040165)) (node (lf 25469513) (lf 7050093540704314) (lf 25469513) (lf 25469513)) (node (lf 64875251) (lf 16236615331852) (lf 64875251) (lf 64875251))) (node (node (lf 40184467) (lf 14182426123294) (lf 40184467) (lf 40184467)) (node (lf 5586648824694721558) (lf 17070915889180) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 59093717) (lf 15344344246284) (lf 59093717) (lf 59093717)) (node (lf 65922747) (lf 22322110502) (lf 65922747) (lf 65922747))) (node (node (lf 10069198377858062) (lf 17066900647990) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 17062723103) (lf 7470929203451944) (lf 17062723103) (lf 17062723103)) (node (lf 52837) (lf 16246161070122) (lf 52837) (lf 52837)) (node (lf 210207) (lf 16789594470436) (lf 210207) (lf 210207)))) (node (node (node (lf 9703941) (lf 214359) (lf 31165806648) (lf 9703941)) (node (lf 14107824649) (lf 6767239608948760) (lf 14107824649) (lf 14107824649)) (node (lf 5912387943877871624) (lf 13218583964718) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 29152843) (lf 7331836686534664) (lf 29152843) (lf 29152843))) (node (node (lf 72205) (lf 13216056901656) (lf 72205) (lf 72205)) (node (lf 6319525391) (lf 23097530396) (lf 6319525391) (lf 6319525391)) (node (lf 108179) (lf 8952248670928954) (lf 108179) (lf 108179)) (node (lf 65399525) (lf 8600948529221644) (lf 65399525) (lf 65399525))) (node (node (lf 41758355) (lf 13426111840296) (lf 41758355) (lf 41758355)) (node (lf 8739122729) (lf 7470927861274654) (lf 8739122729) (lf 8739122729)) (node (lf 63059) (lf 28357195790) (lf 63059) (lf 63059)) (node (lf 17557085600958) (lf 41973816) (lf 17557085600958) (lf 17557085600958))) (node (node (lf 50676383) (lf 13770118172736) (lf 50676383) (lf 50676383)) (node (lf 34276212383) (lf 7049678807921704) (lf 34276212383) (lf 34276212383)) (node (lf 120515) (lf 16383602121778) (lf 120515) (lf 120515)) (node (lf 207143) (lf 15965226037286) (lf 207143) (lf 207143)))) (node (node (node (lf 51726981) (lf 209251) (lf 8176268870715454) (lf 51726981)) (node (lf 5372024290913567754) (lf 8949357889481752) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 19696141) (lf 17481623703598) (lf 19696141) (lf 19696141)) (node (lf 62248621) (lf 21511567372) (lf 62248621) (lf 62248621))) (node (node (lf 54345359) (lf 23128201244) (lf 54345359) (lf 54345359)) (node (lf 20897309677608) (lf 33317477404) (lf 20897309677608) (lf 20897309677608)) (node (lf 45591) (lf 8953898743689280) (lf 45591) (lf 45591)) (node (lf 66973415) (lf 19074670606) (lf 66973415) (lf 66973415))) (node (node (lf 9857679021582344) (lf 13426112888876) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 8202774059) (lf 8738252460682270) (lf 8202774059) (lf 8202774059)) (node (lf 108187) (lf 28364587050) (lf 108187) (lf 108187)) (node (lf 209815) (lf 11429460593700) (lf 209815) (lf 209815))) (node (node (lf 84517) (lf 14596229081166) (lf 84517) (lf 84517)) (node (lf 17071665) (lf 8740315387177000) (lf 17071665) (lf 17071665)) (node (lf 64344805) (lf 9638995040264) (lf 64344805) (lf 64344805)) (node (lf 197939) (lf 16378081337386) (lf 197939) (lf 197939)))) (node (node (node (lf 70153) (lf 200053) (lf 70153) (lf 70153)) (node (lf 6051088909) (lf 8950594840072216) (lf 6051088909) (lf 6051088909)) (node (lf 6020685853485732934) (lf 8738942876680246) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 66969295) (lf 6696731814679564) (lf 66969295) (lf 66969295))) (node (node (lf 27959303304) (lf 30107549724) (lf 27959303304) (lf 27959303304)) (node (lf 25146779283) (lf 13769684058140) (lf 25146779283) (lf 25146779283)) (node (lf 114327) (lf 8953901428043860) (lf 114327) (lf 114327)) (node (lf 17144231350488) (lf 11289874155540) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 41760395) (lf 27700010030) (lf 41760395) (lf 41760395)) (node (lf 8740173341) (lf 7473264323501086) (lf 8740173341) (lf 8740173341)) (node (lf 48719) (lf 14523743888422) (lf 48719) (lf 48719)) (node (lf 210195) (lf 14315683864612) (lf 210195) (lf 210195))) (node (node (lf 5299825684777029154) (lf 17488084270200) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 100933) (lf 7893829403307052) (lf 100933) (lf 100933)) (node (lf 62771943) (lf 8174062599686152) (lf 62771943) (lf 62771943)) (node (lf 207165) (lf 8176266186360874) (lf 207165) (lf 207165))))) (node (node (node (node (lf 71303) (lf 213327) (lf 14319978842160) (lf 71303)) (node (lf 7661178377) (lf 8947708622027800) (lf 7661178377) (lf 7661178377)) (node (lf 14112034373) (lf 8950597524426796) (lf 14112034373) (lf 14112034373)) (node (lf 65393381) (lf 18269368328) (lf 65393381) (lf 65393381))) (node (node (lf 11278859) (lf 209281) (lf 11278859) (lf 11278859)) (node (lf 31720821924) (lf 17475986537500) (lf 31720821924) (lf 31720821924)) (node (lf 54894281) (lf 8738943413551162) (lf 54894281) (lf 54894281)) (node (lf 125557) (lf 14312462645260) (lf 125557) (lf 125557))) (node (node (lf 55913093) (lf 17063668106782) (lf 55913093) (lf 55913093)) (node (lf 5588619561984085014) (lf 17488066179100) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 59093705) (lf 14522663326732) (lf 59093705) (lf 59093705)) (node (lf 33618516188) (lf 14315973287974) (lf 33618516188) (lf 33618516188))) (node (node (lf 25677872795) (lf 13219146793018) (lf 25677872795) (lf 25677872795)) (node (lf 8471207455) (lf 13216704912424) (lf 8471207455) (lf 8471207455)) (node (lf 54887) (lf 55341104) (lf 54887) (lf 54887)) (node (lf 218399) (lf 8319476771639332) (lf 218399) (lf 218399)))) (node (node (node (lf 9710085) (lf 215387) (lf 16243326221372) (lf 9710085)) (node (lf 31317117577) (lf 7893139524179992) (lf 31317117577) (lf 31317117577)) (node (lf 31327621769) (lf 17479207775278) (lf 31327621769) (lf 31327621769)) (node (lf 65919723) (lf 8599298724896776) (lf 65919723) (lf 65919723))) (node (node (lf 9432439138292740) (lf 14178129583128) (lf 9432439138292740) (lf 9432439138292740)) (node (lf 14914706959) (lf 13766999693340) (lf 14914706959) (lf 14914706959)) (node (lf 6128138514200037396) (lf 7895069038252096) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 125653) (lf 21512091662) (lf 125653) (lf 125653))) (node (node (lf 48049799) (lf 15419379335208) (lf 48049799) (lf 48049799)) (node (lf 16255315497) (lf 12528165346334) (lf 16255315497) (lf 16255315497)) (node (lf 63003) (lf 14522128550932) (lf 63003) (lf 63003)) (node (lf 33354337) (lf 32791128120) (lf 33354337) (lf 33354337))) (node (node (lf 59064985) (lf 14594751899712) (lf 59064985) (lf 59064985)) (node (lf 34275683999) (lf 7050091124785192) (lf 34275683999) (lf 34275683999)) (node (lf 8530729332999330) (lf 31193878584) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 203051) (lf 14315952306214) (lf 203051) (lf 203051)))) (node (node (node (lf 10228231) (lf 207209) (lf 10228231) (lf 10228231)) (node (lf 31590274699) (lf 7894101596861464) (lf 31590274699) (lf 31590274699)) (node (lf 28615181) (lf 17070915889198) (lf 28615181) (lf 28615181)) (node (lf 121517) (lf 11288800413708) (lf 121517) (lf 121517))) (node (node (lf 54861453) (lf 24470383644) (lf 54861453) (lf 54861453)) (node (lf 91699) (lf 13768341875740) (lf 91699) (lf 91699)) (node (lf 36375) (lf 8951425916250184) (lf 36375) (lf 36375)) (node (lf 127609) (lf 13075775778830) (lf 127609) (lf 127609))) (node (node (lf 7610840062175368) (lf 14594746656812) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 5660817894048293914) (lf 7894102402167838) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 8811378329097370) (lf 58540092) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 200969) (lf 11704338502692) (lf 200969) (lf 200969))) (node (node (lf 10280713976038404) (lf 17482447125582) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 17068593) (lf 8953895522463784) (lf 17068593) (lf 17068593)) (node (lf 62245573) (lf 9776433994760) (lf 62245573) (lf 62245573)) (node (lf 214327) (lf 14316489175082) (lf 214327) (lf 214327)))) (node (node (node (lf 9291426234108932) (lf 211321) (lf 9291426234108932) (lf 9291426234108932)) (node (lf 14641550861) (lf 8951007156935704) (lf 14641550861) (lf 14641550861)) (node (lf 6020685853350202382) (lf 8739492632498230) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 62773993) (lf 8315212942824460) (lf 62773993) (lf 62773993))) (node (node (lf 13383187) (lf 34142485532) (lf 13383187) (lf 13383187)) (node (lf 64317093) (lf 17068231524380) (lf 64317093) (lf 64317093)) (node (lf 8670640303869078) (lf 14522125405192) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 33484820696) (lf 19879976980) (lf 33484820696) (lf 33484820696))) (node (node (lf 12803069781130) (lf 33328787502) (lf 12803069781130) (lf 12803069781130)) (node (lf 21723960603692) (lf 7895889108576286) (lf 21723960603692) (lf 21723960603692)) (node (lf 114383) (lf 15971282112550) (lf 114383) (lf 114383)) (node (lf 206101) (lf 16789594464292) (lf 206101) (lf 206101))) (node (node (lf 31052354215) (lf 20413167640) (lf 31052354215) (lf 31052354215)) (node (lf 15696547384002) (lf 7049679344792620) (lf 15696547384002) (lf 15696547384002)) (node (lf 64872167) (lf 11425702497288) (lf 64872167) (lf 64872167)) (node (lf 215361) (lf 16379155080240) (lf 215361) (lf 215361))))) (node (node (node (node (lf 83595) (lf 221519) (lf 16245742149680) (lf 83595)) (node (lf 6587435529) (lf 6766964731039768) (lf 6587435529) (lf 6587435529)) (node (lf 14114132549) (lf 8951009841290284) (lf 14114132549) (lf 14114132549)) (node (lf 65393353) (lf 13487288907784) (lf 65393353) (lf 65393353))) (node (node (lf 44898955) (lf 13422886408216) (lf 44898955) (lf 44898955)) (node (lf 8468586027) (lf 12804386476060) (lf 8468586027) (lf 8468586027)) (node (lf 59089609) (lf 8950599403475002) (lf 59089609) (lf 59089609)) (node (lf 25579782195284) (lf 16786373244940) (lf 25579782195284) (lf 25579782195284))) (node (node (lf 8139287) (lf 17476666063902) (lf 8139287) (lf 8139287)) (node (lf 25683644055) (lf 8737290388000798) (lf 25683644055) (lf 25683644055)) (node (lf 56988313) (lf 28356671500) (lf 56988313) (lf 56988313)) (node (lf 33618516188) (lf 16240655521834) (lf 33618516188) (lf 33618516188))) (node (node (lf 7821947101064334) (lf 14594750326842) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 17062194735) (lf 15415736556584) (lf 17062194735) (lf 17062194735)) (node (lf 120549) (lf 28374507568) (lf 120549) (lf 120549)) (node (lf 202021) (lf 22294847526) (lf 202021) (lf 202021)))) (node (node (node (lf 39129733) (lf 213345) (lf 16381571008572) (lf 39129733)) (node (lf 31182900360) (lf 14588952206360) (lf 31182900360) (lf 31182900360)) (node (lf 8177644761352328) (lf 17479744648238) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 62772939) (lf 8383657542163468) (lf 62772939) (lf 62772939))) (node (node (lf 73231) (lf 15419375140888) (lf 73231) (lf 73231)) (node (lf 5444222897855679502) (lf 17065547159580) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 8600134121530564) (lf 7895481355115584) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 33353319) (lf 11289065703438) (lf 33353319) (lf 33353319))) (node (node (lf 7656975893) (lf 23128202284) (lf 7656975893) (lf 7656975893)) (node (lf 16257413657) (lf 14589757512734) (lf 16257413657) (lf 16257413657)) (node (lf 113355) (lf 28358766612) (lf 113355) (lf 113355)) (node (lf 51571114048) (lf 31717382204) (lf 51571114048) (lf 51571114048))) (node (node (lf 18979) (lf 17068653080640) (lf 18979) (lf 18979)) (node (lf 17480567059614) (lf 8738940997632040) (lf 17480567059614) (lf 17480567059614)) (node (lf 27576869) (lf 31193878588) (lf 27576869) (lf 27576869)) (node (lf 215343) (lf 8386959566732326) (lf 215343) (lf 215343)))) (node (node (node (lf 37556871) (lf 203117) (lf 37556871) (lf 37556871)) (node (lf 8245948021818506) (lf 7261195211407384) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 11688643993831436) (lf 17488066179118) (lf 11688643993831436) (lf 11688643993831436)) (node (lf 12886153764588590) (lf 8174063136557068) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 42277513) (lf 25812566044) (lf 42277513) (lf 42277513)) (node (lf 10774259677545490) (lf 17066889341980) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 114393) (lf 7895895551027278) (lf 114393) (lf 114393)) (node (lf 16271594041) (lf 14312731080718) (lf 16271594041) (lf 16271594041))) (node (node (lf 14864921995400) (lf 17068647837740) (lf 14864921995400) (lf 14864921995400)) (node (lf 33738815147) (lf 7472302250819614) (lf 33738815147) (lf 33738815147)) (node (lf 25475613) (lf 15347303339044) (lf 25475613) (lf 25475613)) (node (lf 198925) (lf 8174478674646052) (lf 198925) (lf 198925))) (node (node (lf 44386949) (lf 17070935568468) (lf 44386949) (lf 44386949)) (node (lf 50691232) (lf 14591636560940) (lf 50691232) (lf 50691232)) (node (lf 60132005) (lf 21510516744) (lf 60132005) (lf 60132005)) (node (lf 205113) (lf 13491852310570) (lf 205113) (lf 205113)))) (node (node (node (lf 44372615) (lf 219513) (lf 44372615) (lf 44372615)) (node (lf 8200149517) (lf 8741137873420312) (lf 8200149517) (lf 8200149517)) (node (lf 7825252091006094) (lf 8739904949361718) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 32005804240) (lf 13075507339276) (lf 32005804240) (lf 32005804240))) (node (node (lf 47001235) (lf 12528863702046) (lf 47001235) (lf 47001235)) (node (lf 64054436) (lf 15420031537180) (lf 64054436) (lf 64054436)) (node (lf 31765077) (lf 28355620872) (lf 31765077) (lf 31765077)) (node (lf 33355323) (lf 16237689075732) (lf 33355323) (lf 33355323))) (node (node (lf 9998687764228108) (lf 13425310200886) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 8740697647) (lf 8952244912832542) (lf 8740697647) (lf 8740697647)) (node (lf 12391577405141072) (lf 29975142442) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 217369) (lf 14315683868708) (lf 217369) (lf 217369))) (node (node (lf 15829951401634) (lf 13764315330584) (lf 15829951401634) (lf 15829951401634)) (node (lf 15696546595972) (lf 8738529217639468) (lf 15696546595972) (lf 15696546595972)) (node (lf 60657319) (lf 11700580406280) (lf 60657319) (lf 60657319)) (node (lf 204101) (lf 27938287664) (lf 204101) (lf 204101)))))) (node (node (node (node (node (lf 9739) (lf 216393) (lf 27938289712) (lf 9739)) (node (lf 6587436581) (lf 17475181230104) (lf 6587436581) (lf 6587436581)) (node (lf 54366919) (lf 7894516598079532) (lf 54366919) (lf 54366919)) (node (lf 12674634408824872) (lf 18269364232) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 44380809) (lf 210303) (lf 44380809) (lf 44380809)) (node (lf 14641547789) (lf 21218475036) (lf 14641547789) (lf 14641547789)) (node (lf 21274185) (lf 8741141899952182) (lf 21274185) (lf 21274185)) (node (lf 61984976) (lf 16786373238796) (lf 61984976) (lf 61984976))) (node (node (lf 11416121877) (lf 13765814292510) (lf 11416121877) (lf 11416121877)) (node (lf 93751) (lf 17070110579740) (lf 93751) (lf 93751)) (node (lf 31765065) (lf 16246152157192) (lf 31765065) (lf 31765065)) (node (lf 66975475) (lf 13491071125540) (lf 66975475) (lf 66975475))) (node (node (lf 81439) (lf 14594749278262) (lf 81439) (lf 81439)) (node (lf 17062723127) (lf 6767241756432424) (lf 17062723127) (lf 17062723127)) (node (lf 15491736383648) (lf 14526160865322) (lf 15491736383648) (lf 15491736383648)) (node (lf 215325) (lf 15964957603876) (lf 215325) (lf 215325)))) (node (node (node (lf 68101) (lf 217429) (lf 25517652024) (lf 68101)) (node (lf 7663276553) (lf 11840163174424) (lf 7663276553) (lf 7663276553)) (node (lf 5911824443228325896) (lf 8952246791880748) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 120427) (lf 6909211901459464) (lf 120427) (lf 120427))) (node (node (lf 44906123) (lf 12528862129176) (lf 44906123) (lf 44906123)) (node (lf 8468585999) (lf 15415736553500) (lf 8468585999) (lf 8468585999)) (node (lf 109267) (lf 8740317803096122) (lf 109267) (lf 109267)) (node (lf 65399525) (lf 8317824282959884) (lf 65399525) (lf 65399525))) (node (node (lf 41759383) (lf 13424769657896) (lf 41759383) (lf 41759383)) (node (lf 16929599868054) (lf 6767240414255134) (lf 16929599868054) (lf 16929599868054)) (node (lf 63069) (lf 19080704014) (lf 63069) (lf 63069)) (node (lf 6885977045520137278) (lf 27959271472) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 42286745) (lf 17479754382394) (lf 42286745) (lf 42286745)) (node (lf 34276212411) (lf 7893828866436136) (lf 34276212411) (lf 34276212411)) (node (lf 118467) (lf 14527773581362) (lf 118467) (lf 118467)) (node (lf 200999) (lf 22295900198) (lf 200999) (lf 200999)))) (node (node (node (lf 51714693) (lf 221537) (lf 16386939738172) (lf 51714693)) (node (lf 5370334616419582986) (lf 7260508016634904) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 61710027) (lf 17068231524398) (lf 61710027) (lf 61710027)) (node (lf 121453) (lf 11291505739788) (lf 121453) (lf 121453))) (node (node (lf 54337163) (lf 26213891100) (lf 54337163) (lf 54337163)) (node (lf 8737020457) (lf 26862443548) (lf 8737020457) (lf 8737020457)) (node (lf 48729) (lf 8951424842508352) (lf 48729) (lf 48729)) (node (lf 65400503) (lf 11701385712654) (lf 65400503) (lf 65400503))) (node (node (lf 9857679021583380) (lf 13217241782307) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 95803) (lf 7049402587835422) (lf 95803) (lf 95803)) (node (lf 114331) (lf 15971277393940) (lf 114331) (lf 114331)) (node (lf 206083) (lf 5992772710976548) (lf 206083) (lf 206083))) (node (node (lf 85667) (lf 15420057501768) (lf 85667) (lf 85667)) (node (lf 17071677) (lf 7895478133890088) (lf 17071677) (lf 17071677)) (node (lf 30722597) (lf 16383605267518) (lf 30722597) (lf 30722597)) (node (lf 203057) (lf 14316489170986) (lf 203057) (lf 203057)))) (node (node (node (lf 43855495) (lf 209263) (lf 43855495) (lf 43855495)) (node (lf 6588487181) (lf 7472851201331224) (lf 6588487181) (lf 6588487181)) (node (lf 14919441935) (lf 7050093003833398) (lf 14919441935) (lf 14919441935)) (node (lf 62772943) (lf 11701114131468) (lf 62772943) (lf 62772943))) (node (node (lf 14315163293832) (lf 27700010012) (lf 14315163293832) (lf 14315163293832)) (node (lf 49112723) (lf 15418152481820) (lf 49112723) (lf 49112723)) (node (lf 126675) (lf 8953900622737486) (lf 126675) (lf 126675)) (node (lf 6777679273082794040) (lf 14315164835860) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 8140299) (lf 25812566062) (lf 8140299) (lf 8140299)) (node (lf 17205014647962) (lf 7895064474849310) (lf 17205014647962) (lf 17205014647962)) (node (lf 115421) (lf 16247770109988) (lf 115421) (lf 115421)) (node (lf 203023) (lf 22027460644) (lf 203023) (lf 203023))) (node (node (lf 85543) (lf 17484854656096) (lf 85543) (lf 85543)) (node (lf 101059) (lf 6767929488075820) (lf 101059) (lf 101059)) (node (lf 29150791) (lf 11288260397064) (lf 29150791) (lf 29150791)) (node (lf 198973) (lf 16790399776810) (lf 198973) (lf 198973))))) (node (node (node (node (lf 75397) (lf 215373) (lf 32779565104) (lf 75397)) (node (lf 7663276583) (lf 7469964983286808) (lf 7663276583) (lf 7663276583)) (node (lf 54365831) (lf 7472853885685804) (lf 54365831) (lf 54365831)) (node (lf 61197993) (lf 16236078456840) (lf 61197993) (lf 61197993))) (node (node (lf 7048439726935172) (lf 217471) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 31855040141) (lf 14589757504540) (lf 31855040141) (lf 31855040141)) (node (lf 23102650358856) (lf 7261199774810170) (lf 23102650358856) (lf 23102650358856)) (node (lf 64349875) (lf 16786373242892) (lf 64349875) (lf 64349875))) (node (node (lf 55913107) (lf 14594742986782) (lf 55913107) (lf 55913107)) (node (lf 5588619561984091174) (lf 17483234322460) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 56994505) (lf 29972568076) (lf 56994505) (lf 56994505)) (node (lf 65918651) (lf 22322114598) (lf 65918651) (lf 65918651))) (node (node (lf 10069198377856014) (lf 17068650459190) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 8471211567) (lf 7893141671663656) (lf 8471211567) (lf 8471211567)) (node (lf 54885) (lf 16383600024618) (lf 54885) (lf 54885)) (node (lf 213279) (lf 7331840444631076) (lf 213279) (lf 213279)))) (node (node (node (lf 18092549) (lf 221527) (lf 31703726136) (lf 18092549)) (node (lf 22726658697) (lf 7048714587756568) (lf 22726658697) (lf 22726658697)) (node (lf 31327621829) (lf 14592978742318) (lf 31327621829) (lf 31327621829)) (node (lf 29152811) (lf 8177086256685064) (lf 29152811) (lf 29152811))) (node (node (lf 7608843) (lf 13426107645976) (lf 7608843) (lf 7608843)) (node (lf 14910510631) (lf 12530044393500) (lf 14910510631) (lf 14910510631)) (node (lf 109141) (lf 8953897938382906) (lf 109141) (lf 109141)) (node (lf 65399509) (lf 11428945218574) (lf 65399509) (lf 65399509))) (node (node (lf 48049811) (lf 13770111881256) (lf 48049811) (lf 48049811)) (node (lf 8739122713) (lf 7893140329486366) (lf 8739122713) (lf 8739122713)) (node (lf 42523) (lf 16383592684558) (lf 42523) (lf 42523)) (node (lf 17557083503806) (lf 25543343160) (lf 17557083503806) (lf 17557083503806))) (node (node (lf 59064991) (lf 14182024780864) (lf 59064991) (lf 59064991)) (node (lf 25684700831) (lf 7260785042027560) (lf 25684700831) (lf 25684700831)) (node (lf 124611) (lf 55343160) (lf 124611) (lf 124611)) (node (lf 208167) (lf 16377544470566) (lf 208167) (lf 208167)))) (node (node (node (lf 69127) (lf 199017) (lf 8177093504442430) (lf 69127)) (node (lf 5372024291182003210) (lf 6768201681630232) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 28612109) (lf 14596199980078) (lf 28612109) (lf 28612109)) (node (lf 62248621) (lf 13490529011724) (lf 62248621) (lf 62248621))) (node (node (lf 14177456166022) (lf 26217568284) (lf 14177456166022) (lf 14177456166022)) (node (lf 20899323730988) (lf 34124356636) (lf 20899323730988) (lf 20899323730988)) (node (lf 42567) (lf 8951013599386696) (lf 42567) (lf 42567)) (node (lf 66973367) (lf 16374323240974) (lf 66973367) (lf 66973367))) (node (node (lf 21649238665) (lf 13767023562796) (lf 21649238665) (lf 21649238665)) (node (lf 16524801587) (lf 8949358694788126) (lf 16524801587) (lf 16524801587)) (node (lf 128715) (lf 29975199786) (lf 128715) (lf 128715)) (node (lf 220075) (lf 8174203796737060) (lf 220075) (lf 220075))) (node (node (lf 10276865685341188) (lf 15420862808142) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 8740172337) (lf 8951421621282856) (lf 8740172337) (lf 8740172337)) (node (lf 61196997) (lf 9638996088840) (lf 61196997) (lf 61196997)) (node (lf 199987) (lf 16790399770666) (lf 199987) (lf 199987)))) (node (node (node (lf 9804452359) (lf 202101) (lf 9804452359) (lf 9804452359)) (node (lf 14641550885) (lf 7473263518194712) (lf 14641550885) (lf 14641550885)) (node (lf 6020121941324106766) (lf 8950049110786102) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 34288293583) (lf 6907838048785420) (lf 34288293583) (lf 34288293583))) (node (node (lf 27959302280) (lf 30115938332) (lf 27959302280) (lf 27959302280)) (node (lf 32664022707) (lf 14182002491420) (lf 32664022707) (lf 32664022707)) (node (lf 126663) (lf 8953903038656608) (lf 126663) (lf 126663)) (node (lf 33484826856) (lf 7329639273875476) (lf 33484826856) (lf 33484826856))) (node (node (lf 49102491) (lf 28505319470) (lf 49102491) (lf 49102491)) (node (lf 8202770973) (lf 7895476791712798) (lf 8202770973) (lf 8202770973)) (node (lf 65119) (lf 28363485222) (lf 65119) (lf 65119)) (node (lf 198933) (lf 15964957597732) (lf 198933) (lf 198933))) (node (node (lf 5299825134215644166) (lf 10878086297624) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 22319685) (lf 8738254339730476) (lf 22319685) (lf 22319685)) (node (lf 64869095) (lf 8314800089090056) (lf 64869095) (lf 64869095)) (node (lf 209815) (lf 8317003675764778) (lf 209815) (lf 209815))))) (node (node (node (node (lf 75399) (lf 215375) (lf 15969252575280) (lf 75399)) (node (lf 14107824679) (lf 6063277284020248) (lf 14107824679) (lf 14107824679)) (node (lf 9816541705) (lf 7473266202549292) (lf 9816541705) (lf 9816541705)) (node (lf 61197001) (lf 14311925772296) (lf 61197001) (lf 61197001))) (node (node (lf 11279883) (lf 26212317208) (lf 11279883) (lf 11279883)) (node (lf 31720821900) (lf 11842310131740) (lf 31720821900) (lf 31720821900)) (node (lf 59089615) (lf 8950049647657018) (lf 59089615) (lf 59089615)) (node (lf 16271074901) (lf 15961736378380) (lf 16271074901) (lf 16271074901))) (node (node (lf 14588969297028) (lf 17064349200414) (lf 14588969297028) (lf 14588969297028)) (node (lf 25683650215) (lf 6063278089326622) (lf 25683650215) (lf 25683650215)) (node (lf 65389273) (lf 15347297047564) (lf 65389273) (lf 65389273)) (node (lf 65661164) (lf 16377557605414) (lf 65661164) (lf 65661164))) (node (node (lf 25677872791) (lf 13426116558906) (lf 25677872791) (lf 25677872791)) (node (lf 17062196783) (lf 13766462823464) (lf 17062196783) (lf 17062196783)) (node (lf 58983) (lf 58486832) (lf 58983) (lf 58983)) (node (lf 220447) (lf 11704603792422) (lf 220447) (lf 220447)))) (node (node (node (lf 18098693) (lf 221531) (lf 14319978842172) (lf 18098693)) (node (lf 22726396040) (lf 8737564460603416) (lf 22726396040) (lf 22726396040)) (node (lf 8177645701663940) (lf 13219120837678) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 62248651) (lf 5850382732893196) (lf 62248651) (lf 62248651))) (node (node (lf 45423243) (lf 14182424550424) (lf 45423243) (lf 45423243)) (node (lf 5442533085787212814) (lf 14179318126620) (lf 5442533085787212814) (lf 5442533085787212814)) (node (lf 6128983214411523092) (lf 8739493974675520) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 126583) (lf 14315163262990) (lf 126583) (lf 126583))) (node (node (lf 6414433838244998) (lf 17065021599784) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 16255315481) (lf 12803044301854) (lf 16255315481) (lf 16255315481)) (node (lf 6237280849675981850) (lf 14522665423892) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 33354305) (lf 25543343164) (lf 33354305) (lf 33354305))) (node (node (lf 30249665177) (lf 15418975371328) (lf 30249665177) (lf 30249665177)) (node (lf 13219823971486) (lf 7261197358891048) (lf 13219823971486) (lf 13219823971486)) (node (lf 28627557) (lf 31730751544) (lf 28627557) (lf 28627557)) (node (lf 207147) (lf 15965226039334) (lf 207147) (lf 207147)))) (node (node (node (lf 18616839) (lf 209257) (lf 18616839) (lf 18616839)) (node (lf 12804953031818) (lf 8738526533284888) (lf 12804953031818) (lf 12804953031818)) (node (lf 28609037) (lf 17483234322478) (lf 28609037) (lf 28609037)) (node (lf 62245549) (lf 6696319497816076) (lf 62245549) (lf 62245549))) (node (node (lf 42278537) (lf 26220194844) (lf 42278537) (lf 42278537)) (node (lf 10770410849977362) (lf 14180660309020) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 60951) (lf 8741144315871304) (lf 60951) (lf 60951)) (node (lf 31780469) (lf 16374323245070) (lf 31780469) (lf 31780469))) (node (node (lf 14864921996436) (lf 15416291016748) (lf 14864921996436) (lf 14864921996436)) (node (lf 5660817894048289818) (lf 8738527338591262) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 113245) (lf 27959273040) (lf 113245) (lf 113245)) (node (lf 201993) (lf 6696735035905060) (lf 201993) (lf 201993))) (node (node (lf 10280714512909316) (lf 15421659725908) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 11263474171670576) (lf 12530044394540) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 62245541) (lf 9776435043336) (lf 62245541) (lf 62245541)) (node (lf 219447) (lf 15965762908202) (lf 219447) (lf 219447)))) (node (node (node (lf 9293627404848132) (lf 213369) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 8200149541) (lf 7895888303269912) (lf 8200149541) (lf 8200149541)) (node (lf 32132404879) (lf 8950598866604086) (lf 32132404879) (lf 32132404879)) (node (lf 62773969) (lf 8596687921632268) (lf 62773969) (lf 62773969))) (node (node (lf 4938833749578622995) (lf 11841668929566) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 64317077) (lf 17480549957660) (lf 64317077) (lf 64317077)) (node (lf 111193) (lf 14522662278152) (lf 111193) (lf 111193)) (node (lf 33484296408) (lf 14313536380948) (lf 33484296408) (lf 33484296408))) (node (node (lf 8194897429) (lf 33337176110) (lf 8194897429) (lf 8194897429)) (node (lf 21723960596508) (lf 8740314044999710) (lf 21723960596508) (lf 21723960596508)) (node (lf 130783) (lf 16383598976038) (lf 130783) (lf 130783)) (node (lf 211225) (lf 12254094320676) (lf 211225) (lf 211225))) (node (node (lf 31048683143) (lf 12527360030744) (lf 31048683143) (lf 31048683143)) (node (lf 14595424355460) (lf 7260785578898476) (lf 14595424355460) (lf 14595424355460)) (node (lf 62770887) (lf 7329775102217224) (lf 62770887) (lf 62770887)) (node (lf 219457) (lf 15757360) (lf 219457) (lf 219457))))) (node (node (node (node (lf 99979) (lf 209233) (lf 16795500060720) (lf 99979)) (node (lf 14105727525) (lf 7470652178059288) (lf 14105727525) (lf 14105727525)) (node (lf 10890807817) (lf 7895890987624492) (lf 10890807817) (lf 10890807817)) (node (lf 65393321) (lf 14311925774344) (lf 65393321) (lf 65393321))) (node (node (lf 53287563) (lf 11841667356696) (lf 53287563) (lf 53287563)) (node (lf 6589011471) (lf 13216704909340) (lf 6589011471) (lf 6589011471)) (node (lf 59089609) (lf 7473268081597498) (lf 59089609) (lf 59089609)) (node (lf 65399539) (lf 8175849842965516) (lf 65399539) (lf 65399539))) (node (node (lf 6565383) (lf 17480961031198) (lf 6565383) (lf 6565383)) (node (lf 33201942183) (lf 8948396622106654) (lf 33201942183) (lf 33201942183)) (node (lf 65385113) (lf 29967284236) (lf 65385113) (lf 65385113)) (node (lf 64084188) (lf 41971760) (lf 64084188) (lf 64084188))) (node (node (lf 7824008820896918) (lf 15418170064954) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 17062194719) (lf 17065010289704) (lf 17062194719) (lf 17062194719)) (node (lf 124645) (lf 31730751536) (lf 124645) (lf 124645)) (node (lf 204069) (lf 22295896102) (lf 204069) (lf 204069)))) (node (node (node (lf 43324037) (lf 215393) (lf 15970863194172) (lf 43324037)) (node (lf 31182899336) (lf 15413589072920) (lf 31182899336) (lf 31182899336)) (node (lf 8177645701663880) (lf 13769684058158) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62772907) (lf 5780426305054732) (lf 62772907) (lf 62772907))) (node (node (lf 10615537167) (lf 17064347627544) (lf 10615537167) (lf 10615537167)) (node (lf 5444222897720151054) (lf 17477865592860) (lf 5444222897720151054) (lf 5444222897720151054)) (node (lf 7755433910044820) (lf 8739906291539008) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 33353271) (lf 11289068849166) (lf 33353271) (lf 33353271))) (node (node (lf 7656975881) (lf 26217569324) (lf 7656975881) (lf 7656975881)) (node (lf 16255308313) (lf 15414394379294) (lf 16255308313) (lf 16255308313)) (node (lf 128733) (lf 28358768660) (lf 128733) (lf 128733)) (node (lf 197891) (lf 31985818684) (lf 197891) (lf 197891))) (node (node (lf 20003) (lf 17480559688768) (lf 20003) (lf 20003)) (node (lf 17480567057566) (lf 8950047231737896) (lf 17480567057566) (lf 17480567057566)) (node (lf 30726757) (lf 31730751548) (lf 30726757) (lf 30726757)) (node (lf 216367) (lf 22831718442) (lf 216367) (lf 216367)))) (node (node (node (lf 43848327) (lf 207213) (lf 43848327) (lf 43848327)) (node (lf 16105366963338) (lf 7472301445513240) (lf 16105366963338) (lf 16105366963338)) (node (lf 11688645606020108) (lf 6768205708162102) (lf 11688645606020108) (lf 11688645606020108)) (node (lf 12885122300288046) (lf 8314800625960972) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 54860425) (lf 26222821404) (lf 54860425) (lf 54860425)) (node (lf 5516420955310408722) (lf 17479207775260) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 111303) (lf 8740320487450702) (lf 111303) (lf 111303)) (node (lf 31779433) (lf 15962004813838) (lf 31779433) (lf 31779433))) (node (node (lf 79387) (lf 17477875334188) (lf 79387) (lf 79387)) (node (lf 13081846043802) (lf 7894514719031326) (lf 13081846043802) (lf 13081846043802)) (node (lf 47701) (lf 28362956836) (lf 47701) (lf 47701)) (node (lf 199949) (lf 8315216164049956) (lf 199949) (lf 199949))) (node (node (lf 60117669) (lf 17483244043348) (lf 60117669) (lf 60117669)) (node (lf 50691232) (lf 15416273427500) (lf 50691232) (lf 50691232)) (node (lf 8601235784829092) (lf 21510518792) (lf 8601235784829092) (lf 8601235784829092)) (node (lf 207161) (lf 14316489177130) (lf 207161) (lf 207161)))) (node (node (node (lf 40178309) (lf 221561) (lf 40178309) (lf 40178309)) (node (lf 14645748269) (lf 8952244107526168) (lf 14645748269) (lf 14645748269)) (node (lf 8389164252632206) (lf 8951011183467574) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 62511336) (lf 13487825772556) (lf 62511336) (lf 62511336))) (node (node (lf 7400970914441363) (lf 13424767036446) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 64054420) (lf 17069305270300) (lf 64054420) (lf 64054420)) (node (lf 23374361) (lf 28355622920) (lf 23374361) (lf 23374361)) (node (lf 130811) (lf 7331838297147412) (lf 130811) (lf 130811))) (node (node (lf 9998691925767188) (lf 13218609922102) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 8740697631) (lf 8953894180286494) (lf 8740697631) (lf 8740697631)) (node (lf 30257033889) (lf 14523744937002) (lf 30257033889) (lf 30257033889)) (node (lf 218393) (lf 15964957601828) (lf 218393) (lf 218393))) (node (node (lf 15828072088710) (lf 14176633763864) (lf 15828072088710) (lf 15828072088710)) (node (lf 101959) (lf 8949635451745324) (lf 101959) (lf 101959)) (node (lf 119401) (lf 6907837511914504) (lf 119401) (lf 119401)) (node (lf 209223) (lf 31165804592) (lf 209223) (lf 209223)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f483d9430d0a23a8800e1029c160e28f864308596154a185430cea2003840a70581466ec854e16450b715485953a1ce86428c3b200345b30df861216c4fcf4408f9b3e185913afd0e63f54ea31309c160e29c3e13e84ca13f9ba27009c6204ea18d3a1c38a12d4e2f86985a134dca1e260400f705838a00384c234d83ca0229ba213e9c3d34dc00e1309c162eb9c6214084d26e89c020228b7f04e81752c9d1023e64b233a88f01003c00e70b469338b8a7e38f400f70f8b2271a9c161e7800e6e8869234d8b1e2c98b8a716a15e1469c02430812a1258f623a08fce3a19bb61798b7d3a1dba270f82f21bb4d371a48bae0039ba27059c3e1e78b2271a8b7e3a18ebe14685e670090c26ed838204a82f21bb8fce3f58e823a28f6243784962cc90b634d4e870039ba27059c3e1e78b2271a809a0249c5a6ed82f225886ee3f58e8a4378dc234e4b7f2c89c262df8ebe02485fd2dfc3861a49c1670f879e1469c02430a1891a4c00e7059c3e1e78b2271a838a6819a0a7188b7e85883c685b87ce0268e8614b87fa85e895e287a1b21799c263458d364378e8a3f586ea1a386928709c526fba1ba42883fe18f863a436c0d227a4e8785b809a1f39c1670f879e2c89c6a718a1620f18b7e1fea17a2578a1e86c85e67098d1634d90da3a18f8a16761b3681a16585bdc62003a16d868cdc234c4ffb3fe90ca4386163003a15e858400f7059c3e1e7808a3af851670090c20e0800e6ed85e6709a18b1a6a1a285fe17e1ba400f0228ebe2c89c6a0f1800e42dc95e2589c5a085c7ce1fe400f7059c3e1e7808a3af85222c89c6a7188b7e1459c02315838243090b632490b242e8e823a28f623b990de1258d3a001800e19f821542dcb2271a9c622df8c567058f53324859687190b53afc38a0f28ba22eb8d0d2c8dc3e862a1b21459ba22c88ebe70585f217a9bb670b9c260bc80621e7838607986e63f38fd23f58e823a18e8a3e68f8a3b985ae16586660844ebf1a38b22862a1b21459c160e28ebe051a0ce12f9c662d1a1ca6fb837e2f485ea70b9c261e7841e86d8f51872c0c60ff4ebf6e89c166ec812617c9bb670b82f2018879e05a859e3afa1c74418f892c8e18a705838a2c8868e8709bee86e83fe00a80c68339bb21559c65870dc160e2854a151a1bf7199bb2051a0cd86edc160e28b462fc84be71981461559bb186dc60e1849bee428c3f60fe802a2d184bd2c8e18a86c85166e89c160e285f217a9bb670b9c260bc80621e7838607986e63f38fd23f58e823a18e8a3e690a23b985ae16e821218386122c88b2e199866e6fb8c060fe8be671761b38628bb6705838a0f285f217a801a0229bb670b9c266e882f21e7838686c86e63f38e828658f9a6fb861216b61b30e2868e12b618b2ed9c160e29c020e090c286283ca17c85ea0229bb670b9c2670f9ba21e7869a860618b4309c020e09c1670fa18a8688f623a09c2e3e1879e167618b700869a86250c37009c16848853e43080c66ec50c37009c160e2a12215083fe2fc9c653a6ce9a4304f533d48595426d1023d24f533e383da31bce8a3d448f32cd8e9a42640cb1f480ca23c8bee2084c6b31a8c6e2aa61a3130a1a270561af7009c16848853a18b9c5186ac596869cf4a4408f8509ac26a19461a386884926e88c561489c61868c12a133848d867cf4e866d1063d96197005801a0ff8b4612d61931a59c3d863cc7212d45af07985ad862c5ea709618712d8c7e71961830bc812a13886e6123a17f85c8fcd85be16e6e84ebb85c8eb985ec7ce0268bba1fc61771f3809a2ee87f53bac7ce0268bba1fe4e933a48ee9858dba28589c5985cd1023d84f9f4418f9d85bc8ae716616b00a84b53b1d0723b161672b48981858c8ae718615f0e2809a2ee83c9856d0e63ce6157321815212e50973a290962cd6153051a14f31f84b5852caca2868b09851c38202c855a0f761434448f1984fc9b23c890f6416543319d866219e9431522c66a19f948984ec0aa2f283dd84dc1522aa5c373728dbe70d61333358b6984bcbf23198ce584acae62c08e562a788f5849d0d240361236fb9c1614d9c01847cae628a893e2c25bdb109840e6f6611b2baa0dd845cb5612c611332084b5843c6ce387ce1e3868b69830e0c20d2a10b0b68049841c8122058405220c79e1a0487722089be21d4c7b31e8c762aa610328e82b183fca3a0ad60fb41e8c134429045303cc122c68c0d83dcac225a82fa83cd04a43d8f0d83bcaba0be8afa83acf0a4429079839c88a22d60e33818b693a7d1222368e9e40d60df2038901836ce1639760d73828e39834dbe2702842e70660cf31f84bd832cae2285823a19e831e0a586c33c691123bb42bb28f82b50a9c2ba27182a51afc6c22a986bd831cc5632460c309682d60d260bf82f95ce1b5957582fc6da1b897f582ecae20b08a45327cc9e32b8b6982dc2de0cf60b30468879291c70a82b498f252898e291896d82bc2460c560ab04d813e2aa60a70de83a5) (ReplayFast.packedGroup 6 0x361a24b2bb8dfe396624717086c5890ce5688fccca3348b6988eca3e0ab6237444907588ccf1a0c5622f2bc8752099833d86fca3e86f622b0b6818a0ce61e727f894a8796227421a2234228fed887c20217d621b28d8c3a37a62172268a6d443d112443621330e8d0d883cd8e099a20b1708649881c75e099a0b53a8c7623a862035c7a1ff2b9a1d587ec80e21f61f72b886fe0b4831587cc85a87bd046401d10a40161eb43d9049879c96e0a3a1e3411910a3bc61df3858d862bb874e39661db411910a3c761d728ba191874c96e873d04a43d8f0e0bf61c72f68e55870cd862bb8c162da8e123328e5586fc2560ab61bb2bb8dfe361a1b73958cd23328de286ccd3e3538b6986bd08a3ca61a34428f09864cace2c361873c691123f8614f0958d9e192614b0b0a0ba848c2fe719cf1a4448f05717c24e82d5bef2b9a1496f5cad228889816eccd86438cd5e431ca2237850a32828af90e9c0720e94f9b19e8a160a54f6304ea14d3d2c0ee3d291023a94f3b2fe8bf627a4ea33858e8b3678e59122c38e2fe848937bc08605d4b574228efd1e4cb263cc46173ce90e642e8c91153c616861a19270b800e6f59c1610d854e8488f364418f8a1ea8595153c7926ec86166fb8dee861a1923cc91024318f4a70b800e6f59c1610d83960de854e0519c5212fa0ce3139c661528bd286883da32e878618390a11e4c6166fb8dee861a1923cc91023d29c2e0039bd670584360e5837a1518e8a02c9c020f78bd2719a0ce04e9ba21ea8f99185cdee861a1923cf90ca4388f324408f627059c2e0e5800e6f5837a1e49c5218b86162d58ea286b84be6ec9c0204b9c621259c662c78b322fc840600b85e23479c5d86bc0c63a1847e0fd6187705800e6f584ee70f4f9b70b800e6f59c1610d8f993f5cc7204e851e12e479370b9c161e4800e6f584361538fd6700454f70b9c161e4800e6f58436153a18604e9ba23e6c4f23e6618737b9c2e0039bd670584360e5a185868cdee70b800e6f59c1610d8396051a18712b84c23e645538718f35153cdee7058396154854e86f4def70b800e6f59c161a3a186714879270f84ee37ba1913a1cbe63a14fd7131853a3e6cfd68644f673e68f65864dc2e0039bd670584361fe61871a386b270b800e6f59c3e7059c02131879e10da185862c14e2aa4ea30e58ea13afcebe3ce618737b87f985acbf231fa16a101617f31c84b185bc9e60ac5c63317856204b84951fec00e6f5837a1fe4e8b02c855a0de8e8a0f78b1a2ca83a2681a16d3a2c37a3d28f4e44091063cc8f660e88b1e85b47fb0e88e8a0e78b8671a87fa718612b26f89c284a616f04b855a125610f2b28981717e1a271a5c5b05184b56edcad238c5a0b82a8175681e1723cc528b4268f31429c81221f47e71f189621f950a339087712d5c3962d18b56101802e1784fd73cd8f9b8718595185c3961858ea300a80361018b4a17846170e58ea2101802e03185e26ec8b5614f86153a8cb462fc84be719854270047fb2e9800e6f5804e01c806a7169bb61f389761fe4e8b0de8b8e0e84e833148c9137bcf3a4398fd61ba461712f9c01122c0d2100400f00383b237b9c2e1859c027058e82122853a3e69c5286b9c3e1e792893a0dc3e7059c2e1e78e8237b8b2a2c7800e1189c5e70b8ea21029c161658f8e3a28dca4298c0537bc00e3a08462717a16e2f19c6670f9a0668285ea714a10e18b868e3e690a1377cdde2708ded85bdc3e0038e821189c5e70b8ea21029c161e79a0617a9c6a2dc8dc66829c5218b8f9a1658c06858cf8e845d0e6429610f3a0862e3e6800e70b84627179c6a3718ea20e28bf25f0840600b85e23488ddd3e6ce821859c02705838a3e65a0b1859c02705853a86490a1681dc1670b879e1859c02709869a428853a4a29c51428dc164289c2d4a2c00e0ef83ba3a084621859c023a89c160e2854214f9c666ec8bf2031840618f9a063438ea24a28e822fc800e0ef84627179c2e0e28c662da8dca5fe8d423775a071d1929a8438fcf0b982e20124f9b150853e7199bb22fc8e8703184051e2c3821a5878a8604e8370b9c163a18e82185a1226fb9c023a8800e1029c163e69c623158fcd3e6c00e11e8cea7199c16185a12270b800e3e68ea21029c026fb8e823178fcf3f383823d28f620f7800a1254f9b1ea9c153a0c00e0ec86168489c2e2ca9c3e705879e70083823a88f9a3a08f62125812a04b9ba26ec97b206987c13e6dc1670b800e70f879e185a1223a8840a3e650a31e7861670083823a8a17e1244e7f39f8011185dc1670b86163a1c79e70f46173a186166fb800e11890a20e284b631c8c7e34046171859c524289c2e0e29a061849c261ac84ae1859c5270b9a061849c261ac860e428838a00da1161785a073a1861671490a23a89c160e284ae12d8c7e719854a5ec87465eb50c303184b62d18405185c6163a1c13a05181d1185d0c23a08f4a3a19c2e003840a7058c7231f9c6634085521189bee0df8616)) (q (ReplayFast.packedGroup 6 0x5ef83d24ab834e5c95c5f2538ad28bc4f830938af20d3833a0ad82ae0628f8115fd71a382924259398120b7857e8d186c6717945a19985c25f36347490875e5f38666516a33f28f8d568cf60d37d1845a834633f4a4929a8ccc6923788ca2325a2bd15fd80e0b78e0a15f86ca8cca3420518266363929212d8b4687286518ccd24260397ce717945a5c7d7b235f873a0f4971d717caf26f5c34e717457f4908e0a1bc875e5f397b235f83d25c7857e51657272bc833a78680c60fd571f0908a0a18a8fa64448eee0a38202446c20e60290373559bd515fd2421d797ce5ec83d21bc824e0b78af20d3833a05e819a601891232d8d7e2b7903615f4f8308680fd15fc61e18a85aa26a86ce239848240e857e3fd8f8140dcade3eb8faa42290f640d911a2388a62393571b5c6981639d984d5c6ce6e58b57130f486295c3c926846570b16297bd447c57a4478f7f4348f7d58bce6a603552f1b0831550bc20e0bf524349097125c9a32e54ba33e50b970e49097125c98d9e5c78ae637fa3323968a1a1da971a5c2962d8cfd71e28ca33349097125c98d9e5c78ae62b38dfe2c18e5633b8e358bdc08e074615338587620b7a34285486c95c4d71e5c483728bd571f5c7a3328cf421f08a821e01263432bc82660b783498cecad238e630f08880498bec3fe19357135c486472b9a2f9190c6422798645898cac2083823a87957135c4a3325c76207367a249838ca7e2a086c5260c94e35a89815c8caf288157135c3a34650ba33e2b9952e8ce971258b970a5c68a1a2c3570b08ea0e25c8867a2858ac2083828e8798eee34a91123c6a1f68ac97095c4e33e2b99242099a2625c2970e83897228d1942e285952e8cea11e8d09712286971a412c94a2b0820e89c8f0e43d904a8c3634b2b9a3218d1e33e2b9a33a8c863438c1a33f5c3a0e25c88e765c7633b8ce970d882c76288260ff044a0fd8cee0e25c88e762b3971d8cdcae649140ff03f80f60126333490a0e25c88e6a5c9a32f2bb8dfe36787563964fc74428fc58cac94a1f789658c9d1123e9632328c8b0d415d11241589b18c6cd923668b698c0c5aa18857172b9893a28a8b053fccff63fc570744797034349031490d70654b92425c5835a58b82460b08ae283897220dc83665c7942e2818e6a19b972637fa3020a38eee4448f1a82b87365c06303083971a6edcd6a6ed5717490952e5c1970e8c0a31a5c5962d8c0e0e25c8970e39d971e8bfcae62b3a2b55c5e3020d7971d490d52e5c1a0e25c8924258b8ae20b082468bf89ee5c5971e28c8a1a50b971a19b820e2b0828e8798eee34a91123c68ace82ba2ae1c897095c5c9ee27089ba0b08aba2b8a0e25c88e6a5c98dfe3958e5a33686f25c5a0ae8c7cf1a44490762448af98c6c9ee091a0e25c8866282e8f1a4448eee39d971e28c8a1a50b971a8c5c20e0a363072b9a1918bfe2fe1f0970d8bfe0e25c8a3065c98aee39da2fd8c1e0e239b9721490d52e83897225c1924227ba3065c78a2a28c8a1a5c4942e5c6824219ba3132528ac2083828e3bc910a411a30f1f789698c1c9c6270a0e25c8a30239aa2a65c962fb2b392472518b11490e3068be97261d68af2490924637f8e5a39789e6364833e88f8a828c2cca23598e298c1caf28bfa303838972239d970d8becaf28bea2ff864971d8bee0e239a97218bde0e25c88e6e5c360b72bc876682d62f308989818bbc5c217f62eb2558aa9897c93624062033638de1838e202838a25e0dc971d8b5cc2a8b78b69897cd56377a2d650b92424918c3a30a8c165c4a25e8b9e2de2da8e0238c62a326a8289880e2a288062e33c68f1e444910a3c1904241982fa885e21625a62a38b5942e35592424918dde30e8c2a3059712897a2de2da8d823808de238a8a2233d971a1faa2a21f79e818b7cc963818e29897ca0a2b4a25e5c662d32bca2d18b6c2d601262d73558a3e3788d823778bde3558dde490924630a8b6a32586918b4c74a82d5bd72539bd5843c94e8434f2f3fd8f2d838e0e25c362631d7a0b5838cd56377a2625c992424918e725c78ace2b98a2e30a8c162c18de233d8d828388e298b3caa638c62cb43d8fa98b1d07e8b0d0f63bd62bf362a2bb3608b698adc9462c162b32b3a2af3828e31437d0e643762ab33688f58a9caee1d6833e2a98e598a7c2421c8a29d88ccad60b48afa41d911208e872a88c62a32468c3a5c4623788d8f198a7ca0a2b582d289a83158a6ce123838b698a5c03605d62932558e0e349628f2b5891a2be628b158a0198a1caee3858766399628306688f989fc94e260627b091a1f589dcfee86b831925ec94e25e62633558d868988de189cc2c61b682fd898c9ee28f8a2228b8a36898626f8688ef1848c2c208ea1220c5626b1b0828d899c23a87d62635c7971a5c4942e897cad62ac894a54b820e24687de25aa0fa428481720589e9896cdfe890cace38c61c330aa1c1353cd862bb8d3e3538dfe8906257083a1d3252a1d1894c5c21af624f) (ReplayFast.packedGroup 6 0xb08ae282e83165f6871a8dc984d5c6e3a6265971a27c8a0a8ef94655c6c9968cf971a8dc8e724af8d5617085fa17f80920f28bae1a4571b490856e265a33e8e9830e0dd8e0a3558e725c6a3c22bb8d86395a3a228897ba5f592a66f563c3611a3bf2b4a3615c6c56e8cfa3a639c82c22659242355830e0dd8ae2382a3be2bb8d865c68e561bca3a228da3c21968a460918f1a4448eee8c5913e5139bd716283d26f563c32b897d251480e619c823a54b82958efc2c22b894725f8867208e820e89a8a458e9c99628fa3a64ab92b28eecd568cc61d32b0a1d18edca3e37863a7265a3a68cf63b3363a3af3558de18eac38a17e63a728f8d5639c8de236192c24afa3318e8cd86378639f4aa92a6353639b024822d8dfcad21f798098cfd292603899615b9242355a3621a48ad260289f28cf945a8df866637797ce2e585c240cc5fa8e785fd3a8c7425ec4997490856e0b09032265984a19d8ae239b984e2bb8ea25ef97da1c483d22918d7609197273c8a2ca18a4e8f00490723a34fab1d89725265e39a2ae856e40c82c22b88e0a490a3a26148aee3a897de1968a461c282463c68f2244490f641d8faa5f083d218a8d6e2658e562be8cda24498358e8ce7240c5c5f35a9c5d8e6ce7640c639708e828d8e0c15a074637b33a869140cc56e0c3980e8de90320dd63772b8873e82b63732bb8ea140cd812176924215b98128dd8a062ae82c22b88e0a2bb8ea28e597ce3c68f223c9866a35d824644490f643490ea41d905a40c8afa242891a600811228ea3723738bfe21f89de1ff880e39589b26018cb229597b205f88e98dcce0a8dc63772ae82c22b88a7229e8ad2602a37660089428e0a39a41d637b8de980d8e7c0920f2639308e867e3de637b604856e8e48a060b092428de945a08e867e3de8eee8e6d1123c68e6a605a3973a897ce8e2e3865ec637b8e289428de638b604856e2818aba2b898028e2890a24d8afa6019076200888a4449026237a38f05f97b18e2d8128e492428e3866a39aa38a5f363932bb85d98e3de6224698018e2cea260563872b8873682b63832818afa39a891260598068aac80e8aa637f2b4980a2528aba0b08ae208e820e3de8ef23bd910a43d8f0a411907e0be896a22990a18deca3a04481de076813205d808e021887227882a98ddca062b88c0224687de2be907641f911243d8f1a402884a1ff89aa2008312601817a24d88f915bc56e2b3a36215ba18e5988ace8db9412593924219d8a162b38ae6382971625196522c180e6286965a2528ac208382863bc910a411896e8dccd2a38c636f2b98a328dac36a2c3636744490258d8ce0a3558e31891ce0a891618f0d786450a6c39286342870a6899a0a1635f2b38c025c598018d6c73a5c4635735c8ace38c8d2a5c58dce30098018c8cace2b983568c86353090a2f30f4a15218aa3263f84a4f29a8a4e0bf62878b08fe9859c94e85961b7266899618a615316287061eb614f39b984d846ce76837ce726145e1f27189e63784fa73628c1637645db39a981515bc56e2bb85da593965e3e983763a89646593924247b8aee382964216283d239d96623618e566f5ccd20fe9e195c9c5c28534fa747c91ee2bb8e0a39d96623618a3e86d45db38287660b786c61b283961768fa66f592425f6865a2bb97265ef5bd73e98e0a1d982de1b1839617686ca39d9242382971a5f7865a2bb97c25c9c7060f49f5285aa0d93e9ce0a1d9971a6038fa6604571b2bb8d863964fa738282de1d986c60e585da5f385aa4908a0615f866a35d945a0908f7a3bb91123e986260f497b13dec28e0a5820208380e6602980234dc94e2b48d6a34d45db367a1528a1457f1d98aee6f5456f382971a15f985259982de15b875e891456f605924261385da51c82de2ae8e0a5f897261b186ca16a84825f1824228286722b5858a1c183d21868fa63ea911243d8eee41d8f7a0a590a215b8572039890a05e8cb2233982a84698395c9d816176947249086725f88d560b78af238286f25f197260f483320908a0a2ae8ad64af92c21a48e323288c9629d8ad2611894a083828e3bb8ef23bd911244290f63e9904641f862a186896a4288d6e16a87de2428912349982a60ea132837572749097e25f183d2605858a51c86724af972609883f6787572749097e25f183d25c945db0b792be382824e8bc875e8d08d8e1b186ca19485da8d562f349098168bc82de0d392425f897c60f4824e5c9d2be5c962f316297c515fd71a15fa2f239c965d859cd5285962f38d4a2f28d68e72612635b38282de1b286c60e5a342176a3560998d8e194635705180c6865a1ca2d380498bcce0a0b7a3521b284821b185aa4908e725f6865a1c38d7e8bc946a09086223ea90f63de97be1c38af216283d215c856e32c8cb605e98320d289e2897635338292421bc875e39c97da5ef984a1968d7e0f4a2f251a824218a8fa68d3d1123bb8d5638c8ad260fa34727fa3158bcd2425ef858a0b7824e49097da))) (q (q (ReplayFast.packedGroup 6 0x5fe8e765fd448b122a11a8c7a1d6286a35e7178e6e51b98265c79841717d47260a98465c7c0e63c6cac20838ef70a1a26e89c448b28ca0ad0aac99615b92420aaa35e122a0de8538dfe3bd8efb5fda0be61282c68858e8a8a04ef78538dfe8d78ad639d946e5fe8a0a0b186da3bda3be59886fe7174ef71b68dfe3a297de5c782423fa90f63bda3166ed9841122d24226582aa8d7856e1228efa7d0a2fe60897f6597946a28480e608e82961b0a1f53bee11a8e2448b49089960aaa35e15b848a37f8e8a3be8f1a1b6a18e612a28351a97be5f686fa35da3513c6e18e5fd448b265a11a863a1d50aac99615b9242122a14e0aa8f1a83797f682f82c68858676612621783797f659786fe37f8aee5c2a2813c6cdfe2b58aba39d97fa598a3be0b186da1bf9c5e19697de095a2163c691123c1a27208081120ac627b3258b69717e2165f08f1a16291123f887ad0aac56e265848a8538dfe490a3223a2a27a5fda0be61297da5ef86768548fe64428f0a717983e2b082a989ec56e265848a8538dfe3a292422ae8e765fe97de5f086da196a1523f9910a3c282ab89c8202093834e04482a9853e0ae837cace5c560af82ba0de61260af39da14d122c99615b924282ba38e2bb848a89e9821122e38e2bb848a89ec36a864448b8e38dfe2bb924215b899682b97f682f984a0b18676283848a5978ae21bf970a3958d6e36797da89e82463c890f64169c5e8ef983e60c894a20089b15c2cae233697be60c858a403c17e403448b490984a300848a3668dfe3a2924261286765c2a391122cdfe0938aee4908e5633697be162834e12263935f692ae49097be0fe83d27ce448b8c1983237f8e8a5f692ae2bb92423958cd25ef83fa0f4a39224384898e4ccf27d1638f490856e265a0ae265a38b8bfa1d58c7d7fa39b97fd875e14e61260af8469f4337f8efb3be8e766094efb39d8efa0b186da8c78d9e2b597de1bd9f42598a0ae3c6911241da3be8755f437d08fee42290868d3a1d58c7caee2b58e5a39586f2336a1d641d9086444908a3c68fee7d08e8a39da21759897c260d817e0c661d72808aba2b58e762be891660d5f4339d971f5f097de491c65a854504739c98293e8d0e63e84efb39d97f9265cefa265980e409ca2e8bf49972658efa15b92425168aba2b597e60b1971e6058aee37f8d863958cb233698064918a2228d980a600891620090a24119076298911240988d9491cd864a69292491571f51682c637e971e5f3a3b22888a3660298022469047083894a2828aba2b590a283b907641e91124429062411a2155c7d45a199971d6cecd8654bca3e8eb448b6ce9f4212289e9265cefa4a4929a54b8996603a1bb2b9836a875552f28fa1b9491cd4e37849973be856e5f99816265964e4918a3e54ba3b25f3552f280873237e8aba2b582c60918d7e8dd8f1a3c78f223ca911244290f64229076419905a4488afa8e98e4e24289162218a5632c980626c8aea1ff88f5491d8023decc3a3a74eff3638de93a7cd563774997093834e26581120ae49974a692920b698062b58a3e600891a200a3b25f998162658dfa5f38d7e22297b232d8e9e39342db0d3824e2bc819a0ce82d60b680fe0ae4efb490856e6048efe3de980e2b3952e6058dfe3be9246593552f490856e6048efe3de980e2b3945a28597e60b18ade491964e8e4823a1cc952d491cae60d792453ded45a19f8a165f982c639a981637f8f7a593a3923bb91128ef8f1a8e298053decdfe2ae8ad63a297ce0908f7a3bd90f641f8afa244a34e6014eff3bf981215ba31e5c6980d8c7d7e60b18aba39a98162818dfe5938ae28ef98068c7a38b37f8aee2b8a38a5f38d9e39686f28e383198efcaee336a2833958e5e367876d3bfcefe8c8980d400caf2203892a8a04eff3bf9816093834e83f8dfe8d398060d398124908a062b5824e2bc92924a69802300891a200888a400911240988de236817a32c833a39582d60b689c203f82b58e9caba2b582c629b894a7179809400d00221287de602a36b2899c5d3a2caf21da8e898d5c3d27d5634f2bc8cda0668e56277a25d6f5e366400562f25289693bfd8128c8962d265c72e5ec456f2658ace8d892423bf9bd68d7856e2658ace2b98e0a5c5a2b62708a1a8d5a3a638c8e3634a8d4a359a34e8da8e5633a9ffe30092a24a7a23d8e9e35e382858a38c8d2a3528d668da8e5649e927e88f636b51ca26261163572658ace6f5a2b64908efe8d7a3558adcae68ad635f19d867251b63572658a1a2b39bd615b8efe3828e3234a8e6e8d3d46e89898418cfcac289dc20e87950fb8688fe5403e2761eb4eff2658ace15b8e0a4909bd63bea3626044efb516823a0b08ae2285a3923bb8efa3bf9112434908a3c6900e43e83161bc945a19f8a168d78ace2b9a33e2708e5a8d598158cfd45a2b98b06242893e24c980260180e620088556f5c9965c6ca322b38ae68da499715b8e0a49089968cfa3a65c6946a19c823a6f5a34e3c65bd7) (ReplayFast.packedGroup 6 0x522c8b2236a366405512b319a131444e34e8ef510b2b8a121441cac289551030e0a18143dcaf283050f3252a0f5439cad683b50d335fa3591e2ca0a88c453b14e8789433c9268aa50cb2baa25d0e9cb920e950c30e490c13a0cb6e3a050af0e4a17d424c39285a508b19d948941cc4226f645af0e185ad41bc43284e506b0e4a1950c6cae20c643d70df83d516fc38616f45b70e185b516ec38616e43df0df83dd0f6c37e0f644970e08495123c382123449b0e08499124c382124449f0e0849d25cc94a25c43a30de83a10ebc37a0eb48df2b688dd25bc94a25b496725289650c8cae20c843132b883110c7cae20c74e4f2b78e4d23acada23a48e72b688e5236cada23648e32b688e10eac37a0ea439f0de839d3c4d08a3c44ee74398ee53abd0e63ab4fd34418fd13b8d1063b84f374418f35408d0d24084e9743d8e95406d0f643c4edb4428ed93ffd10a4064fdf4448ffd07bd11207b4fc34448fc13ddd1123dd480b3f78809419cfde44a50633f790cd417cfde42b503f3f7903d3b4d0723b44eb341c8eb13eed0ca3ee4b374408b3539fd10239f4ecb4408ec92cdd0922cd4a6f41b8a6d416d06a29b4fff4188a6d3b6d06629b49b341789b13a5d05a26c480b3ff880907bceda07b40133a5801187dcbca0f8c37e0f861d709183172b88315872ca0a2becad62be4a472b88a455c7caee5c74eff28f8efd871c3728cd61932bba1913a1c38e3a15c630e09c61716c39271661bf0e3a1c93d8c3923d861070e3a105844c39284460db2bba0d9833c39283347eb1f387e91fdc7ce1fd4d272558d2507fc95a07f43cb0e283c9100c38e10044070e3840512bc39212b4b132b98b112c3cae62c34b0b2b98b092c1cae62c143ff0e383fd0fec38e0fe43f70e383f5262c94e262497f253897d261c94e26148971f588951fbc7ce1fb47f31f387f123ecaea23e4b172b98b15208c7d220844bf0e484bd12cc39212c44bb0e484b912dc39212d48ff2ba88fd23dcaea23d49032ba8901241caea2414e672bb8e65395caee3954e5f2bb8e5d709c54e70945e30e585e10d1caf20d1433b2bc83390cfcaf20cf43432bc8341396caee3964e632bb8e61859c75e8d06157364a2913f5c3923f561530e4a155853cbfe377611b3788dde3e98d828b54e0f3848e0e334a1c2832e1b2377434b2bc83497d0c6f215b5c5f203892a21f5bd709090a32828ad60a5a2c642857ef28d97eb30e8dd95c7cd9a871570b3588d4688f511f37f8e89421cc968c650472f78c4938fcca23598e3d404cfc63c7500b2bca229401c666090a1e53fbc802839884e40190193c6e1ee2124f0b06281920124f030d5972115bcae208e8315122cac2083a2710aace063808b6903dc99615b92420aa80f626e89c228f8a2228b8a363c6848a37f8e563368f0219c914251794665139462355858a2458dde30a8cf21f787ea80a4f030aa80f627b8a3e288899628b924215b8a363c6848a37f89c226e8e563c0924227b8a2228d8a3e37f89c226e8e562ae86da3328cd20b18f0a3fb8f793fdd0f6402496b252820e89ca0f225a4fef34aa1b24a9a25644f4f7b8de8ddd3c6d8225fd983e51a8efb03986723c6448b122867239c9471122c48a39c9c5d03dc2aa3be80f53c2d1424aa971e4a84efb361a3ad3bdc7ae8a182950b6cca289e40f703d8f7a0aa40f70aa899615b924203d8ef60b68efa26582aa490a2fe3bd982251a80e63c6983e85982020a18ef24428f0a2b1a2713bec9960aa80f6490856e3bd82da8bf97f50b6c2da1224ef719686728ec94510b6caba39c982a51c9c5e039a1660808ef503dc2aa265856e4908efa03d865a8bfa3b25f640f7490856e26582aa3be80f68bf984d03dd24215b89960aa8efa3fb86da1c080f60b64f2b3caa2221eb42db490a3b28bf965e5ef97da35f82468bc40f7265924215b82aa3be8fee8c8870237e834e4ac92ae0b69832613824e49097be1628cb63fd8d8e0ae8dea378a1be03d8c1617ba2f93fdd7be6138ade2bc87725f6834635f83d205e911e3934fef86e97f53becefa1968e723fb4efb12286da0b18ad63be8e72599a3b25f197e2291a1868544fef8ec97e13becefa1c086fa5f14efb41186da2ae8ad62808e724b092be5f1858a1eb8fee42290862be89160b69839122ce725ff42ab265856e49082aa26e89c21228dfe39686f23fd8a2a28e8a1e8d78efa8d78aba39d946e5fe98425f086da083858a89c900f43e87ad3fdd24215b89960aa848a37f89c226e8e563368e5a1bc89ee7d09bd68d7970a2868f020b186da8638ff640480e63c6900e6105013607981a5948ac20838ada848500f3c6965a5ee982e05fa0c93fdd44e51894121628ada4034f0333694565fa97f25fb80e608388020a1890e1f78f022138ff6404570b8d7a11a82f984a0b1a2825c28e8a5975bd737f89c226e8e563368cb227b8a322899822612983e60c8c022b68802243888a1f788da6f58849122c48a28aa0ad3c5cff63c5611b)) (q (ReplayFast.packedGroup 6 0x31b839e784846a1179e8678a8dba87d88064154d2f17181fd309c202215980a40d9811215d80e5168a0a2158c2609a8ab22be907a304a2f9309d80e6048c2634b4db31f79dfd34bc8562ac945a28280a62659bc22be811641e907e6008c123fda2c225b828a34a89aa8534c2760488566038ab25168a0a02989964a4929a0368afa41e8c1225b962e34a87da84c98022109e863098c368dfa2e5073c2c24398312056817a07349832b38b11215d45a08395651fee0a615485a51a7c88a237426b0299e6108fc25a07f40e32fc8405029c0e225180a5049cea20c540a7516a122604812602980e20719566285980e2aea27a41e907e3ff8c123fda2c2081828a26a823e6028d6a1a7980270d885508fc9aa2ae896e37188562509801081ca16080820e6028ad235a82062628a1e1f69802213880224d9805049c0a603881c207181b65598946265840a51692964a3980e2aea27a428907e08d823e8b082860829c0a6e69baa0498e8e3e485a5029c0e2251945a8489812029866e5f3827e0a080e206d9566285899610292924a6980e0dd8ad62aea27a859907641e907e5f9a3668688ffe30482c60be82fe057980a2b48d6a1a7980224d98061e48802222822a09a88da6058cb65ec4793262a17a182469f35a8ad2287892a25e98061f6888a22c81ef3238691057c2c6252962e25b8db23a580ae20b980224a815e60181ee222869e3f740a70388946029454f37f8e5d081c20226040a703881b6559945a84898122858996102980e0dd8ad62aea27a41d907a30480de268827609080a608d97ce85997e60b190e60579802081980a2b48d6a24d98062228fde37c8e31081caba285818b1f7962d057c0524a5928e20980ee3a9815e39f40df89e907e8b08ff641e8ffe41da3662ae8a164a5928e8d1828e602820208282062b48d6a2508936262980260187da0378802839888a057884a22c88da3a390be3a040e3559945a848981228580e2153835e2b3964e0b0823a062866e5f38ea215b8f228b0828a080820e6028a1a260418b1539566038a122604835e593945a08e8a160628295153c0e2559945a848981228589966038aba89e907a41f8c123fda2c270b866e71a828a26a82361e4980a35a854e04598023728855153c54e00385f91e4c40a25b8d2e3718856600811670987fa1e485b571ad45a84898126039c2e19b97ce559a27a41f8ff60dd80e228589964a4929a080820e6028ad235aa27e26289be28787da600884e2168802371980685e9c6a06688fa18080fa0408892171804970bd45a559a27a41fa2c23fd8aba038a1226048a1626590a20a189aa080820e6028d6a2b4898a70b87da045884e60040e3559a12260480e20d7964e8c788b7516823a0b08ae2285894a2b0820e062a34619b97ce22d98023a8856e3c78f2e304962e25b882e36c89b13a8c6f23a8a2066055ddf3678e5922dcace28a8b05062c2c23bba14285a40e3559945a848981226592924a6980e0dd8aba89e9efa6028ad2062866e5f38d6a038822a176c26a17640e3516828226580da10288b677b898a60085a60388f8e856839e85e9ddd062defa6028ad2253945a559980e89e90768d98376036a1226048a164a4929a8cd89aa09d82425f3a3425f982c6439815a0749df206481898d0caf20b78e0a8598aaa05e819a22188de60163372659efa6028ad25169566603a27a41fa2c241da3662ae8376036a1226048a160a3820222d8d6a89f89c26008e6a6058dfe8d38e566018cb2811c8028a450f72e787f109ac2661da8d9e09a90f6062c18a0875efb5169566603a27a41fa2c241e8c1241d8aba2b580da84898122858996252820e58b896e1f6805e34b9efa09f8db2415882e6008c4221d5efb516820e265840a8d1824208d9df27fe85a63e3a15a3e8839e16d9efa179a0458c8e1e20a2631f8c5980909ac3e609a63172b28a1a2c148b741e8ffe41da3662878c42717887e21d98061ff87da22288de22d817a8e062ff2ada1c98becdc225b62f3336a2d737f8e558aad70a395629322288d98a1c5e6118864d8a0cdfe444627b2aea1c9897c116311a17e21f62572888dde88cc97a89f8c3684e6123848a1972888996354a2223778c3640d8ad2865622b25ea27e08a87f1888cc46377619725ea13b02587f1848d566516980a27f8ac2083a19684e81c68488afa603835e24f964e600823a885c7de0a2a1e258b613b8659566516980a0838ac227f899684e811660087de58b904e414a1262c8a2a2213614f8538855865d566516980a2b089fe036a13a8488afa251980d848d45a602820e2b089fe265907a304962e25ba1221f78d2a600a18328d8c4621ea17f2778de584ed566516820e2b089fe265a13a58b9042304a14241e8afa603835e59382c208ea16b0c597b21cd87421ca97ce605a3725f9613b1f687de600a1333118875848c99683b847e311a0f72e787e983bc3be0ee8215830d12a3425bdb203886d265c9965595bd71999bd5) (ReplayFast.packedGroup 6 0x10163fb0b0820e2b0896e410a1427d0df421ec63f728ba2018fccfde3c141ef34a81ed073c9f6073480b08e82c20838ac28d1a1e63bb8d2a850856e4a586f220297f5430c14643063ef1d187b18facb961a463e331f84b5232c0a60dc88c98f6cabe3b6519b29e8b05232c0a655d88ca8cb957e4668e6a55e519b232919a542a25f1d487b1466c8ca8cb957e4f9957255da3da5588d8e886956a04692968509076246a35d232e25e55793e6046957255d88ca467919a8f08dfe8f895626e6a14241da35e242891255b8cda395a3e76058d058f8cdfe467919a1d391238928e5e364981688f8a6f3598691232d55e467919a8f7957e8978d7e0908ad62ac894a8f695620b487226e68f22850a1ae3cb9076448a35e2428dfa3a58a6e39387fe232888632c88f655b63df37f8d4e3618f7a39563db467919a8f5cd561a48dde3288c9630f8c1640c85d22da63d351c8e6a51b63cf39a98418f2d7c239a97c58f1c13a12d63c355e8e6a55f63bf188a3af8c98eed8e9d8168e6e23e395639302082158e3c7d62aa638b05f83118e0c82a373637f0c5a37b1bc87b1606ccda606635f2ac8af98d6ccda23d63532ac9e4e6e663431f7a06d8cdc2d21ca83198c8c2de891480b170a24617f85fa07ca399004c80a004631f85092958bfcba68becc662da62db1e297b94a5c2d24a5625f0d69509338c24208e835a591411b0469466282983d046c9fe27c9469029c11a0298a328c180a60da8119337cce23378b6987dce563968cb21bca1f623962570b0a37588cc2c20c5622320889e9057c96605788c1885cabe839815e25961f740e8f2e0c661f36ee831187be1420c6411b046a36a029619741d8af985bcca21fc616b3858e65603c2020ac580b277887d600c80e23d485b0b082fd046d80e046885a0809802602a14f2ac89f224687de70958173289085604c88a3f758073608d25559c08e1fb485b0469802603980a2ac89f2029891a1f78afa41d907a41fa3663048ff6259956603da1326048dbe39a885a60580da37f980639589c285b613330f8e9d848cbb21fd580732c8cda81198057bec1960125e870318405793e2362be5e1304382a577fcdfe77ccd863955dd304382b571ac5de34945db25085d9046d56603d8c42029811a71a9dd277bcc42250887611f80962ee8215774c0a6773c11a8405c6b28e89e270dc94221f5c2f27982b5420d7024205bc36f0896d709d62e6f0cc1241e8af96eec9aa2375bab244a2916e6c7220b4a1d56abcace84757e786882f95f3ce0a38d57b38b1a279593c24219ba345516c76a0cf529b1f78abe87c962d4a5c73215b529302387f14a3c9e60cf48b724988b5446cc3e37750bf8c8896d311cd9e1da8e6530dcdde3118c361fc4f1b1d98ea33858e593a0ce5a39586f232c831e23888175c08f25030c0c22054e7f36585ca3494dbb2238cce23d4d2f0b7834931ec85a309e1ee25949970978d2d260e31a39548ef31e88ee22548b720388f909ecfa68b9426b20088dd029c0a6242826a09e8981176c11631081de0768876023827f04c817509ec26a029890a516835e593956608e8ac62b3a0de09d98026048b062848a1a602820e22da21509dca2e2c1426b029890a265980e246891260098060458c427178876287826a077808e0858baa343426b029980e246980224289960458c4221d89126018376400819a22481d20238175082c23a0b08311081d70623641cf1f7962e22c815f408904d049cabe04940a7029894607341271f78f1a58b40df286a305029c0a6516980e082a2fe41da366037823226a824208e97ce5938e6a605876a36783460cf817a0668aa6601826a39940df037945a60381ce082a2fe41fa2c241e8c1286890768508a0a2b580a6265840a0a2828e19b97ce5598aba049964e5c897e60b190e60bf815e6028d6a1768dc277441270b08125037c20a073945a03780da603a2fe41f8ff60819565037c0a651680de09e82766ee40df603820a51681ce559a2fe41f8ff60818282037420b516980e28281ce02989964a4929a082a2fe41fa2c209f80da03e810206c828a08c823a593900a8b6833909fd80e082827e602a19660448572158d522b4a255215cd5288848070ce82de1dc427f60495662ae945a282a2fe41e8c12265896e58b8d2a1f6a1821f7980109accb2239420b604945a080911a55941cf0738ace0298b12073c20a215980a516980e282826a0298996773827e604866e5f3956689e907641fa1428b085da593823a07380da0a245db08a92924a685d909fc20a0299dce215980a516980e28289964a4929a559a27a41fa2c209f9bc20a280fa08c823a593900a087427f516980e029826a215980a559a27a41f8ff641d8a0a2b5899609f8ad22888d5e89798026ab897a1f68806415884a35b8bfe37948076008d5e288883688c9e85082d45a6038a0a2b5826a02989960a0827a6f081166008c2619b956689e820a41d88063e3840a1699e4d201daae102a15a)))) (q (q (q (ReplayFast.packedGroup 6 0x920c4327a4647f1c783d27895e872ae91095fccc7e12c43072b181660c1430b2fc9e850bdc2f6294830925cce425fc897191ecad23288d6238a6477238a4732928af991bcc42717646b2958e95919c0922624e671018d9a2fc8e65842c17e0c7462738da10a38c43870df838618962a38a890795f9d7e63c76463285828d917c942310887d916cf8616864572248049914caa20d2642f287887d8aac4b631f8c723415e2f1519e2d081ccb6200888a0818e4d3c2e42e3c2610b37f98168aa4f0b3c2834390b83460d08262842644f04080fa01257b35eca345912c9263368d09911cc0a4178f45910c35a1d287b9407c7de2008ab2407643f3108d0990ec2de0d06437207819623e63fb045a3f990cd0121aa642f0b5825a0cf423f0b5823d903c9f22ae8f1e850a1a23049076903642b30280ee42aceb242a642722288e1908ccaa38d52a709092a589ac20e27f82c289a641f27e8a0e533641b32d9d718a9c24208e95114a3cd7635c95bd2c3d28e2c389c2271a2a54a3ca8229f875a4a3875a396501f839a216407a4133fd8dbe21262772b0824289d640b0b0856d901ccaa1a4415f2af87de057626b091a26a87563fb310894221d63eb32a85318f3e3ce8fea3ea7e0850673363fb13184f213b9cd58fac4d61369cf58f3e3ce7b39ca61389ea18f3e3ce72884fa7aa63df13184f613b9fc58f5c4d6137a0158f3c4ce1329ca98e4e01e74384e27e762e3281a2e120bce6a6544293252882e410905230490562c890ee0a48836373638332a85298dfce6a52c498f08ea26a15b497335f949520bc94a263897220b82923bb8b2241590fe8e0482f20b884241590ea3736353091824250962e327e8a1653b4bdf2f88bde27a62db53c8a0a67462bb3af82a98a8cffe22f4ebf2e6a3e91bbc3a23af86ed8a3caf22bb8781891c2420a3585f1cf874261757f335c8d7652657d735c8d7664452ab00684b54a9c23a5a648cb24b8b11147c51e0a645cb8668f89046c0a623285ca0dc811936dcdb63a5529f30ea21a450cdde2778d5a21fa39221b411b046835a596411b60f811a519929e5f5a32e611a3ce2ae92a64aa8d568f591425fc529f4a798428918e6a61162472ae8dfe4a992aa8918d926058692359a23e3978d061d3890a5fce2da5fc624737fa24a395874e33697f25ee982e515c9121e2529f2ae92a64aaa3de611a25685090762be8d56450d2a64aaa33228d891a60745cb0298372172485324b9461202c23a4a58f22370a2c28d145cb23280a620285ca046946a21494528cb94728a39469172c35a2b0811a51a8852514a32e51c86923288c964a7907a304a1a241d8ad625294120b085ca58b82fa2268fde37c8dfa38c945644fca821d1a245172d46a450913e08085fe1728e6a2da946e4a8cc16377485321494724a8a28f39a8d5651b52a321494722b086923288c964a79076850a2560d694114a7d14244f8afa39a891a51b945e4a6ca365fb8fa68ae485344f914237f885236498161a4929a359a23d4a6ce5e1d6874e5048d06515890a8d44ce388da35d214cdfe8928e561d68cda504944e5188246244888a05f8e81202c11a23280a68df8ce20d6929a214984a046965e2028dc28fe4853083811a2b08d8e88698223558dde2ff8c3e49080e61f7962e41390528498b228a888514a6c11a0d6929a1ec874639a8ade0838ac225296625fe82c237ea2e24a5529b4a7823a8978d8e886820e5948d563778bfe30f929a490529f8978d8e886820e2b0929e34a896e8fe8c12594907a8a3529f3778c3e4908c2a3058d8e8868692325929e039828a8b0907e8a3529f4a8929e5f4c2aa39f8b69338c0a633897da5f4984a5938eee850a256879c35a59757d309097d2199a13249057d30838ac28798d2a3778c3a8c49821338c0a60d680a65f48ce20838ac20298e6a5f796620b0a2569028f1e2bea1a230482fa229962d5f4c35a3388d560838dde2ff8c3e30e924290186665f4929b039891a4a664070838ac28d18eee3bc8c1258ba4061f797d1901e326850a25643496418dfc8ca04680a6901a4128cb98520d696660b0823a8dfa3f9904c20e2b0a4124ac92ae5f6984a613824219b8d765938dfe8798eee34aa3261a48ca2605a24a39586f288f862216aa155904c35a90464176058691904c20e2b08ce2904966659896462bb8dfe19b964e8798ef28b08d2a304907e58b8afa1f7891238c96525958a7a433637f370a3468df8eed904cac29028afa0b0820e1eca4121bc962e8768315904c2c20838ac21ec86f20c58f1e86888a60be640b0b090768dfe1428df640702988ca046820e906a4168cb8d8e886982a0d6a40a08ea3fa34a8dde30fa412901641b4ac92ae8f7984d905c0a60d680a6232811a0838ce2902a3fa34a8dde30f8c3a490a4120a2a34603986665f464130b08ac23bca2c28688c1241fa40f0be962e2298af9902d66647b91f28f7640749080e60a2640328d8c3a21b4e0f3618e5a3838e618ffcbe6) (ReplayFast.packedGroup 6 0x8b6485b2ae88599a8caee9a846a72ec86a5926c24e9266507033a505936c13a936641f285a41d12bc14612b632328ba3a1516c26651650cf1d7a3210e9caee433437b0de83a59afd042850856d709c9f22ac9c258b4c24e8b449772868975925ca329254b0f0d88b0d9aecace09d66b73829bb5915c5d2855481f24088fe207a4558b4c3528b466b32aa88ef05288ed882cd9e882548b22294899abcd7619b8dcd9aac2de0ce42b70d3824e0ad900a03f66a7222a5099a8c9521f48a3e36189e99a7e05e74488ae814669b35586919a5ca0a27f93b19a4cb4e2d09bc6312668f2868aca25e668b059815d9a1c9f628393b99a0caa638d667f460a67b39a918998eca4227a5bc7250a65541cdbc698e90727a7843a6fc66771f387d228e88798c7e31e41066730e684de142a4b999bc6b62aa666b939852982cca3a1f387d2310a0b1981cd9e98166673828aa9998e00a76d853e7ee665f242a402996c91224693858a8cab6244888a8a8a35d995c7ce1f4811228e8871994c93698f664b9928e76993ce724f6664b4dea64739a9381990c90e8d0663f1f587d28d6663b6f19c1a7b784167d164031f387d290064872aca4868d766374c9a63328fa3b198bc2c6441662728f89521f48d8e981c25627a65df1d687b1338cce20c5654b1f3a501194c26619461834e3a18249a646308b85fd8f8c7de4da5bdb4e587de4f05b8319ea4616d0c3b217e4893063889223e5acf2499bd96b2ccb26b0cbfe33f49772b2897d1a9c9761fd46a31a98a6a1a8510727f91056aecbda31d8b696acca328645aab051a3e16a8daa26aa9b0a13b9ab96aac4ca9815aa36cd9ac21359af96a7c08e687cbaa08549db9679b2e02989da6899a1e6cd9ac2135850a6be851e6d05a1f9679b2e02989da6899a1e6b284ca13f9aba1479acd687e59e6cb80a62769a2613b84c66e0851e6c249db9899a1e952a5de2765a1f9679b2e0299aa26aa9a1e13284fe6a7851e6ac662b663998639a9989989e59e6cb80a698983ca022809201f89da687daa26aa84fa68766272a28a722eb8bb638e662364b992639a9929987c016006819d986d99a32d997d698c17e32d9a61147c13a14766170e583921b366133228b69944c0b2944506f0df906d983c5c21df660b2d184b5981c4c66b25b836e09b3613d9ac9929c08a92966030238215973e5ce0ea65ff04e84ad97ed50239c94f997dcba297cc08a0f265ef11b924197acbe60fe5a2797a9a3668f84ee68965eb97a9ac213e9ac997ac4f21419b35979ce725e865e30b4856d977cae62bc810e0dd65db059901f283901d951cba297649db2b989da2bc89ba95165db11a807e0f265d73d08eb203a65d303ba5cf3ac8f41947c4ce94765cb39a95bd6d8cd4a2da55ef57995ea39a95ed6cbdb2e6d865c7199a269315cc5612565c3622989239a988d96fcbf20fe4fdb3b18fd9265c21a26565bb03183f596dc74264b65b31c6873e61665af02f83fd96ac0be0fd459f172859d969c0be968cbe60ff654b17ca549967ca8a29ca421966ccf607465970718d09964ce6a553573f5ce974239a973d963c5ea38c658b1849535961d28a95965831c6870e1c096856cbc7a21e99b2d0fcc3f21935b636d887aa6cd657f5538e72555657b06b82b1958c0aa95865772fc83fd95cc0aa0f8656f3178495911cb7a2f1a4460e8656b2f18c09959c0b2159a5632f483dd957cc5e946655b2c68b2a3d4655731f8bf2339655306e846d953c146833654b2a28a7238c65470ac8375950d0768d7653f305a1b18d7c9f28d7653b5dd89125db65374178f5d94cc53e946e51a164652f2fca1bd94ac0660e7461f05180c6067461b18789ae1866527016a0a5948c0d203188f9947c12a9474863218a179947cc5e150859a946c5ca125651702c8bca944c546166a1a60f7650f04a8536125650b200891623765072798e563968bf218e8405940ca222b48d5225e64ff335881a23d64fb2198b9e02087f5057c9f6057414307c814201264f70318e6593cc99226a8afa88d831593bcd763008dcd236d08223664eb73d9ece143a015939c4b212f813a14c64e30208b9e21987f1937c8f606781d1936c516935c08a05d64d319a83d27d664834c5917a477a2764ec403b008803a05d5be32ea8bb21a4501f246901d6f1dbe210f84261159bc56f8e482112841a6f864839209bcd933deea1419d0d7aedeba7f09f0e131a0117aee4ce13284ee7ae64cf7b784d67e45cbb72e9f0e74b84f28045cbb9339d0613b9cb9933c50613e9edd932e4be892981629b64c707d85e1930c22e18264bf892a4933648dfe88f8e5d137e4be9249cd61379ca9924c4ea92464bf74c9f121369fc592ee4ba13885067af64bb73a84d672f64b70d9811900bc01600b822d92cc41a1099ecd92bc03e009817592ac66e8a764a72eb83c96f0c9f26f064a33729d11927cdca7e8649b0d4833d338c9f233864970dba305924c50e7aa648f7938311922e1a20bd648783a8301)) (q (ReplayFast.packedGroup 5 0xeb53e34f983b24f867531f7a75281167c784a8cda24b8a7a29f88f69f0c9de3956047243a0459efc67a26367bb04c81dd236c80224588d987be1ee3f867b72508d0d9ecc9121a767ab336a1699d4e7529ea67af1f7a7ab27e8abe259613784d8aa99e9c676198974d85acd9e1d8a1699e8cbaa1fa679f37fa79b1db8e599e5c2567735b633599b619e4c92e8c56137385a1361b2a78f32188959e2e06e22b9d29843ca1a843678724b98398a4ccb28a4678387a896584accda24b88ca84a8b059dfcd9e395677b3b68f1d0f9c3b20f96777222a3d99dcc71a1c299119dbd06e02a8f499dac3b28fa67675ce858649067631c6871262d660f1b3a60e1b2675f1c4870a618675b37fa4219d5c11621f67535c0904d9d3ccda9c2674b2fc8479369cb4e2d78da69b567471fb87ea85e80822e7847d9d0ccee395673f6f887e99cec11611e673708083b218267330fd83fa0338f399cbc15212f4a4b31c84b90f9c0fa0f9846d230c38a0e4852522ec8ba29288c19cae72a1cc8722644672b656873e630479335a87919c9c9c2271864d43dc85e43d672327089c6192498327189c2193a6ca260671f53d87de536660318b85e12eccbb2980463718d863227a671b1d098619c5c9ba2aa671327e8a0e6685def0459ded7bec18e7be670f9c387321d098719c3d95a1ca98b59c2c93623f43a733683a59c1cdfe38d644b14a8e0693949830f980490e9c3a69128a9e2238c2e26067031caa5e19bfc91a66a66fb34aa4059bdccda37f8e566058e359bcc80e22461372bb8e1684d86c91e4e27e28787919bbc38a17d66eb2ff88759b9c4861ab66c31c286fe6326583960a6c25ac492328a892287e4f9b20588dd1b0c6fe08ea5e21b08f999b8cc1e30ca2999b7dee28f59f959b6c3b211b66d71f4895227a5d0f743891257c66d305b817201260ef83b847d743c90e246960907fc5ce07f4b477438962721424b2ce8b4631241ff09281fd9b3e00a7b5850a80c66cb0e5838e19366c7802a01e2589de99a4e00a80388a28056677044a69299d66c31bfa6c1695c87e21c8b9e0855a536959a5227a63db252a3d9474d1d2475804946bd1ae46a8049309cc262125dd30959dd147fc60a17d8d1e17851fb47e91fe0124b0b24c8b0a26f89c623e8aa20ce418b2af81899b0c6f61c0969d911c43e91164ef19aa4ed945c42694548ef29e88ed049c9f604966af285a6ad96cc74296c650f133a50d6f0cab26f063d7131a3d58b6e2e2) (ReplayFast.packedGroup 4 0x5c0907691c88dd294caea93fa2e915dc31a15d8f7e3c948e33958e5a32c86f291d831a2948a662be908223862eb2da8e1e8ba68532948af91d5cd9e1d58e61a13e36641da1c9a12cbfe9ab64773c9a1425c0907691d635b24da359a11c1c2343481b20690c9a10c91a1e2683f1b79925a0ec7360b0a1d5a0de15688f5c2f2709c2da0cc6de029682f083896d072c15a072682b0c28479a09cdfe91ea491a08c6de9f2489b226a3d9a07e27e2628a1e85e64939248e59a06ccb29df6817246987da04d77639a977da03c66219e94911a9c0961a958571c29855a02c9be23e61a7166a1a60f54f5f4188f5d1b0c0e61b0641b0678ce605fa41907fc21a07f41cb07281de05e890a23766c31c6a6c1a01cd6a8436803108a5619ffc3960e486bd9fedbe2085633b35aa3391e4cad21e467f71b8a7c9213c802243884d9fcc0c610067ef395a45688f571309187365c467eb2ea8ba625e67e709187368e183d25c967e3021822d9d5c9de2708c429d567df1ca98919f6c74261f67d7244817e90960ef0458c4283ba3f99f4c0ba01267cf16a83ce193422343e830107fc2e207f410b04282220a94b372cd90d59f2cac60598301514c16651458571c498550ebcb7a))) (q (q (ReplayFast.packedGroup 3 0x250a755365cd9671a6713281a711062c9f60626313321a72d0a4ca120a4529f28d929d081c90e0814c7b27d8c7942fc9fe8c44fef27f90bd376c90e3fb4c233088dd9a20ca22354a201a1fce1677c48e305f88e1a1ec802a1dcd7e8dd8a5e41568731409ca92cdcb3634c685f05fa85da1bd08223750d319990d1a1ad72a05f976d6f5c0e66f5686730a8ddda18c23a0c74fd33f48ea99bcc92a9bc685730ba855a17c7120c74f973e58599a16c72a62f68573068b698e3c9528e366ef0e5a6ed6e0c23a6e061f32ac8965298e3668508a6a298a1f191cc4867df62eb3c9a142) (ReplayFast.packedGroup 2 0x3e082d60ad4c8732184b5a22d55a39a97c60b08a061ec8dfe1bca8526ed944e5ee866ea21c20e26368530d987c19d5c20e442672f0b486fe0c666c30958d8e9b264770c7831a266a851239cf2691d970226488e5960e6c29604b0b0d78b0993bca0e93b48ef2a888ed87cc9f287c5c6b)) (ReplayFast.packedGroup 1 0xa25cb96312613f29a8a5a84f83215c1c31e0c689aa26b8a6629a88ea5c18e4da24ce16395688f1aca0cd3e0ccb29d442b7))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(3,14315832778760),(4,246989877151181639122422788),(11,28494080647),(14,45172365),(41,25814925356),(48,4439367835581750919),(50,32130567823),(55,59091616),(56,32125832838),(61,13217269045277),(63,6836921314120841),(66,22724817541),(70,7470928281763884),(73,3665026609351700),(80,3500503850672786564),(87,4088820295307788),(98,45656347156),(114,6022447958172666893),(115,1948797853168603668),(123,60013),(127,49099411),(129,2292129223619673135),(130,19657938711054),(133,30657317508),(135,7507624615810182),(136,11300513693053964),(143,23932512403),(146,17074032578728),(154,11757088458445326),(157,33479309520),(158,4494185913276007586),(159,23123008132),(161,19248976242696),(164,293118359199224309131521044),(166,31854777994),(169,21515020424),(170,17279518606498),(173,14869487763097),(174,17132664728712),(182,16661983364258),(189,19524392069132),(193,9996490889245716),(194,32125832847),(196,19657937923086),(197,19662099985430),(198,19662099985422),(199,19662099983374),(200,10066995192540174),(206,11016497343630),(207,13078217176214),(208,3501489495608204420),(209,13078217174158),(210,13078081645710),(222,20075359784997),(225,10915271776421398),(231,20072003291652),(232,20079520534565),(233,17551302427810),(234,20079519484420),(235,20080191621636),(242,15691170269828),(245,10347922430381574),(246,10351222040580135),(247,10351220965264902),(248,10351222039006726),(249,24607281799),(252,8671254341561479),(253,24471752326),(254,30917873831),(255,30914203270),(256,15829951401606),(257,30917873286),(290,9998211568384537),(291,10488934797694474),(292,10492234943715371),(293,10492233332577802),(294,10492234943190538),(295,10492234943714826),(299,25009673871),(300,31455795371),(301,31452124810),(302,16105367230090),(303,31455794826),(311,8315216172447789),(327,62215821),(334,2220813917628941),(339,66968766),(340,156453),(347,19662099985433),(349,1015689508846934176782),(351,34274623129),(359,20555726347308),(363,21035958691349),(364,10774259679127079),(365,21043474884114),(366,21043475932690),(367,10774259678340626),(370,156459),(374,27022938784),(376,16655125669522),(389,20149464254508),(390,10911423485731878),(391,14179207298191),(393,8989224335672482),(397,4006810751191576243),(400,25549431974),(401,115360),(404,16930540702879),(420,125164),(423,22963063393294),(424,11052161512006698),(425,32935873173),(431,25550480554),(432,2182315153505402393),(443,1803695848566049308),(469,34288009911),(482,1750639123141246489),(484,109204),(505,5840788570236004868),(506,30657319109),(507,28506688132),(508,30654171780),(509,15696547383940),(510,1803695023932328452),(513,2346201994618463923342),(514,1173552113320820750873),(517,171807),(518,32004480654),(519,2198916836179791387780),(520,15833181032070),(523,4583129106379745338),(531,11546531981461512),(532,4060605038571575320),(533,65383081),(534,9999035523676692),(536,28103232137),(541,15970888681608),(544,5622642505926594584),(548,27971652747),(549,31461054090),(550,7516303142906246157),(557,27836125838),(558,22829382797324),(560,45434508),(562,30256766624),(566,12427655529665609),(567,11757088458443790),(568,1206513731101948720733727),(569,10105486972067342),(570,11759150042745870),(571,16453806429839),(572,7335878509758284834),(573,16383207118022),(574,14321487285390),(575,16383207117966),(576,16383207115918),(577,16383071587470),(584,15973171958408),(601,11970670340647492),(602,850138489812765391385),(603,11970670340647444),(604,8738251657244184),(605,30254925972),(606,16797136956100),(607,15147331848340),(608,2004972976303206110340),(609,16796599290004),(610,16797136160916),(611,1587452352362197524),(613,24602292883),(620,7786378383466204182),(630,114368),(657,19662508932634),(658,16311525660298),(659,19532855917076),(660,566856016033880803338175642),(664,14539608926469646),(667,121061),(702,24202299093072),(705,30256771280),(706,15491464511118),(707,34284602015),(708,30256767136),(709,30255718560),(712,221977),(713,199475),(717,1108916347364581606434),(721,4400730155536113676),(725,219929),(735,23130348164),(748,32939018893),(759,8213862748890262),(771,24755145314344),(772,213845),(776,8777846451187913),(777,548755403131451269745732),(781,17143950561924),(785,17557083483807),(789,10492439491008010),(794,8354875116201114),(795,203559),(798,1071787896534284404744),(801,27291375242),(807,8530935482505890),(823,4602202692574348450),(824,1750392832935080982),(841,17212950832818),(843,13081841052814),(845,55939732),(851,17556951106722),(869,17212682106551),(873,4584398230452530326),(876,3753901208813736468),(877,3885222683124822471190),(878,31595798214),(886,1660426326270547976),(887,65399016),(891,23124581002),(899,17556937735330),(903,8847113526539938),(907,20280848440360),(911,117468),(915,13449173917031486),(917,34291182830),(918,34291182782),(919,34291178686),(920,34290130110),(921,8989220301000326),(927,33618519735),(928,1206513730503195102030862),(929,31320526479),(930,34291150495),(931,7298155903778819076),(932,207637),(933,7588219999861902358),(934,208749),(935,127720),(936,34290105531),(939,203529),(940,207625),(942,153357),(943,119525),(945,207629),(946,199439),(948,207631),(950,7516303143849202714),(952,201493),(953,203541),(954,55675557),(957,416168888682548992158728),(958,1533796807164049945),(959,33481125529),(960,15487029034649),(962,6838846671109764),(964,219933),(965,221981),(966,34290103967),(970,10102389892739120),(971,221983),(973,201509),(974,8142874722520726),(978,10384342939601924),(980,1007260601101019797544),(983,188199),(984,32123213453),(985,10524531889821736),(989,211759),(990,65399023),(991,217903),(992,8417395577495113),(997,27906696304680),(998,10103422970268686),(999,201523),(1000,203571),(1001,33484295896),(1002,34274635417),(1006,204601),(1008,211771),(1009,213819),(1011,6838640511356036),(1012,162569),(1013,31858448013),(1014,162573),(1015,7444245549811274778),(1019,2092913033848825864),(1020,222017),(1021,215881),(1022,191301),(1023,213837),(1024,27836125855),(1025,2092913037880341012),(1026,21516594315),(1027,10032021148561456),(1028,161567),(1030,215929),(1031,4263986241245708),(1032,217933),(1033,127713),(1036,8600678766301346),(1037,65383060),(1039,208721),(1041,8742729321386152),(1042,1588262765723400729),(1045,7444104811786046486),(1046,7570346339377648666),(1047,208745),(1048,208751),(1049,208769),(1050,11842745355909),(1051,20217631100425),(1052,15965241806889),(1056,181071),(1057,8989020462875810),(1058,6767926818665001),(1060,16448427742887),(1061,7155734524663464994),(1062,199463),(1064,1750639122732821512),(1065,8178677569393288),(1066,185097),(1067,31858448555),(1069,5480287018699479080),(1071,2995695673160214),(1072,12530075127439),(1073,33484826837),(1074,31998184590),(1075,49114783),(1076,5588935739084911126),(1078,4439367835572841607),(1079,203637),(1080,65400021),(1081,1750498381620848652),(1084,1588262417285523468),(1085,31327619716),(1086,164637),(1088,1155071743219214861),(1089,4087236378506265),(1090,1659510221278818836),(1091,211839),(1092,17557075361978),(1094,65398953),(1095,66940575),(1096,17557071953058),(1098,4367909821395862690),(1103,29712807607),(1104,4494291740732268745),(1126,30255718603),(1131,3283766948358286364),(1140,3824198903642761244),(1150,1681505132091699915806),(1151,12806293366930),(1168,23129511976),(1169,11263473901919785),(1186,151333),(1187,17479206497820),(1188,30654171789),(1189,19670831480345),(1190,4494186326662677666),(1191,33475895497),(1192,65399015),(1193,8738252460667415),(1194,31452124805),(1272,5815872671201304),(1291,5119331988141257753),(1292,6415121025106489),(1300,3284682693340835853),(1301,1750639054421769753),(1302,17548070436506),(1314,1985390081178635332),(1355,65399961),(1369,28506688141),(1403,8953903055929372),(1419,11969020535539732),(1427,9859950664497689),(1472,217935),(1473,5156593958729039374),(1474,8988883288425634),(1475,31998186126),(1476,5588619149530911263),(1477,59095241),(1478,115353),(1479,34291176167),(1480,25146769567),(1481,5174288396265999382),(1487,8953903049628712),(1516,1750392832129249814),(1523,61978811),(1524,4403762215514631842),(1525,8952248132759136),(1529,10104240880494604),(1530,17144231342281),(1531,33484826825),(1532,32126884011),(1536,16383207118025),(1537,17213353486002),(1538,8706511870202504),(1539,14863981678613),(1540,7444245549811277338),(1541,17556680574114),(1542,4602094451848417324),(1557,6556808893985823),(1559,7471610895302175),(1665,153381),(1666,4511425704489982596),(1671,31865277060),(1673,29973616685),(1684,4439155484330061838),(1685,3898583485611839620),(1688,4295282735464603167),(1703,31865277069),(1704,29975201837),(1706,32123213455),(1707,59085472),(1708,34284585113),(1710,4530145099213014178),(1712,62511209),(1714,61922921),(1715,15971963998916),(1739,114241),(1742,66974361),(1744,32795876009),(1752,16867739141282),(1760,9859947973849620),(1766,38401764895),(1770,22967094648390),(1772,66974421),(1773,128213),(1774,11757088458419726),(1776,7984500744212),(1777,52790937),(1781,1750639125022396953),(1782,8951425934359621),(1784,117445),(1787,30254932128),(1801,6677218756628),(1803,33193800328),(1805,15971962424456),(1814,31452124815),(1815,15971963998856),(1816,20493313791503),(1817,147229),(1818,64852649),(1838,15964967063597),(1859,7895482429121052),(1907,13835337804948),(1908,14868013203609),(1911,34291154103),(1915,28506935957),(1916,34291184366),(1919,66974446),(1924,22724817556),(1927,65398935),(1931,4293278460916555279),(1939,19735533105232),(1953,1749582213826228756),(1966,15965778661421),(1982,7296518382493316),(2000,19679682507801),(2065,44857597513),(2089,10280714513697284),(2090,8811378329066123),(2091,8953903050687020),(2092,27028968089),(2093,17548607307414),(2094,19662508932637),(2095,7894104281219645),(2096,2236333623835939931298),(2097,25028545501227),(2098,8777020206580898),(2099,32126883466),(2100,4185190413478416934),(2101,32811104443),(2102,34288008379),(2103,115401),(2104,29712021170),(2105,11687544483514380),(2106,181021),(2107,55677609),(2108,174877),(2109,31328407749),(2110,181077),(2111,27019784854),(2112,13833189533832),(2113,27030023335),(2114,10068167589903894),(2115,32808217236),(2116,33733826186),(2117,203625),(2118,8777705787065506),(2119,30256763552),(2120,16864778488452),(2121,217929),(2122,34284615887),(2123,17486887361703),(2124,127657),(2125,1206513303092462976857754),(2126,30654171797),(2127,581941131747818552962062),(2128,211743),(2129,10351220562611727),(2130,1659615777616837140),(2131,13041439252),(2132,27295045803),(2133,34289608370),(2134,203557),(2135,26486067365),(2136,185137),(2137,25146769038),(2138,34288006839),(2139,31862131332),(2140,199467),(2141,28506688165),(2142,52529829),(2143,17143959761095),(2144,1178123799146355853660200),(2145,164639),(2146,4511425704497862283),(2147,115359),(2148,34284613792),(2149,28325467697232),(2150,201515),(2151,153383),(2152,213789),(2153,974504720756395526),(2154,10383794401466408),(2155,219935),(2156,8777776389260450),(2157,10913279717174822),(2158,65389209),(2159,30914203279),(2160,8989158574228642),(2161,59095233),(2162,24202299088921),(2163,12004201134830612),(2164,2092772301059929108),(2165,19662106279450),(2166,174879),(2167,34290893499),(2168,174873),(2169,4042027691321350174),(2170,215893),(2171,22067281671182),(2172,23380216818244),(2173,1206513730503194565161998),(2174,8177645703238280),(2175,65389216),(2176,33484288183),(2177,66944183),(2178,34274635414),(2179,17136700190367),(2180,33482186953),(2181,2092772303757412364),(2182,65400009),(2183,46745621),(2184,1163827537165161588665478),(2185,181057),(2186,8600684415003336),(2187,13287462878874),(2188,19662099986966),(2189,181023),(2190,17132664728724),(2191,8988677133927586),(2192,65661153),(2193,9857679029449236),(2194,66972862),(2195,66974398),(2196,25550483114),(2197,19670830431773),(2198,66971873),(2199,50687647),(2200,4087235842161177),(2201,19662509981209),(2202,1533409160056289817),(2203,146201),(2204,9998692604721684),(2205,4087235848452633),(2206,24202295917081),(2207,16797136956052),(2208,34279882938),(2209,4439752590419635349),(2210,8378010180539919),(2211,29980718262),(2212,22984404278854),(2213,23124056708),(2214,8989294401258658),(2215,1749476389053805076),(2216,7434744929804),(2217,12528158519831),(2218,27962463882),(2219,64075963),(2220,64078523),(2221,59095256),(2222,17279921783970),(2223,8777913827689634),(2224,215833),(2225,181017),(2226,215863),(2227,64075931),(2228,25953123993),(2229,66972910),(2230,8741145934869076),(2231,64083676),(2232,15421656855129),(2233,8600822928737442),(2234,5173551314386062350),(2235,32798240404),(2236,66972879),(2237,14320129347717),(2238,4367909821669803170),(2239,4422058708693517474),(2240,5590769657777778198),(2241,59093152),(2242,65653468),(2243,3500503713234621574),(2244,53310635),(2245,59091664),(2246,8989020060222626),(2247,23450402700825),(2248,34290919649),(2249,211767),(2250,11970670340647497),(2251,66945719),(2252,17143955555490),(2253,19661701529102),(2254,65657045),(2255,4087235841634838),(2256,7331829841433148),(2257,9857472864203286),(2258,30256742553),(2259,34291162783),(2260,8736602387934743),(2261,3752841000827772457),(2262,34279888070),(2263,47270111824),(2264,65386683),(2265,211791),(2266,109209),(2267,59095193),(2268,66942647),(2269,19670830431770),(2270,98879),(2271,4582211976243213336),(2272,45438116),(2273,19661164658202),(2274,10068165572441110),(2275,17209723291290),(2276,8596687921635373),(2277,9857679023157780),(2278,4602484650471949474),(2279,4602449393339115564),(2280,34290919640),(2281,4602484374922953890),(2282,64054435),(2283,159513),(2284,65384631),(2285,33484826777),(2286,33476936866),(2287,5066202005209113622),(2288,8953896051693596),(2289,31452124813),(2290,8953896051694636),(2291,22860077101),(2292,4584394785862998040),(2293,31687202341),(2294,14680279575991322),(2295,16240626391589),(2296,7472512969771584),(2297,8989020591850658),(2298,45435020),(2299,50689719),(2300,5138402540597580826),(2301,33484292791),(2302,52791465),(2303,31320526470),(2304,33474843331),(2305,125101),(2306,19662099986969),(2307,10104591994860564),(2308,3885223492365112872004),(2309,17556682409122),(2310,161281861278341021840505067822623),(2311,14595412521561),(2312,65648813),(2313,22967090191886),(2314,970295055908100901892),(2315,8177439543233672),(2316,5174429134292280346),(2317,27971654791),(2318,13081841319566),(2319,31998448297),(2320,50689695),(2321,3912690523461669),(2322,17280312892068),(2323,6837403558417545),(2324,13975596903566),(2325,34289608379),(2326,26671759776808),(2327,14870436729480),(2328,8599579249419396),(2329,8600133714397829),(2330,7588219999860067350),(2331,14871242822280),(2332,5985405233028653),(2333,6351137682297994766),(2334,65653461),(2335,3428587325617888809),(2336,2069861262219413602360),(2337,1750392832666121228),(2338,28664082475020),(2339,896327513964255128590),(2340,8989225404431522),(2341,59081369),(2342,13288402138265),(2343,11698578946090),(2344,9636994643980),(2345,16309645560461),(2346,2183159165579178516),(2347,51206285),(2348,11284102795815),(2349,7472372869529644),(2350,4257390680305859117),(2351,17554119163042),(2352,8599577370371204),(2353,16655125669525),(2354,34276474018),(2355,4401293109648187437),(2356,4185189388996337193),(2357,23128775306),(2358,44911245),(2359,1125845330192522447229062),(2360,61180553),(2361,16249252304548),(2362,8314800613384237),(2363,13237654550507049),(2364,1750639124755791386),(2365,8989220301000335),(2366,31328406153),(2367,31058927306),(2368,65383108),(2369,34291142295),(2370,11758256689549838),(2371,10492233734966797),(2372,3592179123506703),(2373,7222133280271),(2374,978832084612458237962),(2375,7634449879053),(2376,14321487269511),(2377,10280714513697289),(2378,20072003291661),(2379,32122162831),(2380,978832084474884267530),(2381,185127),(2382,4042486463483641896),(2383,8777776390046882),(2384,55323175504),(2385,31317904009),(2386,65383107),(2387,32126883471),(2388,11635914785421),(2389,17486879217319),(2390,1967197832493946920),(2391,1024948944796732117002),(2392,10351839440555529),(2393,20218434833935),(2394,12674015933009960),(2395,10492576929961482),(2396,10351222039006729),(2397,32122162822),(2398,7610908781652111),(2399,8952246238990364),(2400,8949636802314815),(2401,20149715357199),(2402,3284535427102428700),(2403,33612195493),(2404,7892861297381404),(2405,32004719241),(2406,16317826013320),(2407,114349),(2408,31316856454),(2409,31316856457),(2410,24471752329),(2411,30914203273),(2412,13218600484383),(2413,2346201810574659575327),(2414,24471752335),(2415,32125833383),(2416,8953903055929390),(2417,1533409089457764889),(2418,8949353721130012),(2419,18224093612548),(2420,10313974195424260),(2421,10311773024685060),(2422,2183160955517819421),(2423,66945695),(2424,19662107328025),(2425,4475463691648664104),(2426,31320527015),(2427,6063141479798824),(2428,15691170269837),(2429,16034767653517),(2430,4584398359281828376),(2431,25009673869),(2432,8527768477060754),(2433,4601497422166322841),(2434,31049471626),(2435,4584466533713525914),(2436,605607921918219961953244322),(2437,33603536538),(2438,2347211329382389678127),(2439,27690344069),(2440,4584398364667838522),(2441,17140997254809),(2442,4584398367353776192),(2443,4087236386372121),(2444,65367705),(2445,8953967872900150),(2446,600790978725648272820088982),(2447,34280152771),(2448,7331829841171004),(2449,8950256610099776),(2450,17488084303969),(2451,8953899144757825),(2452,66952899),(2453,27970078361),(2454,14183106921041),(2455,17138849727057),(2456,6907838317230127),(2457,7826077127374490),(2458,16249252305572),(2459,2309849960702910756523),(2460,16240650246693),(2461,17069459198105),(2462,8950251241390616),(2463,8953899153146392),(2464,61978779),(2465,17070935552585),(2466,2093475991197604381),(2467,32808217284),(2468,16245765208112),(2469,15421668110873),(2470,127724),(2471,16244139915320),(2472,17556937978518),(2473,22965345096206),(2474,12872058743950),(2475,13237654558633497),(2476,4512023977606591631),(2477,109243),(2478,65389264),(2479,23441671205913),(2480,33468270233),(2481,8598475693652016),(2482,33065617046),(2483,8317002859962413),(2484,6837678436326022),(2485,16934844335766),(2486,23264054408),(2487,8315216164053037),(2488,8989294794986146),(2489,2898338761752725707290),(2490,14320680374377),(2491,83604),(2492,54366859),(2493,17553048831138),(2494,88693),(2495,4583130069123508305),(2496,19661701529113),(2497,66967772),(2498,31998186638),(2499,8952248663047711),(2500,15421669438041),(2501,8811240487490714),(2502,4041637562119121951),(2503,4583130072620763672),(2504,29175148210),(2505,29173310630),(2506,4583551327031819807),(2507,19662509981198),(2508,7825802244214951),(2509,32794563093),(2510,31191290534),(2511,55677125),(2512,17557085608657),(2513,28506688169),(2514,16455154094728),(2515,34279888014),(2516,4265295268322889),(2517,1660319603168655897),(2518,66959533),(2519,7893819194637855),(2520,8952236575325727),(2521,4041288535897301544),(2522,45437580),(2523,1894048284760871428),(2524,4583551040603061791),(2525,14680279575993882),(2526,5174431337616544794),(2527,34291178679),(2528,14820604479842884),(2529,4583588090617568300),(2530,7331837231013948),(2531,27702154890),(2532,59091663),(2533,13837221048980),(2534,4602484643750046878),(2535,8988945692585118),(2536,31865278661),(2537,4041640382981767737),(2538,34279880375),(2539,23380892887625),(2540,22965345094670),(2541,61984969),(2542,14315163555464),(2543,1117615574777223197204),(2544,34291178695),(2545,66962127),(2546,19524396268058),(2547,16929592469031),(2548,3500503231390880388),(2549,11759152459963935),(2550,3609643838391483935),(2551,4582421288110028319),(2552,14588969297037),(2553,2127673134846066202),(2554,16317309628629),(2555,2356472141179077097122),(2556,15829951401615),(2557,19525067356698),(2558,55675524),(2559,49903267),(2560,10351839844781577),(2561,59091604),(2562,14940098106510),(2563,4041639283470139961),(2564,4583551737476186152),(2565,7050081597685806),(2566,34291150447),(2567,16797136145044),(2568,19524262050330),(2569,17552105897122),(2570,8425032319835784),(2571,6128983214411495961),(2572,6767227797009949),(2573,4602273061315110050),(2574,19661164658205),(2575,2069500651668174559773),(2576,1750638642104909337),(2577,31736283789),(2578,13245351814262297),(2579,23034067984409),(2580,98969),(2581,8530729728574626),(2582,1774244517161117179423),(2583,10068167992557078),(2584,19662099984910),(2585,65399013),(2586,3717733045866872335),(2587,12425591528131598),(2588,2959294666136377892),(2589,1952977532969702343327254),(2590,999924496880488220681059862),(2591,34290916539),(2592,65383095),(2593,813190148400054809625),(2594,1783213543638808680479),(2595,16449637537418),(2596,34290130107),(2597,8742042127143080)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s35741,get4 s35741 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s35741 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa3069b31eba18682e69af7cf9d9a1569f81376c7de3765f377cb9f3e1a69f35a13cab6a13581ba5d891a606688702587ed91fc2c227fa8850d0c34291f69ab4b08e6a4ae69a73af8e328b78df22a78e020aaa85693f982208198319f0c17a05f98329d3ccda9d390ca2a7a7c196ec3fa96f8d9a8b543430fea5ba0fd8b4e0058341a61e9864ad69a300f80460baa38da3ecd6a2b48d36262a81e85ba8fa181699f89e890a244a4fe60e699b93f9835a65c92660057e35f897d98f4e3d251a699334aa2592d2cb4a312698f39d9575a22e7e6a2261ef87b87ada62c0f655e67572b0a7555f8d7de39a97e1a61d2ae39a92bda60c2c2263697f32da465889c7ae889a35d189cad237f8625a5ec91289e639f354a39da5dc90e2449821a5ce2c6891696f2ad8af9a13e84e8116643270a2b5851c8269e8a6413d6c0a221080ee42a8c0d060c55a02ca1460608ed23d6696b3ab80e9a59c8fa33969630239a09a33cb9e4a4449f04b8562233a8ce1275e8b7a284d21399e411f9c06e1f9631f079a31da57d09a435695b02a8bca10c83e17a2de3213f9e3579ac08285b5e677999e6a3729e89799cdc236f9e65a55c4ce78d5c9372684ca72469438458f690aec10e0ae66e71b5a6e5979e5e65ea6467a508189516c09a9194c475168aa6311626b1c2865e89a5b272b0820e1bf86da4424f2b1bf86623ca9b99072c80222281ca8395ad76ca9b261849ad5a54ce0239f694f1b885861eb694b083962d8c8cd568c86947059a2a1a50d0428d9a045a4fcd863a8682f2b0a82da4ecd6a9a369372b0820e0be693334aa2b1a4bc0da2878871a4accb639363f32b78ac225282c61228dfa8fc69272b48aa99aac24e0d3a6a9a48ca3e0ad4ffb0da8ff9a47c7420c6691b29d89e9a45c502711691304382b1a43ca3637a690b1cb8cb637e8e4d7d0c2c27d068b728d887d7bddef67d4840e7fc68070b78e161d986c9002cbd2317855e00265370f7a5363015c037f58842700660732a97cd91ac766893627f246a35d883cf265c08f222b8880205fa46a23a58578548c7286284b947bcd6a2b4a8069a3869208a8baa5c587f1356d85602991f247b8272356966239a96668cb8dfe5919bb6090866e59690be5ec965224483a65954d5b02991f247b827b355a69a356827a616c11a1f058571e18e7659897bf84c80f55edc70a1bf98c55a1c3960e486d159ad7b65ef96861be96695efc6f61c1966d5eecaee98157b71bf9855590d86e59c8722616527b5ef927a5c6944d556cace2c1527b5ef955a49e97c228ba20e49f80a6191835e590927a5f08a2e0b0865e1c28a4689a8f225eea2c28c58aca357893e89f97b60808a12891620f8ec97ad5f1c75e883527b191927a1e1a8b549fc372191527b49f927a0298e6e38f97c5a41c94a1228f1626c634b2b3a349a40e372a2a97f239568ff8118a022ada8e98f5e8fe8f7a3d67e068ff7b39f121349ea909eca222b48279a3ec01e17863a7110842a7a64a6f3288a6d601ccce6004d4335085d260157675d8976639d975538fcdfe2b3a25a38d8e3e352a3a51d3c74e1ec5f630f49f61a3dcace37fa74238d50131caa702404a8f1a0cca2e2b3a831a3cc2c61b7a6e5a3bca3e8ee68eb4208af9a39cf1e3c98eda5c0899e23a613f2b8880205fa13e08168e31d98ea239789e6273a6b234b68df090866e0a368db8c6a2d515dc17e15d68bf32aa699a0ccd568464d5b3568b9637766131b6a831398cd8639865872f9a1bd795c9522558a922a5a6111f9cb8a1f947f72e787f53feca322c547e725887e63fe8d3978bd9ce6608e766724867219a8bd75ce5860ea4807201877d757dd5e7959e2e75c5d5f75785561599e19757dd661529d5da35c51a95164bb790840e7885ca339a9425137c4de92e85121399ca177de8d601a807277d68d7776806e7c14d1b3468d2218168d334585b5a33c1863b48f6d8c7c6128c768cb10483a9002c3de0028495a31c71a4426247197a245a30c17e091831da2fcb9e3125ca7066893672942d70b583390dbc36e8d24b0b24c8b093e6c17e1c4831a93c8f99094c2520d381920ce68bb0798211923c2c22818aba923676711f847202f840595ce766162858e5ef64f71d982de3a8a0da2799aaa0d2631f4268b2695c8b2e16d6137123a19e0f65ca7093900a0ce81da0b580fd143c50e7295aaf1d982de3858aee84d4e670d79aad098ce6693d82620d2480b27f8ac2202a31ea0b68b70dc80a5a22d7be5eb97c2a229641320cc8212e68b3817861281247531d487b5a19cd8a3608b6a86ca865a1cccda77f64eb01882f205a5eff02c85460f75cbf7b29efe1099e95143c50e72f84ee13c9d3172fc50e742850693a450f142850e13d9cf5729dcbea1c9ca6144a4e9a1cc4fea1c5cbf7b89cbe13e9f11888cf3a88868af35f8629a2acc8212c68a783aa1c9a28cada2ad9811a27cad237f8e29a26cd7619a9711234c99e2348ed92c2c19a2c2835e29e8a8223e89e32788339) (ReplayFast.packedGroup 6 0xa52904e408a126410a36609c811a243884e03681c955acaca39b946e09c822a542cace2518a1951bcaca36b822a51b92b651c546f5c682294afc22a1f6a93a2b28dae08a87de61192b739b927e0294acb4af8ac9450c35e87f4acb4ad902608a493b28b971624e8c3a8868aca450546324ba6b94adc22a59892b647b98414adc95e36b985208a89463fe957a51b92b6517cac2083871aa3187a291f542f1c4a47d504d056410a7ad4b0c23a42f4daf08a885a029a49636b822a2b3885a029a496286a306270a8f536bd1ee0464a1b08aa3160468b11216ce422168a1a4b0822a837956a2838ace84a956e2bda18e8db91ee8ad950a4f99572270823a8b5a24a32c86f249e817e0c7a20e36ba7514b0c22a8638e422168a1a518822a8378ace8db91ee8ad89c289286f24b09652517981e19ea47d4b0c22a2b3a2b6270a2d647b89468378dfe4b087a238da73e7fe8cea7fd883a7ff52c308a8af62b3a36e8ad89c249ea24a1bca2d632c91ee84a942e50492c1518c22a2b38af61e687a68db971684a91ee8ad92c250b9462270a2d632c927a504c17e5969412083a4654b0c22a2b397168dba12a47ba2b690789c28b58cb250b94624b0880229982c20b188ea5969412592902e083a3728b0a2465915463594945e9d5981d50bd462595a75660b52c3811902a40ea1a23cb831a59694122b0942d286c22a2b3957a4af9662286a2b54afe18e08a4a1b08a89c22868a32892984251b86f24aee47e1e8a755216c22a8c888594abe5064a1d0da8884c2727d87de24388023095283197a275356c2c2441485b4b092bea0c822909ec2c22169c660c5422b08a8279236c3968ea427b09e822a23680a6356a0ad434c466969422ba148229362cd8a3058de9259c242434422b236822a029a0ae2598d5b5ef9575259c22a09ec0a62368e7282b97be55f422b1e187c2046a6b625987861f0811a09e88da08a94725ff92be4b0879225b8202614866e8a7835a599422b1e187c20469bb63808d6a259827a1838e6a29b8792931822a17e83ca44697fa39a87861f0811a5f0835a59849671e187c2046827a236984e51a95765fd82c61c992b24ab896e1e4984a0808a1619b898e879427b1e188da09e9282356a25e25995094a0cd5a5f6a25e5974d5b35697da1e19286236984e6128d7251a92b24ab878649e87421f0a3ee04697f62b4929637e8f2e449a90a393983232c89363428d6aa694d5b2368d5a4a092ba611a8828f297e28fb97fd5f8c8da51c92be4b0a702850907629b9bb68f08a9ea6782a94aed28239a92ba61097c29ad97f95f0c8da8f4a9aaa618e6a4a5a14241da3c289e890a29b9bb62a782aa244a9994aec7864a1e88261652831e1895e61647b71d187b5356c786236827b5f892824a1827925bcad22888d5284649673569411236c8da25b895e25992b704687c20294967236a85202948db259896e4ad88da3558f7a4ad48db3368e7660d8cb21e1895e55e80f683b89122229826236a35d4adc96639d8dfe25b9dfe8b5a77e39792b64ae98165f0890a34157c339d97de5f089f22528ad6608a35e6069075608c76655e90c6598581b5f789c24ae92b61e18dfe444876e60d981a09082b651b581b35b878641588026099c6aa6250e3091891233850c72ae82c2793a38525be72e25b89666108e76029a4b61f0496f2598d8677f8cb28e790c68eda3a25198a36607a2f2606a84e60b4967608984a36190e2608984a37f896e3a297da97780a625997f66ce946a55da79b197a579608cdfe25b8e8a5f6a5de02989665fd92b24ab8d76a6380f68a098322b6a72e60f89fa9e689c271a82b6608946a2008242a41679b37f896e97780a6a6380f69cb983e27e89668a098323958cb283b9822a5da0469d487de200a413904902d9cbcdfe6ed657b090a26f122a26e8d1641740e8f2e9cb496f59789665fd896e361a24e6ce8d561bc946a55d90c68e8a5e260f8a363c7820e6089dcf304818925bd65e2598dfe4ac92ae612896e3958e5a1bc8cca33495766d89dce9e680f6a54a23e328a47a0ef8c3283ba7462ef5dcf55d8dfe8cb97da6ed983ea149dcd25bc9665fd965e36797da1c88d6e61282d24ac92ae605957676a983e773896e49080f619aa8897e9ccca3225dcf51a866e91f5dab35aa89d25bd2ae4ac95768da983e2b098165978d9e5f6824625997f61c889e627082d249ea7c20c88f1e8688c1225b80a61ec8e521a48cfe34aa7ae310982125bc786198a2721db8202797a57a76a49671d3a37202997da7e9946a55d80f6a70984a49e8706a7189e69058d2a93d965e091a2323c78c128da983e27e8ac225b896608087de773982193de4f6a0164174ab92b2905a9c737f92b24ab8e563328cd26d88a6e9fb69c37e99b3a51a50e3438983d7e9e3725f6874e029865e09c8dfe49e870655d9fa67978766597a26a9ad983d7e9e3720dda4f60b787667e982627fc85367d469bf00c804609ba6d5a6edf5a10f9f39a6dc736)) (q (ReplayFast.packedGroup 6 0x4dc87ce940936a25291be0b189868d9a8a208aa045261d372245a5424da43076f1935908acdf237e8cb277c9381089c22a0c18a2e08989868ec9151261e1ba0c142270a4822a089924e0c1a1ba1838a2e2b982d22b687cea6fa50236191724629b9a37ea7763c74307089924e44e822a0a4917a0c192da4f443074748dfa22282d22b68abe8f68f1e29193163638efe6f1a3b62ff938e34a8c25089d13a08a82924e6834e26193624f48dfa0938ada47786da0b1888a2b1822688e93b2080894a3f78f060c1916d4e6d14245e53870d382b94d8c35687f524f44e822a489a1ba44d513b44e924e1a3936228f878625487d239c923e36197ba9e7536344e924e1bf82d239ca65e4d892da48653633388232091a6a298d52db1f4895228f97ba36187861a3a79d493c22a44e91360a487ce997a50239c917246289f23618dfe238914944ece7244e921a47aa65e0b1a35e41ea1a29fd916fa2f81c944ec22a0a487ce261912e940a65e4479dfe1b691724548cb2452a35e41d908e8d98ff2491a04644ea3fa4594987093a6a108ad2da4508af208a8232266824245b924e4c596522618a364ec904a4e353071f78969493d2da450822a090916e08c8e72493848a868907a997a35d493caf24868d869b58a22447930d08ad24e473924e4b6914247482c64b69142997a8be89e822a41e925f868a7f5493d2da45089fe493860e5948a3645b86da0b19106122820e2b0a26e34a8f0e868896a19ca2c241e8dde0a28c3e49a925e20fa35d45bd1de39c916e47a524f0a492da450924e4778e7247a8d8677fa65e32ca35e41da36635597ee81191c5493c6da0b1910689b8d2a1978672446924d4b6d2da1a393064d88ae62b3a9a237f921a6c991e94d8d3624749b264775363899a14241d9362473a65e89e53630b486fe5955337244a96d4c1c2924b687ce48f8dfe9408aee487868e463a9a21228ace868922641ea9794b6ce724b6902648952db4098e72477945e47452c3250a401181c6064ac83b249a521b1f3a5024f051d31f3a5024ec51cf1f38026011803e00ca502474516f009804600f803246b876a893513f0399c31357c65e89b43533828351261ca22363a6d50caca2235789850a4d1ce0a4936244f916e1f3832a4e78a0a39c8e762ae93aa4e9a502997939a872820e41e907e868a2c289ca2464cda3724c1432b0a4936244f916e837938640993a619e8e6e4ea89462b987d62b3895237f8aaa44f916e5568b128c589c24e6a24a4b0832a486526328ba2b544fd13e4e7836a44fa34a4e7513f0a4936244f93a639c9b3a4ea513f0a48e764d843532bc82de8e342930a48e0a0d493a64b6916e55b930619b957e4e692625988d2a44f939e2b9a38e47382de898921944fc3524e982921d3913d498c3524e982921d393aa2b39261598e2ae0a4557f9ad829155be3ee0a452db0a4874e4ea83524e9a496498ce6a4e74293498939e2b98ace0a493aa1d4cb0e1c9cdfea6842930d493a6498939e925916e28587524c1824219b8ace35d80462d785e24cd80262b78726473957ea60921a0d880de847939a08b93860a48d2a17f52630d493a644f87524c193360d493a61f3a5de1ec8dfe48692da1bc9bb60919b9a0b4939a3c88ce28b2a89a498a3fa99647531d4956e4e74753925916e4cd83524e991ce596939a8cb93aa202921a0d88751596c7cea4e556f0d4a32e4ea8e6a4e9513f39a93a90d4d56e0d4921a473913e4cd82c6952939a355a32e98ca3f64ea916e4e78732595c23a9978ce155bc35248691ce44fa54a4e680262d780464c185e235585fe080822e6cea4964ea96564e7435344fa54a89780462d785e20098d5617f822e0d487c144fd1ce952939a87793aa8d88ace44f939e4c1956e45b820e595a44248656570b0a40e895556f4c1939e8b4921a0b0956e09196463385653363964b2bc82669b55647242a656996557f1f3820208389764e6497f2b4897d55dce0a55ccace908556f4ea873e4c14a8b2a58a8a27a44db55b84f21369f8555bdcfa1319cd955acc7271652bf2a0a681331ce0a4af4cc33308b2a331550b65686fa62d546f8ae8e354afe0e238d497b2b4a2de25e87ce2da50337478dca7564a27952896d041c1060f248f38ea90310abc35a1f0422728982260ab437f0df8bd223c52b76f484227a6527b11ba3fe11f42bb09382b9413cc3e34350231049ffd36bcd4aa544b37a0ba94a2e28b35081cd7237e82052b2c24e1dc833d286d28a9494853021a29608b41cb08a8aca4ad822a0728dae8379829072caca36b8a1a39b957e08a8aca36b8a1a0728e6e60ea792611885219e8af62c2966650b9279286c22a214827254248530728aca36b822a2b3902251c885239b8a19408caca36b822a28c836e2c180a639ba785214c85208a484f0838189072cdae55a957e51b92be2b28a0e08a89468c598462b0820ea5290522c881ca6e0a18e59941cb2b28a0e4af8dae55a957e08a89468c598462b0946e) (ReplayFast.packedGroup 6 0x89c30621682260a491361c891820c893da4a5a14241d872649f93c91c9ca0a4cd43231c891821a383221c993ca2ab899d1c8e4964f287521c8931e8cb93da37e87520b4a36a4ee894a8d7a8a241d472392593ca0b487220918ce28da93b944dc30608992360ab8859267c9121e292ed1d4c9166f193911c9caee1c943232b38ae61d44307216899e0c183220ab92250c8c306267868e21693aa45e91364f48dfa4778ac60a4888a0b1823a1cc832144dd1de2bba5de1eca32e37f92261bc9316a68866e2b4a47e4ec43074ea885a1a38292281830644d957e2bba5de1ec8dfe1bca9a22b491ae592e5e2850936146bca0646ba2c64cd557f44d8a0639a933641da14255f82ae48f557f8dea5e144dc2c6281933641da14299ea5de8cb9136452a38645451fb24490c546bc026011803e00ca5de8cb921e59391f9465cd6a901472797787250c1cab60a4885a4ea8026011803e00c830635d8d7246b4307469912e1f3957e471a3fa46583069778db50c1d12e19f8026011803e00c83064638e6a9f991af47aa32e46b557f2458e6a47aa5de463878a469556f05f91a54eae852216538b39a93951efc3661ef4db739a91e91d6cdb61d6a49936de22e36d499f49f88590c8c30e0a48ada2d6803e00c84be06792e605f83223c78f263b697022679a42692854223a498f0f485827cb497f39a922525edfca7e684ee7b049777ef9f8e13b9eb5216c98e216897639d93aa25f897a8379bc645e497b4e2956e25ea0de4ec556f19ea26e090a0de4c5538b28e8a2a2878e764ea9316a03917a95e93b125fd38a39d93aa837956e3678aee45e897e28793b26c9911e489497f285867a0b187ce9b5964a08c922689b86fe9ef93b2080897d55be0de517ce6e4f453ab83791dd4e2c9521f48a3a5ee8e6e39da0de4f4524f0d3824e83f498f2168976089924e4f291e62d993ba1f39bc68fe918249c9b2619c923689b8242263931d493e0de2164b67287897b2d78b662d38b4225e51671f793b1412cffe8394db70938da5216c976089885a36d904a1a3913e2b9916544fd1e639b91e9412d24e2518ffa8c5a68644f904a39b9189412ce6e41293c1493cae61a3916786393a544fcac69a191824c193b93a5ccaa0724db7216897647189463fea316459938a6c9a18e48448df1bea6e5216c976089868e0a48b5a00f8b4e00c8e9644f8e7639b938e4f4911e47784be4b984060b186da39d8e6e4f48ac6237902a86883029fd815a2168caa14b48df243888a200a04636d88dd44fc68e2d6803e2d380324f293922638a0224591e64bb84be1018aba2be90768d9a6a636da0453a5c97608982923a5829225d8e764e39226200888a243913e05f92e525ecd6a25e513f489829290588dd3a5d3ca48d93920b489162228ab63e692ed25dc97649682264de80262d38b4200c8e964dc971a457867e837935a312811e300913d3a5c226992822625d82924de8e96482924e4d688022818dfe4cd9076850a3666e69baaa069301493ce96496937a99d8942457924e19f89127984e97496937a2d380323a5935a99d8942457867e447930210092d2244a3553a5cb422d38826312925a4de8c0200c911e4c0840293492d125dc2264de82921f38976457971a4dc8a068fe935a245a64a2ada19637f87ce8fe935a200868e8d99baa9a98cb29df8b5a00f8b4e00c92d212f840636dc56615585627cb49771f3a3fa4d682260a4897636d92d24c0871e4de866e0908d7620091be222890e863937289e90768c9a36618a9baa15988dd36de18e4dc898f447a64925dc2260a4920a1f3a3fa4d688024de8a162b689764c0898e4dca64a2458d9e37f88e24b4498f08e8a16251a31646f936a252820e4b4a7021ca8f2236da98125dd20a08e82d22008a1609c8ada1f38d7619b87226e6898e4ea8f22080924e3a5937225289764da53ab19b8d7608e88022858ada6e68f226a98e954e9cace1c9539f25d85f29a3524f2bd837508ac7ce8c5a3e2750422708a90260a4924e089939e46293d247a93a689e907685082ae7d0923d0cac7ce080820e0ca93c14e9c9164b093954e7c2266eca32e08a8026011822e1a380462d785e235585fd4e6cb4e00c84054b6d2c24e2422708a822645790264dc829246f92da4b093594b6c7ce245a5024b6524f08a902608987ce493937245791be99792c294092da4d6536341d93354b6d36a083a3e2709524f4b6924e0ab91f54b6d2da493929685090764098ab24b98a0a9978af94b6d24e08a9149493ce422d38b5a339868e00f84be0a48cb61cb80320ab819e49392da7729d927719d9e1a68536768862e76152db2d6868e00f84be05f918e4b69fca1b7a8be47c52db156853e8099f4a18ba01a1a69fe9493cb5a00f84be2d3803210187827729f7a1569fd1473dda276b861276144df99c84dd136c4da7b49eae1339cad44ede4e88c422b4098292089a85208a4ab32ac91de2b091d12accaba2ac91cd0c1c2d20b1918d08ac306))) (q (q (ReplayFast.packedGroup 6 0x4cb83624d08ae639b93a64d4436308983564cb8e760ae4357089927e4d083120ae82920d5836646d915608e83624cc89161d5a48d0d8c23a1f3a3fa250925219f89122ae87ce1f497b2428a92e4ce4357089927e4d0829224482ba089927e4d08a060c4830e0a48b5a2d7804600f8b4e00c8e6a4d4819e4b284be1eca32e37f817e2389d6239492fa178840675985424734313089831225f86064d083564cb836219143570d58226181897e4d082ba0c4874646d91562c3932e19e965a37f8e8a4ce92fa1d2e99289d474739b9351181c97e0d587460c482ba1d2937243391de45e867a0d493b20838026011822e28593169208d76090a8de34a8eee8b0a3263fa92e61c1862a188a94e0f485aa181474b0ae897e0d5874645e83120d491de4ec820e433931619b82420b78e0a1d286c616aa5de4f48d72285a8de3bba326188873a4b947471d183111d6c9e63c6436f19e866245443570c48af20ae8daa09383560db875a28c8f02369475b0db83120d5a2d225f82ba51793710dbc31215f83570c4897e089934228c835686482264d482ba0db8e6e4cb436f2bc8a320d58daa1d68a820db497f25f83110d4cad20d4497f0ae8daa08982921f387d239d897e4cba64a0b78e0a0d487663c68e5e2b489c22798cb2244a0b60d281ae29581b621c497f0ae8e6a089a44297793510c4c2ba0c48226480922625f923e1d38e76482431308992020ae8292a4ca0de4848a0e596a0de484890e4638e0a2b3921e1f7a216908816647c42bb0ae8ace0c492620ae499f2b987d62548ace99947630b083190cad57607242bb0ae832a0c482264d0922626793d287793722ac87624c591d2477a26a6ce91792acc32a08993420c4899ea4f93d1267c32a26793720ae82264d08312474a85248991de0b08ab225787ce45e823a9a5820e36c831691f8f1e3c88c128b08d568fba94a0a293160369166199a18136cd2261d092e5267c99e390832a0ae92260a48b5a00f8b4e00ca41a4b9499f0ca91de0ae92261e18e420c482922d6803e2d380320dd899e4c5a6264b9819e3399a61267c32a0ae92260c482c28958f1e868a7f6a2f92b1261de8a79447472b383510aec32a0c482260ae91424d0a4424dc42bb0c4898687f89860a482260c4832a1d18e422d68b4e00c93425c893164b98ce61018cb6477899e45e82ba49a865a0f49f5d261c3120ca835e0d3917a47789864c5899f197824247490be4b0938d261c35e0ca82264d097c60c447470ca8312089874626191424d0498791a83111d1c32a0c491424f4432b0c482922d68b4e1d189862678db291a8ce65f18ab6244a46a4b093962808b4e00c93261018e620d38afa462832a47a4e6391a8ab624492c24e58a024bd8afa41da3669a9817a757432b0caa97136cc99e91aa4424e0499f08982924d4899e4b09331267c912a3f8cb277f49870a4831208989864b093322168cb64b249870c487460a4898639c8cb6267498739c82929108af61f3a5024b0935a811a366261499f91092d11efc11284047470c482260a492c29968db22678746480a87e48f8cb647d47470a482260c492c29968db22b687461efa87e39890824d693824c0880228082461cf8d7e4cd90768509056297a1d5420c3124b0a65a39c93964c98ab62808afa41da14282e91e9398e87e3988a0a08e908239c933641da142a1792f5398e87e39890834e088164b44e63a1f8e7298c91891efd2c24cc8a024cd90768d9a6a61d5c17e4b247474b087468778e621d593324b286f24be8802280817e8baa8c11d1d2c244d87464d488164b24747280933641da1428d9a6a605f90824bd91a6452a2561ef87464b1508308e91a68dea231267d2c22679082a3f92c2a1f91374e588164b550834b0908136cd2c2996829232c8db2420e8fe4844db34b0a65a0a487ce9408db28d990764cda35e28092d936cccb24b0a0469f592d5295d35a4daa046420a35d267d332216ca02811a3664d8481705f8cb61d088e65c147b739c92d11d4c6f288c472705fa91d0c8c20e89143130c482264d282921c993ca2b98a326f19392243832248d824e3c0857e36943230da8292089934a4bb832200f80320c3819e2519d6d1c9d1e6089934a0c4875248d82c20a482264d283124bb875248d8ab659183222228f9a4de83661ed92ee2d380324c784068e188161c947538b4857e1d4432305e817e9aa92350c4c29222282264d28b4e00c91820c893ca24491e689e9076850a3660c492ee1c892365c8931e101872605ea43a1d287661d4e64e4de47271f3a50a4e489428fe9e2a0f492711c8c23a0b0a3890c4d1820a483224f28912479a27a41da1421c8835a48d823a0b0831205f92ed1c8d1820a482264d283224f28912479a27a41da366254937a0dd92ee1c8931e090865e5ec93ba39c93da2b49aad1c8e16605ea42632c8cb685a93d90c8d1e60c8890e1c8432347b89460c8872383793910c8d1821f3802601193ba08b820e36c43072959055) (ReplayFast.packedGroup 6 0x3cc8e8725589522e5a2f9295cbe66c19af61e7894e3a1a1be18384661a099ee09c828269b9a9a47d852604643a36bd84366c184ee0e783a22958b866c6468b6bd9b0613b839a1a28f3314a81c91a2c68a6a64a5725380720199b0e6a79a291fbc082687468b1a299ee6bd9b0613b839a06e86ef14981c91a2db166bd84366c184ee0e6894e036847e490868a14988426a79b0d1a9c82621095666c3468b01684360e78f423ac807a6b4a44617b9b1e94b9a4517bc0a203b40f337287aa1a2407b104894e4948f423ac807a2e48b862e38b7a6c39b1a6c89b166a7a4fa68a99ee01980aa03b80ea20982821a99a6d01ec4124948f423ac80f26c3807201e9a2a17b86126bf83961fb923e67b80aa1bb47ef01e9a2a1fb87f706e9a991fbd25203c9b0e01c9a4602c807a68a8f423ac99ee104916649a80e917bc5ee6c146ef06a80ee20f9b1117bc07a68a92523cf8fba3cc909a10487a21a0827247d9a6e9bb828267b923e69180b20f585466bd407b6a687ee0e685ee256860a01e894e48045ef0e684121fb9b0614187f66bf85ee69b82f21e886ed1fdc3ce2a68a96253895a27389d216a864e1b387f669b807a0a7c22e0a79a991fdc95a08091fd1fbc4120f3815a0e69b06141852697b40f303c9a2a01984121fb808202599ee69b80aa45947ef3d1905e3d08eb225387f66c58bca30288261fb47f7253a4fa1fd99ee20980aa03b40f33d1905e3d08eb2104894e02392626c5a4fa1fd99ee209805a02a80f2295926b09c91f669b5263253808e2f28c0a3018826371a1226c8525349484122538b922e19b0e6c69a9e68aa52a1419b05494e8ca013805a01a99ee69b92134849a9948fc076254895a04ca7d1484c94e25692030a7822d47dc94e256a7e147cda820a09a01473da7e0a099fd46dd9ea0a09a6946bda720a099f1469c9b69c55167105805a0a0a5d6a3251571329d3113ad15613a9cce1399cf513ac51213a9f81455dd0a7e584e2805514b0f185f944ec9f68ca513729e88f5436ce6e66a50b71dba77e1de49a30de89a281d5083317855e958a19e12546bb1aea66d2d1c05203b41f707d822d1edcb4673f4357089893636d92f642092e61ed90b642092e61f383564bba50290092de4b587de7a09c260d9914a08391a50d5d0824b98db60d550b736d92f642092e624692d69008e6a4bb508342094620895083089a7c64bd92ee2b3a1c639b92d1269d66a59048d326988d1309cabe3094e133849fa5408c9fea524f67367a901267c4d22674f0327fa82d3a2c88e60148cb2b388c923bca9223b4e63148a4a5394c1529e34c870548c8536de63e0894db39948225369ce169fb4d972bd9d0d073cabe0734c57045a45d2d9e28e10180ce4364b5f2ae91392d6ce1a3654b431438b0f14c81c92acc79a42d4a570a080f1291c08e6a7a42e85b449331785423d98491268cb86829499f14f812e315442f10b899e83484521139bf1267c42e6f99f3a1159f5910bc42e26784221099c31267c42e70284327ff442f107842e10a9c19111c4462679cbe107842e7b74447268a9ba10d84467d149a37a59e921149e9d267c40e106902125fcb8694947471d1854a1519c791d1dcca1559c6d0dbde927b9856675e431b1148c050c4de22790854a79f42bb4c2930e39c8e7664299063539dfe3618cb233697ee63c8912a3f98e10a4c17e1c4831908ac9fa2528ada2009411089c2260c482ba0a4836e08a874646f91de1d3897e47a875724488151d1c74608a836e0898e0a0c482ba0a48b5a2d387561d3899e4f492b232aa4221a48ad234a93b233992e63418cb6250a7524e3499f08982920ae83120db822a1d589122ae8a060b08afa41d897e05fa48e29889a2a28497f1d383551d5d372281888a244933641da3661d5817e4b447576eea48d1d1c22a0db82260c482ba0a4874646f874e36d91dd1d1c4c292b82c21f380262d081661d19bc68fe89422d9a2e20f28756244933672d907a868a7ca13b9d011d5c026011822e130a4ae4ec917a0839c8a72184ee71f47471d18912243938d1d1c166130a4ae0b087ce1d1874e1d58ad29c4897e26793b245990f2727820e0d99179267c1664078e6a4f0497f4e2938d1d5c1662b1888a382a2ae38d8d2a32388be3ff907a1d5938e28193351d5ca0e05793366ed93b11d1d3724d6901e9ad936908ac36e08982922b3a0de55d81ca92ba1c625191be4d6816624382290dbc2920ae831208987461d58ace83789468dba3160db8e6e4e5918a4f0823a19e90bd0dbc746251955a2708ace8db82920ae83120898756382899e8dca24a0db86b690881ca92b86e27fb9d12238c4ce7e84757382899e0afa0de4718802243894655689c239b91ea55ba1f51d1c2ba1d18e76517474708983120aea37239d91de4c592e69d782c235d8a46198a7e63c7a14249a8c123f8a94e4ac8caa9d686922b48d2a4eca4829eba0b24e3460719ba2610d8c9c28b5435739a92f5089c3120c382ba0898356)) (q (ReplayFast.packedGroup 6 0xbc956214983b254e8382162839b93a8fda1b94383133812a1a0848d079c1e60e685aa17d42b325589528bf41e76b19b5e16a84ce120815a255895227489b60e2838207983a217f9b862ed8bf22da852231982b2473852e5134523117a5ad0e8c5aa14f83a1126c3320dd43a30e28956254894e27289b617f9b866968bb62fca52e2da8c666df88ae6dd8c5685d41e707985366b841e76d785aa27389d219383826b881e618484ce120815a14b97ad079c6120e289562548bae6e18c662da8bc20e88f4e3e7a19a9438b3216d81e669f43836d784ce04a85421258f6a31b83820f69ae1124ceea6b943db10786122f483d90e8c41e18483d90e0c12a13384963db8cb2124849a0f183c20e08be60e843830e2812a12083822539e566879a7e6dd806207987c63a3809e0ff449b12484ce49084521139b7a95199fd124c40a947439f1148dc6301406701984360e743a3133854204a849685c8f861ea9b7a0dfc452165429f1e789d226d82b20a79a126788542440429f133844e50d84920a09a91084c29e084837e0e888ae68343a305680f2133852e490844e22b9b6d0dfc0f20ec836713381c9084c0f2133829e2e287c604a838a25389d226d8e860d9840a11883b20e8821208089620ac94660a091b668499e614d8bd2125811a3da865e31b83d9084c46210280f2133812a0848c5e1258f7212699e267a85e60df8d1667d449b133812a12642130ec846203c8a9a2a589ce2749a926e19aee8a185e61b39b5a1a68211126d0821fd879e6b843a367e9b724209add0d9c38a3a180f2133829e2e287c604a8ba20e0895625485220e89a7a6dc80921798c5e12583ca0d99b450e8c29e03c84ce0e28e86148812a16b83a21799a7e6a4879e1fd43a30a7838a3a180f214884ce16b92422e287c604a8a9a2a586ce126879e0e8449b2e8838a255895227389d21fd9b866d6869a345849a3138b6a2f9864e6bb86125d1449b1fd8382126a51a94c8f6a14d9a5e4259aee2f0a1bd1fdc54295745af0e28ba22558952113841e67899ea0248be632783c9148cd2a25889b627482020ac84ce04a894e17f85220bc853a552940216b86a76dc868712586833aea4e916bc94e11391f2107866667a862e56c452326d89d20ac894e6d799fe473844e50f4497150a56d0a7c29e32aa5450e8c38a3a184c22e287c60e089562549a7e6cc9b8617985423179b4a12583673458f6a4258bc2327429f34a8e3903cc3a26ad8f4203c421318497c903cca9629d8e360a783a26ad8e6214880026c19af627389d26c0879e03c85ea6bf8212951845e6c59ad219386123558dca636421369b83a26ad80f217a9afe0798a962a686ce000829e1489b066bd9b021e780a62539a9e6c3806e398840a27489b667b82b20a0949e1b78d5608494c63b78dca8c79b161189ad103cdb066bd9b021e7829e2539a9e6c383a26ad8e62148800269b89d226d9b2203c89622e294be0d982b1000c3a26ad8a9629da58e0004367102829e6bd83a26ad838a48fa5461179a466c59ad23718f3ea578d3903cdb020a782821fd99ed000da6e6bf8366000840a6c087860a79af60e89ab60e2828267b923e117846a6919ad26c586123cf8f563ee8dca1a140030d9840a16b9a6e6bf81e66c0878603c9ad218486823ec8fb64268b263b885b6a2e8b2e00083e103cc36610285ae6bf9a6e6c09af60e89ab6117846267b9b16015a8ba3a48fbe03c45af0d983a26ad83b269b9b062a58a9a1b39afe6c0829e27489b607286de16b86126b4845e11899ee0ac9b1621e82821a994a116bc3a26ad83b21029b021e19b066bd85ae2c98fb21a1888237282826c5a54667b43670e89ab60a78a9629d8e6238d429f37983666bd9b020a790d2107a5a66b450d30d9894e0a7a4fa6c39b023799a2a6c183a26ad89ce27491f669b82f255289626c885ea4349afd47dc3a26ad836601f9211434d0d26b4864e962429f0e89ab60d9807e253895a0a79af66c09b161148de668a9b0627389b669b82f237a8dca5544de70d99af66c19a2a13e83a26ad89ce26d83b2117846a6c09b1647d9a6e0bc920217a9b223798dc655e52036b49b0227389d26bf864e184955d47ddb166b49b020e89ab627389d226d85f21799b223799afe1938dc618497dd0d9daf66c19a2a13e83a26ad8366459c3b2072436768a99ee6bd91666c184fa0e89ab6253895a47d83c24809a9a0d9822d480d9ee6bd9b021139b0668a84fa0e89ab627489b669b82b20bc82824f851ff4268f3147ddaf6490844e6c051676c19a2a4599a6e0bc9af613e83a26ad838a25589526c0879e029852e0ec953e114841e6c59ad22f98c9d459c3a26ad8f432a585f229d8e3121ec94e27289b63ba887938eca9629d8e393cfcbca7bf4c0b2de841a2f28c093ccc54aa004e872f68e851a9c94e1a94a5778b8912677468b39a95d50e8db0201ec39a01e9ad20e39b066bd879e13b84361a28be60e88f3e3cd8fba3e285922959a461559b1e) (ReplayFast.packedGroup 6 0x3da8b6a3dc8da232a825e041a8562f88a4218c425f36888f217f83ba0fa822e097864d041c38a1f08a6e36b8caa0dc835a1ec8f563da8f963258b6a3dc8da23ba8786046a3ee8cb862e18d8d0a2fb8632290a0ee041887518dc1c2071847a1a1463318c8a8a38c8a7229d86351a1d0ae3db83ca01f842e5cfa61e074890a1a197925e8963a20597a93e5c9368304f7335592a13daccaa36b87d201187d6009822692b822e0f28aea3798f6a83b81ae11e863e18e862e9b585fe3558a413d5c7c21ec86f28fb8dae29b838a0d683728cb8ad2a208d6a1a4a406516a81e42b83ca0808f560fa84620b6a4ae0728f6e3dc86863e593c91a1cdc236f9ffe1a184ca8164f974d2923647986de7a14f7399f91793dbe3923db9d3a1339fcd3dbc4fa1329ced3d5cad235aa81e1798a6e901945a0f286926ed8a9e36b838a0d68f563daa73a9c9a2293dac38a9518cf633a8c1e0b6803200f87d29374f5706ea4ae11e8c1e0aa4f4366f99a621699d13b8cc7e33ca74a3394edf074a54e3414ec77349ce273b9b9272087e67374ec313384ca7449c8a74e9d2a6e79d261f9cdc21f94ebb2a7a4fe0aa4e933a39b3668d84e26be4e8f3a39b0a13e9a2d3a3c4ce1329a3d13ac4ea3a38e9213391553a4ce8e7f184fa73a4e8f13f85021349cd53a1c5467cc4e3b253a925379c93623e4dd728f8d8a86ca8668ed498f96e898d374e70e5aa4dc701d817534ede8a78e4c4f066a709311d95e12198b9262cad226247e720f87e52cccdfa0b4873290c92952a5c1c234149d39f289cf83a9335272c036269c01e05d495b22281cd0d8c3628c1495308e8a0a2d748e7311a52e0d148831748d2521fc17e239487b385a4911fdca3a717479f3538649088c2221eb46ef5ed969a1bd96ad07dc1f617e42e712d8c8612c82e62aa46e71d384b11a9d66a26986a61c787365a846a7a1696891a5d53619d95b91a0c5ae50c86811a1dfb236f9fad1a0c6721969495192ca3636197e9172e68e84ea10d16de0f206245af16b943a50c944516bc5ae5d2866e5de45af19794325d445935108e6a512453b3728f59148c5221c5871a59d452362687125b544972de844a829448f10c855e123449334f8d25123c0529db43db1a48e3637483af375a9190e8c4d214f899e17285990e7e2da8b889f227f94f90e6cd2a44140b302c8bca151a5350e0c5260dfe3ce072436714aa3d6072431b703843280442b328fa2010a7c9ce2748649084c556166416b15283d9019c51a07240630568062019848205a8365079c472111924105accee14b412b25389ca26d8169018c1e60e58066018812a3a19a8a25389ca26d88a66a1816b687a7a2020887d04ac15a13384820e84063133848205683a2079806605684ce12080620bc86ee0e58e866de8c6625589522eb839a2da9b5e2dc8dc62f08bf21148c066b8905e14d8f95018c3963a18c6601884ce04a8956254816a3b0a15a84582126de83ae6b18bae0e68b6a6d78b723718bc20c6421304a8062133816a3b18f9205681ca0e58e863198482255895214983c62da8bf20849b6a6ba879e1078536164421308484261149add084c7a616941e701981e6133812a120815a255895269d9b4a084a4ea3b18f920a78c6607285260f1838a2da8e862fc9b526b6853610985990a7db4e22a9b55084c06613384820568cee0e8406701981e6133812a0849b5a6d29ada150849685c8f866d1879e1078595084c29e01984ce04a82b208486a669e4213019829e0ac83660ec82126a49aee0bc85361079531084c0660a782b21e785ea133812a120894e150849685c8f860df83826bc9aea08484910e0c4ce019829e0ac879e04a841e1fd42b317a84ce04a84822539ae26e19b8a6d7841e0ac90826de99fe084a4fa6dd429f133848205686ed019c1e60a79b4a0e0839a133812a6e19b5e6b1849668180650e6c5ea6e243830a7848225383820e69b7a0848eea6dd439b34a86090e0c4ce04a82b32dc9b866d78496a508bc60e7429f0a7879e69e879e6dc84ce04a86850a7c1e6133812a0a78be60ac9a926a38542125a1723e1837e69e42b3133812a14e83821a3839a15084960aca1726d48f860df9b450e6c956256848d0e0c2f2133812a0e6429f2a681e61208a960a783821a386ce1709102150853e10180c6697448f6d6a6026e34383133812a0ac86866d642b314e84ce04a895625685e218b86866e3429f07984ce04a89562569a766a48542125a1723e182b2178829e18b86966a042b30799a7613385c20fe840a164429f04a84ce6a4849685c8f863daa15a15081e669d84822539a7a019837e6999a8e17a84626a5829e084a4fa6a141e7133812a1208a9a2a585aa079869a1b3838269e85f61e782b26a485421258f6a85c8c6e3e183da0df9a6a6a38be611885220a742b3079869a2a6815a2a5848216a86ce0e09a7a9bb85fe133812a0ac8bc22f68bf26a39a6a1148536184a1350acc2b20e8c52e0724383133812a120815a)))) (q (q (q (ReplayFast.packedGroup 6 0x32a86922ed8cca3418cfe8b583b22509045041ccaa8faa4e60708cca341408704180862b4a3ee07981f632aa44a90841f742ba8aa38d41e7041a382079803a0df41e72d48c9632887c2041a38216483720d68aa60218a9a8fba8822b4894e8cb8b6a0db8cb233a8cee84b8bee0798472111a3ce07d8d5a7ae81ba2918e2221d85fa16a8566372955258e97aa0819445159d75e5d8885a5d6436f2d48c9632887c2041a38216483722a980862a6a8828cb836e34281c20df436f2da8cf6a158c1e2f981ca8f381ba069929235685660db897a25d8dd213b882e7e29d8a10480722e49d71374ca8e6f29eb275d883e10a88ce5e0436f15984d61328a8e0db9bce10a973d159cde67aa897a7cc9d8e1598dd1379cde67c58a8e6f4855e8e9973d379c4c6a6b9f3e374c4125cf4d5b3569ef27e884c67fb4d5b3569f7e13b9ea5356c4d61329ec92d4c7c2041a3821648aa60218a9a2b4a32e1a48e363588e062d48b6a2f8837d079cbda2fc81e5351cd062f68d0d2f8c1c2a118bda3414b532d481ca3398a96143459302185922cccd6a1a44aa792b837d164c7c20218a9a8fb810632885912a6cad23808d4638c459316481c92a3de8e7a484ca7a6489720b9f321319f3d20bc4ee1359f2d19fc2ea24d912a23f42eb1f48de608941f73258ca232a82ea8f39aa28e38aaa00ea0aa3e58895021c1061f08786021811a32aa3ea14a816e0708d068fba0cd021c1f602142071b78b3107dcdae9a68f7219f882e08982d9021c4c208181061f0835a0dca32e0e787b28fb86f220b868a34a869218290ae07d80868f34a8b5bc8e6a5bb49a75498e6a54a42eb1308a822a68a8e2a992be615a3ce04d89a60ba4207081882f04187c21e18a6e36ba3ee19f8be232a8592046467f008804208ba6ed164cc9642ba3ce069a4ae00e912a2068b69081e3ee081425f6298742675420704187c20d683728cb878619f882e32a90ae04683ea097a3ce34a859206e81c200e8206342a12e11d90725e5976258d86de9d5420732a90ae8f3815a3258ca208997d219f8c1a30582060838a8a90282c23c7a1a2a4d4a8b5b7967e5bea97e5b3482f1f083728cb835a19f869234a83e919fcdd29c3967e1cb96f90fac25e16483ea62999d665296ea66e8cb61c88ade37e82c62b1817e222a8e50fac94a3c08ac2410a14290296de5aa96fa2b6888a0b18dfa3f741071f0835a0dca32e1e1838a29b8dae1eca3ee1bc8f5604186929a68d2a2f8882e0faa7b633f825e32c85920818f02410a14290296f65b7a7525b34207629820667443eb1e187c20e28a6e36ba3ee3d581062f8882e1a48d2a9a687b21bc835a0dca32e2ff83ea3418942097859219f8a8a6298207675994a66e82066684a8b3c09042850a40a5b78c265b3467f67199d230999ad0fac7861f0838a29b8dae8fb8f560418be220b82261a48d2a9a687b21bc835a0dca32e2f69aba3398e3631f8aae09783ea04683b214b815a069859219f99c662c99d25bd99562a28f1e1c845935738592585467f19f8f0241090528508f16902a9360b196a919fd8a6675994a5ba99ba5e587222b78dfa0b1817e222867e3c79a4e3b64be324d8d0e3418bda3338b6a00f87d21f584be37981a614b84ea046482f1f083723d581069a6839e1a48d2a1ec86f28fb835a8cb868b2ad8be21a28e6a20b8f6a35698ae67094565bc4f6b50a948653a817e4cda2361d84d5b3c09042304a14241ea5e24cd96e52f8cab62f899be65099ce539960e5b8929608382c69034be34cd891241e8c1208c8be22a2959a502878a5494be362a94f21e296ed2a2c2c63048f021608dfa540423365395d23c094ad041cf561f087b21bca3ee36b8a6e0e2835a0dca32e1e18c8e32a8c9642b811a3da8b6a3dc839e0418d2a17a82323e583ea2a28be26539942a5195d12f8cab62f8959a583940a51595252f8c6de0b189d266f91065394a8b2ad868a39a882e1b782c62a2910627499c12a2c9d253a482f584959e54a89121e2940d1a2e37e20b868a0838e6a6f0891265143eb09783ea65295ce5aa864f3c0a1da90243eb19398a65ba961666e848605f83e9193c5921b7a62d164d60a54896260b4929637e8f1e160cada9dd43eb2f886de0699d8d097d47e53b94e252a940650894fe2528ac22b6817e22282c637ea77a1d842333688eea42b838a9518cf6307a8562f9a5f619381d208c817a0fa8592097944251f94ee53494aa16084861f79f89097ca8a2f8976209799492f8c6de0b1910662984860599cd52a2d54e56595ce160867e91c45932ad8e6a1648a8a567960254aa8425754a8b18ca33e083867e6f0891a5e2463366a86365bc4593164940e52ca71e52185821b7a0090fac39e0fa863250294d650986872468b5d18ccab618c959a57495fea10952518cc6325bb99a618dc91a25446333c0820e4108fee850831e58e80e65b443eb58899d253e96f665586de356425f19fa33d041c38a36b87c229b8c960dc835a1ec8f56) (ReplayFast.packedGroup 6 0xa2d87ee21b48332508d0a32c8ca2323957a549962a479873e20c8f9658386ea566891221f48333808a9a5868d4a38c8a7a22d8a89164c0ae1ee8c963288c8e041839226e859220c957a47988925868aa63808d4a38c8a7a2cc8cea6008a8b583a2a22448a892cccd0a8289aaa24488b65834aa7479957a323a8563e5960e8a889122a948930e48a9a9ada8565fc8d0920ccc96328839230ea40228da2be37a459326e80ae1ee8c961b98c8e1f0835a04183920218b3202b87ba3258ca202187c2041835a8a9839220c8d9624691c657f8eba8af8d563dc859222082d920ccab632586e63288a0a0e488322be907641e8c122d48a26224913a4758bed224ca0a2b595f6580894a35f90561ff889212d4bef2828ab62be907a3048ca26f5913a552882e4468d3e3e54b532ba839257f91e644e8eba586894e2b482e52cce2a62828ad623182262ad8d964cd888a072907641ea1423ff88be2a28aa694f952657fa87a58a4aa780d84fa81f4a8b80f84fa82149bb0e48a0a04187c21ee890a250893620c8cf602b8c961b980860d6a2a62b5933641da14226e8a4e2008a8a289a6b65499b9a5744a8b850951ea1d961d293d5fe28995f526ecc263a795fd20cd60e57c8a262ad96062bea0fa44e47bb1f0810628280ae021869234a828a242894224d81c207181ca089850e18c8cfe2ff8d4a1ae8e0638d8aae2b48afa41e907e304901a1d4a6ae20ba1f21f787ba57c482f57d961a6f58c3e55247bb309a69a57f475356a95ae30995b11bad526566a10a58346bb1a48bb60e48b6a30786b74aa83c918ccc7e1b986922ed84b60068ee20f2428b02b83921e18d063438d4631f9aaa3af8f62074a546143811a4678a9a2da410704180ae0a290ad164c0ae292814600f801a00a8fd63258ca20e4a2be886859233d8c3e04781d1164cdea37789b626e8e2238998550a2c1063258ca20e48e0a0a2893633d822639485928af87b237a8dde1ad8e2646945930418c960a2a6b62828aba2428afa41e8c1241da44202b86e685087b21bc84b61aca40a006803608b85fe34a8f022a2428b9ad80ae0418c961e1828a16487b212d801a00d814608b81d604684b605486b291086e617f8e26355816618c820e2a246336869a161ae459314781050a2c1061478289111ce0a1748d4a3468d250a2c7b208e80ae0418c9628286f212d86b61aca40a006803600f81460548f2208b81d28b080da0a2820e17fa44232586e63288af60e48e262948d5617da8d60f28d0a83b8cb23d08e6a18c410702b83920418b3216497ce1a48a7a11185fb3418d4631f9aaa0ba9b61111c6921e1890a25486f233187ba17a81c2111459304180ae5fc8d06242a37a25444471438119041cb3204143db5fc8cfd041c6922ae8a0a0218d2a0418c7e3418cfe2428bfe2be907a41f8c124068f020ab96929aba69a5bb410702b83921b9810612ca4421d4410734a820e6f0890a34180ae6aa8aba02181061b983921f0835a164410708382423fb80da8f181d102bc39202187861308caa1a48d2a041868e382a44255d874e5f384a629e8aae2b4825e2b5844628283da164824217e87520838f0289d90066f08fee410905219b890a3c587b234186f232c80ae58f904e5bf40af443820e252824235f8e4e4158a6a29380ae20ca9361ba8fd22d147535bc921e39a96ee94f8d0e33fa7b624d8cb25b2885a5b645fb32a869234a856617e8e6a1cf89522428d46a2f93ba6d845fb0b08a0a62b8736431a38618c890a3c8a2129ed901aa1299d9164c69234a859264285665a745931a48d2a16496920839bc28538e6a242968e8849699164c69234a8566617930e2548e6a242990694f8d0d159c23a3c090421eca1421d443db02183da56f8e6aa2f95b90f6c08632a8692111a2a634a83da58791ea9a69b6258a8d4635d894224d960208a96110f6ccaa9678e6a0f6a8be54943db1a48e6a021a2a61598d063438d46339a4366d887d201191e609b83d9159c73e39a8d7e2828ad624289362be822641da142443a376a188a5e29a90563938cb22358cfe94f960d111c4464fa940e44b93de39a940a94f8d0e242893620593fd111c086111947652691525058566343a53e39a9495159c90a24d8816523444711194f651e941e45c8e6a53ca53e343890a24d8816537444727c8446521942a46290c6242836d111c4469a69ca1111ce6a09182c21cf8ce22428d469a691826d8425f34a8086081825e45e949253b9406508a2563c78c1244e94d2250836f3519b61097cd2a09796ea5a5952289d866e9a696f5097cd2a08e825e56d91de56596161ce8d7e27f9b62351894224d95fa84f9609097c23a0db8f1e3c88c12406a2ca3c098a6640825e2598d7e5e58446250893666899ba284a13d111cd0e4138bfe9ab99d10dbc2c28dda71a88c420764498b65be99d653f96260b087369af8f01079cabe44e410702187c20d687b232a86920e4878236c8d4e0418bb6079a31a8b58cd26d841e7)) (q (ReplayFast.packedGroup 6 0x549aa204884d601e84ee25e9d8a6fd80a20168442159802a17d8b8e2e49f9e7e28e22389a96117ddd728ff9f2d159c4420168dee05d9de202382827e280ea2e4a5cd143cece3b5a15a41883aa2c68b1e32f412300e83da0019ea27b99d7a6f38c5e04b856223380a212781861a68ece3b59ec643790623308cbe39a8bc22c68b2e2da8d323479ee9001c4ca7b09bca75d844e028855623385a23e38f863ab8eca06181220018dee03a828277543db25d84ca7b643077ef84c680342cf0a382ce13584ee78c42cf78184ca780428f7829e361319e410a2c7d21f588f60894107041825f07087c1081c1ca054e3d6054820613284fe7af42077b884e67a841538f5a3de142a6dd041ccf600480af13a81c9004c0861e1839202b801205487c20dc835a1a48d2a041874e5f38aae2b4811a0b38bfe0a382060978c7e341894224d82890b3c0ae1f0878605481065f38ad2046a84633f8d0e14389360b3410705480ae04183d90b3c1c618c4107041828f05487c202b81c23d88d05041c7c22ff80ae1e1810604681521a48d2a0d683720048086143a5463b7894224d82060a2c28a159a69a0b3428b53b94e230994d1081c2060a29cf213f9d190a2c51213ea001081dfee744850281741531f080ae42ba6b632580ae12d8036051801a1478ca2058839208b828a0548cf630781d22daa8d6111415332580ae1ec84b60069a1e0a2a3fa00d822e1e1811a1ac8e0a0d6808600a826e054814605386f20dc86e63288c8e05880120e485fe34a8e263558d4a6d88206469839e19f828e11e80da0718d0a32c85f615982ce0c145f753b94fa538a752534430735f8ade09082963bb8b22850910e3938a6a296856e26c96de20096cd0a3c39e1ec86f20f390922fe8bf6342890a0c1856635f82ce090862a6948fae2d5a1ae0a385f6565952205f960917dc20e89596e9159d5b664085665a5430753b94069a294d10b3c66e674962215996f50a2cc9602b87b212d8036006822e1ac8ca20f285f5058c7d21f5822624d816107dcc8238d41072b480ae07d40b734281c611e40130b3869202d8a7a02b839217e83061d3a4422bd80b62b482ce9a6839e0048106021894224d87b21bc8f6a39a82890c1caf602d8ad20b3a69a0e7869234a801204180ae5fc8d0624289421f08aba1e1811a2be907a8688c120c185930b1a8210c1d4a644e94a10b3c0ae42b82ce02d8e263258ad202b87b212d86b200da4610b3cc9602b92a902dc0b638d87c20d680ae32586e63288c8e38c80120418af60e480861e18c8612c84b60518d56352a6b619f811a0e782ce39a949a521942a1cd8f690b3d4f2a5194e50a2c97252594268d49482535a13e53940b702b8e0aa2a401304180123818c9631f828a33f894224d8bfe4fe93fe1a48e3634a8ad23099401004c7c20b38ca2323808604193ee02b86e65038d7e44b93e60e4835a4f782461cf8e6a5028a2650089f202d801234fa53e2448f964ff42cf04180ae44b93e60a2894224d93fa4ffa3c621686921438cb233f8d4a1ae428b02b8d066aa828a07581da0b2c13a371410702180ae04187c20d687ba0c1859234a8c961b98ca28a98a0a0e487862ad8816046882a0b291ea0b38afa41da1426e695d6382a2ae29e87ca584893693f81620b689de22047cba6d959d0b3c91a24496021fb96110b2cc8e282873e35f8e6a0b2961a004891a24495fe1fb960d0b2ce6a2ad8c963288a0a0e480b6475a2be5fb8a4e246882e37740b735f873e3258ca23238392004890a24680b61fb91c68af8eba38c8a7a05889be378416320c88f502dc2264a68d95004c94a2ad8ad62be8ce241d907a2998a6a0b282ce850910e4158ffe22f831e39387fe1f288b2058817a02d8cb22f388d61f790ca472801120acab634a86e60e4918e54a8e6a549a2be5fb951a2469bd64469505205c08602b81061f0835a1ee83061648d2a32586e632883922b48a262a6a2ae8548a4a051867ea3e8202269881658aa4aa5754817282873e39a95d2592960d164cc961b98a0a0e495be544881639a859256e8a2656c481732586e656f955e34a8c8e41d907a8508ffe4a595a28ab8ad256c881656b89361fb95aa9e8891a1f7a06e22e84fa80a48172448816560430702b87ba32586e60418a0a0e480860c18ab697295ba28995b2164907a304913a56a89424a7459389f933656a87ee56b430702b87ba32586e632380861f081060d6a2a628285924a3866e2ad8e6a0c189421fb9612244933622290a241e907e0368ffe40688b29ab87da9ba47ef250a6f28aa430739a830624696010c1c66e2828ad62ad8e6a2be90a2580907641e907e3ff901a9ab884220d830622c459302b87ba32586e632380861f081060d6a2a62828ad61648bfe1fb887e54995fe58a8ab62468d7e2be907641ea1423ffa3762978a66415882a22c487f1648bfe3a7486f26fa17d20cdaaa32188f91fbcc961b98ca20e489423429aaa20c8a269008a368af97ee86c8812) (ReplayFast.packedGroup 6 0x933a01d038df1a7ba84fa7304087a0da8d9013c97601384d60c1404f0f69f09000e85200040132cf8b49000c0120008caa14ba3821a4838a34a8bb601387c20dc835a070a8462f881a634181221ec82aa1bca4222b48086a2f9b620e78c4a3a28cca1a283e9021c00200483b28e0404f000801232a86924afa382382800717a86cd000c0860008006013808a29b83ca1f081c206e808a342817611e802a038404f07c826e0218002001804e054825e342848e1009071097c1c27814153001825e09b81f200080060138086072848e6f380127a89ece0548ca27ae8d0a0ee83da78183720699d7a127973a5cb891221d97322038a45127c55a96f8a8d123c1ba781426f07c80020048086001804e0729eba1e1826e12781be0688d0a75da5be2a38426151848d127c26e004800200181ca7ae81f21e19bca13a849e1519d760699e01127c45612744eb0008012021800601381ca07c8a8e097856109bc0120008006021804e0729eba07c8786132826e6f484ea2a38562159c1c2782456396f8d0913ac45614d849f38b906d123ce2e3cf41f3004800200181ca0548ca27ae81f213b84c612388264a49fba20e884225d81be6fe448f0218002001804e07281f213184ee0049eba1238942342849e96f8895127c43e2de8c0a427909a3cf9d8e0689bfa01682e9123c0020048086001804e0729eba07c843e13184ee2de815232892927ee80721238d0a96f88960ba8c0a6fe909e068909a3cf9d8d123c1c278d41f3001825e0048086000800601381ca09b811a0169eba07c8b7a0548ca234283ba0ba8896100cbf2100841b005802a05d43bb2098846210929280a42eb02a8bca90a426f06e87c107cc41a112889696a811b70384d66fd40b72dc8dbe02c404f000808601387c1001c012001837d013c47211f80be038a595011c54274d402f7f28556763400700b8bb602185ea001838a00080121e187b20ee8d6a35287c2046835a13a8c963888e26011847a02d81ae03e804e8a38782a68a23d013c6ce2a882ea3f340474e68b6a2fd8bf20fba2d61e08fce1b3402f0018002021869200b809a85b8942045a43ea0a81d100bc0060e28002004808601385e602487b21f0835a00b80b6011a6b66ed8dfe1e040471a48ca208b804607c8156a0d8781055ce0a1b3402f1a4804e1f0835a0dc800237780061eca3fa0e280864e6802e05541fb0178f59055c08603884060558bf6290a2d69ad878100bc3ee00b8a9a0b6404f001a3fa1a4838a000808626287c21ec8dde0dc835a290804e4e681560fb82da17f89561748d222d94157004808603884063428bf624da2d61e08e0a8ab8a7229d8a824a186ce07e826d013c7c2001838a000847a02d81ae17f804e048c7d60ba404f1f081ae0d687b21a48ca20048086013a44e0488e328ab8e02178412329e8a82055404f17385d688f8781001e15e29b83ca005801a009807e0248006013838a00484ea3258cee07781d20d6848e6d8849e0488f6d14edf9274184e2804450f8029cfe1389f89123ccd6067400729b83ca00580860fd8005061e162168404f1e187c21e48119001c00229b83ca024807e013a15e0728d0a24d894633f8c8e00487c210b879206d800606184ce13e9fc26fe9fba763a49e3d641871d197325ce81078a89735001c42e0418186123800673f9b9614e9c71123dbf67e2853a762418773c9f7e001c006138a009041df92741800680b407b13384fa7f040071389c0e8069f3e8048842123400304180061f0835a0e28ebe00480861ec800217c85e61a488f233a8c1e0a282aa0b68e328558a821b38781018dbfa7f28f327cc401f6e79d363cc9cc5000c7b200187c20d6838a3af8012021800297d808a92b8c1e05d813604f801e1a485fe33a82da1748d228b58781007c38a0aa85ea6d886ce3258e121e0400304180061f08372072835a951838a3af801202181d213a8c9633a87920a28eea01e81863a3849e94f9b623078c1a0f28a42005801e09b8bde00080621329a39127cf6e3b08ec613e9fa26fe9fba77987e67ef407b1188079061c4ea1e48eea33a828a325a5460e28ebe2ff81223dba53e17a9b623068a421438c1e0f28016007826e061849e2f7450f2a49ad66ca9a3293f875246b9451127db361389a35061c0f26be8bdd048c12206184e27e388a67e241877409c8673c9cfe1f99b95048dfee7039dea80387e6802400700480060df407b2f9a7f1001c10600480861e187c20dc81a606e81ca92b8ebe35681523258cea00e812201e800613584ee25e89767629bf623380a20168442159802a006803617d881e2e3978e7e78c1e6d840070f680067a89ee675e9bce317812e15888ce028849e06186de3b595b6501906619b8e79048c1227b39f167aa9f0a6f49d7e150844e028812e23385a20618ed23e441230c18122131a01a7039d9a028805a110812e15888ce1438185048c97a7e09bfa7638436028805a15585a23e38eae03b882620f92927ee407b))) (q (q (ReplayFast.packedGroup 6 0x898b4a4c691212d2c7e6090a26e5ec89126504b33655a79a6434b2f38582de2a2968633682262c8ce164484b1f89a96f52c0c7aa1e59e451e6de3e1e69e5d2b5cac28d1a1e24084aaf1c19ff1194cd9e1da86512a9dd9a8a29f812a2c7668364a670409279297ca7a3224a5b3c687662798d2d1b4c7660b786d1293e7823c349e32dd80b126ee05e81488a281549b34afa615137c3920e280f600e84dd269c9a6796420714a8205269c7aa79047bb1ee9491260cdde3058c2a870a29a39f497733682251eec65a51046030e58022010838a08bc22e180474fa1f8cda0898e163618d568d88a6e2a0a616369474793983651cfc65a1eb472b58d967e5aa86fa1e1876e5a5865a0f49b669cc9f511b0e94e07245fb222817e87d89aa3a045d736b9b620b6a0d5098c72a09885d653c93b662a96ee1c485fa1d185d609894f21ca98aa5bb87121a2a1423f885fa1b0a372641873e55d98411b0c72a17594f209896ee17e98aa1c493b61b0874767487ba25446c3175872a53c82625bb85fa62a868a3c99702000a7c666f8dfe83788d69df99a632ca04517ec5d653c872a62a82625bb868a3c7a1a21c482c24ee93b600099da0648ace8ad89761de994e1b68dfa404984232a957229b9e6e0aa8b0235145d7098872a175941e51e82c239b94f639d94ee9f18dfe2b3a0de537a2b6533817e2708981175c2621ca800219e85d617e8e764ec93ae62996ea37f868a1c4a1423f8a94e0728caa901912229b8e363528a7a88f90b618be2d68c684a638445fb175862e1ca45d71ca867a09885d69f185fa1b0a3721d38ace83795768ad81ca270a94e8b58fe232c87451b0c5fa9f1867a00086c237f8ace83788d69df8cb21d18fe2a53897b9d681c921ecca630c8d0d1d3c7061c496911d1e1428d9868a5b6a0465b246c31be87125a945fb9f1967a6278ace837a2b662589c2892a2d61bc8cb29028f265c0a045175c67a1d185fa39b96f255d868a1c485d607245fb39b99525bca0de9c090da3c786c286888925e742631d382624ed93ba86385fa1d98f1a8368d926058cb23368cca3d0a8569ed45fb0988002863863a67442631d3872a09889a639b85fa53d42631d382de1ca867a86389b238587665a1897a39d86328dc8f1a4ec990209889e621e98161c18d2e06d8d0e30c8ba27bd979526cc72a863862f000862d20dd0ce640474f1ca800220d94f2863839e674863a44782ba19798aa65386fa1b6a28266f933641e908e8688ff21eb88921d348371ca883686389a739d94ed20dc72a20d897a863911e2698e7665249a700082ba35d82421ca870619e8e762698fe23f9a326868862a0f488925e549a739d93ae4ec86da1c1867aa53924660f979632aa4062248a6e34a8d4a3c3a23e406a84a33f497b1caa18e39d98a520de18e39d88351cac00252f998a6218a1625e96ba0b0872a26989b2661a37263490c635d866e244891a9f99976659977271aa2f126cc0024da936638f49a71ca800252f96ba08e8a16621936a4d9998e35c874239a99862b98e0a55d8ace837a2b665989b68ac8e3684f8c9665d82e69838aa235282da24ba4fd1cac00252f96ba0b08a1662199229c0a14241d872a66389a666193368a09975269cdfe00096ba9f1a0de23599766598d9e05f8983200890e87d472b00094be5aea7023cb91263c78fc61ca8d7239a8dfa393a90a661a8f232c9976029892e32a8d0525ec0024da936625ea18e66189823858766448498352f9886662911e63499221c7866e35d82422ae8a168a099762449336428907641e907e036a326868901a18a85920f383d2029977290183b234aa84a11d497b000a18e98a497755da7f661049739f29c6682e48932b1859222481ca056a769241c242197870e3bd48d72b3a6429e748cf98a819218bce6e18e99d5064d9d239c99d9035c34e77489be784810e095900a042821a3c28982012862e06480d5224c2c61b68301223d0fa0bd487f1b881c917ece0a2b385f920dce6e67542bb0ae990120be7ba076482b64c885a64f481b93f9b61205c81233947f73298c2e34347ef0b082c65a947e73558f7a77f47cb29e8a9e38c47bb4ee891a24499a60e999bd1e4c66a9f9478306682251d6caf29b0a626a4847530f0a3e91d3d79a16298a91d1ce6e62b473f197a94d0aec2ba63446e739c961d1aece725bc469b241822518ec69a39c86391a6d98a39a998d1a2c23a1c4a23119fe2be29e8a7e93fa1b22208b6918ed98e39d99d918cc75a82d45fb0b78af2a3845f704487f5178c88e23f45d7861a94d173d572072456318e863e4a1455b32a817513ae3ce1499241135ccaa106449f3358819123c20e853440386c86910fae1b284641f307ca5e50f6c3da39d8e7262e43db62d8e6e62c43bb39c8e764f5430739d934509bc19a24d88fe4328aa2278415f09b8e6a65b815e662426f65c998e057c91a057425fa04977907cce7639b97a5054c896103841604640e3038815213b84f274e4153) (ReplayFast.packedGroup 6 0x3d8f729b28dde30a879a0b1848a25aa1a26f6907a2da8afa2428dba85389d2667479b853993915ed16e27f8ac21b8857a0b1a79a25a87da1f789d263b87e663f457b083867e632418b15e87a6363820e2b08786355a8be44697ee82f80f61e68f0e87a816606299365e182c61c0867226cc58e08847e730e8a366b347a71e18d56a2f911a82f80f61e998c25d387021228672163900d1e9c3229e6870e8b087a65d8457b65682c61b6a79a441991234a8d8e15e448303584821f98e7245d917a2578d56a2f911a51a8a6e1a494421b88c96163a2be5fb94d29cf88e71f7a0091f9c0d612082de3828786355a8be433911a1a48a6e98580f63258e721b8820e05982f63c3a2c287a832206293164a698e51e9cfea1cf467f09083221978ad65ec8ef2229a489120c2de382895e1e18d56a2f90ce16e911a8d88a6e1a4a61603d8a7a3238c961b8848253f918a0b6a2be059a2a25fb94ea9cfa71e93f9d260709e71120c786a2f8d5644680f61b886923258c8e29ba3622b0820e27f84821e98afa24281668a882f63c3a2c20c8932619f98fd1e9c20e1b8907a868879b05982f5120d3d2644a2be12097ee66c478f1c5870261c457b5fb911a15e4783197865a51246a3066a6a91a7e6aa1e0a9211a2c02a10141eb2f581e9194d2ba1e3862f0b08ac20bf8f0e8b089fe44287968e545bb3828d4107acd1627f8ade2b0894a2cd8d3237d90d63938b2631685ba07a9059186c7723c2457b65694fe66c8efa5e9457387381890c8c9fe0c84483090865e42f4233200890e8d9869d055cc429ed40d708c84820558dae37f82320958d9e9b28faa1f98ac2035a2d63968cb21bc857a0b186da1868db28bc8cca334a23e6d8a406072865227c868a121858618b8f063dd8fc215ca7ce1a8465362c99c6121858615d462f35982c689ca7f608081ca0f18609186c7e60558d9e08ca2d636b82569b2923629ba23d15ed9565ab98760b0a2f2650834722289123e640d70958d9e9b2876a194834e0d188e6066822603544ab336970d055c15608c84830da9ab1055c7e61e1879a12a815627c8dfe0fb876e120931a4c79121120cdfe3978db24488cda48b92ea47e93a10fbc97637f8db29d68caa29b8a7a26ca23e18b41571f9879a08c87862b0990e5bda0ba3c7a1428688fe205599561b6a2720808b21055c7e6643879a5bda0ba8508fe23c98f7e3c8a2ca3c7a1a21c282c24f293c612a82322b0897662c8b2e1e987a20fb93ca4f183d25c4861a35b85aaa248cb215e857205f848267181563378cae4af4b2f62c990e4f293c649183ef0fb97a112ac7e61e6878607286e212a8b2e2d282c22d489f2274a28263e4b531e187e61e681ca1b884aa2cb89ce2d2473f163873d2d2d6ae0b189f2274a2825b84b2f1e687e612a81ca1b882321e18ac264396f682ea14a85082023f88b2337f98b21db924639697a22c0c9c2279a91112ac1ca1b887e61e68b0227c84aa4c6931e5a682c225d8a6e88f8166274a89292198fa277a31a2428db912ac1ca2c0879a27384a92c7cdb288fa3e6a2444ab08c81fe38587e648b923625d8a6e88fa89227089e627798168c6869238d8d2a29e8e1212a923648ba35a03f96e2244980e6f04b031f9879a64396f6273c2c282e852b4978f1d0bec53214a815a1aca21e0be43ef0ec810e9b6927a0fb8c9e14c852a05684a60be9b629cd4977352a4551e6c2321d2c34e26987a61e89e3d1bbc7669ff86c32c88976153468b27498a1049c802243812508cc7e608c917e46086ee36786c237f8ace36ba30a8e6423327f86ee1b087e62b089ce1d28ace88197161bc82329d596ae4c196d108cc6c21f9895e1b6a25a5ab8d2a1a2a1da08c474b8dc86ed1a2db261a298751bbc6c21f986ee460917e38f46ef1b089ce2c087e64a986ee1d2a7561e64b0327386c21f98b025a698661a28f1e304a25a34a8f012c0c65ea4ca275273e18e1b0474b1f986da631865e1d2479b5a68d5e5ab46c31f98ac21b0879a53e94260b08b0236794828bc94e6273888a3e64b031f9879a1b0942653e895e0e794968d4870a2d789cf45f9182244891a53983a6535479b1b087e6257839e1e68d9e8dc8b0289286f24ae96ae8bc848a27396e12c0d9566c996f51e6c6c21f98b1e1e686ee4ae969a1978b491e6c6c21f98db21e686f24ae922e5a6865e89d8d2a29b86924218da51e6c7860dd8b021e64b1f2c7990d1b0c7e6257839e2b086c253e918245f911e52594822cb876652b86da2d4a2d66058d062428afa41e908e8688ff222492465114b531f994ae1b682c645f918253e895e0e78cda3328cd25399b622748b3390181c92cbcdfe1f9917e46091211b0c7e6257839e1e18ac20838b2e1bc87661da8b321b0868219798c625a87da853a3fa63a46c31f98b322d298c661982c61b6848a441a1a234a8fe690186c12d2c7e60908b4a89b97b28bc8cda4d1934a242a3e52cbd11e2cb8b521e887aa1e5a0052d4c7e62cc8dfe1538cda)) (q (ReplayFast.packedGroup 6 0x2828222274858662742b366898a64eb8db277ca34e32c8cd233299ba86ca046446903a5e58ff2491423723e8225062c65e19c974d042d3860d382b22bc87861dc87a69cc8f0a78993224bc83d249d40d7042971a06283ea1288302035878608d82fe52b877a1b6867d129c70ea3c448b2b085710bfc10a2b39716062823653583ea50982c22b09576072a7f63c3848a8ac42370428ace5c583ea16d82360fa818a16d820e042957621f82fe07244a30fa818a03596fe16d9501122e1ea18b43eb863810908dc3ea062923248a94265aba79a8fc870237e82c61b6848a3c18fc21ab8c6244186aa3458f0e87a910e2b089fe25a8b8a2b78d322cd90d635e8b26393a8d22f38236a4143eb06280d665795026c996fd0bfc3ea5b441eb2b69811042c10a39c81e90beca828b3429f2498e8a20641eb0bf818a1b8984a1b6995617f85c218694fa19381fe0958dae07a96f60b0810a62c871638293c64f29b2e0358ac21e18caa1788f1e8688c120a782fa0f083f29838a828358d2a17c913a1ef99ad0fcc4a61288b6a0128da20fc429f170a25283886429c8829e1298f3a175464f35991490f9c3e60eca6d28fa461b0bf86da062995617f85c207a96f604298b21c586e2612942e193867234a9b425e845ff06281ea5bd810a62c87160bf86e261286da65580d61e1990e1df8d7e82e82463c8a2ca32a87a28c08cc507ac10a06282fe1b699561b8984a4f193ca433990e07a84de53e42ff0428e720bf43031c5871a5a042ff062810a18696f61c680d61e1872a06280d60f68302042861a5bd871a9d594fa09582c236b8ac21708a6e1788f1e8688c120bf82021ef85fe18b99ad178c2c24f193ca1d8829205e99c624d849e2da8cce178461b06280d60c090ce65583da186873d1c3cfca3c48591186c10a1c08dfa0b1818a12291063c18d2a3f0a406a3c98490c0c10a39c810a062990e1c38ade0358ac2252878618699560b18dfa1d496f61dda0ba3c7a1a23b68302164889e6128caa81a4753042818a64381ea1cfc48253e461b062990e04281ea53e80d61e18ac218696f60b0a0ba3c7a1a20c0a7ca056984a32a853290197ce17a877e838461b06280d64f193ca0d384de0f6984a1619e4107ae79a07a410b06280d6677810a18686da1b8995e61480d606290ce5bf82c262e93d64f68ac21638346673462f34a9139186c0d6062861a657878618b84825bf86fe1cac77a19fe0061eaa04d18bc0d606299de186995e0b189f22b0895e540848a441896a8688d2a3f9a40661498ba1bea94e19c97aa83b87de66d461b04280d606299de035818a43396fe0b08dae4f593da2b0834254098ba0d199ce24d858e6148166921891a66d8a3a0449c5e3a2a855163c93632aa4063418d461634343083862d042c0d6062991667789f24f593da1e1810a1b686e2657985232a834254084de5bf870a0918b5e242a4063518d06295858f3339b61137c1fe0d382de093900a094a6d21d480490d0e6fa4a0410b035818a64599de137995e04296fe82e8f1e850a1a23f898ba49188925ea410b06280d6645995e9e695024f587860d3810a0809e125ea98ba1dc8341042c18a0359916657a79a540834e1bd82c627c93d64f68ac21e1a1d289c8d2a868a4063f998521cf97aa0428619137c0d6062991667789f22b0878613795021638afa295a27e1a899b65bf8a3a044a46e717870a62e877e5eaa5ea7d8458f07f818a03593d64f69076423a1423fca0ba5bf834e0b7824e402825262e804a491810a5ea44df035818a677820e19f43eb0598321062c7c61e1818a28f8d8a355a8be3a7a1320fa418b1f1a6322c884de06280d625787861dda5821caa132a2f8e9e03d8c3a30a87ea2738b2e1638e7263987de8084b2f39c974d25cc2c225c472b0628b221f184de84c9b2e28f8e721ca4b232b587c5137c0d606287c62b58a3e1e18d56a2f8e9e84c8f728ec8c3a9608b220fae6ba2b3892e33da2de08984de0fa4b231e1a132a2f80f61b8a3b22c882c29f28f06868a14241ea0ba644a27e63b4b231e1a132a2f80f61b8a3b25be96d65a7963e196858e246a2252b5ce0a355952e3a7a36230a8f7a1a48a823258cf6985828a8af49b382ea1861cf47c7062878640983761e1a8be84c80f61b889a5194cd56a2f85c229b88f116dc20e194418b16d81891e9c7a663286fa61a47a71c186f661e479b1c3870263045b71e1a132a2f80f61b884830d389a50e1d9125e983d262d418b45081890c8c5b60bd41eb2b789fe252928209083221978d7e1c38ad63bb8ef28b090561f18b8a8c9910e304a8ae0e181ea188418b03584821e68e721e6818a52a8dfa1c094aa0b1a8be51aa7f63c18fc29b9947d1e6c18a52c94fe0b186da355879a36397ee536891aa2fa48605994711e6c6da0b18ac252686f61e0e8be4469472512878215ec16626c418b0628e72062857a099879a1b686e2a2f97fd1e6cd8e27f820e2b0895e1e18d56a2fa3b24468dae5fb89be) (ReplayFast.packedGroup 4 0x47483e9042ce72042994a1c08dfa629a8be12981c90a1c166223a94d042c10a39c8835042ce0a0b7a6161a7810a39c94ed042c10a1b8916d042ce0a0b7a61616e8d5639c93b21a48ca232582da32aa1328af8fa695c97965fb89ee24180e6668409745080d60ac921a0a182fe2538a22354903694080960fa810a40d82023548a222aea3b20c082c61b6a2723c3a2c212886f61e08a0a89144a33548ad2288932284643033548ad2288934e84642ff48693be0bf99520c0a92253d43030c0990a3638aba355a8be5fb81ca66a8592246a8a50c0c6da0b18aba1bd865ea2fa132072857a5e742ff0b782fe4e1834e1d682525e783f664298ae16283d278642ff2ae94f64ef921a4338d5684c990a29b86925e78c960bfa2be5fb99a90a1d21a67593ce0c0995a8da8ac640d820289ca1a23f98f0e8b08f068c986da94080963548a2253fa3b2644a2461bd865e86d87ae0a1842230d97a50face0a0b7a6160c0caf22b482de253903694080963548a2216ea0d685b8c6a9faa2be3088b690bfc91a6f542b30359bb2a1ca24e1da878691a82ba77f8cb21bc8dfe6ce8d56a2fa13219281ca1b882b220a82c6164a1a20bf8fe651e924650f42ff05986e22b1865e))))) (q (q (ReplayFast.packedGroup 2 0x62c18a1ee410b86c9119025d14202580d604282b239ca36a94087ce45d896d0acc0d602582b20bd8e72a2fa0bd0bdce72042903694082023548ad23908786a20879a215818a1dca4068b781ca95ca15e12c87ae3f9a1a20bd815a13642b30258e720ac42ff0d483e90acc0d6025810a) (ReplayFast.packedGroup 1 0x84c80f60c083ea1ae82c29fd8f06850a0ba0ae43eb361874e9e743031b896ea64097961c289b10bdc70aa6c42b308989360a2426b2438269)) (ReplayFast.packedGroup 0 0x4db5ba94ee89999490c0cd56a1c822626042bb1e1a8be)))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,193),(1,8812954437372570),(2,5378642594998538279),(4,17075106320552),(7,2715964655925323653644),(11,4293417954743442986),(17,4292356787106764300),(19,14316511207469),(24,2715964798449518404138),(25,31854512684),(30,8174470607165965),(33,4602272717717726370),(37,17132521816605),(43,31720559756),(44,2165429058742013455),(45,4123793666625039),(53,16128442909),(56,16789600790573),(60,55399466),(65,1958385097351395561484),(66,8777019928695458),(70,5990695558203912),(72,99982),(73,7158254834196),(74,16317709918405),(84,5992768953668133),(85,61969065),(87,615307422216498193293934604),(88,51206315),(90,10351840919839271),(96,1838984329988414986),(97,24816333904936),(98,4041640387142517305),(100,4584398367334901825),(114,88108),(115,3805764097970708),(121,45664479817),(122,14539541818416666),(124,8953903049638440),(125,8318655107520138),(126,4229349467233801),(129,61953188),(132,10703683565146127),(136,435058354614027574064140),(137,105667),(138,2183901958442357270),(139,4402984577314923652),(140,55452668430),(141,14320815146638),(148,21381067399),(151,4584398364663119912),(152,17070924277789),(154,22962927866382),(155,31998165151),(158,1749582213826227220),(161,600638190020084382228),(162,62496963),(163,11704364726317),(164,10068167992557082),(167,8634423258219682),(171,98975),(172,122051),(174,2300662334058019193373),(178,23130348169),(179,22860087341),(181,11016496293518),(185,4511848055746156715),(186,1895035233885753860),(189,1173050821126929949),(190,125083),(191,33476146847),(192,34290888354),(193,8738528003654202),(196,16377557579823),(198,8172128239112743),(200,2995696210028556),(202,59078188),(208,2995146454743577),(209,1750639055227076122),(212,28639590047),(213,99886),(216,34288026272),(217,31720032316),(219,8636420419847330),(223,23130097804),(224,44648588),(225,4583551050282745895),(230,8626020377965593),(231,17072550654041),(232,7497010925583),(235,2301059815422825958550),(238,17488075866689),(246,17488091841070),(249,6838367113528466),(250,17556937206942),(251,66942637),(252,153668442904564456800869825455236),(256,8777157913969826),(262,45161095),(267,31182098473),(273,32664012948),(288,21380760124),(290,2995696210031636),(291,6677216901657),(292,17213354010290),(293,10281058110280196),(294,7894519165300879),(295,60661390),(296,4584432793393101878),(297,4296761933584925),(298,34279887502),(309,62200455),(310,1352666675044629323229249),(311,6838641989598873),(314,11704902686760),(323,6907838048788525),(328,8950595631219263),(330,19731225786906),(334,8174475453423661),(342,31846634628),(344,2051487105161052909223),(345,14384419338276),(349,1015996246272198065690),(352,28672418684442),(355,27834014370),(356,38133324317),(363,4474338759325807144),(365,5849887816217),(366,65398459),(370,16798213057224),(371,65651244),(379,9293627406422532),(381,31192879769),(382,2356472129889045855770),(384,32804783768),(385,2183829455355263513),(393,34281456802),(396,34274623647),(397,3417908944058905),(398,8953901445333588),(403,60122285),(404,33469329064),(416,4474338759325811257),(417,1750497905015011862),(418,30917873291),(421,4473985939682913308),(422,16382399448718),(424,27832172185),(425,13219151821887),(429,8248834239844517),(432,34275423906),(436,8989219897300127),(441,8951412080804380),(442,2642359232225267431446),(443,66942623),(456,10068165572442649),(457,10071468406488602),(465,16249252300860),(466,41759297),(469,8740413398559),(483,7894098241421887),(484,2183897761444019738),(487,17556939572386),(493,4402419562538360844),(498,125131),(505,33474581188),(507,7471889933941275),(509,30790488749),(513,4582425770739182734),(514,2292091768809470489),(517,8953285926556359),(523,27959301768),(524,8423386415454379),(531,23376049748505),(532,14591654439565),(534,14789418569),(537,8741766837915785),(539,33484296391),(542,30790474409),(543,23102519837),(544,17212950832827),(548,19539031258653),(549,11704603003941),(562,59088544),(563,8953903061237844),(564,7516304312079519258),(565,8987502583573662),(566,125091),(567,5660818100069358106),(568,5985473952766477),(569,13480445114416),(571,32136337039),(572,16798200715432),(590,65389257),(596,3418389980396057),(598,3805764099281428),(601,10915890115400217),(603,33476150434),(604,2291114748165661),(605,66971323),(606,66959404),(607,10281332988987913),(609,16240655491117),(610,32805062804),(611,1205885175204974112822313),(615,20493046666767),(616,2697482933075846384132),(617,41976380),(622,16245765208120),(626,45164173),(628,1750498317067106842),(632,2165426928438234639),(646,10386267629963785),(649,65383074),(657,4277589541349825160),(659,10035529875761732),(662,34274623118),(663,8812479994772138),(665,12529670622341),(667,229),(674,34288006815),(675,5992772711762980),(677,32005767821),(678,124629),(681,8385581942857775),(683,6689504993501231),(684,10703685445507112),(690,2346201818696603481241),(693,65369753),(704,33196159636),(706,59088543),(707,31718447148),(711,8988675652286114),(716,124972),(720,61950092),(721,9293627405898246),(726,32812922551),(770,24753123380773),(777,7985440267849),(785,4584395744452041259),(787,31998186655),(789,29043821737),(801,53303467),(846,16240655489578),(849,61984464),(869,14183081222684),(873,4602343773656676002),(875,124599),(876,130755),(877,66953411),(885,17142607594649),(886,1660426739394025480),(900,17555203658922),(910,17209721459866),(911,34284602530),(920,31853726349),(921,59085471),(929,3068292482136298511),(930,31595798217),(932,29975189549),(933,121388),(942,8846973406643362),(960,23380213643801),(970,2182033334934986783),(972,20218437193225),(985,34273581227),(987,16790406096941),(988,127719),(1022,59089049),(1032,11969020128410137),(1036,8600948530538508),(1042,14678216111065100),(1069,8812474077639838),(1073,1750498385116020253),(1080,1750392764221898266),(1101,16384952213190),(1103,17488084238876),(1104,65389215),(1113,44386860),(1115,127532),(1125,109229),(1147,115413),(1151,26746787483145),(1171,52772505),(1182,12529670623366),(1183,115393),(1195,1206513735508808806535335),(1197,2996169743511343652),(1199,120987),(1200,65376963),(1229,47270113359),(1255,30254925989),(1307,8319554378892450),(1346,4583551319515628095),(1366,59093200),(1370,31854777999),(1372,65651373),(1373,59078317),(1430,59091651),(1434,12806291751487),(1441,17205419656858),(1497,4475465348847531048),(1521,33469329055),(1792,1921998196476869644842),(1828,5992357174729228),(1833,7296518386171545),(1898,66967765),(1907,55991112212),(1917,13491067975685),(1945,32810025081),(1946,31862131337),(1954,22859012653),(1997,6274522838491174),(2129,4276885838710477372),(2171,600638190020214928398),(2193,9857680237408788),(2207,47270111817),(2248,66974433),(2308,3092013497195602152516),(2329,7570571694612),(2330,34290890399),(2350,11428923724325),(2365,34274629791),(2396,7893141671674417),(2401,31316856463),(2414,34273317031),(2433,57767597),(2436,13217241003549),(2507,130773),(2515,66952846),(2517,2994940296313369),(2521,15973836477092),(2534,2995146326817305),(2561,34274628767),(2572,33479296162),(2588,66974415),(2593,28506688149),(2604,8315758391094823),(2605,8776879538801800),(2606,9714395154229764),(2607,127661),(2610,10280716258265604),(2611,31325260429),(2613,16317833628297),(2618,23034067988560),(2619,33471153305),(2626,13449173369910831),(2627,33484820681),(2629,4256187252598905352),(2632,17137230495385),(2634,6885977045511994415),(2637,9998206727893516),(2643,5766898775356103197),(2645,5992346437310989),(2646,20217633197577),(2649,2347050187581398027406),(2650,13970947721923588),(2661,31998186697),(2667,5992769762910255),(2669,19664387989023)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5aa967e37f9226488a77e3348cca6d8a4065978f6691c42f71a6838609ea36a0e782221e1a75e0bd862a1db869e4c593121dba79e92f9c6a605a74635983bf0ef8c322ef469f0358662813462b09e839e0bd810e088a75e18a8222618931225d83ee29b8b1e26997da07085860599cf518ac2c20358d76198824682e8f1e3c8a1a28b2862a0f3a6da1aa42f7088a75e0b080d61e1a7a61ab82f61a746af9e9a75e618974e162a1ee05e817e9d398f50bdc2220bd83ee95c46ab9fd81c90e1c69a09e8222035809664497d69dc8662091a0ba0bd8f228b2862a0f383da0e18586043a6da613469b0e782225be80d60e782225a586621e1967e1c1869a1a7c76e813469b59f9fee16186830fb965d19fc11270d45c74d0933e1e1876e932423f6d89e65066c2260668121086c21a171823d18bcc5e02a8bd215783de3d78cb915dc6f61c19871122e4a274b439f1d282790dbe752904a0450d0db621a442936449312197427b0358e6e129822253f82220d0942237f82c209e946a0a4947e367a3729df85861c4a2f252a8cb2538848615d43430358e6e0888342129839e0db822252480d6a03822252a947e1bd83bba538fe686885910e7c36e08880d612994fea038766524947e1618aad0dbc27a0724343129911e53f429309e822251a949251f94221b885860bd427b0358e6e03582920d0836e39d8dfe088917645e94aa09ea77e3348cca6d8a40509ec6da08887860c38376025949282e8f1e868889209e436f08880d639d94fd0d0c4a608883ee53f429308880d639d94fe508829208880d639d94aa1b6911e5248d76a03947e32a8dfe45d80968cea40629b839e34a8d4a0d68cfe2ff8dce43b90fe8688ff2224924651042930358e76088942253f8dfe18c8a5a90182de1d986c606985ea8fa427b18b9e59088c0d639b91ee025827a2b3a36e09885b60d08ace8db836e21f81ca2b3971647b8096035827a8db82622b082c20c3a2b6270848a36b82921a083ba370816619f8221122c0d61e1827a2b3a36e0c388d612294b23ca867f16194850a4e0de2b38dfe36ca7c68b58cd2332867e451916a0a49161122c8d6526436f2b389469d6957232aa4064629186381836d0d0c0d639b8ace8db9576072887e0d097168ac8d2a12286828dc8db24538e3d1a0c34247b8096035827a2b3a36e0988ac227e82c29c78a4e9f2448b25c82790d0d1ee025827a2b3a36e0d082610bdc0d619882f50c8c9de17f427b0d18ace47b80961e189468638646837955a0da89c209883221a386da0b1827a37f8db28b5a79e3348cca36b867e44c848a483467f6d882da38a427b0c882c61b691ee02586460da82628638ace50a827a122c20e122432347b8096191836a098894655689c28638ace035832237fa7c636ca2d63968cd233286f29d681ca21f867e506966e083867a0a1467f8378ace8ac9b6238d9216851920d0c8d1ee02586460da82628638ace50a96b209e820e55d887e0d48321197c7661b0464b21e81c90d4c1660ca42930a4817e0d48f25172cd6a17246430a2881d18bc7861a0461b000a281180ce161b44497016849517fce1a22044933608491178cac240845d700095e115cc08e43d45332498e89149ca8623b44a739d80d5025cdaa025435b3348cca33682262da426f3368a8a3138a9e09b835a444448377f8cca334a872089a1b1060c78e542412f04b81810eed4b21bf94290d4d70209a434739b80d509ed7165b5419314c852632684bd035c19202580d62b3827a8db826109ed1ee064c0960ee8aba064827a02580d60d498aa65386da0b1834612096ed0d1c78639c8346676a28266f44a3367a6ca15e43538da82790aec2de38587665a18352a09426b2228269064c27a8da82ba390809603581910aec27a8da80960ae827a03596ee67682c23ea990682e8f1e868a7f60fb98410aec2ba39c80960eec27a035a36a67442bb09e809603586ee8da99d909ec096128a5fa09e8e7202583ba15c80d609896f6655a2663c7a1a235aa4060ae427b15c83ba12880d6025826267796fe657823a1bf86da254827a0808d3624699b50eec4a2025a5fa035809609887861288ad29ad8d6a901a2de07286e21758aba2828e7299283ba65783da12c8c461be8586178865e6458dae12945e316186fa0b186e20598221129c2c62b4a2de7e19e320cc89d212999ce37c849e91e8b69175c0d602582621288d6a90181ca9ad99de655870237e84a60f6457b367a2d637fa47a5c28e7e88f45730358096136e6b609844a303580969cb82610fad19607243031f487d61a642bb16481c9025d026025418b0aa9571025c0960ae8a228ec83020628aba94087ce40d82021e1a8be84c83ea03d86e28528e7212843030629bb22898e7248e418b8da83021e18376215a6b60fa818a9ca8776797430394087ce488896d0aec0d60258786355a8be84c80f60ae8d8e8eca6325fb865218089ee1fb8ac69fd8f06868a14241e83021368afa39ca6fd) (ReplayFast.packedGroup 6 0x1a7843685ea69e1ea8d0630789360ac84362e88bfe0e286920aa8e3634a8ad21aed5da5778c2617546af1eaa69d14bceea217a31502bc52e02b46aba459b9d1a7c4369368d0607081aa00b87c226995891a6c4561089f6d1a0c41e70a45971139f4d002dbfa7129bea14d85963e38f8631ba172002416b7129c2a6fa816a70844531149c42113a059114c4561149c29150dbfa711899e6eb44bf769a05e0e89fa100bc02e150853e77144437f0a08a0e89dbd10dc44210d864e2d0444310d9ece12f9c0e1109fed19ec4f6822443710d8b4206f8d0510ec43a6f484567c3443b10f843a710443712f84366f4844e7bc443712f843a10d9c2919dd2b610e840e6fa464f06e9e4112fcd0612f8b4207081be6ef46236f484f67114617152855676045f715c81be70e9bae0de85563cd8f8a16587aa70a457b31486150f3c8420f344bf33f8b4212f8d0515de0827c4805a03b882620fa8ce81d4567228a009154c1a6788421315c821217181ca13d8565084c4c215d81aa0849dc67c58546166805a15489a1084cf323d3909a3cd8f8625f821275f45778239f123cc805a4a289a103ac36604e85767c19f1675f9ef201780e915dc1ca15e857514ac52a7a645ef0a0a8b912fc4be15940eb02885561ea85a23e38eae03a828237b9dd912fc4be16d81ca13d85c70709e7916dc1c2790457b01681ca13da05e823a0761ea85562e485a23e3a15a0ea457776684f6770452b7cf84f67dc44db76d9d9a7719db20de85522ac44bf15c81aa129c566128c4c212981c275a84a279044a7016a076814a00a2e187aa1fe44a30de8f363e28b9201682121fe87aa81843f37fba01a8018e4a15a879662442e742b8e0a0b943ef6ed8ee90f9c85e85e43cf0178b7617b90aa95a43bb2ea92910e7d6b69f699710e1d8d662283d25dd434766187de65a4317564890e56342870c5828656186f65604317570958a1c795a50a4c2921be87165754293561870256742871be870656842232b3a705060cc728c4a18a12f40f77a29e79035c4f2782409700583b6299408712980f6021823a0b08292060809637f8d9e0728e5a1bc852a88c409702182c20a480f6035822239b81ca025995a14aa265060c09608880f609c8786021830e0dd80d619e966a1db9e5d025c0f609c809602185b613640871298286021829203d80d619e827208880965979226488967e1b88e6e5bea37215e96aa09886fa0604287021829203d80d619e8272088809639d81ca59f96961b883861c1a6b609881830838285021c29203d80d619e82220258e7639b81ca02190ce44781820f640870a481ca0358e7608883460e198720c598620b185769fd8f063c3a3268b080850e1c29207280d639d82220e1839e15d86fa630439f03d80d619e8222a538fe23f98fea8c9a1a28b0808616498c1021cdfe03d80d6285867a09c809635d8242593a246188826208085aa2b4a47a35a8d36262a2de1f387f200880850e1c29207280d639b8e7603d867a088818306083ba65643470a480f609c8222025a6b6098820e93d83da0a481ca1b880d639b8e7603d867a08899121c182850c5c2220d198b50a4c4a603d8272025829216d83150a4c29236b839e08880d64888e6e5be8a6e37f83850e7c4a60a490ce44780f609c8222035809639ba4066568d2a35a86da0b19106098439b96b81d10e1c35a9df42930358e7603d82920d182c61b6827208880960e1991232a9daa901839a098438703d829209c80969e6831746582610bdc3b211d429303d80d619e8272088809639d8e6e0bd8dfe6ed826216da40634aa27663082925a542f70358e6e39d80f619e827208880966569912901a60634a8ad289d826103dc4a60358e6e03d42571188d0103dc25603d84a209582f61b6839e08885c60bd82561b8827b0fb81c903dc2560bd86da09e822203d8dfe3ea8dae4cf83869df40f709582f61b886da0e782221e180f636c83ee29b876e4cfa4bd095c0d608882f609e86da65681fe1b8984e4f493ce0c582c20e7a76209597a6043a6da0f383e608880d664497d619882465c9a0b9095d8b607f8e0a4f493ce1e186761628caa17d82561708dae193858e4af99ca983817e0fca61e76545f764497d69f943170bd86e21b6839e08896fa1a096a90bdc2f617d8315128c27a0958d9e9b28db2128869a9d183bf37fa77e3328cd236b9b620d682da0ef469b77ba79517dcd9e37f827a095a77e36ba6ca0e1ca6e0d6431708898b60bd827a0e183164f493ce17d858618a984d17dc2220e185f667580d627e827a0bd83160b09fee370a1d2080a79666ca746239462b0f98caa4af899517de36a09e431708897a6035867608882c262da762162a1ee1eb817e3f88fe63fa99ca850a1a2406831626689ae17d8dce34aa4069f281c917dcbfe30085f666c43870bd839e08896fa0e18dfe088839e489922215ea77e3348cca36ba0ee6d8835a0b6a7460ef4387088839e59f827a09580d658d8676162a20a)) (q (ReplayFast.packedGroup 6 0x6f4416334181620849c460de9bd1058dece1939c0d04fc13e34381be15e413f058a4da058808a05d800a30f8c1e1b8803e04c813e10487063848341058c00a05885b31d88d0d058c366058813a1b8800a2728f6291381ca102859e08485b63414597165844115ec47a002437b2e18cf215c9c4a70e857a0de459f1889c0d14fc37a70e441314fa9ad002e69a0028cfe1048cda3328cd2089859d002c00a1048cf236d8cca2f6859f1b88341002c00a341886a1ee8413104800207c400b9a68009159e016703a0128028b6e210805e0ba400b0028d0e1598cb210486e201b80861a48d2a9ed800224d976a49681f25de976e189a7525dc459786a906d159ccfe002e69a104800a1b88ebe1ec400b000a69a0029f3e7dc841216781f204b86921ee89e63679f4e17ca10216b400b9a680090e9c5b2711400b1658ba2104800a1f88cf200083a61a487ce15947e31048d062509046000812f8b581f1002c12e1658ba210486e21ec806e021a5f613085a63e38c6e1458ba2341800a25081aa02a8c4a14f8bc20f7400b97d84c2145800904bc59604b8ba210486e21ecc0021d4c1f21a0c6920f9cd4a0d6412f805841201b8086341893604b83e673d412f8068bd207081aa93687c27669f82a1a812d084cb420848d05193e0162e1a01a34181aa05d9d9a1308a1a9594597104859600083a71b8806e021977649681f23af8dfe5c78c4a0e989425db891282045971048596104800216745b36f4862270e8b868298f463a68c922288c5270f8cf2712459f2d0836604e815a1b8806e021977649681f25de86923af862637f8a0634a97725c78c4a0e9976e244a2162e087e2167894205ca2a9167c17625084c21fe9f09165c3662d086e27039fee16587b21f086927b3805a02a813a2e681a607081223518d063128c7ea238826a15a4e67f980ee344868e3a98b2616c459780586e201b808649681f21a48ebe1898dfe2ec971e8028c4a2288942803456b06e9e790c6c31a10984227104413104859615a8d0e0719e2115ac596104859e01f9f721939cc615a9cc67dc88aa7da456b43d8569193c1ba788459f2d09e9a06ea4b9165c412107df3e1659be9104c42a01b8086104864e109841e8169ef2817a546167a69a1a0459f13085160689fa214f9da6167899d1a0c6820719e59193e69a19386820719e411a0cd4634388661d4442b10a84221a0442b703842a7fb4413104840e7fb441719d84167b3481702a8b451fbc42a81747eb7319d1210a9b9d1f3cd6a3ba47c728da8b687e88151efd88a02195951eee2d63af90451e9cbf296f83fe00aa372833479b1e687a51ebc79a81c87a72119c391e6c83a20f9c411e5d72a5d08e725ce425f4bc92e239c92cd07cc1f2097478f74d9cc61579cd51d4c566820875274c456b22b9f650fedf1675f856a7c043f70fd83fa00aa6091d4c8a681d45679e288aa2289d250f6ce023af9ab901bc7521dd806e0f687522b38e36380a0161b88cf23af9aba80387ce15947830dd9e41105c416703474f1d386910f6c7520f687772518d0d1d4c69235587511dce57e54f47632d0875b06f84751d4c6921b8806e1d28cca3368cd21d3c2266d8474b000872b57b870b1c28e7639c96291c2d62239b96251b8c38a0e483650f6c06e0f6a69a0008ebe2f68692312a0de1b8870a3328db21ca858a46e9b611cad55254f8e76553470b1ca858a57b43db000869234a806e32c8c3e05583da37f8cda38d8ace2b4870a1d2962258296169d495f91d2ce7657f873f216960d1c2d5da57a85d69d495dd1b8d59a5628e7656543db30f80023af806e2f686e20d980ae0e284620f68ace1918e361c283560aa43db57b83da1c289a51b8c06e33c873e11a86e21d1c1d20ec9aa91cfc06e0558c3e33c80022d0871e3d8a8ce382957257b87aa26e472b554a592555471f0d98c7e1d1470f00a801a047470b1b881a614f443f10f840e1099f0d10fde9a10f9f6d1c1c3da97046ff8dca54d1bec4c212c46f779d9e229459d691b8c5163d846db3d990911b4ccda0898cd23328aee0d6a31a8a689564ab453f14f9d8e14d9d8114fc53e3a146c76eb853e6fe46c311484be11087aa372977918bcbda2e88c49185e54e31fa312a59443711c8bf29d943e722b88aa80283e6803406f9a6861633f8d06805843601b9cf618b88ae217a00918be17a17bc8ae802406f1859fee18b8cfe341a0168068436936a5f615c9f82130a00a2e0869283185f217a90b242e9dea7f9a1723b9806e71885ee76681a2703462f10d8cfe34186168058c4285ea00a18b87c207086c118bc61610d8cfe31084627cf846a703840a341a01a805894685ea00a18b86c322b9cf518be4da7e0862e39095ee07089a51aee64a4f4937239b93c9185c61633f46af74d854a731469f29e8a9e38d46170008436341894285e894624d86162ff869e1ab86923548d2a9a787aa1ae46af10d8ba2411a2d61ab95ed185cc4200086c1151c6167dd854677146c3) (ReplayFast.packedGroup 6 0x9e897728d09769007c002007431b2eb8caa84c83c90a0c31a0d09f3d007c2820078e9d034c1660de401f0a09dfe00280d230f8caa33d8e62072a5460fe821205b801e80343430c6869a6fa42830008341018dc8a749896274e401f0a085a23e38c6e00784ce01843fb10a841d0ecdcf680388a6802434300280d20e283420d9c2b20cf4343034800a0d083b210283de0fc846a06c8d090a0c2821e384ce0d943f332a81ca1ca82a2021837b73d837a73143df32a83d7022827d0ecc00a32a81ca2eb8e620f281f201f87ea0a8c1661ca40d303483820a88c3e1d68d090a8c0d20a8838295487c10e9c1be34243677cc854a7f242a30e082b20d982a206983a50ebd96a24399790e9c00a0e8ccaa0a3c28e07242a300284120a843670e0800a32a81ca0d081a60a343431048705034c002034433f605a2d5097ccaa002412f06e80eb92e9e09034c0ea13a82b20028c9632a8ca207280d277f879610481aa342816e01340d304b80d2495416f07c821230e9776246976904bc1f28c6812d03ac00a0788cf60a2816e3258caa03a81ca104a3ce0979dfe0a8e2d660592e24b38e764ba425f01d828a097870630e841a375811d0a0df3e7e0855e8064213021877107ecc1694fa2e5078c43e7cfa4b2804416f10586767cf40eb32a81ca8f381a210581527a640d34998e7649b402f00b8aa5033c4528049fee1169c0d01bc43a7b39c0e112a011002c002002403301b9c0d002c00a034803233682263328bf20e3834101bdd9a7fba00a8048dca07e403300c8d0e00280d224da55602b81c206aa7b60d980ce2fc8ce631d806e021869238d8ad29a68d2a056a17a1c1a6620ec83460729e8a05740cf00280d22fc838e0338cda332874d033c00a034803234380ce03a80ad033c032343800a03480ce03ac93695540cf00280d294b80323438bf207081be0ff80ce0d986924afa69a17c833a1b082a61e0403300280d201b80860e38cf200c840a1188c3e3108c321198b420d98f621c784c203a83a21b4a372296927a02781da4a483769a482720a885a677d8f8ea5a83a503ac00a11883661c7868e2d08f621308c7e119840a2fc806e021838e95586ba1a4816e51b8b6a347a74629e8d129a4a522101860e9b485a60788f8e8568fa208485be7bb897e812403300280d20e380321e983662e8868100cc0d233c800a2fc838e03aa556968a52200c8a7a51b40eb9a6800a0348bf296b83663afa52e33c838e1d487061a487ce9a486c611389b9034c00a33f8d062f980d22d084622e889429a68c49034c00a33f8d060e3857206f82820ac81aa93680ea034840a9b8a77e49e841a13084a606f9c0e6f485f671240eb0a08d0693681aa070894224d82b204e800a33f81be15c8be60e380d230f92be51b8a7229d8ad21c180ea0cf83ae158862a29043af49e80ce201433f1308cfe1028d0606f85720fe84da12883f21559c4903ac41a37b80ea10188220cf40eb10281ca37b859e78480ea1e040d333f8ebe34189420ac800a2f9838e312a5a297a80d2033841a363869296783ae51b433f099833e0a9863e98e43a70e99c0d0a0c00a33f8d062f9838e0d984622e882b2250828231243a31bf83090c4c37679e428351b82aa2978401003cd9e96e400b0039f7200282822d09cc605583110a0c2820e881be34343a30a080760039f727cf806e021800a102846a30c8c427a6852a2e187fa1fc80727d94283002847a0039f7200282822d09cc6310831322ba17a7d94283002800e11b85520039f727cf800a1029d820e8a4da7cc400f000800d05bcad20f68e3505ac54a38b8f3104fc28277e40b32808685003c00e2d0806e002840a05a846a34381c606c886204f80b205986f505ac00a11e800e2d0800a055806e021840a85e816e33c813e0f581b60de83de1698f8e31b831205a43df14083de823909a152a4590dec6ae38b83790f5c00a00381562d0a17a05b8cf204f806e021840a15185a23e38c6e0f7816b102869217a816a02a8f320f5a08d0f7c37a1aa85023cca08d0dedb9e3cc9d3505bcb4202b874634140b374b9d3271da4a22db80b1058dd2e71da4a2278413f80585ee73d400f01b8086002840a055813e1308162145a17a0038d0e06a81be104856611085969459bad003c00a055813e058a17a14584c201b80861028c3e11a816e33c837a0699e421698f8e31b800e79e80aa0f785360f543df7ee88a27ef43d795683dd003dc4670e88a2003437b04f8162145800a30f816e33c846a055a17a130806e021840a104869217aa69212f85a63e38f8631ba17215080aa0f783d62c68b2a1848f52812416f0028156056806e02186e234182b206a89361048706623988a61f9882189901e621416300285b204f84c2002815601b8086102a8ce05881a206a8379058c13e002836605c816e13086e2048816206f8d0631f8c1e0d04163055a8ce01b8086102816233c837b9a485a63e3a15a3ab821202a857625f9f0a2289f05084c53e))) (q (q (ReplayFast.packedGroup 6 0x84c800232a81ca009838e00b82b20cf87060a89cd60119cf500bc00a2eb8016007838e0c2802e00ccdae0d6402f005801e002a1320008c962eb86ba84b838e2fc830a44a82aa6d88e7d00ac7ae08440271469569005c00a0098032398801e0e3812200d851e00b801634281be01b833e0008795005c026007a5a200a8016002855a00c4037002802600c801e2fc84d60ff403300d8302007838e002833e00d800a007802603e8d0a250800209781ca04b838268983f641a90ae0a68c8685b8e0a00a814e00c8e3a041806e0478efe032412f0c080cd041c772021976a1f79771033c01e0e3800a2eb83ca01f80ce07c8f72325a0c903ecbe633d8399003c00e8b54037009801e0028bf233b839900cc15e7494027009801e00c803611983a500dc032002851e0028122009803200d847e342808a07087c20c6802e007838e002833e1c1403700c825e0098122007800a1188c3e310800214781ca0078be6a3380fa00d41030eb891a244996103ec01e0e3800a0cf82da2a680cb05880b7021870900fdbfa1319bd100ddf0604ba00900cc25e0078032117810e040800a072a3ce31c9a260d084b603a80362b48e26930403300280260978002072840a0748cf6250847e85e803202d8c7200f90ae12d8e0a006831a6ed870616181620a89d2502dc03200b80b603280fa37287aa0618105058c346058810b65c8e6a65b41072dd8c0e30188422f19c49032c0ca74940fb8189d129479fa1032e07a9479fb9009c00a00780fa3368aee33b8cea2fc8c66048838e3288caa18982da832a4be07286da25580260329a9e10d847e8fe85620438a4103ec01e002a12e2ba8bf2048838e32a82da25580fa42480ea5fc8e262d640fb0e38bf204882da32a81ca33a8cee00980ca36b8435032cbf29358dae1a240278f3845e074401f00280ca041801e398851e06e83a1007c026002801e03e83820978c6612c839233b8db633489760b640fb04180ca0028bae01f80f9041c0ca002810a398851e041819f06983a1041c026007800a042851e0568cea0a080ca33b8db63368c8e08d84125ce97321898105042c00a00780ca0098cee36d8cda07481de042838232a9aa9042c38a2eba4be0cca61e03eccaa0f240cb009801e336800a33b8cea00080ca14782d6068811606e80fa0a3851e10484c20b98316021834903ec00a0078026032851e0b581a210481ba0008cee36d8cd233a8c660e2810a269823e62340cb009801e336800a33a81d603284760e080fa06ba54e051863206740cb0758002009800a0078cee36d8cd2319838a2eba31a92f835a0cb811604380ca04289562bb862625d8dae290a79e0cd89e90d2e816622432f002801e0b5ccea11e41d7002801e33a8472009801e3368cd20028cee074811603e88220008c6636d8bae0e28b6a255a4be8c681d2040810e04581d62bb86260b5a16e29083be25d89ea0cba79d0b9e00e76ea07e9459f6906cc1b247642d70e280d2074a1b211a8ddd0a2d4c219b98d5096d992021962108dc3921049249084e07e70f884281b41fb1339d2902ddfc21339d2d009c0020028caa002801e33b80b66aa802607e8bae01f83ca072831a1c181a20459e6a0ec82a208441fb0688381009c01e0028cee3198cea08d87c607280b66aa81fa0a0831a009847a0e28a261dca8ee021943a5da9776123977108dc00a00781ca02d9aaa07e87060f582a273d8213731853673541fb33a828233b8c660e09eba013847607c87c60ee879a5da978a39c9785058c7de18e834502dc00a32a81ca00280b62eb801e33a81fa01f83ca0c6840a1c1841214790ae38283ee05841fb002801e33b8cea3a7870610481e314781d102dc00a0078cea11c80b506cc0864db416f09682d504bc4c67ee40d31f487d608d40b7007800a33a8caa03481ca078851e689834272e80ea1dc8e26038816602d40d3002801e33a81e21048795007c00a00780d200fc3920cf8caa00f829903acc720b940d3002801e04b851a05b800a00780ea04b8d0a1468002034840a250a17a07281fa06f81b2058c2a205841fb002801e03a812e00080d2102a4da0fc40d31468bae0728e620f2807e0a080d21dc416f0c6801a0a6416373d9cc60589d25057e00a13c9f0502ddcf673180b671d412f03a847200080ea0788d0a0028caa072801e0e481f22898936250851e1dc80862b180d25dd976a5dc976e03681662808dd9034c08603440eb007800a03aa8d61468cf6936956a07440eb000812e084801e05b800a31c83922e58cf60a28c162da8c3a30f81fa86c82aa1248a820028caa31c83923759e1e03a81ae0dd834a1ac870e12e412f084800a007839232386ba32aa4e2072812e3078c420b68a9a04381020de872a0a880860989d2674483461f7815e370996d0dec00a32a8b7d04bc00a32a81ca08481f204b82a273d9cc61039ca90d0dac66cc84f268e42130028caa007800a33d8c721479c5a074416f30e800a33d8c3e0e48a26084816e) (ReplayFast.packedGroup 6 0x6d8443f034a83110ec0d2a3b44370348e3d10cc0d2a15442b0348a51107c0d23694417034a6f5050c0d205044130348fcd103c0d2383440703498150aac0d20aa4403034a3310ffc0d286c421f034821d0fec0d28c643f3034a2990fbc0d244a43df0348e1d0f5c0d232743cf0348b69012c0d2012439f0e79f0e19ea0110e7c39e13b850a810439f7ca84fe7b7437f1329bc90d5e04280485127414047011a7de5b1433b148839d09cc01646e42278e081c9082c3920e288c20df40d3082965a034420b0008db20d5419b1bc9dde1a940d336c80d20008355034c2269f1892e2b3a0de5568a3209c819a089892e034817a87183ce46f936a4d6920a082820e0ce427309c808644f43571ae827308989369ae835606682720f583de0fb80024dc920a46f874218d43ef09c8db20fb43df09c8db20f783ef00093810f7c2720f780024dc43df09c83de000915d0f7c3d609c82260d5819a2baa626000920a46f93021d0824602c43d709c92c2000935909cc7860f58e7209c43d70218db247a43cf457808644b439b20e9c5503dc39a03d43c70f1966e61e871a61b43c70f1871296d43c75ac87165a843c364a808657443bf495808646443b358c808654143af5ca808654c43a71329c822589cdd0e8c4fa1389de22589f890e6c9861328d390dec37a13b850a794437b78184fe785436f1389f850d2dc9672684ee723433b7738f1d0c5cc12868a93622685e10adc2c25f9a4090a0dfee372a011093cd2a03e423735d879108ccf8255141ef1608281064c01a0f0817206441d78c68ea1053d7a20059551042e4f28a440ff140a00d03ec0fe89f4017053a36a00540a707b88b9005c01603e8002053808608c810a0ad80a5042c1d619740a708980860538002005810a08c82364df998e660924e137997297680a508dc57e66642332bd800a04280fa000814e021a62264a9922493826e646991e245901e1f78231042c14e2b580fa0008016021992e6ce814d005c14e09380160d3a0fd005caf6053800203e8e4208d8e6a021831604286a2005885a0ac43170008af605380fa3908ad608dc08608da6210adc6a264b40fb0008af608680fa0e283928e040fb053a36a03e42a728f8253120a3a1049e4666b28125086e61200240ff41e8c1207940fb2bd814e000800a98480fa9018d4a32a92be29b808603f835a8b589c236c82b503fc68e093a6460d2834e402825203f821a8c342330bc9c2503ec0022bd800a984814e49380860538002093a8be32aa4064de996e4af8d2a0d3833a03e831605e904208c997d03fc24e0d3900a086819a0a9a6ee03f434b0d38ac90abcd7e1cea929053c14e0ab80860db8a0a0d2837a36c826e37f8caa9019bb634a82623c0820e3049bc241e890a4cd8d46341935e3329b610dec34a0db814e0ab808632aa40634a8d6a098820e6f0a14e244810a0ac869e400436f05382ae021915a457834a0b7826e52e8caa9018a6e1898d2a352835a52f8d0633f89422ff8c2652d434ba2f814f053a4f605380860ab80a62bd800a1b781d6527932e447862661b98be648820e853991a186879e250a0ee647992a5d9a5ba244866e8d5414f0ab8aba2bd80860d2814e433a6b609882de083a14e04282fe090a0ee07c80ca40197b234a89121f290020ac42ff6378e6a63642df5318e6a532414f0d282ae0db8a0a5f182de021a13238282fe985837a66398864da98d25dca3ba090814e28d99650dec20e355869232382de382a6161f28a6e16e80860298166853a2a2066a3ba28d996244a8c4d0dbc34a02182ae029915a4578d560bfa3ba1a494be28d8c8e05994b61f7891a22e8ffe41ea27d0d2c0860ab80a62bd834a00286de988434b0d280860ab80a62bd800a1b7932e4ca8d561a48a6e2898c96648a2be08397ee85399190d2c0860ab80a62bd82e6527433f2ce83c6329a669061c90e061428ba03828904bc90e04b40cb19c80c90a4c0860a4433711583cd0cbc52e85e431b28e867d0bac4320ba43170d39ca50c0e13219442f72258a8d058c08605842e71b780090b5c48656642d324485f90acd98239a997d0a8cdfe42d854d0a3cdfa4a582d23c78fc62374283445a90909cd1de0219371097d8d602195b508fd52a02196c508dd32a4cba921084cbf234240471c08045077d6be0219521075c3960e486024ca419f28781163158c4284182f5061c7de27d88020db412f1f78abe04b41631a5865a1989551057c24235d8229053c66603989668eb829504bc80252241230b495c1047c26258641072ff8cf903ed96e0799989033d6b60219519032c2724228666636406f0b096a1011c7321cb967100dd08a16b402f1c6950d009c262175401f566962a32d960d005e61a623400f211a5d2125400b007802600580c6968a52e00281aa342400b0078026005a52e003a1be2d380c6968800a00d802e0e0403700080260028caa03340270058026002802e067838100bccaa55a4027005800a0f7800a0078016)) (q (ReplayFast.packedGroup 6 0x187416f01a9d32045a17a81d9e7a071813f229a081043ddc206b9e7901ae016043813e01a410f043816b2518009043c10e343413f1eaa05d043e01681787aa310a8ce81da05e1189f7214f9c46805840a05aa08e33ca082002855620f927e5c6939e52da7e204f406b459a016142840a7c482062d0813a19ba08a2de81aa1fe8072016806a81d9c4677e81be043811611581a206ea88605b9bee0c441ab19ba08a0818b4204ea0160b2817606a9c460239dc2135a0760cda08d19bc2062d09f12805840a30c8c424a4a0762e480721fe82ca71181aa77080a201c8b920028946820883e0ea41ab2d0820606a866d095c1a606d82562d046830699e7919fc56a2d04313000831104cc9da38e407739d857d012c07604c804919ecd0e341864a07540d331f80d107dc1f6585400f016800d19dc9c2602466f1488d05197c93e1fc465b18a961639d85d5195c3c21b786d657a46538159ffa1329fa9193c1020218d9517fc5fe0f3463f17f82d90e6c39a714a096210a09d0e6c39a7138846826439b20f839917dc8ba22f888a65d87de65845ef13e9ba514ec4fe1449b9501ec5ee01e8539130c4c217d84fa1389e3117de95679044c37249c950dbc4c20db85f518ec01617545db02a8f4aa56425346c82510e1d3f600594c1048c5a20e18016176406f04882c601b4123048951518dc08618a8e7658542df0b794c118ad61a0219989176d5a60f4958905cc17217646275dd808655346033c0a0f2a4d450b0e28392081447f11f850a13f84ee7c9450f143860112ecd0e18b8d050fec4ba38d43f30fc8e120fe8e55188c086172e322172461702185cb0199555168c5a25dd41073238105141c13a05d4343172834213e85066af449712580bb31f8c66081404b02e804903cc0f21859a3a1329a31185c4e21339b3117cc00252f808650045cb17c8341143c50e13384fa7ee436f172836d139c442139460314384ca73745ef73985ee74b45f713085ca73e45f368c84ee68841fb7ef81fa803437f04684ee0df9bcd172c4fa1329cd9122cbae02483c90e9c3a67568dc274543a736f90310a0c28217284fa13883a63729f7d0a0c28212284ce9279fc1172c5ca73c84ca73445cb1728dca17bc4ca74145cb3729ce5020c7e630e892628da1fa0208a269fe45bf24b955916eccda0d944e738c84e61a4431f22289121c4817e0f1831e91d89aaa1b456f323812d146c7a200244979398205100c8da100428f2438959075c392075411f12585c9019d02601980868638e6e549406739b8086019a0de57f4067021971a50289468c5811e0198f1e30481e634aa2b21e183c2021959a0a38b31019c0865c6940a251823a1c6830e3908786a18a26615b817a0f082be146960e019a60e29f8a9e16be80a8ad451b02188c61ba44e738082d9058d96202195f1046c11a6f340cb03c80ca13284e66cf40cb6cc84d26df403716b816200d80ca531451765b808657f42132f9821110aca7aa02406710a806624b83923a585ce0f6c3da341442b24b85ba0518519104c41210a406716e814624b8066148829a33e406724b85160198d0d145c51616e81a6191402f02185be00b959d178c92e16945db0ed8b0d16fc7861c4871608f45bb24ba7c655685a626f8cd616dc6161568329142c50a80e434b16d85ba0d29bcd16ec4f613f9bd116ddc1e6f784ee711450b1429ed90d2c50a70340d716d834a13e80d516dc34a790850678145b375384fe74045a724088fe26f9199168c01654f459f10486cd165d5ea0059991075cbda075458f021954e39d9551160d8d600595a50f1e14241d8f265c09336264a7b1099c3faa2441cf099875e195404701183c5049c88a0738c8e049457f6498086573457b12da83e579407f022807e07444c38019d221339fb507dc6e617541cb13081f5025c096072419306481c9086c4c2086433f0cf81c9067c19e07242cb13082c903ac4c203a4577130a5f10fdc4c20fd45731308851062c18a072447311c81c90a6c4c20a6456713086b5158c7f6072455f1309a0909fc4c209f403b1308039106c4c2106455b1308831155c4c22724553130a5fd152c4c255a4547130a4f512bc4c212b454313090ad14fc4c2951452f130a5f514ac4c25fc45231309aa9146c4c28aa45178fa81c913cc4c217644eb13088f1137c4c243044db1308ded135c4c23d844bf130a15d12ec4c284443d70f581c90edc3b607244b7130a0bd0f2c4c20f24177130817512cc4c212e44a713084b5128cca6072417305c81c9125dbe2358a68d124c4fe75543a30e884fa1329b9107dca4a07d43a774184e27e443a36e584e26fd40633db83a29b180621339de62589fb90e8c3a20e987b511fe0827c284f680343ab97483a90dec37a79e9e0a13d9e41075cc7e0f340d303481d50f6c0d20f6418b03481890a7c0d20a74473034858d11bc0d23ae4467034a2bd117c0d292f445b034a4c90b6c0d20b64457034a44d114c0d2189444b0349ef9110c0d2) (ReplayFast.packedGroup 6 0xd39c2d028c00235d81b21148a0e02186625858a6e00286d63a58b3234a8d4a079835a30490ee6b08dcd01dc06a028808602080761d980d20ae854e1518b3232c8cda0ca8d2a582a75258540d30288e76020407700080a2020a18e01d40a3000806a02895c2005857e8c8835e2c2911e89683c26ac80de64798be34a949e0578025028e46a028405f000805e57740a329687669ff863215180d206981b6128864a12e8b41027c1c20de4083021806a020809e5888222323835e2c28362037960e32c812e586409f000a32291a809e15f4083000808601a80a202083c21d9854e32c8cda1cf4083021806a91a91b20a9808284c93f25688ab62469bd600c40a3028806a0008dfe021959a015868e114961a24680fa34a86922cc84069d082d616185427e340831da840d01ac06a053808201a8086470843658040cf1b58009020c06a019814e01ac00202094b65c68069020c00201a811e000806a0588e0a8908d2a5768f02410a142020996e8c891420cea40a033408300095da01a8162382a24234a8f02410a14203b80ce18180829024163000991a000806a058811f0479965058c00201a9356058843e65b416300095da01a935603b80ce202843665c40ef8638069020d8ce8dc833901ac00261f800203b95da01a80ce058851602098ce39a997228182c24d58236a0e90c65da8f228b08452659864e903964e8bc82022c094b5020c00261f80ee5768162145806a0338e6a65c8d9e0b08dfe8bc808219385f9058c00205898ce01a80ce61f873606a94b600095da4d58a2684c9966971803106ac0024d58439058c00205880ee576806a03382c24d5833a289996698c94b6902820e903416300095da4d5a372646800a1b7810d053c0ee39d8e72002814e0008086470960214595c61b5810d053c00203b8e7639c8086470960214584823618a6e10740ef00080ee65a40830008161016c0da045829619c803306a800200c80861dc80020eb800201683b200c808606a86260c7858ea1c9545016c00200c81aa18983be0028e76053810e91a86d6016403300081aa54f85a218983be0208dfe29b81da00ca77d076c00211686f229b84525dc89f25ca96325d2876e09190c625d80b294e835a5da8532099408300081aa020943a0ef843a07c408300081aa168963254f86260ef808200082c207c84525dc820e903a40a06fc6f2116408300081aa54f86260ef81be28980825dc848e5da41bf00081aa94e800206a8626168963254f976e89e907685087220eb41ab00081aa0218ace06fa36e50e41bf00081aa0218ace06fa18e58c82c2837894609da2b65da977a8c589ee5dc820e1f7880a43c83525d541bf00081aa021977e0ef843506ac00254f81aa172955106ac00254f8616000a0de55083be8968222114836616e8d2a08c954905ee00e703883e802416f000988a005958901ac00201a40d70008376035413f0139eba211837e00a410f3a584821a440a32bd809f00286d645b4043028809e00340230008dfe0e58022010838a0159b3a3559bb608b40ff00094c20a2a275034ca8a1d980d2a0140f722982f258b40ef02195f9031ce6203d40bf13e850200340ab14e9c1d028c0a203f9d29028c51216c409f80e84fa753406b65a8016576405f021801665e40470a48045016d7560219539015d37602191e1014c3ce1368445003c16a0158052003a5a295d8d01015c16a01480c6770809e0159c46016a076017800e820883e80581d2076800a2bd83720d7841a01a844e817406b03b83b23ad8eb240f8f92247817e166405b01a8d0e171805901ac16a016808e2e780a1016c056014800e05a805a01aa089028c072085406b96181d1016cbfe014800e0169dc294b8d01016c05605e81d1015c0560719e79015c05601480be003a5a2340405701480be003a575014df720149c4615a9f720149c46015a076938a08a80584262f2800e2d084be944810d015c16a7dc8052711813e15a9d31014c7ee003805201a8826015a076016a08a21181a9016c16a01ca0f5015c83e06a405302a805e0168056014a0767c49dfa74c84be179a4da817a04a7f1a0161848536869406b02a80ee3ad905e01aa08a30282ea1769f122dca09217aa8b101ac0aa03b8eb23e4800e05aa082002806a0cb8ba281d88a674c8576936a0167f18536166406b00280025c680aa03b8eaa3cd8ea6426800e01a862224e976901ae05e7c4a8ca00d8b1a01a40738c5800901ac60e0f8400f102806a7c48b42003a08a30c8c4205a9292820a0762e4807205b9c4620f9e7a0699dc202883a905bc06a19f400f01a8b4215a816e770806a2d0820604ea016711800e135a08e0cda0760238175003c16e77080a201a9f12102800e06ac16a820416f01a86822d0406b01a81aa822406b05b9c46459806a02b9d32805840a310846285e9f7281d816a82081d220f8522205a08e47f8ea506ac16e459806a02b8bfe11e81aa05a81d106ac52213784ae0958d025c88936)))) (q (q (q (ReplayFast.packedGroup 6 0x4bf423300095dd08bc00266042230009979086c002634420f000998507cc0025df41e700095c1078c00264941db000932906dc00257941af00095a506ac00257a4197000937d060c00256241730009515058c0025af413f00096b9046c0025a840ef000876d038c00262440970009995024c00264b407f00098d5016c92e0098b0626f869e23e4047011805a2a78a925c58ba224b82760e28ae61278c4a11a807e074855e062405b24b85ad011d7162e8892e09d838a009803e333862e1498b1206581a602b85229538172104403f24b80263414013118801100bc11a0df803d009c00224b802633a802e16980460cca7c61de8e96382955a15289be23d8aa298340472b3802633a892e2c189be23d8aa22a789b6011813e1b24047000802633a892e2c189be23d8a9e26d802e169a7c62b981822c281a6011836e3a5402f2c58b1226f9135009cace00080e2024802624b8d0a248a3169e8a7c62c189b626f802e016813e2c2877a1df8096177a725025c92e34282760078b0626f8b12024a7c63868b0a06a8aa20b888fa11281a694b82820ed405b24b80e2248a3169e88d0a2c189be3a5855a01640930e3838a05b402f3358c66024402724b8d0a3358c6603889228c5a7a201a839a0098ace2c189be00ba7fe024c3d60f3855a2eb805900bc0029f18b0a01140272b3892e3428b122c189be271802600ba45223e402f2558b622cf8cd62b985260c982aa2aa4027000892e2c18a3226f82762c489562d88b3e03889228c5a7a201a839a3428cd69f18ae600b804600983de06b8aa20b888fa11281a605883821af85ea02485de018830a02580ed06be6b207886c906ac0021b386ca177877d05bd07211d8031047c5d216740e3047892e05b8bae2e984a2342838272e80e21568dbe21b801d05bc92e05b838a3428c6633583ce068c38a3808ace1108e3105bc8ca06b85e2127820a0e08c660f38163255813f2b98e962b380e9047c92e06881ba2c5842a2c4410f0e89b9e7039bfa9479c4901dc00201d8069041c00209c81b103dc00202d872a9ada62208683e903bc42e00c40df0f98b31016c13e21d8069015c0025728086647401f03d808600780ee015a7c60434057000801e03b80f601580b68bc84162778a7a8d6401f03d8086566805a037831e007405b251805a0418cb203d8086566801e1c4817e909903a3cba8623fe9409016c0028c5862a0418cb203d8086566801e1c4817e0c388c6222890e01a971a28a940a08e89fea188f223c9a2c25c0805a23a87fe21c9a56987a2f5041c00203d8086566801e05fa316222862a2afa0de01a8802243826a1f789f640a902e3ff8ff622c8106212401f00080f6021811e231801e32c80560588366341416303d80860479526231801e2508021047c0f60219526047816225080f6021952604780de05b89121bb800201580f60f0851a00286d62cc8a6e352835a819416f03d811e02d416303d802202d411f03d8086549a0de008810d03dc00204780f65b0894616540f700080f603b988e05f811e24295ea2518942037806a2ae8a02a3a8269047c00203d80ee623811e666816203785961d596c1058c002058a18e5b041630008ace03d811e66680ee62395ea0b087263c78c123fea3165c594c618a884e01a411f047815f2b39716020411f00080f603b988e57a80de16596c205f811e63683c6a0e411f37f800a8dca77e332815d03dc00203d893204795ea05b96c20b08ae23fe94c60588f1e30483163c08df234aa241058c00257a988ea0ea40a9c098da1d083c28dc999903dc00204780f605b96c257a80de0028936058806a029e35e41e8ffe85380fa1f782f2029411f000816e5b0811e01a892a058411f000862a000811e8da94c5047c00203d816e5b0988e57a811e6668742254a792037411f0008a1203d816e5b0988e57aa7920378aba1e2811d03dc00206a890a05b96c262395ea3fea316531862a08389fe2b0a7c66668742902a7560ad8f1e30480f506ac1aa01a891a03741ab000890a05b81625b0416f0008b0a1654163058a0de0374163000880e01581628d68a7a10541630008af60c385329bc8056002815e38281623a584a69838aa20a782f9058c69238d8a7a0a7415f00080561958e96351814f1108691047d0c60f0a372636410f019962903bc002583808665f40df0008259028c0fa01a40839cb80828c8806a5c6826202880025c680d2083915a10d40d32438125028c0029f1935e10d408300091ba10d401309280122f98ba20f340770d187de18e402386380024478dfe01d868e0288082165802205b858277c810e14a848684c898e00c40a39cb8002028801636a806a1968e76000801646e80d232c8cd23328cda110805e15b8691034c00200591ba0d9824e1a440a3000806a283911e01d81b2097845235d80a257999860d18ac600286de29b8e9625e8b3229e8d2a35281e60d68c128b590ee366a4ee0fc977619e8cfe2428bfe31e8dce036828a) (ReplayFast.packedGroup 6 0x15a72e8dc801e00f802a01b805e0118256028813d011e37200780dea2489de83686f2036804609782320d9869e8d640df9cb823a08680a30d986923418d2a25080a1011c2c2091a1d602ca1420118069036c246281933641da142a6d818209681be88c406f8dc803e058807e35d8246017a72e083824e0d98d061a489362508d2a036822100ac0568dc801e00fa72e021831e39d8a6e25d91da56d95220d68d760918366341869224d894234a80da00a405703ca72e037800a186801e0b88e76015803e01b80ee1b785d608c828606b90e205c40ef03c801e00280de0b88e76015803e29b810a03b845d042d33e0c181d903cc10a037c0f237f810e29b80de9df803e0a8410f0e2839208940f30078e961a480b60a580e203c89363518d06333844103cc2b61d282c603d830a02d801e03c8e6a00582b208f817e0f1a33503cc0960888d7237e81ed038c19639a824d036c22a01a40c32e58c160ff846617f409f2d0809e0388349027cb4202780da0008b42081813a05d808e03080f2136844611f883e01a887630b81d6341410b1d280b60b9829503ccb421548205038c1ba0de40c39b384fe9b384ee7c8409b2098326243802901cc73609a80e1004e02a210a035003c2aa1574003000800e0049a9e01c8002003801203083b900ac2220219609004c00e000800a251803a00a80120228e6205d8c1e04d882e5568ae626d8afe31a81a20b64013000800a251800e056806a147817a00b804e004883e1319f05003c16a341800200384d6081400f003816a000809a05584bd026c02a8fe852d003c16a003800201a809a022a17a05e84d214180126fe409b01a80020d2847e0268846a33839d026c34a003811605e40137ee883e7ef40030028946056806a0048002003811a010817a20f850274940130008b420268bba004865e002401300480022d084be0748c4204c4013000a17a2d040030488382000a17a000806a048801201e810a03c8842043400300080c324f8009004ccf6000c00204883822eb820a030801205082aa3068069050c1fa05e80f220f810f6e784ce6fe40130008cea04881fa030815a01a817a004840a043883e03cdd261339fb9004c0c2056806a05e80020488382082800a5c6a6ba890955a00c801217a803623887e9030c002048838212f8c4285e400307481220e08bae03c8e92082802a026a17a3ba867628790a603082aa34d8142087814a0004123048816a057c1d21488d09056e0de0024123152a599042dc0e042a011046dc0e1409b9d00dca2e9c98035031c0c60b3411711f84f620f9f05042c842802402b21d802a01a410330783cd033c84201a405b0e09a260d080e9015e372016815e367a2d68bc82320988122015405b0578d9e8b58cb2447805a077825605c811a2819336216907a0458069016d11e01b805a06d8a062ad8109016d11e01b8ac601680ce0b5405b4478dfe01b8d9e05f810201681b20baa3360458f1d040c8c604085f9033ca06042405b0c3805a03341230b98a6e037405b04882c22ae8a060428059048ccdaa65a7aa2a78265016c9422bd82628dc80560b98059045c9428688592016c562016410b0c38d9e4cd891241da3668dc8dfe8b5819a04241078d9891205fa7d69ec8a6223440cf367a37237fa2f2060806e0b4823100fc03e008404743a801e2818046017c27a29b89760d6803a08240470078942a248d0a3419c6a2ff8032011823a0d94047a248d6e385866a3738d2a0d982fa985403f399803e1d9804601781e600581e1017c046399805e06d81062508a6e00286de016405f01180ce39980320bf89424938312199812209b805e96e89127d540cf00580463109c6a033a90e06a40cf8fe804600f8766281924e03381920cf819d033e3fa1f68116399894213c82ba12a81d22ad805e0569336244904a41e404700f876601180865688e66033808646a8251011c08600f8766011818e08591b20944217085825200c83960e3839216283d27cd42530cf894201642170cf81928fe819f0678215063c33e25091a2016ce960378d05011c76602180460168e760078a36094405b39980cd011ce6612d800900fc03e39981b2116403f00f8e76893801d00fcaf60418459009c03e33580269f1892e16f89be16d4027011802608140472b380460e2802624b86921738bb611b4047016818e011808a05d40470168046009892e04ccd0214880ad000c00204c4327000864d0c7c00218d431700085f501bc00201b412300081210b7c0020b7431300083850c2c00223342ff000858100dc00200d42eb000857d077c00207742e30008579066c00206641b300081b10b5c0021ef42cb00082fd0a8c0020a842b300082b10a1c0020a1423f000823d0aec002126428b0008289040c00204042b700087050a9c0020d14297000a6210a4c002983427300089d909ac00296c42670009111098c0024d7425f00091b9096c0024b342570009205093c0024db424b000837508ec002)) (q (ReplayFast.packedGroup 5 0xf8a3e0928a36288a7a20028382143848a01d806202181f500fca2228f857215d860900ac00684c80163288c963a58a3e271803e40284a600a84c100fc02a0358566130402b14780c5005e69a001c01e00a80b6038803e01a8046026847200f806a015802a011809a24280b600280f600582a69cf801e038874a059800673f850e13b84fe72c9d461528c9612781d2110a8d60e94007242804a79281ba0699c12127884680b800633a8c960b690ca1108321012ca6e38284ee13284fe012809e7ac9e0e325813a069849e014404b155841a936808a7f7827e04783ee190404700a80b600280f6005803e0a9a73e01a80960c2874a2b1801e0118166012805e088893680a84ee1329f1e9369fd5017c94a061a0e60498e4640582ee07a404b059806a2b7894a0029d4273f893613f82220c5812e0a3888a4058e460bb8fdd011c02a02d800a03d801600f806a007830a1d280e201282f20348045012c03e00a80f60c28b3234a80b600582a600789fa038a216011c472088403f25080469ed8d0a00f8049011c94229b802a02d801e03880563068c420018e9600f805e0b6400729b8e0a1a492be3418d4a0f381d600180b900fc02a3a580b600780e23258442306881234a80561d28166005809635c80f60c28e0a0c6821234282de0ad8cd62fa86023c082220af8a6a0b0904200f8162443804607382ae0bf405f17484e9012c05600a80b600780e233a804a28e811219d90a618f404b3a5805633a82fa00a874a059801e02d80160258d7203d830a38282de00f84d60e940473a5805633a802a1d2816602d801602580f60c2801e1ac85c201f80fe0ad84d61ce8dbe74f403f1b286ce1bc85aa170807e0a2964e090a3bd005c02a00280f60c280b600780e21d280563828016011806a01289120aca6f214c803e335814e3a5829a0a484420be404b002802a1d280f60c2801e39a80b6005823e011806a0b089fa2b180e22be907641e804a1a4869e0a7822e04182b5012c02a1d2801e00280f60c289fa0158ac639a80b6005823e2be907a3ffa1a2011806a0b080e23238e96059a2a2439a93622e88be0ac82de1f68962221829e203892622d81fe28e9d520128871011c91a029403f011801e39a802a02d874a005823e03d830a27e803e0ad4047017804601a405f00a80f60c2805685380fa0808d2a8bb404700a80b600780e22508d063428c9636b843100fc2c239a82ca01c8246431823602c890a07ca43e01a402b) (ReplayFast.packedGroup 4 0x3c01a015801607081ba00483ba0238baa291812a275881200e802a0034013015801606e8002070801a21d806a00484ca007851e700883a2119bfd007c00200484ca21d806a1479fe27f6883e701401321d806a007803e0049c1500fc83a2119c11007c87600f8069005c01a005802a0164017001a0de01a80060078002251815e85e801601e401f0018ae6006805600a81c69ae8b0600789b603a8281005c01620e850d00fe036706883e80b402300a803d006c02a00f80522d086922ed80ae015802a01aa17a0088042012805e01183ca00681c9017c02a5f3404700a8e362d08bb61428c1e0aa404320e884201081c60118001014c02a0148056070802a08180ca02282721578e06380850a3438ba2040852d015c646001405304e83f9005c00201480161389c01014e07e75284e27f8403f5c58005008c02200f80be802404b0d580be1249d2d011c0aa14e85ed00fc02202f851280c402b2b38005008dcfe75184fe74940177509ba27528876033400b01980070018d560028402001400b0018d5684c80163288e9628d8a3e00a824a00f820a0118022002404784c8ca23258e961be85660a68302030870e0fd816d002c0060058e96328a132355802a))) (q (q (ReplayFast.packedGroup 3 0x3418d460218a7e31d97160208ce5003c9460008e9617383da1dd400300a801a00380120828016003801a004802a000853e0164003006800683780560da800e47ba7a233d806a00c8c9600481d2000814600784b1000c00214383a203987de17c401f000800e0068cf600a800609da0dea258be6015836a47ba7a201aa2b6004a2b2007838214383a217a883e00d8651007c01a001802a8ad89b62b980e9004c02a006800e004838a39880173258c1e1394013006800e01581c200883ba01a81ba0048be63078032147804e00b82f6054883e1089ed5004c03a006802a32584e5) (ReplayFast.packedGroup 2 0x48ba20e280062518d4600040172a58b41003ccea00340130018946008400f1a38495002c01e0018016004800a00381e5000c00206240230068d0d007c0020ca401b0008e95004c09202195d5003c00600480260218262003401300180022318e9600485cd005cace0008979004c946)) (ReplayFast.packedGroup 1 0x619180020028005000c012000800e0068015000c01a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z150:=zu 3 0 [2,11,35] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z266:=zu 5 0 [1,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z460:=zu 9 0 [8,11,13] (by decide)
  have Z470:=zu 9 0 [11,13,1] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z568:=zu 11 0 [10,9,27] (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z604:=zu 11 1 [9,15,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z677:=zu 13 0 [12,9,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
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
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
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
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1174:=zl 22 0 [20,18,30,6,54] (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1892:=zu 36 0 [37,38,44] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z1997:=zu 38 0 [39,36,34] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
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
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2331:=zu 45 0 [44,47,37] (by decide)
  have Z2334:=zu 45 0 [44,41,37] (by decide)
  have Z2338:=zu 45 0 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2474:=zu 47 1 [45,43,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3053:=zu 59 0 [58,57,63] (by decide)
  have Z3056:=zu 59 0 [58,57,27] (by decide)
  have Z3059:=zu 59 0 [58,63,27] (by decide)
  have Z3061:=zu 59 0 [58,51,27] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3213:=zu 62 0 [63,60,54] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3290:=zl 63 0 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3390:=zb 6 5 (by decide)
  have Z3401:=zb 8 0 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3415:=zb 9 2 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3454:=zb 13 2 (by decide)
  have Z3456:=zb 13 4 (by decide)
  have Z3458:=zb 13 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3536:=zb 22 0 (by decide)
  have Z3539:=zb 22 2 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3543:=zb 22 5 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3550:=zb 23 4 (by decide)
  have Z3551:=zb 23 5 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3555:=zb 24 1 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3581:=zb 27 0 (by decide)
  have Z3582:=zb 27 1 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3586:=zb 27 4 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3595:=zb 28 4 (by decide)
  have Z3598:=zb 29 0 (by decide)
  have Z3599:=zb 29 1 (by decide)
  have Z3601:=zb 29 2 (by decide)
  have Z3603:=zb 29 4 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3614:=zb 31 0 (by decide)
  have Z3615:=zb 31 1 (by decide)
  have Z3616:=zb 31 2 (by decide)
  have Z3618:=zb 31 4 (by decide)
  have Z3619:=zb 31 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3637:=zb 33 3 (by decide)
  have Z3651:=zb 34 5 (by decide)
  intro h16 h38 h64 h72 h78 h87 h88 h90 h92 h94 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u8 := (R u72 (m.sepC 7 (by decide)) 72)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s35741 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 35 0 (by decide)),(R (R (zp false [23,27,53] [] 0 0 (by decide)) u88 88) u92 92),bk1.1.1.1.1.2.1⟩,⟨Z986,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z986,Z986⟩,⟨bk43.1.1.2.1.2.2,(zp true [21,31,35] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2648,(zp false [3,20,39] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨(R u72 Z179 72),(m.conC 0 (by decide)),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1111,(zp true [11,59,62] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨Z2047,(zp true [26,41,47] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (zp false [5,23,39] [] 0 0 (by decide)) u88 88),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z459,(zp true [14,28] [32] 0 1 (by decide)),Z459,Z459⟩,⟨(R (R u90 Z1357 90) u92 92),(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨bk43.2.1.2.2.2.1,(zp false [3,30] [40] 1 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩,⟨⟨(R Z695 u16 16),(zp true [26,31] [32] 0 1 (by decide)),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1576,(R (zp true [19,21,22] [] 0 0 (by decide)) u87 87),Z1576,Z1576⟩,⟨Z2479,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),Z2479,Z2479⟩,⟨Z3439,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),Z3439,Z3439⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 41 0 (by decide)),(R (zp false [23,51,53] [] 0 0 (by decide)) u88 88),bk65.1.1.2.2.2.2⟩,⟨Z1003,(zp true [11,19,47] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1853,(zp true [21,41,59] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨(R u120 Z2673 120),(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zp true [11,21] [32] 0 1 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1152,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z1152,Z1152⟩,⟨(R u120 (R u72 Z2094 72) 120),(zp true [28,38,59] [] 0 0 (by decide)),(R u120 (R u72 Z2094 72) 120),(R u120 (R u72 Z2094 72) 120)⟩,⟨(R u90 Z2976 90),(zp false [5,33,39] [] 0 0 (by decide)),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [19,21] [16] 1 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R Z1407 u92 92),(R (zp true [14,21,22] [] 0 0 (by decide)) u87 87),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2294,(zp false [6,20] [40] 0 0 (by decide)),Z2294,Z2294⟩,⟨Z3211,(R (R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u88 88) u94 94),Z3211,Z3211⟩⟩,⟨⟨Z774,(zp true [28,47] [32] 0 1 (by decide)),Z774,Z774⟩,⟨Z1592,(R (zp true [19,22,62] [] 0 0 (by decide)) u87 87),Z1592,Z1592⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [23,53] [46] 0 1 (by decide)) u88 88),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3495,(R (zp false [18,23,39] [] 0 0 (by decide)) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 47 3 (by decide)),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.1.1⟩,⟨Z1042,(R (zp true [11,22,59] [] 0 0 (by decide)) u87 87),Z1042,Z1042⟩,⟨Z1889,(R (zp true [22,31,38] [] 0 0 (by decide)) u87 87),Z1889,Z1889⟩,⟨bk113.2.1.2.2.2.2,(zp false [5,9,20] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R Z321 u8 8),(zp true [11,59] [32] 0 1 (by decide)),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1202,(R (R (zp true [13,22,26] [] 0 0 (by decide)) u78 78) u87 87),Z1202,Z1202⟩,⟨Z2204,(zp true [31,38,62] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z579,(zp true [21,26] [16] 1 0 (by decide)),Z579,Z579⟩,⟨(R Z1434 u26 26),(R (zp true [14,22,59] [] 0 0 (by decide)) u87 87),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨bk109.1.2.2.1.2,(zp false [9,30] [40] 1 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3318,(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),Z3318,Z3318⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [31,62] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R Z1624 u87 87),(zp true [19,35,38] [] 0 0 (by decide)),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3543,(R (R (zp false [20,23,29] [] 0 0 (by decide)) u88 88) u94 94),Z3543,Z3543⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 53 5 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1095,(zp true [11,31,47] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨(R u38 Z1969 38),(zp true [26,28,47] [] 0 0 (by decide)),(R u38 Z1969 38),(R u38 Z1969 38)⟩,⟨(R Z2811 u56 56),(zp false [5,17,57] [] 0 0 (by decide)),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R u72 Z394 72),(R (zp true [13,35] [16] 1 0 (by decide)) u78 78),(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R u90 Z1281 90),(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨bk107.2.1.1.1.1,(zp true [38,41,62] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u64 Z3065 64),(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨bk45.1.1.1.1.1,(zp true [21,62] [32] 0 1 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R Z1514 u94 94),(zp true [14,31,59] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3375,(zp false [17,20,54] [] 0 0 (by decide)),Z3375,Z3375⟩⟩,⟨⟨(R u90 Z926 90),(zp true [41,62] [32] 0 1 (by decide)),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128),(R (zp true [21,22,59] [] 0 0 (by decide)) u87 87),(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128)⟩,⟨Z2575,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),Z2575,Z2575⟩,⟨Z3589,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 35 5 (by decide)),(R (R (zp false [23,29,51] [] 0 0 (by decide)) u88 88) u94 94),(R u1 Z18 1)⟩,⟨Z991,(zp true [11,14,21] [] 0 0 (by decide)),Z991,Z991⟩,⟨bk107.1.1.2.2.1.2,(zp true [21,31,59] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R Z2654 u56 56),(R (zp false [3,23,33] [] 0 0 (by decide)) u88 88),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R u72 Z185 72),(m.conC 6 (by decide)),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1115,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1115,Z1115⟩,⟨(R u38 Z2051 38),(zp true [26,47,62] [] 0 0 (by decide)),(R u38 Z2051 38),(R u38 Z2051 38)⟩,⟨Z2893,(R (R (zp false [5,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z2893,Z2893⟩⟩,⟨⟨(R Z480 u26 26),(zp true [14,35] [32] 0 1 (by decide)),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1362,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z1362,Z1362⟩,⟨bk43.2.1.1.2.2.1,(zp false [3,54] [40] 1 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R Z746 u16 16),(zp true [26,47] [16] 1 0 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1580,(zp true [19,21,35] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨(R Z2485 u128 128),(zp false [20,39] [40] 1 0 (by decide)),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3456,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z3456,Z3456⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 41 5 (by decide)),(R (R (zp false [27,29,33] [] 0 0 (by decide)) u92 92) u94 94),bk1.1.2.1.2.1.2⟩,⟨Z1007,(zp true [11,21,26] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨Z1861,(zp true [21,59,62] [] 0 0 (by decide)),Z1861,Z1861⟩,⟨bk49.2.2.1.1.2.2,(zp false [3,30,39] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [11,26] [32] 0 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1157,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z1157,Z1157⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp true [28,41,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u126 Z2984 126),(zp false [5,39,57] [] 0 0 (by decide)),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [19,28] [32] 0 1 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R Z1411 u92 92),(zp true [14,21,35] [] 0 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [6,27] [40] 1 0 (by decide)) u92 92),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3255,(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u88 88),Z3255,Z3255⟩⟩,⟨⟨Z809,(zp true [28,62] [32] 0 1 (by decide)),Z809,Z809⟩,⟨Z1604,(zp true [19,26,59] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk113.1.1.2.1.1,(zp false [24,51] [40] 1 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3501,(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),Z3501,Z3501⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 48 0 (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),bk65.1.2.2.1.2.2⟩,⟨Z1064,(zp true [11,26,47] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [22,31,62] [] 0 0 (by decide)) u87 87),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R (R Z2756 u56 56) u62 62),(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R u72 Z331 72),(R (zp true [13,19] [16] 1 0 (by decide)) u78 78),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1222 u8 8),(R (R (zp true [13,22,38] [] 0 0 (by decide)) u78 78) u87 87),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨bk43.1.2.2.2.1.2,(zp true [31,47,59] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk107.2.2.2.1.1,(zp false [6,20,54] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z589,(zp true [21,31] [16] 1 0 (by decide)),Z589,Z589⟩,⟨Z1467,(zp true [14,26,41] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk109.1.2.1.2.2.2,(zp false [9,54] [40] 1 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3326,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [35,59] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1630,(zp true [19,38,59] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨bk49.1.2.1.1.2.2,(zp false [3,5,20] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3550,(R (zp false [20,23,51] [] 0 0 (by decide)) u88 88),Z3550,Z3550⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(m.conC 9 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1099,(zp true [11,35,47] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z2008,(zp true [26,31,41] [] 0 0 (by decide)),Z2008,Z2008⟩,⟨(R u120 Z2818 120),(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u90 Z1287 90),(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨bk107.1.2.2.1.1,(zp true [41,47,59] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3080,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),Z3080,Z3080⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [22,31] [32] 0 1 (by decide)) u87 87),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1518,(zp true [14,35,59] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨(R u126 bk109.2.1.2.2.2.1 126),(zp false [18,20] [40] 1 0 (by decide)),(R u126 bk109.2.1.2.2.2.1 126),(R u126 bk109.2.1.2.2.2.1 126)⟩,⟨Z3388,(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),Z3388,Z3388⟩⟩,⟨⟨Z941,(zp true [47,62] [32] 0 1 (by decide)),Z941,Z941⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [21,26,35] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3599,(zp false [20,30,54] [] 0 0 (by decide)),Z3599,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 37 3 (by decide)),(R (zp false [23,30,33] [] 0 0 (by decide)) u88 88),bk65.1.1.1.1.1⟩,⟨Z995,(zp true [11,14,47] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1833,(zp true [21,35,47] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨Z2662,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),Z2662,Z2662⟩⟩,⟨⟨Z194,(zb 62 4 (by decide)),Z194,Z194⟩,⟨Z1140,(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),Z1140,Z1140⟩,⟨Z2080,(zp true [28,31,41] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R u90 Z499 90),(zp true [14,47] [16] 1 0 (by decide)),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1383,(R (zp true [13,47,59] [] 0 0 (by decide)) u78 78),Z1383,Z1383⟩,⟨bk107.2.1.2.2.1.1,(zp false [5,17] [40] 1 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨(R u126 Z3189 126),(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z750,(zp true [26,62] [16] 1 0 (by decide)),Z750,Z750⟩,⟨Z1584,(zp true [19,21,59] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk49.1.1.1.2.2.1,(zp false [20,57] [40] 1 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3463,(zp false [17,33,53] [] 0 0 (by decide)),Z3463,Z3463⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 44 0 (by decide)),(R (R (zp false [27,29,54] [] 0 0 (by decide)) u92 92) u94 94),bk1.1.2.2.1.2.1⟩,⟨Z1019,(zp true [11,21,38] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨Z1876,(R (zp true [22,26,47] [] 0 0 (by decide)) u87 87),Z1876,Z1876⟩,⟨bk49.2.1.2.2.1,(zp false [3,39,53] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨(R u38 Z266 38),(zp true [11,35] [16] 1 0 (by decide)),(R u38 Z266 38),(R u38 Z266 38)⟩,⟨Z1164,(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),Z1164,Z1164⟩,⟨Z2175,(zp true [31,35,38] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨(R u126 Z2989 126),(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [19,38] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1420,(zp true [14,21,59] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk45.1.2.1.2.2.1,(zp false [6,54] [46] 0 1 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨(R Z3262 u128 128),(R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u92 92),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z813,(zp true [31,38] [32] 0 1 (by decide)),Z813,Z813⟩,⟨Z1611,(zp true [19,28,47] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨bk113.1.2.1.1.2.1,(R (R (zp false [27,29] [46] 0 1 (by decide)) u92 92) u94 94),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3517,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 51 1 (by decide)),(zp false [39,51,57] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨Z1076,(zp true [11,28,35] [] 0 0 (by decide)),Z1076,Z1076⟩,⟨(R u38 Z1955 38),(R (zp true [22,38,59] [] 0 0 (by decide)) u87 87),(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨(R u126 (R u120 Z2771 120) 126),(zp false [5,17,20] [] 0 0 (by decide)),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨(R u72 Z380 72),(R (R (zp true [13,22] [16] 1 0 (by decide)) u78 78) u87 87),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨bk43.1.2.2.1.1,(zp true [35,41,47] [] 0 0 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨bk107.2.2.1.2.2.1,(zp false [6,24,54] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z604,(zp true [21,35] [32] 0 1 (by decide)),Z604,Z604⟩,⟨Z1487,(zp true [14,28,31] [] 0 0 (by decide)),Z1487,Z1487⟩,⟨bk109.1.2.1.1.2,(R (R (zp false [15,23] [46] 0 1 (by decide)) u16 16) u88 88),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3339,(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),Z3339,Z3339⟩⟩,⟨⟨(R Z905 u26 26),(zp true [38,59] [16] 1 0 (by decide)),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u64 Z1638 64),(zp true [19,47,59] [] 0 0 (by decide)),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨bk113.1.2.1.2.2.1,(zp false [3,5,39] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3557,(R (R (zp false [20,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z156,(zb 57 3 (by decide)),Z156,Z156⟩,⟨Z1103,(zp true [11,38,47] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z2020,(zp true [26,35,41] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨Z2830,(zp false [5,20,39] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨Z406,(R (zp true [13,59] [16] 1 0 (by decide)) u78 78),Z406,Z406⟩,⟨Z1306,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),Z1306,Z1306⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,9] [40] 1 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R (R Z3101 u92 92) u128 128),(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [22,47] [16] 1 0 (by decide)) u87 87),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1533,(zp true [14,38,59] [] 0 0 (by decide)),Z1533,Z1533⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3413,(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),Z3413,Z3413⟩⟩,⟨⟨Z960,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),Z960,Z960⟩,⟨(R u38 Z1749 38),(zp true [21,26,62] [] 0 0 (by decide)),(R u38 Z1749 38),(R u38 Z1749 38)⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3614,(zp false [20,39,51] [] 0 0 (by decide)),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 38 3 (by decide)),(R (zp false [23,33,53] [] 0 0 (by decide)) u88 88),bk65.1.1.2.1.1⟩,⟨Z999,(zp true [11,19,26] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1844,(zp true [21,38,47] [] 0 0 (by decide)),Z1844,Z1844⟩,⟨(R u120 Z2667 120),(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zp true [11,14] [16] 1 0 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R (zp true [13,19,22] [] 0 0 (by decide)) u78 78) u87 87),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u72 Z2084 72),(zp true [28,35,41] [] 0 0 (by decide)),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨(R (R Z2968 u26 26) u62 62),(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨Z512,(zp true [14,59] [32] 0 0 (by decide)),Z512,Z512⟩,⟨Z1398,(zp true [14,19,31] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [5,23] [40] 1 0 (by decide)) u88 88),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨(R (R u126 (R Z3207 u94 94) 126) u128 128),(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u88 88),(R (R u126 (R Z3207 u94 94) 126) u128 128),(R (R u126 (R Z3207 u94 94) 126) u128 128)⟩⟩,⟨⟨Z758,(zp true [28,35] [32] 0 1 (by decide)),Z758,Z758⟩,⟨Z1588,(R (zp true [19,22,38] [] 0 0 (by decide)) u87 87),Z1588,Z1588⟩,⟨bk49.1.1.2.2.2.2,(R (R (zp false [23,29] [40] 1 0 (by decide)) u88 88) u94 94),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3488,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(m.conC 4 (by decide)),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),bk1.1.2.1.1.2.1⟩,⟨(R (R Z1037 u88 88) u92 92),(zp true [11,21,62] [] 0 0 (by decide)),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1885,(R (zp true [22,28,47] [] 0 0 (by decide)) u87 87),Z1885,Z1885⟩,⟨bk113.2.2.1.1.1,(R (zp false [5,6,23] [] 0 0 (by decide)) u88 88),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R u72 Z285 72),(zp true [11,41] [32] 0 1 (by decide)),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1170,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Z1170,Z1170⟩,⟨Z2179,(zp true [31,35,62] [] 0 0 (by decide)),Z2179,Z2179⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z565,(zp true [19,59] [32] 0 1 (by decide)),Z565,Z565⟩,⟨Z1430,(R (zp true [14,22,31] [] 0 0 (by decide)) u87 87),Z1430,Z1430⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [9,23] [40] 1 0 (by decide)) u88 88),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨(R u64 Z3274 64),(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u94 94),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u72 Z823 72),(zp true [31,47] [32] 0 1 (by decide)),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R Z1620 u87 87),(zp true [19,31,41] [] 0 0 (by decide)),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨bk49.1.2.2.1.1,(R (zp false [27,54] [40] 1 0 (by decide)) u92 92),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3525,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),Z3525,Z3525⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 53 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R Z1090 u87 87),(zp true [11,28,62] [] 0 0 (by decide)),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u38 Z1964 38),(R (zp true [22,47,59] [] 0 0 (by decide)) u87 87),(R u38 Z1964 38),(R u38 Z1964 38)⟩,⟨Z2787,(zp false [5,17,33] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R u72 Z386 72),(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R Z1276 u26 26),(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u43 Z2225 43),(zp true [35,47,62] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3056,(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),Z3056,Z3056⟩⟩,⟨⟨(R Z615 u92 92),(zp true [21,47] [32] 0 1 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1503,(zp true [14,28,62] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3357,(zp false [17,20,33] [] 0 0 (by decide)),Z3357,Z3357⟩⟩,⟨⟨(R u90 Z920 90),(zp true [41,47] [32] 0 1 (by decide)),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128),(R (zp true [21,22,31] [] 0 0 (by decide)) u87 87),(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128)⟩,⟨bk113.2.1.1.1.1,(zp false [3,6,39] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3581,(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z165,(zb 59 2 (by decide)),Z165,Z165⟩,⟨Z1107,(zp true [11,41,59] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨Z2041,(zp true [26,38,41] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨(R u120 Z2872 120),(R (R (zp false [5,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [14,21] [32] 0 1 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u90 Z1353 90),(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [3,23] [40] 1 0 (by decide)) u88 88),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3105,(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),Z3105,Z3105⟩⟩,⟨⟨Z688,(R (zp true [22,62] [16] 1 0 (by decide)) u87 87),Z688,Z688⟩,⟨Z1572,(zp true [14,41,62] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [18,57] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3433,(R (R (zp false [17,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z3433,Z3433⟩⟩,⟨⟨Z982,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),Z982,Z982⟩,⟨(R Z1780 u102 102),(zp true [21,28,41] [] 0 0 (by decide)),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨bk113.2.1.1.1.2.2,(zp false [3,18,51] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3619,(R (R (zp false [23,27,30] [] 0 0 (by decide)) u88 88) u92 92),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 35 1 (by decide)),(R (R (zp false [23,29,30] [] 0 0 (by decide)) u88 88) u94 94),bk1.1.1.1.2.1⟩,⟨(R Z988 u87 87),(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨bk43.1.1.2.2.1.1,(zp true [21,31,38] [] 0 0 (by decide)),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨(R Z2650 u56 56),(zp false [3,20,51] [] 0 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u72 Z180 72),(m.conC 1 (by decide)),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1112,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z1112,Z1112⟩,⟨Z2048,(zp true [26,41,59] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (zp false [5,23,51] [] 0 0 (by decide)) u88 88),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨Z460,(zp true [14,31] [16] 1 0 (by decide)),Z460,Z460⟩,⟨(R (R u90 Z1358 90) u94 94),(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨bk43.2.1.2.2.2.2,(zp false [3,39] [40] 1 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨(R u126 bk109.2.2.2.1.1 126),(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u88 88),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩,⟨⟨Z696,(zp true [26,38] [32] 0 1 (by decide)),Z696,Z696⟩,⟨Z1577,(zp true [19,21,26] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨(R Z2482 u128 128),(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3451,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),Z3451,Z3451⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 41 1 (by decide)),(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),bk65.1.2.1.1.1⟩,⟨Z1004,(zp true [11,19,59] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨Z1856,(zp true [21,41,62] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨Z2674,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),Z2674,Z2674⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [11,22] [16] 1 0 (by decide)) u87 87),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1154,(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),Z1154,Z1154⟩,⟨(R u120 (R u72 Z2095 72) 120),(zp true [28,38,62] [] 0 0 (by decide)),(R u120 (R u72 Z2095 72) 120),(R u120 (R u72 Z2095 72) 120)⟩,⟨(R u126 Z2978 126),(zp false [5,33,53] [] 0 0 (by decide)),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [19,21] [32] 0 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R Z1408 u92 92),(zp true [14,21,26] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk45.1.2.2.2.2.2,(zp false [6,20] [40] 1 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨(R u64 Z3213 64),(R (R (zp false [15,23,30] [] 0 0 (by decide)) u16 16) u88 88),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨Z775,(zp true [28,59] [16] 1 0 (by decide)),Z775,Z775⟩,⟨Z1599,(zp true [19,26,28] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3496,(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 47 4 (by decide)),(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),bk65.1.2.2.1.2.1⟩,⟨Z1044,(R (zp true [11,22,62] [] 0 0 (by decide)) u87 87),Z1044,Z1044⟩,⟨Z1890,(R (zp true [22,31,41] [] 0 0 (by decide)) u87 87),Z1890,Z1890⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [5,9,23] [] 0 0 (by decide)) u88 88),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R Z323 u8 8),(zp true [11,62] [16] 1 0 (by decide)),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1203,(R (R (zp true [13,22,28] [] 0 0 (by decide)) u78 78) u87 87),Z1203,Z1203⟩,⟨Z2205,(zp true [31,41,47] [] 0 0 (by decide)),Z2205,Z2205⟩,⟨bk107.2.2.2.2.1.2,(zp false [6,18,54] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨(R Z586 u16 16),(zp true [21,26] [32] 0 1 (by decide)),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1435 u26 26),(zp true [14,26,28] [] 0 0 (by decide)),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨bk109.2.1.1.2.1,(zp false [9,33] [40] 1 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3320,(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),Z3320,Z3320⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [35,38] [32] 0 1 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1625,(zp true [19,35,47] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3545,(R (zp false [20,23,30] [] 0 0 (by decide)) u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 54 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1096,(zp true [11,31,59] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1996,(zp true [26,28,59] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨(R Z2812 u56 56),(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨(R u72 Z397 72),(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R u90 Z1283 90),(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨bk107.1.2.2.2.1.1,(zp true [38,47,59] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3067,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),Z3067,Z3067⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(R (zp true [22,26] [32] 0 1 (by decide)) u87 87),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R Z1515 u94 94),(zp true [14,31,62] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 (R u38 Z2338 38) 45),(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,⟨Z3378,(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u90 Z927 90),(zp true [47,59] [16] 1 0 (by decide)),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [21,22,62] [] 0 0 (by decide)) u87 87),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.2.1.2.1.2.1,(zp false [3,17,18] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3591,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 37 0 (by decide)),(R (R (zp false [23,29,53] [] 0 0 (by decide)) u88 88) u94 94),bk65.1.1.1.1.2.1⟩,⟨Z992,(zp true [11,14,26] [] 0 0 (by decide)),Z992,Z992⟩,⟨bk107.1.1.2.2.1.1,(zp true [21,31,62] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R u120 Z2659 120),(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R u72 Z186 72),(zb 62 1 (by decide)),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1127,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z1127,Z1127⟩,⟨Z2054,(zp true [26,59,62] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨bk49.2.2.2.1.1,(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R Z483 u26 26),(zp true [14,38] [16] 1 0 (by decide)),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1365,(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),Z1365,Z1365⟩,⟨bk43.2.2.1.1.1,(zp false [5,9] [40] 1 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨bk109.2.2.2.2.1,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨(R Z747 u16 16),(zp true [26,47] [32] 0 1 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1581,(zp true [19,21,38] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨(R Z2486 u128 128),(zp false [20,51] [40] 1 0 (by decide)),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3458,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 42 0 (by decide)),(R (R (zp false [27,29,39] [] 0 0 (by decide)) u92 92) u94 94),bk1.1.2.1.2.2.1⟩,⟨Z1008,(zp true [11,21,28] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1862,(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),Z1862,Z1862⟩,⟨bk49.2.1.2.2.2.2,(zp false [3,30,51] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z244,(zp true [11,28] [32] 0 1 (by decide)),Z244,Z244⟩,⟨Z1158,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z1158,Z1158⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp true [28,47,59] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R u126 (R u90 Z2985 90) 126),(zp false [5,51,53] [] 0 0 (by decide)),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [19,31] [16] 1 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1412,(zp true [14,21,38] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk45.1.2.2.1.1,(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨(R Z3258 u128 128),(R (R (zp false [15,23,54] [] 0 0 (by decide)) u16 16) u88 88),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z810,(zp true [31,35] [16] 1 0 (by decide)),Z810,Z810⟩,⟨Z1605,(zp true [19,28,31] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨bk113.1.2.1.1.1,(zp false [24,53] [40] 1 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3503,(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),Z3503,Z3503⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 48 2 (by decide)),(zp false [30,33,39] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨Z1065,(zp true [11,26,59] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨(R Z1939 u102 102),(R (zp true [22,35,41] [] 0 0 (by decide)) u87 87),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u126 (R u120 Z2762 120) 126),(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u88 88),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨(R u72 Z333 72),(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R Z1223 u56 56),(R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u87 87),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨bk43.2.1.1.1.1,(zp true [31,47,62] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk107.2.2.1.2.2.2,(R (R (zp false [6,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R Z590 u16 16),(zp true [21,31] [32] 0 0 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1468,(zp true [14,26,47] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk109.1.2.2.1.1,(zp false [9,57] [40] 1 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3327,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),Z3327,Z3327⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [35,62] [32] 0 1 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u64 Z1632 64),(zp true [19,41,47] [] 0 0 (by decide)),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk113.1.2.2.1.1,(R (zp false [3,5,23] [] 0 0 (by decide)) u88 88),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3551,(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z139,(zb 57 0 (by decide)),Z139,Z139⟩,⟨Z1100,(zp true [11,35,59] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z2015,(zp true [26,31,47] [] 0 0 (by decide)),Z2015,Z2015⟩,⟨(R u120 Z2819 120),(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R (R u72 Z403 72) u88 88),(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),(R (R u72 Z403 72) u88 88),(R (R u72 Z403 72) u88 88)⟩,⟨(R u90 Z1290 90),(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨bk107.2.1.1.1.2.2,(zp true [41,47,62] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3092,(zp false [9,17,20] [] 0 0 (by decide)),Z3092,Z3092⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [22,35] [32] 0 1 (by decide)) u87 87),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1521,(zp true [14,35,62] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [18,23] [40] 1 0 (by decide)) u88 88),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3390,(R (zp false [17,23,33] [] 0 0 (by decide)) u88 88),Z3390,Z3390⟩⟩,⟨⟨Z957,(zp true [59,62] [16] 1 0 (by decide)),Z957,Z957⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [21,26,41] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.2.1.1.1.1,(zp false [3,17,39] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,⟨Z3601,(zp false [20,33,39] [] 0 0 (by decide)),Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 38 0 (by decide)),(R (zp false [23,30,54] [] 0 0 (by decide)) u88 88),bk65.1.1.1.1.2.2⟩,⟨Z996,(zp true [11,14,59] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1837,(zp true [21,35,59] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨Z2663,(zp false [3,24,39] [] 0 0 (by decide)),Z2663,Z2663⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 62 5 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R (R Z1142 u88 88) u94 94),(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u120 Z2081 120),(zp true [28,31,47] [] 0 0 (by decide)),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨Z2942,(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),Z2942,Z2942⟩⟩,⟨⟨(R u90 Z501 90),(zp true [14,47] [32] 0 1 (by decide)),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1384,(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),Z1384,Z1384⟩,⟨bk107.2.1.2.1.1,(zp false [5,17] [46] 0 1 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R u126 Z3201 126),(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z752,(zp true [26,62] [32] 0 1 (by decide)),Z752,Z752⟩,⟨Z1585,(zp true [19,21,62] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk49.1.1.1.1.1,(R (zp false [23,24] [40] 1 0 (by decide)) u88 88),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩,⟨Z3464,(zp false [17,39,53] [] 0 0 (by decide)),Z3464,Z3464⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 44 1 (by decide)),(R (zp false [27,39,54] [] 0 0 (by decide)) u92 92),bk1.1.2.1.2.2.2⟩,⟨Z1025,(zp true [11,21,41] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z1879,(R (zp true [22,26,59] [] 0 0 (by decide)) u87 87),Z1879,Z1879⟩,⟨bk113.2.2.1.2.1,(zp false [3,39,54] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R u38 Z267 38),(zp true [11,35] [32] 0 1 (by decide)),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1167,(R (zp true [13,21,31] [] 0 0 (by decide)) u78 78),Z1167,Z1167⟩,⟨Z2176,(zp true [31,35,41] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨(R u126 (R u90 Z2990 90) 126),(R (R (zp false [6,15,23] [] 0 0 (by decide)) u16 16) u88 88),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [19,47] [16] 1 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1421,(zp true [14,21,62] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk45.1.2.1.2.1,(zp false [9,17] [40] 1 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3263,(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),Z3263,Z3263⟩⟩,⟨⟨(R u72 Z820 72),(zp true [31,41] [16] 1 0 (by decide)),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1614,(zp true [19,28,59] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨bk113.1.1.1.1.1,(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3519,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),Z3519,Z3519⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.2,(zb 51 2 (by decide)),bk1.2.1.1.2.2.2,bk1.2.1.1.2.2.2⟩,⟨Z1077,(zp true [11,28,41] [] 0 0 (by decide)),Z1077,Z1077⟩,⟨(R u38 Z1956 38),(R (zp true [22,41,47] [] 0 0 (by decide)) u87 87),(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨(R u120 Z2773 120),(R (zp false [5,17,23] [] 0 0 (by decide)) u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u72 Z381 72),(R (R (zp true [13,22] [32] 0 1 (by decide)) u78 78) u87 87),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨bk43.2.1.1.1.2.2,(zp true [35,41,59] [] 0 0 (by decide)),bk43.2.1.1.1.2.2,bk43.2.1.1.1.2.2⟩,⟨Z3047,(R (R (zp false [6,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z3047,Z3047⟩⟩,⟨⟨(R Z612 u92 92),(zp true [21,41] [16] 1 0 (by decide)),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1488,(zp true [14,28,41] [] 0 0 (by decide)),Z1488,Z1488⟩,⟨bk109.2.1.2.1.1,(R (R (zp false [15,27] [40] 0 0 (by decide)) u16 16) u92 92),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3351,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Z3351,Z3351⟩⟩,⟨⟨Z906,(zp true [38,59] [32] 0 1 (by decide)),Z906,Z906⟩,⟨(R u64 Z1640 64),(zp true [19,47,62] [] 0 0 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk113.1.2.2.2.2.1,(zp false [3,5,53] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3572,(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z161,(m.conC 2 (by decide)),Z161,Z161⟩,⟨Z1104,(zp true [11,38,59] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z2021,(zp true [26,35,47] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨(R Z2839 u87 87),(zp false [5,20,51] [] 0 0 (by decide)),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u90 Z1341 90),(R (zp true [13,31,47] [] 0 0 (by decide)) u78 78),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R Z3102 u92 92),(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [22,47] [32] 0 1 (by decide)) u87 87),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R Z1540 u26 26),(zp true [14,38,62] [] 0 0 (by decide)),(R Z1540 u26 26),(R Z1540 u26 26)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [18,33] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3415,(R (zp false [17,23,54] [] 0 0 (by decide)) u88 88),Z3415,Z3415⟩⟩,⟨⟨Z970,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),Z970,Z970⟩,⟨Z1755,(zp true [21,28,31] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk113.2.1.2.1.1,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3615,(R (R (zp false [23,24,29] [] 0 0 (by decide)) u88 88) u94 94),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 38 4 (by decide)),(R (zp false [23,39,51] [] 0 0 (by decide)) u88 88),bk65.1.1.2.2.2.1⟩,⟨Z1000,(zp true [11,19,28] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨Z1847,(zp true [21,38,59] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨Z2669,(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),Z2669,Z2669⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zp true [11,14] [32] 0 1 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1149,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z1149,Z1149⟩,⟨(R u120 (R u72 Z2085 72) 120),(zp true [28,35,47] [] 0 0 (by decide)),(R u120 (R u72 Z2085 72) 120),(R u120 (R u72 Z2085 72) 120)⟩,⟨(R (R Z2971 u26 26) u62 62),(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨bk43.1.1.1.2.1.1,(zp true [14,59] [32] 0 1 (by decide)),bk43.1.1.1.2.1.1,bk43.1.1.1.2.1.1⟩,⟨Z1399,(zp true [14,19,47] [] 0 0 (by decide)),Z1399,Z1399⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [5,23] [46] 0 1 (by decide)) u88 88),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨(R (R u126 (R Z3208 u94 94) 126) u128 128),(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u94 94),(R (R u126 (R Z3208 u94 94) 126) u128 128),(R (R u126 (R Z3208 u94 94) 126) u128 128)⟩⟩,⟨⟨Z767,(zp true [28,38] [32] 0 1 (by decide)),Z767,Z767⟩,⟨Z1589,(R (zp true [19,22,41] [] 0 0 (by decide)) u87 87),Z1589,Z1589⟩,⟨(R u49 Z2505 49),(R (R (zp false [23,29] [46] 0 1 (by decide)) u88 88) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3489,(R (zp false [18,23,24] [] 0 0 (by decide)) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 47 0 (by decide)),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.1.2⟩,⟨(R Z1038 u88 88),(R (zp true [11,22,26] [] 0 0 (by decide)) u87 87),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1886,(R (zp true [22,28,59] [] 0 0 (by decide)) u87 87),Z1886,Z1886⟩,⟨bk113.2.2.2.1.1,(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(zp true [11,47] [16] 1 0 (by decide)),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1172,(R (zp true [13,21,47] [] 0 0 (by decide)) u78 78),Z1172,Z1172⟩,⟨Z2201,(zp true [31,38,41] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨bk43.2.2.2.1.2.1,(zp false [6,17,20] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z567,(zp true [19,62] [16] 1 0 (by decide)),Z567,Z567⟩,⟨Z1431,(R (zp true [14,22,35] [] 0 0 (by decide)) u87 87),Z1431,Z1431⟩,⟨bk109.1.2.2.2.2.1,(zp false [9,24] [40] 1 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨(R u64 Z3283 64),(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u94 94),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R Z826 u78 78),(zp true [31,59] [16] 1 0 (by decide)),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1621,(zp true [19,31,47] [] 0 0 (by decide)),Z1621,Z1621⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3536,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),Z3536,Z3536⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zb 53 1 (by decide)),bk1.2.1.1.2.2.1,bk1.2.1.1.2.2.1⟩,⟨(R Z1091 u87 87),(zp true [11,31,35] [] 0 0 (by decide)),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u38 Z1965 38),(R (zp true [22,47,62] [] 0 0 (by decide)) u87 87),(R u38 Z1965 38),(R u38 Z1965 38)⟩,⟨Z2807,(zp false [5,17,39] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨(R u72 Z388 72),(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R Z1278 u26 26),(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨bk107.1.2.2.2.2.1,(zp true [35,59,62] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R u64 Z3059 64),(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R Z616 u92 92),(zp true [21,59] [16] 1 0 (by decide)),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1506,(zp true [14,31,35] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨(R u45 (R u38 Z2331 38) 45),(zp false [17,20] [40] 1 0 (by decide)),(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,⟨Z3359,(zp false [17,20,39] [] 0 0 (by decide)),Z3359,Z3359⟩⟩,⟨⟨Z921,(zp true [41,59] [16] 1 0 (by decide)),Z921,Z921⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(R (zp true [21,22,35] [] 0 0 (by decide)) u87 87),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨bk113.1.2.2.2.2.2,(zp false [3,9,39] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3582,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),(m.conC 8 (by decide)),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1108,(zp true [11,41,62] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z2043,(zp true [26,38,47] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨(R u120 Z2878 120),(R (R (zp false [5,23,29] [] 0 0 (by decide)) u88 88) u94 94),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [14,22] [32] 0 1 (by decide)) u87 87),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨bk43.2.1.2.1.2.1,(zp false [3,24] [40] 1 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨bk45.2.2.2.2.2.1,(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩,⟨⟨(R Z692 u16 16),(R (zp true [22,62] [32] 0 1 (by decide)) u87 87),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1573,(zp true [14,47,59] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨Z2435,(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),Z2435,Z2435⟩,⟨Z3434,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),Z3434,Z3434⟩⟩,⟨⟨(R Z983 u87 87),(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1781,(zp true [21,28,47] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3620,(R (R (zp false [23,27,33] [] 0 0 (by decide)) u88 88) u92 92),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 35 2 (by decide)),(R (R (zp false [23,29,33] [] 0 0 (by decide)) u88 88) u94 94),bk1.1.1.2.1.2.1⟩,⟨Z989,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z989,Z989⟩,⟨Z1807,(zp true [21,31,41] [] 0 0 (by decide)),Z1807,Z1807⟩,⟨(R Z2651 u56 56),(R (R (zp false [3,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z181,(m.conC 7 (by decide)),Z181,Z181⟩,⟨Z1113,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),Z1113,Z1113⟩,⟨Z2049,(zp true [26,41,62] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (zp false [5,23,53] [] 0 0 (by decide)) u88 88),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨Z470,(zp true [14,31] [32] 0 1 (by decide)),Z470,Z470⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),(R (zp true [13,38,47] [] 0 0 (by decide)) u78 78),(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨bk43.2.1.2.2.1.2,(zp false [3,39] [46] 0 1 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R u126 bk109.2.2.1.2.2.2 126),(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),(R u126 bk109.2.2.1.2.2.2 126),(R u126 bk109.2.2.1.2.2.2 126)⟩⟩,⟨⟨(R Z697 u16 16),(zp true [26,41] [16] 1 0 (by decide)),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1578,(zp true [19,21,28] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨Z2483,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),Z2483,Z2483⟩,⟨Z3452,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 41 2 (by decide)),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),(R u65 Z34 65)⟩,⟨Z1005,(zp true [11,19,62] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1858,(zp true [21,47,59] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨Z2678,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),Z2678,Z2678⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (zp true [11,22] [32] 0 1 (by decide)) u87 87),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1155,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Z1155,Z1155⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [28,41,47] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u126 (R u90 Z2979 90) 126),(zp false [5,39,51] [] 0 0 (by decide)),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [19,22] [16] 1 0 (by decide)) u87 87),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R Z1409 u92 92),(zp true [14,21,28] [] 0 0 (by decide)),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk45.1.2.2.2.1,(R (zp false [6,23] [40] 0 0 (by decide)) u88 88),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R u64 Z3220 64),(R (R (zp false [15,23,33] [] 0 0 (by decide)) u16 16) u88 88),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z776,(zp true [28,59] [32] 0 1 (by decide)),Z776,Z776⟩,⟨Z1601,(zp true [19,26,31] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨bk113.1.1.2.2.1,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3498,(R (zp false [18,23,54] [] 0 0 (by decide)) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(m.conC 10 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.2.2⟩,⟨Z1057,(zp true [11,26,31] [] 0 0 (by decide)),Z1057,Z1057⟩,⟨(R u45 (R u38 Z1892 38) 45),(R (zp true [22,31,47] [] 0 0 (by decide)) u87 87),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨Z2731,(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),Z2731,Z2731⟩⟩,⟨⟨(R u72 Z328 72),(zp true [11,62] [32] 0 1 (by decide)),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1206,(R (R (zp true [13,22,31] [] 0 0 (by decide)) u78 78) u87 87),Z1206,Z1206⟩,⟨Z2206,(zp true [31,41,59] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [6,20,23] [] 0 0 (by decide)) u88 88),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R Z587 u16 16),(zp true [21,28] [32] 0 1 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1439 u26 26),(zp true [14,26,31] [] 0 0 (by decide)),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨bk109.2.1.1.2.2.2,(zp false [9,39] [40] 1 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3322,(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),Z3322,Z3322⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [35,41] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1627,(zp true [19,35,62] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3546,(R (zp false [20,23,33] [] 0 0 (by decide)) u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(m.conC 3 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1097,(zp true [11,31,62] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z1997,(zp true [26,28,62] [] 0 0 (by decide)),Z1997,Z1997⟩,⟨(R u120 Z2815 120),(zp false [5,18,54] [] 0 0 (by decide)),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),(R (zp true [13,38] [16] 0 0 (by decide)) u78 78),(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨(R u90 Z1284 90),(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨bk107.1.2.2.1.2.1,(zp true [38,47,62] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R u64 Z3070 64),(zp false [6,30,54] [] 0 0 (by decide)),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨bk45.1.1.2.1.1,(R (zp true [22,28] [32] 0 1 (by decide)) u87 87),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨(R Z1516 u94 94),(zp true [14,35,41] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk109.2.2.1.1.1,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3382,(R (R (zp false [17,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z3382,Z3382⟩⟩,⟨⟨Z932,(zp true [47,59] [32] 0 1 (by decide)),Z932,Z932⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp true [21,26,28] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk49.2.1.1.2.2.2,(zp false [3,17,20] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3595,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 37 1 (by decide)),(R (R (zp false [23,29,54] [] 0 0 (by decide)) u88 88) u94 94),bk65.1.1.1.2.1⟩,⟨Z993,(zp true [11,14,28] [] 0 0 (by decide)),Z993,Z993⟩,⟨bk107.1.1.2.2.2.2,(zp true [21,35,38] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u120 Z2660 120),(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z187,(zb 62 2 (by decide)),Z187,Z187⟩,⟨Z1128,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1128,Z1128⟩,⟨(R u38 Z2060 38),(zp true [28,31,35] [] 0 0 (by decide)),(R u38 Z2060 38),(R u38 Z2060 38)⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R u90 Z488 90),(zp true [14,38] [32] 0 1 (by decide)),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1381,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1381,Z1381⟩,⟨bk107.2.1.2.1.2.2,(zp false [5,9] [46] 0 1 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨bk109.2.2.1.2.2.1,(R (R (zp false [15,18,23] [] 0 0 (by decide)) u16 16) u88 88),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R Z748 u16 16),(zp true [26,59] [16] 1 0 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1582,(zp true [19,21,41] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk49.1.1.1.1.2.2,(zp false [20,53] [40] 1 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3460,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 42 2 (by decide)),(R (R (zp false [27,29,51] [] 0 0 (by decide)) u92 92) u94 94),bk1.1.2.1.1.2.2⟩,⟨Z1009,(zp true [11,21,31] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z1863,(R (zp true [22,26,31] [] 0 0 (by decide)) u87 87),Z1863,Z1863⟩,⟨bk49.2.2.1.2.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩⟩,⟨⟨Z247,(zp true [11,31] [16] 1 0 (by decide)),Z247,Z247⟩,⟨Z1160,(R (R (zp true [13,21,22] [] 0 0 (by decide)) u78 78) u87 87),Z1160,Z1160⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp true [28,47,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R u90 Z2987 90),(zp false [5,51,57] [] 0 0 (by decide)),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [19,31] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1418,(zp true [14,21,41] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk45.1.2.2.1.2.1,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨(R Z3260 u128 128),(R (R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92) u94 94),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u72 Z811 72),(zp true [31,35] [32] 0 1 (by decide)),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1608,(zp true [19,28,35] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨bk113.1.1.2.2.2.2,(zp false [24,54] [40] 1 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3505,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z3505,Z3505⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 48 5 (by decide)),(zp false [30,33,51] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z1067,(zp true [11,26,62] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨(R u38 Z1950 38),(R (zp true [22,35,62] [] 0 0 (by decide)) u87 87),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u120 Z2764 120),(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u72 Z335 72),(R (zp true [13,21] [16] 1 0 (by decide)) u78 78),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u87 87),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨bk43.1.2.2.2.1.1,(zp true [31,59,62] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk107.2.2.2.2.2.2,(R (R (zp false [6,23,29] [] 0 0 (by decide)) u88 88) u94 94),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R Z591 u16 16),(zp true [21,31] [32] 0 1 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1471,(zp true [14,26,59] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3328,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z3328,Z3328⟩⟩,⟨⟨Z883,(zp true [38,41] [32] 0 1 (by decide)),Z883,Z883⟩,⟨(R u64 Z1634 64),(zp true [19,41,59] [] 0 0 (by decide)),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3553,(R (zp false [20,23,54] [] 0 0 (by decide)) u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z141,(zb 57 1 (by decide)),Z141,Z141⟩,⟨Z1101,(zp true [11,35,62] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z2017,(zp true [26,31,59] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨(R u120 Z2821 120),(zp false [5,20,30] [] 0 0 (by decide)),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R (R u72 Z404 72) u88 88),(R (zp true [13,47] [16] 1 0 (by decide)) u78 78),(R (R u72 Z404 72) u88 88),(R (R u72 Z404 72) u88 88)⟩,⟨Z1292,(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),Z1292,Z1292⟩,⟨bk107.2.1.1.1.2.1,(zp true [41,59,62] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R Z3099 u128 128),(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [22,38] [32] 0 1 (by decide)) u87 87),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1522,(zp true [14,38,41] [] 0 0 (by decide)),Z1522,Z1522⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [18,24] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3401,(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),Z3401,Z3401⟩⟩,⟨⟨Z958,(zp true [59,62] [32] 0 1 (by decide)),Z958,Z958⟩,⟨Z1731,(zp true [21,26,47] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.2.1.2.1.2.2,(zp false [3,17,51] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3603,(zp false [20,33,51] [] 0 0 (by decide)),Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 38 1 (by decide)),(R (zp false [23,33,39] [] 0 0 (by decide)) u88 88),bk65.1.1.2.1.2.1⟩,⟨Z997,(zp true [11,14,62] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z1840,(zp true [21,35,62] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨(R u120 Z2665 120),(R (R (zp false [3,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 63 5 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R (R Z1143 u88 88) u94 94),(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u72 Z2082 72),(zp true [28,31,59] [] 0 0 (by decide)),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2946,(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u90 Z505 90),(zp true [14,59] [16] 0 0 (by decide)),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1385,(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),Z1385,Z1385⟩,⟨bk107.2.1.2.2.2.1,(zp false [5,20] [40] 1 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨(R (R u126 Z3205 126) u128 128),(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨Z753,(zp true [28,31] [16] 1 0 (by decide)),Z753,Z753⟩,⟨Z1586,(R (zp true [19,22,31] [] 0 0 (by decide)) u87 87),Z1586,Z1586⟩,⟨bk49.1.1.2.1.2.1,(R (R (zp false [23,27] [40] 1 0 (by decide)) u88 88) u92 92),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3465,(zp false [17,51,53] [] 0 0 (by decide)),Z3465,Z3465⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 44 2 (by decide)),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),bk1.1.2.2.1.2.2⟩,⟨Z1031,(zp true [11,21,47] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z1882,(R (zp true [22,26,62] [] 0 0 (by decide)) u87 87),Z1882,Z1882⟩,⟨bk113.2.2.1.1.2.2,(zp false [3,39,57] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R Z268 u8 8),(zp true [11,38] [16] 1 0 (by decide)),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1168,(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),Z1168,Z1168⟩,⟨Z2177,(zp true [31,35,47] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨(R u126 (R u90 Z2991 90) 126),(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [19,47] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1422,(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),Z1422,Z1422⟩,⟨bk45.2.1.1.2.2.2,(zp false [9,18] [40] 1 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨(R u64 Z3270 64),(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u72 Z821 72),(zp true [31,41] [32] 0 1 (by decide)),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1617,(zp true [19,31,35] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨(R u113 Z2521 113),(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3521,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z3521,Z3521⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 51 4 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1088,(zp true [11,28,47] [] 0 0 (by decide)),Z1088,Z1088⟩,⟨(R u38 Z1959 38),(R (zp true [22,41,59] [] 0 0 (by decide)) u87 87),(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨(R u126 (R u120 Z2775 120) 126),(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨(R u72 Z383 72),(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1254,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),Z1254,Z1254⟩,⟨bk43.1.2.1.2.2.1,(zp true [35,41,62] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3052,(R (zp false [6,27,30] [] 0 0 (by decide)) u92 92),Z3052,Z3052⟩⟩,⟨⟨Z613,(zp true [21,41] [32] 0 1 (by decide)),Z613,Z613⟩,⟨Z1489,(zp true [14,28,47] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨(R u109 Z2328 109),(R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3352,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),Z3352,Z3352⟩⟩,⟨⟨(R Z907 u26 26),(zp true [38,62] [32] 0 1 (by decide)),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u64 Z1643 64),(zp true [19,59,62] [] 0 0 (by decide)),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨bk113.1.2.2.2.1,(R (zp false [3,6,27] [] 0 0 (by decide)) u92 92),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3575,(R (zp false [20,27,39] [] 0 0 (by decide)) u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(zb 59 0 (by decide)),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1105,(zp true [11,38,62] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z2022,(zp true [26,35,59] [] 0 0 (by decide)),Z2022,Z2022⟩,⟨(R u120 Z2867 120),(zp false [5,20,53] [] 0 0 (by decide)),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨bk1.2.2.2.2.1.1,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),bk1.2.2.2.2.1.1,bk1.2.2.2.2.1.1⟩,⟨(R u90 Z1342 90),(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2241 107),(zp false [3,18] [40] 1 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R (zp false [9,23,29] [] 0 0 (by decide)) u88 88) u94 94),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R Z665 u78 78),(R (zp true [22,59] [16] 1 0 (by decide)) u87 87),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R Z1541 u26 26) u62 62),(zp true [14,41,47] [] 0 0 (by decide)),(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [18,51] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3418,(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),Z3418,Z3418⟩⟩,⟨⟨Z971,(R (R (zp true [11,13,22] [] 0 0 (by decide)) u78 78) u87 87),Z971,Z971⟩,⟨(R Z1778 u102 102),(zp true [21,28,35] [] 0 0 (by decide)),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,⟨Z3616,(R (zp false [23,24,54] [] 0 0 (by decide)) u88 88),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 38 5 (by decide)),(R (zp false [23,39,53] [] 0 0 (by decide)) u88 88),bk65.1.1.2.2.1.1⟩,⟨Z1001,(zp true [11,19,31] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1849,(zp true [21,38,62] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨(R u120 Z2671 120),(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zp true [11,19] [32] 0 1 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1150,(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),Z1150,Z1150⟩,⟨(R u120 Z2092 120),(zp true [28,35,62] [] 0 0 (by decide)),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R (R Z2972 u26 26) u62 62),(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [14,62] [16] 1 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1403,(zp true [14,19,59] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨(R u126 (R Z3209 u94 94) 126),(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),(R u126 (R Z3209 u94 94) 126),(R u126 (R Z3209 u94 94) 126)⟩⟩,⟨⟨Z772,(zp true [28,41] [32] 0 1 (by decide)),Z772,Z772⟩,⟨Z1590,(R (zp true [19,22,47] [] 0 0 (by decide)) u87 87),Z1590,Z1590⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [23,39] [40] 1 0 (by decide)) u88 88),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3491,(R (R (zp false [18,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 47 1 (by decide)),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.2.1⟩,⟨(R (R Z1040 u88 88) u92 92),(R (zp true [11,22,41] [] 0 0 (by decide)) u87 87),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1887,(R (zp true [22,28,62] [] 0 0 (by decide)) u87 87),Z1887,Z1887⟩,⟨bk113.2.2.1.2.2.2,(zp false [5,6,54] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z300,(zp true [11,47] [32] 0 1 (by decide)),Z300,Z300⟩,⟨Z1173,(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),Z1173,Z1173⟩,⟨Z2202,(zp true [31,38,47] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨bk43.2.2.2.2.2.2,(R (zp false [6,17,23] [] 0 0 (by decide)) u88 88),bk43.2.2.2.2.2.2,bk43.2.2.2.2.2.2⟩⟩,⟨⟨Z568,(R (zp true [21,22] [16] 1 0 (by decide)) u87 87),Z568,Z568⟩,⟨Z1432,(R (zp true [14,22,41] [] 0 0 (by decide)) u87 87),Z1432,Z1432⟩,⟨bk109.1.2.2.2.1,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R u64 (R (R Z3290 u56 56) u62 62) 64),(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u94 94),(R u64 (R (R Z3290 u56 56) u62 62) 64),(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [31,59] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R Z1622 u87 87),(zp true [19,31,59] [] 0 0 (by decide)),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨bk49.1.2.1.2.1,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3539,(zp false [18,30,54] [] 0 0 (by decide)),Z3539,Z3539⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 53 2 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1093,(zp true [11,31,38] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨(R u38 Z1966 38),(R (zp true [22,59,62] [] 0 0 (by decide)) u87 87),(R u38 Z1966 38),(R u38 Z1966 38)⟩,⟨(R Z2809 u56 56),(zp false [5,17,51] [] 0 0 (by decide)),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u72 Z390 72),(R (zp true [13,31] [16] 1 0 (by decide)) u78 78),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R Z1279 u26 26),(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨bk107.1.2.2.2.2.2,(zp true [38,41,47] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3061,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),Z3061,Z3061⟩⟩,⟨⟨(R Z617 u92 92),(zp true [21,59] [32] 0 1 (by decide)),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1507,(zp true [14,31,41] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk45.2.1.2.2.2.2,(zp false [17,20] [46] 0 1 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨Z3372,(zp false [17,20,51] [] 0 0 (by decide)),Z3372,Z3372⟩⟩,⟨⟨(R u90 Z923 90),(zp true [41,59] [32] 0 1 (by decide)),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R (R (R Z1675 u88 88) u94 94) u128 128),(R (zp true [21,22,41] [] 0 0 (by decide)) u87 87),(R (R (R Z1675 u88 88) u94 94) u128 128),(R (R (R Z1675 u88 88) u94 94) u128 128)⟩,⟨bk113.1.2.1.2.1,(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3585,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),(zb 59 4 (by decide)),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1109,(zp true [11,47,59] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨Z2044,(zp true [26,38,59] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨(R (R u120 Z2887 120) u128 128),(R (zp false [5,23,30] [] 0 0 (by decide)) u88 88),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [14,26] [16] 1 0 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),(R (zp true [13,35,47] [] 0 0 (by decide)) u78 78),(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R Z693 u16 16),(zp true [26,28] [32] 0 1 (by decide)),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1574,(zp true [14,47,62] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨(R Z2457 u16 16),(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3436,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),Z3436,Z3436⟩⟩,⟨⟨(R Z984 u87 87),(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R Z1782 u102 102),(zp true [21,28,59] [] 0 0 (by decide)),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3637,(R (R (zp false [23,27,39] [] 0 0 (by decide)) u88 88) u92 92),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 35 3 (by decide)),(R (R (zp false [23,29,39] [] 0 0 (by decide)) u88 88) u94 94),bk1.1.1.2.2.2.1⟩,⟨Z990,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z990,Z990⟩,⟨bk107.1.1.2.1.2.2,(zp true [21,31,47] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R Z2653 u56 56),(R (R (zp false [3,23,29] [] 0 0 (by decide)) u88 88) u94 94),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u72 Z184 72),(zb 62 0 (by decide)),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1114,(R (R (zp true [13,14,22] [] 0 0 (by decide)) u78 78) u87 87),Z1114,Z1114⟩,⟨(R u38 Z2050 38),(zp true [26,47,59] [] 0 0 (by decide)),(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (zp false [5,23,57] [] 0 0 (by decide)) u88 88),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨Z472,(zp true [14,35] [16] 1 0 (by decide)),Z472,Z472⟩,⟨Z1360,(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),Z1360,Z1360⟩,⟨bk43.2.1.1.2.2.2,(zp false [3,53] [40] 1 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z724,(zp true [26,41] [32] 0 1 (by decide)),Z724,Z724⟩,⟨Z1579,(zp true [19,21,31] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨(R Z2484 u128 128),(zp false [20,33] [40] 1 0 (by decide)),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3454,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z35,(zb 41 3 (by decide)),(R (R (zp false [27,29,30] [] 0 0 (by decide)) u92 92) u94 94),Z35⟩,⟨Z1006,(R (zp true [11,21,22] [] 0 0 (by decide)) u87 87),Z1006,Z1006⟩,⟨Z1859,(zp true [21,47,62] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨Z2681,(zp false [3,30,33] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [11,26] [16] 1 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1156,(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),Z1156,Z1156⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp true [28,41,59] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R u126 Z2983 126),(zp false [5,39,53] [] 0 0 (by decide)),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [19,26] [32] 0 1 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R Z1410 u92 92),(zp true [14,21,31] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk45.2.1.1.1.1,(R (zp false [6,27] [40] 0 0 (by decide)) u92 92),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3237,(R (R (zp false [15,23,39] [] 0 0 (by decide)) u16 16) u88 88),Z3237,Z3237⟩⟩,⟨⟨(R u72 Z808 72),(zp true [28,62] [16] 1 0 (by decide)),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1602,(zp true [19,26,47] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨bk113.1.1.2.1.2.1,(zp false [24,39] [40] 1 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3500,(R (R (zp false [18,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 47 5 (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),bk65.1.2.2.1.1⟩,⟨Z1063,(zp true [11,26,38] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨bk109.1.1.2.2.2.2,(R (zp true [22,31,59] [] 0 0 (by decide)) u87 87),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2734,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u72 Z330 72),(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1212,(R (R (zp true [13,22,35] [] 0 0 (by decide)) u78 78) u87 87),Z1212,Z1212⟩,⟨bk43.1.2.2.2.2.2,(zp true [31,41,62] [] 0 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R Z588 u16 16),(zp true [21,31] [16] 0 0 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1466,(zp true [14,26,35] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk109.2.1.1.1.2,(zp false [9,51] [40] 1 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3325,(zp false [17,18,20] [] 0 0 (by decide)),Z3325,Z3325⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [35,47] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u64 Z1629 64),(zp true [19,38,47] [] 0 0 (by decide)),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk49.1.2.2.2.2.1,(zp false [30,54] [40] 1 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3547,(R (zp false [20,23,39] [] 0 0 (by decide)) u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 54 5 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1098,(zp true [11,35,41] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z2006,(zp true [26,31,35] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨(R u120 Z2816 120),(R (zp false [5,20,23] [] 0 0 (by decide)) u88 88),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u72 Z401 72),(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),(R u72 Z401 72),(R u72 Z401 72)⟩,⟨(R u90 Z1286 90),(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨bk107.1.2.2.1.2.2,(zp true [38,59,62] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3076,(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),Z3076,Z3076⟩⟩,⟨⟨bk45.1.1.1.2.2.2,(R (zp true [22,31] [16] 1 0 (by decide)) u87 87),bk45.1.1.1.2.2.2,bk45.1.1.1.2.2.2⟩,⟨(R Z1517 u94 94),(zp true [14,35,47] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u126 bk109.2.2.1.1.2 126),(zp false [17,53] [46] 0 1 (by decide)),(R u126 bk109.2.2.1.1.2 126),(R u126 bk109.2.2.1.1.2 126)⟩,⟨Z3385,(R (R (zp false [17,23,29] [] 0 0 (by decide)) u88 88) u94 94),Z3385,Z3385⟩⟩,⟨⟨Z936,(zp true [47,62] [16] 1 0 (by decide)),Z936,Z936⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [21,26,31] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.2.1.1.1.2.2,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩,⟨Z3598,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 37 2 (by decide)),(R (R (zp false [23,29,57] [] 0 0 (by decide)) u88 88) u94 94),bk65.1.1.1.2.2.1⟩,⟨Z994,(zp true [11,14,41] [] 0 0 (by decide)),Z994,Z994⟩,⟨bk107.1.1.2.2.2.1,(zp true [21,35,41] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u120 Z2661 120),(R (zp false [3,23,53] [] 0 0 (by decide)) u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z191,(zb 62 3 (by decide)),Z191,Z191⟩,⟨Z1131,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1131,Z1131⟩,⟨(R (R Z2074 u8 8) u56 56),(zp true [28,31,38] [] 0 0 (by decide)),(R (R Z2074 u8 8) u56 56),(R (R Z2074 u8 8) u56 56)⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u90 Z495 90),(zp true [14,41] [32] 0 1 (by decide)),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1382,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z1382,Z1382⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨bk109.2.2.1.2.1,(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R Z749 u16 16),(zp true [26,59] [32] 0 1 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1583,(zp true [19,21,47] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk49.1.1.1.2.1,(zp false [20,54] [40] 1 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3462,(zp false [17,33,39] [] 0 0 (by decide)),Z3462,Z3462⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 42 5 (by decide)),(R (R (zp false [27,29,53] [] 0 0 (by decide)) u92 92) u94 94),bk1.1.2.1.2.1.1⟩,⟨Z1018,(zp true [11,21,35] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨Z1875,(R (zp true [22,26,41] [] 0 0 (by decide)) u87 87),Z1875,Z1875⟩,⟨bk49.2.2.1.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R u38 Z256 38),(zp true [11,31] [32] 0 1 (by decide)),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1161,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),Z1161,Z1161⟩,⟨Z2155,(zp true [28,59,62] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨(R u90 Z2988 90),(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [19,35] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1419,(zp true [14,21,47] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk45.1.2.1.2.2.2,(zp false [6,54] [40] 1 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨(R Z3261 u128 128),(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u92 92),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u72 Z812 72),(zp true [31,38] [16] 1 0 (by decide)),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1610,(zp true [19,28,38] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk113.1.2.1.1.2.2,(R (R (zp false [27,29] [40] 1 0 (by decide)) u92 92) u94 94),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3506,(R (zp false [18,27,54] [] 0 0 (by decide)) u92 92),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z88,(zb 51 0 (by decide)),(zp false [30,39,51] [] 0 0 (by decide)),Z88⟩,⟨Z1068,(zp true [11,28,31] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨(R u38 Z1953 38),(R (zp true [22,38,41] [] 0 0 (by decide)) u87 87),(R u38 Z1953 38),(R u38 Z1953 38)⟩,⟨(R u126 Z2769 126),(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R Z352 u87 87),(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R (zp true [13,22,62] [] 0 0 (by decide)) u78 78) u87 87),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨bk43.1.2.2.1.2.1,(zp true [35,38,62] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [6,23,54] [] 0 0 (by decide)) u88 88),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z602,(zp true [21,35] [16] 1 0 (by decide)),Z602,Z602⟩,⟨Z1473,(zp true [14,26,62] [] 0 0 (by decide)),Z1473,Z1473⟩,⟨bk109.1.2.1.2.1,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3337,(zp false [17,18,51] [] 0 0 (by decide)),Z3337,Z3337⟩⟩,⟨⟨(R Z904 u26 26),(zp true [38,47] [32] 0 1 (by decide)),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1636,(zp true [19,41,62] [] 0 0 (by decide)),Z1636,Z1636⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3555,(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z150,(zb 57 2 (by decide)),Z150,Z150⟩,⟨Z1102,(zp true [11,38,41] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z2018,(zp true [26,31,62] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨Z2827,(zp false [5,20,33] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨(R (R u72 Z405 72) u88 88),(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),(R (R u72 Z405 72) u88 88),(R (R u72 Z405 72) u88 88)⟩,⟨Z1293,(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),Z1293,Z1293⟩,⟨bk107.1.2.1.2.2.2,(zp true [47,59,62] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R (R Z3100 u92 92) u128 128),(zp false [9,17,39] [] 0 0 (by decide)),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [22,41] [32] 0 1 (by decide)) u87 87),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1527,(zp true [14,38,47] [] 0 0 (by decide)),Z1527,Z1527⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3412,(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),Z3412,Z3412⟩⟩,⟨⟨Z959,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z959,Z959⟩,⟨(R u38 Z1742 38),(zp true [21,26,59] [] 0 0 (by decide)),(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨bk113.2.1.2.2.1,(zp false [3,17,53] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3613,(zp false [20,33,53] [] 0 0 (by decide)),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 38 2 (by decide)),(R (zp false [23,33,51] [] 0 0 (by decide)) u88 88),bk65.1.1.2.1.2.2⟩,⟨Z998,(zp true [11,19,21] [] 0 0 (by decide)),Z998,Z998⟩,⟨Z1841,(zp true [21,38,41] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨(R u120 Z2666 120),(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R (R Z1145 u88 88) u94 94),(R (zp true [13,19,21] [] 0 0 (by decide)) u78 78),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u120 Z2083 120),(zp true [28,31,62] [] 0 0 (by decide)),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨Z2949,(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),Z2949,Z2949⟩⟩,⟨⟨(R Z507 u78 78),(zp true [14,59] [16] 1 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1397,(zp true [14,19,21] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk107.2.1.2.2.2.2,(zp false [5,20] [46] 0 1 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨(R (R u126 (R Z3206 u94 94) 126) u128 128),(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),(R (R u126 (R Z3206 u94 94) 126) u128 128),(R (R u126 (R Z3206 u94 94) 126) u128 128)⟩⟩,⟨⟨Z756,(zp true [28,31] [32] 0 1 (by decide)),Z756,Z756⟩,⟨Z1587,(R (zp true [19,22,35] [] 0 0 (by decide)) u87 87),Z1587,Z1587⟩,⟨bk49.1.1.2.1.2.2,(R (R (zp false [23,27] [46] 0 1 (by decide)) u88 88) u92 92),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3467,(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 44 5 (by decide)),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),bk1.1.2.2.2.1.1⟩,⟨(R (R Z1036 u88 88) u92 92),(zp true [11,21,59] [] 0 0 (by decide)),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1884,(R (zp true [22,28,31] [] 0 0 (by decide)) u87 87),Z1884,Z1884⟩,⟨bk113.2.2.1.1.2.1,(zp false [5,6,18] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R u72 Z276 72),(zp true [11,38] [32] 0 1 (by decide)),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1169,(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),Z1169,Z1169⟩,⟨Z2178,(zp true [31,35,59] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨Z2999,(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),Z2999,Z2999⟩⟩,⟨⟨Z559,(zp true [19,59] [16] 1 0 (by decide)),Z559,Z559⟩,⟨Z1423,(R (zp true [14,22,28] [] 0 0 (by decide)) u87 87),Z1423,Z1423⟩,⟨(R u45 Z2312 45),(zp false [9,20] [40] 1 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 Z3271 64),(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u94 94),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨Z822,(zp true [31,47] [16] 1 0 (by decide)),Z822,Z822⟩,⟨(R Z1619 u87 87),(zp true [19,31,38] [] 0 0 (by decide)),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3524,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z3524,Z3524⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 51 5 (by decide)),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨(R Z1089 u87 87),(zp true [11,28,59] [] 0 0 (by decide)),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u38 Z1962 38),(R (zp true [22,41,62] [] 0 0 (by decide)) u87 87),(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨(R u126 Z2778 126),(zp false [5,17,30] [] 0 0 (by decide)),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u72 Z384 72),(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R Z1275 u26 26),(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨bk43.2.1.1.2.1.2,(zp true [35,47,59] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R u64 Z3053 64),(R (zp false [6,27,54] [] 0 0 (by decide)) u92 92),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R Z614 u92 92),(zp true [21,47] [16] 1 0 (by decide)),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1490,(zp true [14,28,59] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨Z2329,(R (zp false [15,39] [40] 0 0 (by decide)) u16 16),Z2329,Z2329⟩,⟨Z3353,(zp false [17,20,30] [] 0 0 (by decide)),Z3353,Z3353⟩⟩,⟨⟨(R Z908 u26 26),(zp true [41,47] [16] 1 0 (by decide)),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R Z1646 u16 16),(R (zp true [21,22,26] [] 0 0 (by decide)) u87 87),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3578,(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(zb 59 1 (by decide)),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1106,(zp true [11,41,47] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z2038,(zp true [26,35,62] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨(R u120 Z2869 120),(zp false [5,20,57] [] 0 0 (by decide)),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z429,(zp true [14,21] [16] 1 0 (by decide)),Z429,Z429⟩,⟨(R u90 Z1343 90),(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2242,(zp false [3,20] [40] 1 0 (by decide)),Z2242,Z2242⟩,⟨(R (R Z3104 u92 92) u128 128),(R (zp false [9,23,39] [] 0 0 (by decide)) u88 88),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z677,(R (zp true [22,59] [32] 0 1 (by decide)) u87 87),Z677,Z677⟩,⟨(R (R Z1545 u26 26) u62 62),(zp true [14,41,59] [] 0 0 (by decide)),(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [18,54] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3432,(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),Z3432,Z3432⟩⟩,⟨⟨Z972,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z972,Z972⟩,⟨(R Z1779 u102 102),(zp true [21,28,38] [] 0 0 (by decide)),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨bk113.2.1.1.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,⟨Z3618,(R (R (R (zp false [23,27,29] [] 0 0 (by decide)) u88 88) u92 92) u94 94),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 39 5 (by decide)),(R (zp false [23,39,57] [] 0 0 (by decide)) u88 88),bk65.1.1.2.2.1.2⟩,⟨Z1002,(zp true [11,19,41] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1850,(zp true [21,41,47] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨(R u120 Z2672 120),(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zp true [11,21] [16] 1 0 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1151,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),Z1151,Z1151⟩,⟨(R u72 Z2093 72),(zp true [28,38,41] [] 0 0 (by decide)),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨(R u126 Z2973 126),(zp false [5,30,51] [] 0 0 (by decide)),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(zp true [14,62] [32] 0 1 (by decide)),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨Z1404,(zp true [14,19,62] [] 0 0 (by decide)),Z1404,Z1404⟩,⟨bk107.2.2.1.1.1,(R (zp false [5,29] [46] 0 1 (by decide)) u94 94),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u88 88) u92 92),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z773,(zp true [28,47] [16] 1 0 (by decide)),Z773,Z773⟩,⟨Z1591,(R (zp true [19,22,59] [] 0 0 (by decide)) u87 87),Z1591,Z1591⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [23,53] [40] 1 0 (by decide)) u88 88),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3493,(R (R (zp false [18,23,29] [] 0 0 (by decide)) u88 88) u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 47 2 (by decide)),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),bk65.1.2.1.1.2.2⟩,⟨(R (R Z1041 u88 88) u92 92),(R (zp true [11,22,47] [] 0 0 (by decide)) u87 87),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1888,(R (zp true [22,31,35] [] 0 0 (by decide)) u87 87),Z1888,Z1888⟩,⟨bk113.2.2.1.2.2.1,(zp false [5,9,17] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z320,(zp true [11,59] [16] 1 0 (by decide)),Z320,Z320⟩,⟨Z1174,(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),Z1174,Z1174⟩,⟨Z2203,(zp true [31,38,59] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z573,(R (zp true [21,22] [32] 0 1 (by decide)) u87 87),Z573,Z573⟩,⟨Z1433,(R (zp true [14,22,47] [] 0 0 (by decide)) u87 87),Z1433,Z1433⟩,⟨bk109.2.1.1.1.1,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3317,(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [31,62] [16] 1 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R Z1623 u87 87),(zp true [19,31,62] [] 0 0 (by decide)),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨bk49.1.2.2.2.1,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3540,(R (R (zp false [20,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z3540,Z3540⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 53 4 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R Z1094 u87 87),(zp true [11,31,41] [] 0 0 (by decide)),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u38 Z1967 38),(zp true [26,28,31] [] 0 0 (by decide)),(R u38 Z1967 38),(R u38 Z1967 38)⟩,⟨(R Z2810 u56 56),(zp false [5,17,53] [] 0 0 (by decide)),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u72 Z392 72),(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1280,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1280,Z1280⟩,⟨bk107.1.2.2.2.1.2,(zp true [38,41,59] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R u64 Z3063 64),(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z618,(zp true [21,62] [16] 1 0 (by decide)),Z618,Z618⟩,⟨(R Z1513 u94 94),(zp true [14,31,47] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 (R u38 Z2334 38) 45),(R (zp false [17,23] [40] 1 0 (by decide)) u88 88),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,⟨Z3373,(zp false [17,20,53] [] 0 0 (by decide)),Z3373,Z3373⟩⟩,⟨⟨(R u90 Z924 90),(zp true [41,62] [16] 1 0 (by decide)),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(R (zp true [21,22,47] [] 0 0 (by decide)) u87 87),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨Z2574,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z2574,Z2574⟩,⟨Z3586,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),(zb 59 5 (by decide)),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1110,(zp true [11,47,62] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z2046,(zp true [26,38,62] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (zp false [5,23,33] [] 0 0 (by decide)) u88 88),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z455,(zp true [14,26] [32] 0 1 (by decide)),Z455,Z455⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨bk43.2.1.2.1.1,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R u126 bk109.2.2.2.1.2.2 126),(zp false [9,33,39] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.2.2 126),(R u126 bk109.2.2.2.1.2.2 126)⟩⟩,⟨⟨(R Z694 u16 16),(zp true [26,31] [16] 1 0 (by decide)),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1575,(zp true [14,59,62] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨Z2474,(zp false [20,24] [40] 1 0 (by decide)),Z2474,Z2474⟩,⟨Z3437,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z3437,Z3437⟩⟩,⟨⟨(R Z985 u87 87),(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1784,(zp true [21,28,62] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨Z2628,(zp false [3,20,33] [] 0 0 (by decide)),Z2628,Z2628⟩,⟨Z3651,(R (R (zp false [23,27,51] [] 0 0 (by decide)) u88 88) u92 92),Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
