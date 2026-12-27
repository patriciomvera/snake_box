import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s20668 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008893184392282140) (lf 57349) (lf 57349)) (node (lf 24741897609229) (lf 1099005866588143720) (lf 24741897609229) (lf 24741897609229)) (node (lf 8120901705) (lf 1062963873886077008) (lf 8120901705) (lf 8120901705)) (lf 1139548161054703804)) (node (node (lf 10403029131) (lf 10603626526) (lf 10403029131) (lf 10403029131)) (node (lf 16845873323) (lf 8707601870102859120652) (lf 16845873323) (lf 16845873323)) (lf 876645) (lf 3211569)) (node (node (lf 97317584773261) (lf 116562057658446) (lf 97317584773261) (lf 97317584773261)) (node (lf 99135754527527676485877768) (lf 846774596413046804) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16846266603) (lf 3449251)) (node (node (lf 88521357615255) (lf 1135030259721961536) (lf 88521357615255) (lf 88521357615255)) (node (lf 44535523123217) (lf 127554355527716) (lf 44535523123217) (lf 44535523123217)) (lf 1085498367919587504) (lf 1144030866671910996))) (node (node (node (lf 2483101701) (lf 983068) (lf 2483101701) (lf 2483101701)) (node (lf 130303739125901) (lf 6493893499862860808200) (lf 130303739125901) (lf 130303739125901)) (node (lf 1007643) (lf 8707908152260916215888) (lf 1007643) (lf 1007643)) (lf 9408965512754617893054)) (node (node (lf 9887652997286160605188) (lf 927828389891932190) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 69823350956087) (lf 8560081960708442816524) (lf 69823350956087) (lf 69823350956087)) (lf 1990819) (lf 3227973)) (node (node (lf 7748434236364146507923) (lf 139654889193596) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1663051) (lf 765703206855852070) (lf 1663051) (lf 1663051)) (lf 15906726061) (lf 3539327)) (node (node (lf 303139) (lf 14161084424) (lf 303139) (lf 303139)) (node (lf 16174948553) (lf 8707664936990316838954) (lf 16174948553) (lf 16174948553)) (lf 66528305913909) (lf 1143993478645252112))) (node (node (node (lf 13221798021) (lf 109955995140124) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488437388) (lf 7231916385199915925512) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 6510321749) (lf 3162383)) (node (node (lf 113810124955787) (lf 11543248940) (lf 113810124955787) (lf 113810124955787)) (node (lf 1613893) (lf 130851279847436) (lf 1613893) (lf 1613893)) (lf 15906676901) (lf 3318163)) (node (node (lf 10805764245) (lf 123151745286198) (lf 10805764245) (lf 10805764245)) (node (lf 14832771213) (lf 129754989854828) (lf 14832771213) (lf 14832771213)) (lf 140203907735783) (lf 10940039198)) (node (node (lf 11879637157) (lf 116010423418930) (lf 11879637157) (lf 11879637157)) (node (lf 102762974726248130400632900) (lf 936852088397889584) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17114783975) (lf 116557896908816))) (node (node (node (lf 9740205138888510980100) (lf 1080977167783411740) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1466419) (lf 134149546344456) (lf 1466419) (lf 1466419)) (lf 1843423) (lf 3490079)) (node (node (lf 44533509398541) (lf 13422362678) (lf 44533509398541) (lf 44533509398541)) (node (lf 15503794375) (lf 127552879132686) (lf 15503794375) (lf 15503794375)) (lf 9076870068535266164902) (lf 3195245)) (node (node (lf 10671579283) (lf 1008916274136809536) (lf 10671579283) (lf 10671579283)) (node (lf 100949364644900102929465358) (lf 93469494558756) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 62129856716849) (lf 16912769148)) (node (node (lf 1450121) (lf 116011094638640) (lf 1450121) (lf 1450121)) (node (lf 1827033) (lf 127555160834096) (lf 1827033) (lf 1827033)) (lf 2072827) (lf 1080943082922835984)))) (node (node (node (node (lf 1106053) (lf 1144001175226662940) (lf 1106053) (lf 1106053)) (node (lf 59926672416805) (lf 15839518828) (lf 59926672416805) (lf 59926672416805)) (node (lf 15101272265) (lf 1071984267280367720) (lf 15101272265) (lf 15101272265)) (lf 2089087)) (node (node (lf 11476787339) (lf 116558836432926) (lf 11476787339) (lf 11476787339)) (node (lf 12013887643) (lf 846767998806310924) (lf 12013887643) (lf 12013887643)) (lf 1925349) (lf 3359031)) (node (node (lf 114909770817673) (lf 14228062292) (lf 114909770817673) (lf 114909770817673)) (node (lf 128107132035271) (lf 104463537258516) (lf 128107132035271) (lf 128107132035271)) (lf 16040943819) (lf 3219847)) (node (node (lf 87421577519247) (lf 138546787582016) (lf 87421577519247) (lf 87421577519247)) (node (lf 62128917192777) (lf 6494019617145101828134) (lf 62128917192777) (lf 62128917192777)) (lf 1085497268139327664) (lf 711647907975233552))) (node (node (node (lf 2483200005) (lf 4295393308) (lf 2483200005) (lf 2483200005)) (node (lf 103915728511117) (lf 738678308946083848) (lf 103915728511117) (lf 103915728511117)) (node (lf 2056413) (lf 129756331606096) (lf 2056413) (lf 2056413)) (lf 3293443)) (node (node (lf 11611021453) (lf 86869472182302) (lf 11611021453) (lf 11611021453)) (node (lf 17114325151) (lf 882808890453426188) (lf 17114325151) (lf 17114325151)) (lf 7047258149) (lf 3359055)) (node (node (lf 29139004465157) (lf 109955995140148) (lf 29139004465157) (lf 29139004465157)) (node (lf 15772278987) (lf 792727003643379754) (lf 15772278987) (lf 15772278987)) (lf 139104396091565) (lf 89619861864464)) (node (node (lf 1368227) (lf 1004410478438940684) (lf 1368227) (lf 1368227)) (node (lf 16174948497) (lf 1044938479052324906) (lf 16174948497) (lf 16174948497)) (lf 1135041812513980628) (lf 711647910256951312))) (node (node (node (lf 2617319431) (lf 131948912050204) (lf 2617319431) (lf 2617319431)) (node (lf 62125695672337) (lf 96766150443016) (lf 62125695672337) (lf 62125695672337)) (lf 6241820701) (lf 3408145)) (node (node (lf 927828394321764490) (lf 139649520484396) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 14295834821) (lf 10738581518) (lf 14295834821) (lf 14295834821)) (lf 9003074085041038983332) (lf 3473761)) (node (node (lf 1237129) (lf 139646432968758) (lf 1237129) (lf 1237129)) (node (lf 15906414733) (lf 13154648132) (lf 15906414733) (lf 15906414733)) (lf 9372026984762366017742) (lf 548918)) (node (node (lf 1450151) (lf 129756533358700) (lf 1450151) (lf 1450151)) (node (lf 8117540287063797563540) (lf 12617908272) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1693419988264583256) (lf 138548129792016))) (node (node (node (lf 13490004103) (lf 116556286296092) (lf 13490004103) (lf 13490004103)) (node (lf 64324987412517) (lf 7674485122781442850828) (lf 64324987412517) (lf 64324987412517)) (lf 1843297) (lf 3227941)) (node (node (lf 79724190736521) (lf 983094) (lf 79724190736521) (lf 79724190736521)) (node (lf 8486430125394151096454) (lf 1098966279941685268) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 13282160193960349040712) (lf 3162479)) (node (node (lf 1269899) (lf 1144024264971190336) (lf 1269899) (lf 1269899)) (node (lf 131405666967695) (lf 96768029491236) (lf 131405666967695) (lf 131405666967695)) (lf 62129454063665) (lf 10939727926)) (node (node (lf 1044931881714614408) (lf 1044957720908464176) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 2023635) (lf 134152230699056) (lf 2023635) (lf 2023635)) (lf 2056435) (lf 954842293893496848)))) (node (node (node (node (lf 1597573) (lf 426012) (lf 1597573) (lf 1597573)) (node (lf 103915728511147) (lf 720652915320127496) (lf 103915728511147) (lf 103915728511147)) (node (lf 761931) (lf 15973449838) (lf 761931) (lf 761931)) (lf 14093884494345342271550)) (node (node (lf 1155085) (lf 138549069316126) (lf 1155085) (lf 1155085)) (node (lf 1126004373065187482) (lf 846770197829599244) (lf 1126004373065187482) (lf 1126004373065187482)) (lf 1925351) (lf 3350935)) (node (node (lf 7674566190327676371080) (lf 15033368672) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 128106595131529) (lf 134150351650836) (lf 128106595131529) (lf 128106595131529)) (lf 1941613) (lf 3441021)) (node (node (lf 8191210140627843104910) (lf 9371954905720602493000) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 14027448521) (lf 12617826342) (lf 14027448521) (lf 14027448521)) (lf 16577880243) (lf 79168461307920))) (node (node (node (lf 10000343173) (lf 139646432870428) (lf 10000343173) (lf 10000343173)) (node (lf 130304812884133) (lf 10738532360) (lf 130304812884133) (lf 130304812884133)) (node (lf 1728715) (lf 129757942218856) (lf 1728715) (lf 1728715)) (lf 3227913)) (node (node (lf 43432789811215) (lf 900806794946347038) (lf 43432789811215) (lf 43432789811215)) (node (lf 21475369022) (lf 1071960074803331084) (lf 21475369022) (lf 21475369022)) (lf 7852564517) (lf 3375445)) (node (node (lf 116558232961156) (lf 131948912050228) (lf 116558232961156) (lf 116558232961156)) (node (lf 14027415693) (lf 11409817642) (lf 14027415693) (lf 14027415693)) (lf 16980484269) (lf 1335324)) (node (node (lf 10773348923200854310916) (lf 14161117196) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8855446076609906933904) (lf 8707908131370195288106) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 1135041812513980628) (lf 711647914015047696))) (node (node (node (lf 13355786375) (lf 954873077803057180) (lf 13355786375) (lf 13355786375)) (node (lf 1369155862660481040) (lf 1071960074534895624) (lf 1369155862660481040) (lf 1369155862660481040)) (lf 16980386013) (lf 3391773)) (node (node (lf 9346855575561) (lf 524340) (lf 9346855575561) (lf 9346855575561)) (node (lf 14295801989) (lf 846773496498749454) (lf 14295801989) (lf 14295801989)) (lf 16040927463) (lf 3195235)) (node (node (lf 1777813) (lf 1144030862041055286) (lf 1777813) (lf 1777813)) (node (lf 1062963874826322060) (lf 15839002732) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 1144046262788341966) (lf 13423370312)) (node (node (lf 1908903) (lf 1826976) (lf 1908903) (lf 1908903)) (node (lf 974937) (lf 8707746005082144538672) (lf 974937) (lf 974937)) (lf 2056315) (lf 1134986279256490000))) (node (node (node (lf 13490069641) (lf 1135030259721961500) (lf 13490069641) (lf 13490069641)) (node (lf 11437512784544503578646) (lf 792721504743063564) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1585320401457348688) (lf 3211559)) (node (node (lf 88520417992841) (lf 13825065024) (lf 88520417992841) (lf 88520417992841)) (node (lf 57729796874309) (lf 846766899831537684) (lf 57729796874309) (lf 57729796874309)) (lf 16175145189) (lf 3441009)) (node (node (lf 1279072873654468620) (lf 1135020364117164096) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 8781650092566125297862) (lf 882808892064038948) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132507192107217) (lf 113254932701248)) (node (node (lf 10994736873683535806474) (lf 14966734898) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1630359) (lf 114361155321906) (lf 1630359) (lf 1630359)) (lf 1711436586065756252) (lf 9372080975723843518480)))) (node (node (node (node (lf 1204363) (lf 13825064988) (lf 1204363) (lf 1204363)) (node (lf 95119232770189) (lf 7231754255613330292744) (lf 95119232770189) (lf 95119232770189)) (node (lf 1007699) (lf 130854635290686) (lf 1007699) (lf 1007699)) (lf 1148555360443678942)) (node (node (lf 9887580933094851559428) (lf 900806791724957726) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16980091053) (lf 93467883945996) (lf 16980091053) (lf 16980091053)) (lf 1990891) (lf 3506497)) (node (node (lf 1204243) (lf 138554572243056) (lf 1204243) (lf 1204243)) (node (lf 8560226109437932765320) (lf 103365100175396) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 13429734148749317144620) (lf 3408255)) (node (node (lf 15100813471) (lf 9372081013107238862932) (lf 15100813471) (lf 15100813471)) (node (lf 123709085573321) (lf 7231916403891613597738) (lf 123709085573321) (lf 123709085573321)) (lf 66528306159669) (lf 1008885487810871312))) (node (node (node (lf 11074117765) (lf 116553870131228) (lf 11074117765) (lf 11074117765)) (node (lf 8707709976289488486564) (lf 6494019600652427411464) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1663131) (lf 134156257230956) (lf 1663131) (lf 1663131)) (lf 3195149)) (node (node (lf 113809185431691) (lf 1080950780041494558) (lf 113809185431691) (lf 113809185431691)) (node (lf 565315) (lf 114358605185036) (lf 565315) (lf 565315)) (lf 15638241477) (lf 3359063)) (node (node (lf 1302679) (lf 1144037459110920244) (lf 1302679) (lf 1302679)) (node (lf 14832771269) (lf 11812470832) (lf 14832771269) (lf 14832771269)) (lf 13503584177088541573222) (lf 13086752796)) (node (node (lf 1026915284114751620) (lf 14161182740) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1990867) (lf 134151828045866) (lf 1990867) (lf 1990867)) (lf 8121147495) (lf 8264916043329066860560))) (node (node (node (lf 13356032135) (lf 1135017065582231580) (lf 13356032135) (lf 13356032135)) (node (lf 16174686381) (lf 114358336749576) (lf 16174686381) (lf 16174686381)) (lf 794719) (lf 3359007)) (node (node (lf 44531361898505) (lf 983092) (lf 44531361898505) (lf 44531361898505)) (node (lf 6912811079) (lf 936852086116188174) (lf 6912811079) (lf 6912811079)) (lf 16040911047) (lf 3228009)) (node (node (lf 1777801) (lf 1144037459110920246) (lf 1777801) (lf 1777801)) (node (lf 1695823) (lf 6494019616045590200356) (lf 1695823) (lf 1695823)) (lf 62129856946257) (lf 15033983072)) (node (node (lf 15637815461) (lf 14966620196) (lf 15637815461) (lf 15637815461)) (node (lf 581655) (lf 8781587024572645507120) (lf 581655) (lf 581655)) (lf 8523833451) (lf 1143993478645465104))) (node (node (node (lf 1006739467) (lf 1144046255204073500) (lf 1006739467) (lf 1006739467)) (node (lf 12685041835) (lf 6272631652368769122316) (lf 12685041835) (lf 12685041835)) (lf 1013431976714764448) (lf 3162411)) (node (node (lf 114910844559503) (lf 983104) (lf 114910844559503) (lf 114910844559503)) (node (lf 57729796874249) (lf 8707628896098669903892) (lf 57729796874249) (lf 57729796874249)) (lf 7449976939) (lf 3252619)) (node (node (lf 10551960982613777399830) (lf 1135023662652096576) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8781650092016033906830) (lf 1098981674178215972) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 132507057856721) (lf 131954482479168)) (node (node (lf 1417261) (lf 129757338894444) (lf 1417261) (lf 1417261)) (node (lf 5973385289) (lf 936856487249707076) (lf 5973385289) (lf 5973385289)) (lf 139104664527037) (lf 86865713807388))))) (node (node (node (node (node (lf 90117) (lf 1080950779503951900) (lf 90117) (lf 90117)) (node (lf 59926403964965) (lf 15570985064) (lf 59926403964965) (lf 59926403964965)) (node (lf 15101272277) (lf 1071971073140834384) (lf 15101272277) (lf 15101272277)) (lf 1139548160517701820)) (node (node (lf 11476770955) (lf 10603642910) (lf 11476770955) (lf 11476770955)) (node (lf 12819259563) (lf 90169349013516) (lf 12819259563) (lf 12819259563)) (lf 876647) (lf 3244337)) (node (node (lf 114909770817677) (lf 123159127523406) (lf 114909770817677) (lf 114909770817677)) (node (lf 99135754527527676485861384) (lf 97866467393556) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15906726091) (lf 3506553)) (node (node (lf 88521357615247) (lf 1144037459110920256) (lf 88521357615247) (lf 88521357615247)) (node (lf 62128917192783) (lf 129753378816036) (lf 62128917192783) (lf 62128917192783)) (lf 8892402629997261095088) (lf 138549404860536))) (node (node (node (lf 4630585349) (lf 16912449564) (lf 4630585349) (lf 4630585349)) (node (lf 103915728511141) (lf 846754804398145544) (lf 103915728511141) (lf 103915728511141)) (node (lf 1827037) (lf 8781695128555888640080) (lf 1827037) (lf 1827037)) (lf 3195139)) (node (node (lf 9731940491) (lf 954849988058808350) (lf 9731940491) (lf 9731940491)) (node (lf 69823350956063) (lf 8707655913298387664908) (lf 69823350956063) (lf 69823350956063)) (lf 8929278100447367282850) (lf 3293509)) (node (node (lf 1220629) (lf 4295409716) (lf 1220629) (lf 1220629)) (node (lf 1695947) (lf 792724804620124198) (lf 1695947) (lf 1695947)) (lf 139104396091621) (lf 139651063988259)) (node (node (lf 319523) (lf 950350790235832332) (lf 319523) (lf 319523)) (node (lf 14027399313) (lf 97867943788586) (lf 14027399313) (lf 14027399313)) (lf 68727329169461) (lf 86871082516496))) (node (node (node (lf 7231862348606289805445) (lf 113254932676636) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1450033) (lf 7674638242969750470664) (lf 1450033) (lf 1450033)) (lf 8389402717) (lf 3244303)) (node (node (lf 113810124955783) (lf 123156845821996) (lf 113810124955783) (lf 113810124955783)) (node (lf 11953940559313576148996) (lf 134149814779916) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16443547845) (lf 3375457)) (node (node (lf 1237141) (lf 131948912050230) (lf 1237141) (lf 1237141)) (node (lf 15906513037) (lf 134153036365940) (lf 15906513037) (lf 15906513037)) (lf 132507192058063) (lf 13087522846)) (node (node (lf 1368229) (lf 122607493185586) (lf 1368229) (lf 1368229)) (node (lf 102762974726248130400632852) (lf 1044938479454978096) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 139654554599654) (lf 123154966773776))) (node (node (node (lf 1188989885118226438) (lf 1135020364117164060) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 16308920467) (lf 720654015100207116) (lf 16308920467) (lf 16308920467)) (lf 1827023) (lf 3522847)) (node (node (lf 44533509398537) (lf 14227767350) (lf 44533509398537) (lf 44533509398537)) (node (lf 13490512007) (lf 130851414065166) (lf 13490512007) (lf 13490512007)) (lf 1908841) (lf 3244397)) (node (node (lf 10671579275) (lf 1080973869248479296) (lf 10671579275) (lf 10671579275)) (node (lf 100949364644900102929432590) (lf 6567833613938326896676) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 62129722695761) (lf 16913031292)) (node (node (lf 1908913) (lf 950367285326413872) (lf 1908913) (lf 1908913)) (node (lf 1777863) (lf 8781713125362212110384) (lf 1777863) (lf 1777863)) (lf 17114816755) (lf 79172890787856)))) (node (node (node (node (lf 1138821) (lf 11543085084) (lf 1138821) (lf 1138821)) (node (lf 59926672416781) (lf 16376291444) (lf 59926672416781) (lf 59926672416781)) (node (lf 1843417) (lf 15570796648) (lf 1843417) (lf 1843417)) (lf 14093884496544902529118)) (node (node (lf 13624270987) (lf 123155906297886) (lf 13624270987) (lf 13624270987)) (node (lf 16845791403) (lf 8707610877302113878028) (lf 16845791403) (lf 16845791403)) (lf 1990885) (lf 3424567)) (node (node (lf 114910844559497) (lf 138552693194836) (lf 114910844559497) (lf 114910844559497)) (node (lf 128107132035269) (lf 114359142055956) (lf 128107132035269) (lf 128107132035269)) (lf 16040943787) (lf 3375485)) (node (node (lf 105014031999119) (lf 139646433427520) (lf 105014031999119) (lf 105014031999119)) (node (lf 53331750363153) (lf 8707628905994274553894) (lf 53331750363153) (lf 53331750363153)) (lf 16577896691) (lf 774698303697944592))) (node (node (node (lf 4630683653) (lf 113254932578332) (lf 4630683653) (lf 4630683653)) (node (lf 130304812916909) (lf 765699906710355976) (lf 130304812916909) (lf 130304812916909)) (node (lf 1810587) (lf 130855843250256) (lf 1810587) (lf 1810587)) (lf 3350935)) (node (node (lf 11610988677) (lf 1134993975837982750) (lf 11610988677) (lf 11610988677)) (node (lf 17047216286) (lf 936852085981970444) (lf 17047216286) (lf 17047216286)) (lf 7315693637) (lf 3440975)) (node (node (lf 46732801187861) (lf 113254932676660) (lf 46732801187861) (lf 46732801187861)) (node (lf 13893197963) (lf 882798996190953514) (lf 13893197963) (lf 13893197963)) (lf 16175177901) (lf 79169334018064)) (node (node (lf 1400995) (lf 1044951121422778380) (lf 1400995) (lf 1400995)) (node (lf 123709085524113) (lf 1062952877561839658) (lf 123709085524113) (lf 123709085524113)) (lf 138554908754148) (lf 7379409277394614468624))) (node (node (node (lf 2617368583) (lf 8053587996) (lf 2617368583) (lf 2617368583)) (node (lf 62126769446929) (lf 882808890184990728) (lf 62126769446929) (lf 62126769446929)) (lf 8389369885) (lf 3490065)) (node (node (lf 927828394321764486) (lf 900814491527741484) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 13490495621) (lf 846766899428884494) (lf 13490495621) (lf 13490495621)) (lf 7449944167) (lf 3490145)) (node (node (lf 10805747849) (lf 1144024264971190326) (lf 10805747849) (lf 10805747849)) (node (lf 15906611341) (lf 1044949473497514064) (lf 15906611341) (lf 15906611341)) (lf 1144046262788374758) (lf 1597494)) (node (node (lf 11879637129) (lf 134154579869812) (lf 11879637129) (lf 11879637129)) (node (lf 9003002018649834406036) (lf 104465416306736) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 13872496543863466164312) (lf 139647641436176))) (node (node (node (lf 13490004103) (lf 1144030862041055260) (lf 13490004103) (lf 13490004103)) (node (lf 64324987412501) (lf 78074720927756) (lf 64324987412501) (lf 64324987412501)) (lf 12986944728738600517712) (lf 3309861)) (node (node (lf 88520417992845) (lf 16912449590) (lf 88520417992845) (lf 88520417992845)) (node (lf 1646665) (lf 10738630676) (lf 1646665) (lf 1646665)) (lf 132506789404873) (lf 3244399)) (node (node (lf 1279038238836817932) (lf 954876376337989696) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 113813078204559) (lf 846774597486788644) (lf 113813078204559) (lf 113813078204559)) (lf 13577312605488242360368) (lf 109962102112320)) (node (node (lf 1342096881098178570) (lf 14161412144) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 1728663) (lf 1098981675117740082) (lf 1728663) (lf 1728663)) (lf 2056427) (lf 1008885489422041104)))) (node (node (node (node (lf 1138823) (lf 442396) (lf 1138823) (lf 1138823)) (node (lf 97318390292621) (lf 6272523563778688778248) (lf 97318390292621) (lf 97318390292621)) (node (lf 1007709) (lf 16376103028) (lf 1007709) (lf 1007709)) (lf 115457101795695841518534718)) (node (node (lf 15944059559947) (lf 139648580960286) (lf 15944059559947) (lf 15944059559947)) (node (lf 1126004373065121946) (lf 7231889365801174908940) (lf 1126004373065121946) (lf 1126004373065121946)) (lf 1990887) (lf 3375425)) (node (node (lf 7674638247921714299016) (lf 138553498501216) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 128107668971721) (lf 747687708834709540) (lf 128107668971721) (lf 128107668971721)) (lf 68727060930661) (lf 3506557)) (node (node (lf 8191210140627843072142) (lf 1080973869785677896) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15101206735) (lf 129753513033766) (lf 15101206735) (lf 15101206735)) (lf 16846315699) (lf 79169132396560))) (node (node (node (lf 11074084997) (lf 4295409692) (lf 11074084997) (lf 11074084997)) (node (lf 130303739076749) (lf 846766899026231304) (lf 130303739076749) (lf 130303739076749)) (node (lf 2056403) (lf 130857453863016) (lf 2056403) (lf 2056403)) (lf 3293449)) (node (node (lf 43432789794823) (lf 9298059819944828796958) (lf 43432789794823) (lf 43432789794823)) (node (lf 175926223028272) (lf 12617613324) (lf 175926223028272) (lf 175926223028272)) (lf 6778560549) (lf 3391829)) (node (node (lf 1237015) (lf 8053588020) (lf 1237015) (lf 1237015)) (node (lf 15906463941) (lf 103365905481776) (lf 15906463941) (lf 15906463941)) (lf 9298240007368016167084) (lf 1597468)) (node (node (lf 10773348927598900822020) (lf 14966423564) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 696403) (lf 127554758180906) (lf 696403) (lf 696403)) (lf 138554908639444) (lf 9297870661063897497616))) (node (node (node (lf 10134610055) (lf 1008916274136809500) (lf 10134610055) (lf 10134610055)) (node (lf 1369155863667154960) (lf 12617580552) (lf 1369155863667154960) (lf 1369155863667154960)) (lf 1810645) (lf 3440925)) (node (node (lf 26939175854093) (lf 14227767348) (lf 26939175854093) (lf 26939175854093)) (node (lf 8412670170696942895236) (lf 7674638246268285353998) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16577798375) (lf 3228003)) (node (node (lf 1319049) (lf 1080987063388209206) (lf 1319049) (lf 1319049)) (node (lf 1062970472298791052) (lf 15973220462) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 1144045712696983758) (lf 13826023502)) (node (node (lf 15637733513) (lf 116011094540324) (lf 15637733513) (lf 15637733513)) (node (lf 729111) (lf 107763951239216) (lf 729111) (lf 729111)) (lf 8523849851) (lf 79169132609552))) (node (node (node (lf 13490069641) (lf 1144037459110920220) (lf 13490069641) (lf 13490069641)) (node (lf 11437512784544503480342) (lf 103364831576076) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1585320401457315920) (lf 3227943)) (node (node (lf 114908697059465) (lf 14227767360) (lf 114908697059465) (lf 114908697059465)) (node (lf 44535120437257) (lf 8707601874500905631764) (lf 44535120437257) (lf 44535120437257)) (lf 15638241481) (lf 3457393)) (node (node (lf 1279072873654419468) (lf 1008922871206674496) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 8191291231262545068174) (lf 936852087592583204) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 132507192107185) (lf 123156241842240)) (node (node (lf 11611234443) (lf 116012436914256) (lf 11611234443) (lf 11611234443)) (node (lf 2023575) (lf 129754318340146) (lf 2023575) (lf 2023575)) (lf 1711436585663037532) (lf 10603446300)))) (node (node (node (node (lf 1597579) (lf 14227767324) (lf 1597579) (lf 1597579)) (node (lf 130303739125925) (lf 8707493781512778776584) (lf 130303739125925) (lf 130303739125925)) (node (lf 679963) (lf 129755526299716) (lf 679963) (lf 679963)) (lf 1148555360443547838)) (node (node (lf 9887652990688889487364) (lf 86869472083998) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16912982188) (lf 846773496364531724) (lf 16912982188) (lf 16912982188)) (lf 1925315) (lf 3522881)) (node (node (lf 10403094675) (lf 139654083887216) (lf 10403094675) (lf 10403094675)) (node (lf 8560262138234951729288) (lf 882795697656070180) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 139104396091627) (lf 3441023)) (node (node (lf 123705863954577) (lf 9372026976508780085344) (lf 123705863954577) (lf 123705863954577)) (node (lf 114912858284177) (lf 8560081977201117233194) (lf 114912858284177) (lf 114912858284177)) (lf 68727597867093) (lf 1080943082922541072))) (node (node (node (lf 13221601413) (lf 123151745204252) (lf 13221601413) (lf 13221601413)) (node (lf 8707655931444491223180) (lf 846770197561163784) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 2056347) (lf 134156391448686) (lf 2056347) (lf 2056347)) (lf 3244301)) (node (node (lf 87420906365063) (lf 9298239963929923944478) (lf 87420906365063) (lf 87420906365063)) (node (lf 1614019) (lf 8707908114877520871436) (lf 1614019) (lf 1614019)) (lf 15638241445) (lf 3408215)) (node (node (lf 1237127) (lf 109955995140150) (lf 1237127) (lf 1237127)) (node (lf 15906513093) (lf 1062947379332612146) (lf 15906513093) (lf 15906513093)) (lf 13503521126143666995278) (lf 131948911812636)) (node (node (lf 1368103) (lf 14966489108) (lf 1368103) (lf 1368103)) (node (lf 1728659) (lf 8707664940288851722288) (lf 1728659) (lf 1728659)) (lf 8121147447) (lf 9664102416))) (node (node (node (lf 1122313) (lf 1144024264971190300) (lf 1122313) (lf 1122313)) (node (lf 132503030833297) (lf 127552476479496) (lf 132503030833297) (lf 132503030833297)) (lf 778319) (lf 3408159)) (node (node (lf 44533509398543) (lf 16912449588) (lf 44533509398543) (lf 44533509398543)) (node (lf 4899528711) (lf 1044938477173276686) (lf 4899528711) (lf 4899528711)) (lf 16040911015) (lf 3309929)) (node (node (lf 972865490509791368) (lf 1144052852273938486) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 61028331806735) (lf 6567806592340562624548) (lf 61028331806735) (lf 61028331806735)) (lf 62129856946225) (lf 16107724912)) (node (node (lf 1351817) (lf 122608164356138) (lf 1351817) (lf 1351817)) (node (lf 974871) (lf 114361021104176) (lf 974871) (lf 974871)) (lf 17114833147) (lf 900799095143661584))) (node (node (node (lf 2885787659) (lf 138546787581980) (lf 2885787659) (lf 2885787659)) (node (lf 12685041819) (lf 6493992581253686394892) (lf 12685041819) (lf 12685041819)) (lf 1013431976714698912) (lf 3195179)) (node (node (lf 88520417976457) (lf 16912449600) (lf 88520417976457) (lf 88520417976457)) (node (lf 99135754527527676485877828) (lf 93468420816916) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7315742763) (lf 3375481)) (node (node (lf 10551960982613777399822) (lf 1144030862041055296) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1712209) (lf 12617809956) (lf 1712209) (lf 1712209)) (lf 132507057856689) (lf 138549404860480)) (node (node (lf 26941055131685) (lf 1728700) (lf 26941055131685) (lf 26941055131685)) (node (lf 8120901717) (lf 1044942878306795588) (lf 8120901717) (lf 8120901717)) (lf 139104664395965) (lf 900806791724777500))))) (node (node (node (node (node (lf 90119) (lf 86869471903772) (lf 90119) (lf 90119)) (node (lf 59926403964941) (lf 1099008065611399276) (lf 59926403964941) (lf 59926403964941)) (node (lf 14564368585) (lf 13960183888) (lf 14564368585) (lf 14564368585)) (lf 9335178535360133824700)) (node (node (lf 13624254603) (lf 10603724830) (lf 13624254603) (lf 13624254603)) (node (lf 12819194011) (lf 6272640659568023879692) (lf 12819194011) (lf 12819194011)) (lf 106994141370981130044981282) (lf 3309873)) (node (node (lf 114910844559501) (lf 123159530176596) (lf 114910844559501) (lf 114910844559501)) (node (lf 128106595147973) (lf 1098981673104474132) (lf 128106595147973) (lf 128106595147973)) (lf 15906726059) (lf 3539321)) (node (node (lf 105014166282395) (lf 131949449314368) (lf 105014166282395) (lf 105014166282395)) (node (lf 53331750412305) (lf 130852890460196) (lf 53331750412305) (lf 53331750412305)) (lf 1085498367919390896) (lf 139648916504696))) (node (node (node (lf 2483134469) (lf 17046683676) (lf 2483134469) (lf 2483134469)) (node (lf 97318390243469) (lf 78074452492296) (lf 97318390243469) (lf 97318390243469)) (node (lf 1810643) (lf 127557308317776) (lf 1810643) (lf 1810643)) (lf 3227907)) (node (node (lf 11610988683) (lf 1008893184392560670) (lf 11610988683) (lf 11610988683)) (node (lf 69823216672799) (lf 96766418878476) (lf 69823216672799) (lf 69823216672799)) (lf 7315726437) (lf 3342661)) (node (node (lf 29139004465171) (lf 123151745204276) (lf 29139004465171) (lf 29139004465171)) (node (lf 1925323) (lf 103365234393126) (lf 1925323) (lf 1925323)) (lf 16175177957) (lf 13087408144)) (node (node (lf 352291) (lf 1004393985764278284) (lf 352291) (lf 352291)) (node (lf 16175079633) (lf 882808892466692138) (lf 16175079633) (lf 16175079633)) (lf 139104664576213) (lf 711647909451644944))) (node (node (node (lf 1105927) (lf 116553870213148) (lf 1105927) (lf 1105927)) (node (lf 35737416605713) (lf 8560081958509419560968) (lf 35737416605713) (lf 35737416605713)) (lf 6510321693) (lf 3293455)) (node (node (lf 711647915559436422) (lf 131952938975276) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 97926681115941660810297348) (lf 738678309348737038) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16443547813) (lf 3408225)) (node (node (lf 10805764233) (lf 8053588022) (lf 10805764233) (lf 10805764233)) (node (lf 15906611397) (lf 1540256) (lf 15906611397) (lf 15906611397)) (lf 140203907735759) (lf 442403)) (node (node (lf 11208532105) (lf 14161510560) (lf 11208532105) (lf 11208532105)) (node (lf 134704470204565) (lf 1062952877964492848) (lf 134704470204565) (lf 134704470204565)) (lf 13872496543863466164312) (lf 131951059927056))) (node (node (node (lf 1188989885118226436) (lf 1008922871206674460) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 133052920774802) (lf 6493893502061884063756) (lf 133052920774802) (lf 133052920774802)) (lf 2089183) (lf 3178789)) (node (node (lf 10035389090457605750796) (lf 15033172022) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 15503843527) (lf 134149948997646) (lf 15503843527) (lf 15503843527)) (lf 66528037642313) (lf 3309933)) (node (node (lf 1302683) (lf 109959216431168) (lf 1302683) (lf 1302683)) (node (lf 100949364644899552838074382) (lf 846773497975144484) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 62129722695729) (lf 17047249022)) (node (node (lf 15637815433) (lf 950373882396278832) (lf 15637815433) (lf 15637815433)) (node (lf 2023641) (lf 129754184122416) (lf 2023641) (lf 2023641)) (lf 17114816747) (lf 1134986279256588304)))) (node (node (node (node (lf 1204357) (lf 900814488306286620) (lf 1204357) (lf 1204357)) (node (lf 59926403915789) (lf 16376389748) (lf 59926403915789) (lf 59926403915789)) (node (lf 1777865) (lf 1071986466303623276) (lf 1777865) (lf 1777865)) (lf 14093884496544902398014)) (node (node (lf 11476885643) (lf 131951999451166) (lf 11476885643) (lf 11476885643)) (node (lf 855787295240175770) (lf 91268860657676) (lf 855787295240175770) (lf 855787295240175770)) (lf 1876163) (lf 3506487)) (node (node (lf 114910844690577) (lf 139652204838996) (lf 114910844690577) (lf 114910844690577)) (node (lf 114912455598217) (lf 129752305074196) (lf 114912455598217) (lf 114912455598217)) (lf 16846250155) (lf 3391869)) (node (node (lf 8191075032088930599054) (lf 1144052852273938496) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 62127843385361) (lf 8707655927592038826022) (lf 62127843385361) (lf 62127843385361)) (lf 16846332147) (lf 9663905808))) (node (node (node (lf 4630814725) (lf 116553870114844) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577741) (lf 792721504474628104) (lf 130304007577741) (lf 130304007577741)) (node (lf 1827019) (lf 134154378182736) (lf 1827019) (lf 1827019)) (lf 3178761)) (node (node (lf 774698310208405636) (lf 1144001175226941470) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 175926223028272) (lf 1044938477039058956) (lf 175926223028272) (lf 175926223028272)) (lf 7315693605) (lf 3457359)) (node (node (lf 14295408787) (lf 116553870213172) (lf 14295408787) (lf 14295408787)) (node (lf 14027415749) (lf 1044928582776586282) (lf 14027415749) (lf 14027415749)) (lf 16980484325) (lf 107212047908880)) (node (node (lf 1466531) (lf 1044957718492545036) (lf 1466531) (lf 1466531)) (node (lf 132505178546321) (lf 12617859114) (lf 132505178546321) (lf 132505178546321)) (lf 138554908754132) (lf 7600770206279531741200))) (node (node (node (lf 9597689991) (lf 139646432968732) (lf 9597689991) (lf 9597689991)) (node (lf 1369129474381414416) (lf 936852085713534984) (lf 1369129474381414416) (lf 1369129474381414416)) (lf 15101305045) (lf 3522833)) (node (node (lf 927828394254614662) (lf 9371954890327439704108) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 117111478853765) (lf 846767998940528654) (lf 117111478853765) (lf 117111478853765)) (lf 7047274535) (lf 3514795)) (node (node (lf 1319061) (lf 1008922871206674486) (lf 1319061) (lf 1319061)) (node (lf 1062970472298791108) (lf 13959954512) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 1080995317913796814) (lf 1335360)) (node (node (lf 15637815463) (lf 1310803) (lf 15637815463) (lf 15637815463)) (node (lf 9003002017000365523092) (lf 7674728336952530599984) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1693419988264484952) (lf 79169132593168))) (node (node (node (lf 9731907717) (lf 1080987063388209180) (lf 9731907717) (lf 9731907717)) (node (lf 64324987297813) (lf 81373255860236) (lf 64324987297813) (lf 64324987297813)) (lf 12986944728738600517712) (lf 3326245)) (node (node (lf 97316511015053) (lf 17046683702) (lf 97316511015053) (lf 97316511015053)) (node (lf 44535120453701) (lf 6272631656766815633428) (lf 44535120453701) (lf 44535120453701)) (lf 16175145191) (lf 3342703)) (node (node (lf 10478164980977407000588) (lf 1008919572671742016) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 131405532717199) (lf 8707664933691781955620) (lf 131405532717199) (lf 131405532717199)) (lf 13577312604388730732592) (lf 113254932676643)) (node (node (lf 1342130966025822242) (lf 14966718512) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 1827015) (lf 12617924658) (lf 1827015) (lf 1827015)) (lf 2072701) (lf 9298239956233342550032)))) (node (node (node (node (lf 1204359) (lf 524316) (lf 1204359) (lf 1204359)) (node (lf 130304007577771) (lf 6493884492663606050824) (lf 130304007577771) (lf 130304007577771)) (node (lf 761883) (lf 107764890763326) (lf 761883) (lf 761883)) (lf 140204578824383)) (node (node (lf 24740957921293) (lf 86865042898974) (lf 24740957921293) (lf 24740957921293)) (node (lf 1126003272882405530) (lf 8560054939110678544396) (lf 1126003272882405530) (lf 1126003272882405530)) (lf 1892547) (lf 3408193)) (node (node (lf 7674638256168252850312) (lf 139653010145376) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8560262142083443769540) (lf 765702107344224292) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 68727060930605) (lf 3359103)) (node (node (lf 8191210140077751713934) (lf 9372081006510169096264) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16174948559) (lf 6567833617236861780010) (lf 16174948559) (lf 16174948559)) (lf 2007157) (lf 900799095143366672))) (node (node (node (lf 13221568645) (lf 109955995058204) (lf 13221568645) (lf 13221568645)) (node (lf 130304812884109) (lf 7231862342004387381256) (lf 130304812884109) (lf 130304812884109)) (node (lf 1728667) (lf 134155988795496) (lf 1728667) (lf 1728667)) (lf 3326217)) (node (node (lf 9961593089371192508422) (lf 9371846796239801221150) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 175926223028272) (lf 8707745985290935238668) (lf 175926223028272) (lf 175926223028272)) (lf 15906709733) (lf 3424597)) (node (node (lf 3691241495) (lf 138546787123252) (lf 3691241495) (lf 3691241495)) (node (lf 13624713357) (lf 882802294725836848) (lf 13624713357) (lf 13624713357)) (lf 1957999) (lf 3624165404)) (node (node (lf 88255274414894044026257412) (lf 116009215361044) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1745107) (lf 129753781469226) (lf 1745107) (lf 1745107)) (lf 2023543) (lf 9371657637358869921808))) (node (node (node (lf 11208351879) (lf 1080973869248479260) (lf 11208351879) (lf 11208351879)) (node (lf 11216124835161333661712) (lf 104462731952136) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 16980353237) (lf 3490077)) (node (node (lf 44531361898509) (lf 15033172020) (lf 44531361898509) (lf 44531361898509)) (node (lf 1630279) (lf 96766553096206) (lf 1630279) (lf 1630279)) (lf 15638257863) (lf 3309923)) (node (node (lf 14563942537) (lf 123153356161078) (lf 14563942537) (lf 14563942537)) (node (lf 1062970471896088716) (lf 16375873652) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 1974385) (lf 14228676692)) (node (node (lf 1450149) (lf 122608164306980) (lf 1450149) (lf 1450149)) (node (lf 778263) (lf 8560226095687728234544) (lf 778263) (lf 778263)) (lf 8389615731) (lf 1008885487811084304))) (node (node (node (lf 1646729) (lf 131949449314332) (lf 1646729) (lf 1646729)) (node (lf 12819341491) (lf 1062937482385784844) (lf 12819341491) (lf 12819341491)) (lf 1013431976714764496) (lf 3309863)) (node (node (lf 97317584773263) (lf 15033172032) (lf 97317584773263) (lf 97317584773263)) (node (lf 57730333745221) (lf 90169885884436) (lf 57730333745221) (lf 57730333745221)) (lf 16175145161) (lf 3482023)) (node (node (lf 1302559) (lf 1080980466318344256) (lf 1302559) (lf 1302559)) (node (lf 8781650092566125297806) (lf 1044938478649671716) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 132507192074449) (lf 131952334995520)) (node (node (lf 15772000427) (lf 122609506680912) (lf 15772000427) (lf 15772000427)) (node (lf 9076798002143725928598) (lf 130853829984306) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 139105067245757) (lf 86864908501020)))) (node (node (node (node (lf 7158066364012550996100) (lf 15033171996) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460059277) (lf 76974940848136) (lf 103915460059277) (lf 103915460059277)) (node (lf 1007691) (lf 130855037943876) (lf 1007691) (lf 1007691)) (lf 1148555359906676926)) (node (node (lf 9887652997286160605194) (lf 86869472100382) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1564735) (lf 7231916387398939181068) (lf 1564735) (lf 1564735)) (lf 1925283) (lf 3547567)) (node (node (lf 12013707411) (lf 16912449656) (lf 12013707411) (lf 12013707411)) (node (lf 8560262142083443769480) (lf 1062939682751217700) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16175177963) (lf 3473791)) (node (node (lf 15100813457) (lf 9372081019704308629600) (lf 15100813457) (lf 15100813457)) (node (lf 132505178595473) (lf 8707655929791062081578) (lf 132505178595473) (lf 132505178595473)) (lf 68727597867061) (lf 79172890492944))) (node (node (node (lf 11074183301) (lf 8053506076) (lf 11074183301) (lf 11074183301)) (node (lf 8707709976289488486540) (lf 8707628889501600137224) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 9224371956932425629850) (lf 3293453)) (node (node (lf 113809185431687) (lf 9372026940224896368670) (lf 113809185431687) (lf 113809185431687)) (node (lf 1630403) (lf 127552744914956) (lf 1630403) (lf 1630403)) (lf 16443613413) (lf 3424599)) (node (node (lf 10671546515) (lf 113254932676662) (lf 10671546515) (lf 10671546515)) (node (lf 14027366541) (lf 11946688562) (lf 14027366541) (lf 14027366541)) (lf 140203907735787) (lf 131948912074780)) (node (node (lf 1324114368157466630) (lf 116009483894820) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1744981) (lf 97868346441776) (lf 1744981) (lf 1744981)) (lf 8523800631) (lf 9664118800))) (node (node (node (lf 1188959098322862084) (lf 954876376337989660) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 16174686353) (lf 129751499767816) (lf 16174686353) (lf 16174686353)) (lf 1040479) (lf 3440927)) (node (node (lf 26939175837705) (lf 17046683700) (lf 26939175837705) (lf 26939175837705)) (node (lf 6912860231) (lf 1062952875682791438) (lf 6912860231) (lf 6912860231)) (lf 16577781927) (lf 3342697)) (node (node (lf 1269787) (lf 927851479636181056) (lf 1269787) (lf 1269787)) (node (lf 100949364644900102929465414) (lf 846770199440212004) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 62129856913489) (lf 1335416)) (node (node (lf 1908901) (lf 14161362986) (lf 1908901) (lf 1908901)) (node (lf 103367511432038938879508502) (lf 8707908134668730171440) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16980599027) (lf 927820693310537744))) (node (node (node (lf 2885804043) (lf 1144052852273938460) (lf 2885804043) (lf 2885804043)) (node (lf 16845873331) (lf 846766899294666764) (lf 16845873331) (lf 16845873331)) (lf 1013431976446263456) (lf 3244331)) (node (node (lf 97316510998665) (lf 17046683712) (lf 97316510998665) (lf 97316510998665)) (node (lf 99135164195684672269221896) (lf 8707655917696434176020) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 7449960491) (lf 3408249)) (node (node (lf 10551960982613777367054) (lf 1080987063388209216) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 53331750412361) (lf 104464611000356) (lf 53331750412361) (lf 53331750412361)) (lf 132507057660081) (lf 139648916504640)) (node (node (lf 26941055131661) (lf 1827004) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510288969) (lf 13154877508) (lf 6510288969) (lf 6510288969)) (lf 139104127525053) (lf 927828389891653660))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1134993975837704220) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055082509) (lf 15839420524) (lf 26941055082509) (lf 26941055082509)) (node (lf 1777877) (lf 1062977068025610344) (lf 1777877) (lf 1777877)) (lf 1139544861982818492)) (node (node (lf 10403045515) (lf 109961766567966) (lf 10403045515) (lf 10403045515)) (node (lf 16845889707) (lf 6494001588452941152268) (lf 16845889707) (lf 16845889707)) (lf 1892581) (lf 3522869)) (node (node (lf 97317584773257) (lf 131955623329876) (lf 97317584773257) (lf 97317584773257)) (node (lf 110514274869385) (lf 12617678868) (lf 110514274869385) (lf 110514274869385)) (lf 16846282987) (lf 3187075)) (node (node (lf 105014166282383) (lf 1135039055815114816) (lf 105014166282383) (lf 105014166282383)) (node (lf 62127843434513) (lf 134151425392676) (lf 62127843434513) (lf 62127843434513)) (lf 1085498367650955440) (lf 1144052856904466556))) (node (node (node (lf 4630618117) (lf 3624304668) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577765) (lf 81372987424776) (lf 130304007577765) (lf 130304007577765)) (node (lf 1810635) (lf 8781713142954398154832) (lf 1810635) (lf 1810635)) (lf 3252619)) (node (node (lf 9731940485) (lf 1080950779504230430) (lf 9731940485) (lf 9731940485)) (node (lf 1432213954964668446) (lf 97865930522636) (lf 1432213954964668446) (lf 1432213954964668446)) (lf 7047258181) (lf 3424585)) (node (node (lf 46732801122323) (lf 139646432886836) (lf 46732801122323) (lf 46732801122323)) (node (lf 1663115) (lf 11141382182) (lf 1663115) (lf 1663115)) (lf 16980517101) (lf 79169132453904)) (node (node (lf 1351843) (lf 950367282910494732) (lf 1351843) (lf 1351843)) (node (lf 15101206673) (lf 936852087995236394) (lf 15101206673) (lf 15101206673)) (lf 139104664461525) (lf 711647909585862672))) (node (node (node (lf 1006706695) (lf 123151745286172) (lf 1006706695) (lf 1006706695)) (node (lf 62126769446957) (lf 8707655911099364409352) (lf 62126769446957) (lf 62126769446957)) (lf 8389369941) (lf 3375377)) (node (node (lf 927820697673220230) (lf 11543707692) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11953940565910645915652) (lf 792721504877281294) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 15369543845) (lf 3440993)) (node (node (lf 1319063) (lf 138546787123254) (lf 1319063) (lf 1319063)) (node (lf 14832672909) (lf 12751994942) (lf 14832672909) (lf 14832672909)) (lf 140203773485263) (lf 1335350)) (node (node (lf 15637733541) (lf 14966816928) (lf 15637733541) (lf 15637733541)) (node (lf 9003002018649834406084) (lf 1071960077219250224) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1693419988264583272) (lf 9664659472))) (node (node (node (lf 1122439) (lf 1080980466318344220) (lf 1122439) (lf 1122439)) (node (lf 29140480991253) (lf 846754804666581004) (lf 29140480991253) (lf 29140480991253)) (lf 1826975) (lf 3195173)) (node (node (lf 10035389090457605734408) (lf 16107044918) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 13893165191) (lf 1062937482922655764) (lf 13893165191) (lf 13893165191)) (lf 13282196226605860044900) (lf 3342701)) (node (node (lf 1269907) (lf 1135017065582231616) (lf 1269907) (lf 1269907)) (node (lf 114912858267791) (lf 8707655926492527198244) (lf 114912858267791) (lf 114912858267791)) (lf 62129722499121) (lf 10939269174)) (node (node (lf 1908873) (lf 1044951123838697520) (lf 1908873) (lf 1908873)) (node (lf 1728711) (lf 130853695766576) (lf 1728711) (lf 1728711)) (lf 2089211) (lf 1143993478645547024)))) (node (node (node (node (lf 1335429) (lf 1080958476085461020) (lf 1335429) (lf 1335429)) (node (lf 97318390292645) (lf 5239505895649074839560) (lf 97318390292645) (lf 97318390292645)) (node (lf 761939) (lf 15839232108) (lf 761939) (lf 761939)) (lf 14093884496544365527102)) (node (node (lf 13624500363) (lf 10604183582) (lf 13624500363) (lf 13624500363)) (node (lf 1126004373065187498) (lf 6494019602851450667020) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 1876131) (lf 3244351)) (node (node (lf 6493974569610265067656) (lf 131956428636256) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 128107668906181) (lf 130851816718356) (lf 128107668906181) (lf 128107668906181)) (lf 15772246187) (lf 3416479)) (node (node (lf 8191210140627843104918) (lf 9371873840927309676616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 62128917192721) (lf 882808892198256678) (lf 62128917192721) (lf 62128917192721)) (lf 16443662515) (lf 79168327090192))) (node (node (node (lf 9463472261) (lf 131948911951900) (lf 9463472261) (lf 9463472261)) (node (lf 103915460010125) (lf 103364831543304) (lf 103915460010125) (lf 103915460010125)) (node (lf 1826971) (lf 8781713156148537688168) (lf 1826971) (lf 1826971)) (lf 3211529)) (node (node (lf 1171471) (lf 8855337962174994251806) (lf 1171471) (lf 1171471)) (node (lf 175926223028272) (lf 1062952875548573708) (lf 175926223028272) (lf 175926223028272)) (lf 7852564549) (lf 3539279)) (node (node (lf 14295408773) (lf 123151745286196) (lf 14295408773) (lf 14295408773)) (node (lf 15906513099) (lf 1062942981286101034) (lf 15906513099) (lf 15906513099)) (lf 15906676909) (lf 1144021517400522768)) (node (node (lf 10773132750418740527108) (lf 1098994316951322636) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 132506252353681) (lf 8707746001783609655338) (lf 132506252353681) (lf 132506252353681)) (lf 134706416615636) (lf 8855148803294062952464))) (node (node (node (lf 11208302727) (lf 927851479636181020) (lf 11208302727) (lf 11208302727)) (node (lf 1369155863667154988) (lf 1044938476770623496) (lf 1369155863667154988) (lf 1369155863667154988)) (lf 1843421) (lf 3375389)) (node (node (lf 1187857) (lf 442420) (lf 1187857) (lf 1187857)) (node (lf 15369674949) (lf 846770197963816974) (lf 15369674949) (lf 15369674949)) (lf 7449927719) (lf 3539297)) (node (node (lf 1220745) (lf 1080980466318344246) (lf 1220745) (lf 1220745)) (node (lf 990906280788394124) (lf 15570567272) (lf 990906280788394124) (lf 990906280788394124)) (lf 1144046262788374734) (lf 1597504)) (node (node (lf 1368201) (lf 1728672) (lf 1368201) (lf 1368201)) (node (lf 729159) (lf 8560172052492199690288) (lf 729159) (lf 729159)) (lf 1693419988130267224) (lf 79172890689552))) (node (node (node (lf 1187977) (lf 123153356161052) (lf 1187977) (lf 1187977)) (node (lf 1387172460461703188) (lf 738678309214519308) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 1585320401457348696) (lf 3162407)) (node (node (lf 114908697059469) (lf 13422362688) (lf 114908697059469) (lf 114908697059469)) (node (lf 57729796874311) (lf 6493992585651732906004) (lf 57729796874311) (lf 57729796874311)) (lf 15638257865) (lf 3375473)) (node (node (lf 1279072873654468628) (lf 1080977167783411776) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 131405532684431) (lf 97867541135396) (lf 131405532684431) (lf 131405532684431)) (lf 132507192107241) (lf 113260637044800)) (node (node (lf 10994736873683535806474) (lf 14161428530) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 2023623) (lf 104465550524466) (lf 2023623) (lf 2023623)) (lf 1711436586065756268) (lf 1134986279257047056)))) (node (node (node (node (lf 1597575) (lf 13422362652) (lf 1597575) (lf 1597575)) (node (lf 103915460059301) (lf 846753704886501384) (lf 103915460059301) (lf 103915460059301)) (node (lf 680011) (lf 114361960628286) (lf 680011) (lf 680011)) (lf 140204310388927)) (node (node (lf 80999653353768227677749252) (lf 86865713987614) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1126004372394033306) (lf 8707628891700623392780) (lf 1126004372394033306) (lf 1126004372394033306)) (lf 1892515) (lf 3440961)) (node (node (lf 7674638256168252833928) (lf 16107110512) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7969930299079227113608) (lf 792723705108496420) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 13429788193594314408036) (lf 3383707)) (node (node (lf 10805829777) (lf 1135020364117508174) (lf 10805829777) (lf 10805829777)) (node (lf 14027448465) (lf 846773498377797674) (lf 14027448465) (lf 14027448465)) (lf 68727597867123) (lf 927820693310242832))) (node (node (node (lf 10000375941) (lf 113254932594716) (lf 10000375941) (lf 10000375941)) (node (lf 6936768500368374268044) (lf 90169080578056) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 2056395) (lf 130857722298476) (lf 2056395) (lf 2056395)) (lf 3178765)) (node (node (lf 87420906365067) (lf 1008893186003435550) (lf 87420906365067) (lf 87420906365067)) (node (lf 21475369008) (lf 107761535320076) (lf 21475369008) (lf 21475369008)) (lf 16443580645) (lf 3539285)) (node (node (lf 1237139) (lf 139646432968756) (lf 1237139) (lf 1237139)) (node (lf 15906463885) (lf 1044931881311469616) (lf 15906463885) (lf 15906463885)) (lf 69826572574799) (lf 10939269148)) (node (node (lf 15369347237) (lf 122606285127700) (lf 15369347237) (lf 15369347237)) (node (lf 1728707) (lf 130853293113386) (lf 1728707) (lf 1728707)) (lf 8523817079) (lf 7600833256674315042832))) (node (node (node (lf 13355835527) (lf 109959216431132) (lf 13355835527) (lf 13355835527)) (node (lf 11879686289) (lf 107761266884616) (lf 11879686289) (lf 11879686289)) (lf 2072797) (lf 3522845)) (node (node (lf 26939175854089) (lf 16107044916) (lf 26939175854089) (lf 26939175854089)) (node (lf 5302198343) (lf 882808890587643918) (lf 5302198343) (lf 5302198343)) (lf 16577847527) (lf 3211625)) (node (node (lf 1777825) (lf 1135030259721961526) (lf 1777825) (lf 1777825)) (node (lf 1062970472298741900) (lf 846768000416923684) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 62129856946281) (lf 15033720928)) (node (node (lf 11879620745) (lf 14161313828) (lf 11879620745) (lf 11879620745)) (node (lf 974919) (lf 8707800048277673082928) (lf 974919) (lf 974919)) (lf 8389615723) (lf 1134986279256506384))) (node (node (node (lf 1138699) (lf 1135039055815114780) (lf 1138699) (lf 1138699)) (node (lf 12819341483) (lf 10738565132) (lf 12819341483) (lf 12819341483)) (lf 8302034753247350751392) (lf 3326247)) (node (node (lf 114909770817679) (lf 16107044928) (lf 114909770817679) (lf 114909770817679)) (node (lf 57729259970569) (lf 6494019607249497178132) (lf 57729259970569) (lf 57729259970569)) (lf 1080992019110461640) (lf 3506545)) (node (node (lf 10551960965571011592206) (lf 116556286296128) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8781650092566125265038) (lf 1062952877159186468) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 132507191877809) (lf 131948912074816)) (node (node (lf 1053936882281627786) (lf 129756533588076) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 6510288981) (lf 134152364916786) (lf 6510288981) (lf 6510288981)) (lf 139105067180221) (lf 86865042718748)))) (node (node (node (node (lf 872488965) (lf 16107044892) (lf 872488965) (lf 872488965)) (node (lf 130304812884139) (lf 720654014831771656) (lf 130304812884139) (lf 130304812884139)) (node (lf 614427) (lf 134153572876356) (lf 614427) (lf 614427)) (lf 1148553160883421374)) (node (node (lf 9887652997285959254020) (lf 900806791725056030) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 35738356211743) (lf 7674638245168773726220) (lf 35738356211743) (lf 35738356211743)) (lf 1990851) (lf 3195205)) (node (node (lf 12013723795) (lf 17046683768) (lf 12013723795) (lf 12013723795)) (node (lf 8560262142083443753096) (lf 11007164452) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16980484331) (lf 3506559)) (node (node (lf 123156108132496) (lf 1098994316682887176) (lf 123156108132496) (lf 123156108132496)) (node (lf 15101206729) (lf 96768432144426) (lf 15101206729) (lf 15101206729)) (lf 66528306044981) (lf 1134986279256293392))) (node (node (node (lf 13221666949) (lf 138546787041308) (lf 13221666949) (lf 13221666949)) (node (lf 8707709974640019669132) (lf 846773496096096264) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1810525) (lf 3326221)) (node (node (lf 113810124972175) (lf 11543167020) (lf 113810124972175) (lf 113810124972175)) (node (lf 1663171) (lf 129751768203276) (lf 1663171) (lf 1663171)) (lf 15906676933) (lf 3490135)) (node (node (lf 10671546503) (lf 116553870213174) (lf 10671546503) (lf 10671546503)) (node (lf 15906611409) (lf 127555966599272) (lf 15906611409) (lf 15906611409)) (lf 132507192090831) (lf 139651063988252)) (node (node (lf 126455045701766) (lf 122606553661476) (lf 126455045701766) (lf 126455045701766)) (node (lf 64327135043605) (lf 882808892869345328) (lf 64327135043605) (lf 64327135043605)) (lf 17114783987) (lf 9664200720))) (node (node (node (lf 9740205138888510980100) (lf 1008919572671741980) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 131953275011216) (lf 130851011411976) (lf 131953275011216) (lf 131953275011216)) (lf 778271) (lf 3473695)) (node (node (lf 44531361882121) (lf 524342) (lf 44531361882121) (lf 44531361882121)) (node (lf 13893181639) (lf 12617629710) (lf 13893181639) (lf 13893181639)) (lf 15503777959) (lf 3178861)) (node (node (lf 2080612379) (lf 954873077803057216) (lf 2080612379) (lf 2080612379)) (node (lf 100948774286038799349235726) (lf 8707628904894762926116) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 62129856913457) (lf 1597560)) (node (node (lf 15637717129) (lf 14966669354) (lf 15637717129) (lf 15637717129)) (node (lf 1777875) (lf 8781695110963702595632) (lf 1777875) (lf 1777875)) (lf 16980599019) (lf 1008885487811166224))) (node (node (node (lf 9597722763) (lf 94568603549726) (lf 9597722763) (lf 9597722763)) (node (lf 12684976283) (lf 7231862344203410636812) (lf 12684976283) (lf 12684976283)) (lf 843877) (lf 3178801)) (node (node (lf 114908697043081) (lf 123158724870216) (lf 114908697043081) (lf 114908697043081)) (node (lf 99135754491495030974873608) (lf 96766955749396) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 16040960235) (lf 3424633)) (node (node (lf 86441664369572064459407374) (lf 123153356161088) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 62127843434569) (lf 114360215797796) (lf 62127843434569) (lf 62127843434569)) (lf 1085498367919587536) (lf 139651063988288)) (node (node (lf 59926672416811) (lf 14966882372) (lf 59926672416811) (lf 59926672416811)) (node (lf 8120967257) (lf 1044949475376562256) (lf 8120967257) (lf 8120967257)) (lf 1139548161054703836) (lf 954849988058529820))))))
set_option maxRecDepth 524288 in
private def p20668 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36162db85d308961674387c70f0be1360e37e85c49ae30df46b84d81824634722efc5df0bba128a6bfc39706991a9e38086a68caf1a7432b47178272065c038815a8e2b1c5c22e87150c1935f62308ce4863f058418f4d7b8b7617326bcc0a7003935de0af8d4388be350a6bac3db0b9935ce328869499d71144205846119d535c616b830098e706746394541825615026b7c26b02dd18a600386c10c5132060d58c8087970ed422a83ca9adb05a46b5c327087935a6091816e9887117c1528c4287e30fc40ad464d8d3a1932354c7170d51359e01780ac9acb11446b1c4610332102c23c4c8d835632326b0c421082605ba6afc3b307f604ac2d0844907850f1e1da83c699a70ed46694d5d807602b26adc69b056d355615082b08deb11646aa46f38dea1bca6acc4570a4e17fa6abc4570bfd1b2e36586cd0d320ada6aacd0b1a65337622f8cdc8e1f1724386c70f0e19316e22e8c5a9aa734f42e44cfd88ba33f26a8c5d30b3a2cd26a7c3230879353621c83549a9704b400e4ce387fe31142d08ce29a9304ac22485a10a811c3e38786fc9a8f16742f84c5b98b605e26a2c3b30b360f0a6a1c66102f135061b480c89a7f101c68f4d3d8d661bf269dc5a10b911c662db8718966b11641ff844316691a2638b86888d731c5c35c83dc9a7316fc2e084a29a13342415a4cff884233fa1e5c40707951a6e34e869a9a6f1c74356c6f50d59316622f82a518b134d62ce85c89a670ffc222846e9a63119c1548c509a5f1004696c4e50b9911ae1fe838908d534ae1dc843c9a53113c675c3a508e9335e0b78cd719d531662e98c591885343e1fe838b08d9340638b87151a01196634986990e2e1b3432c86cb1a1e05e265fc3b5197d198e34e86629a4f113c1d384768d171c043454c5998b233fa66eccdd02f134962e98cfa9a471a4c34c87170d9a19643658179082a11ba67dc2a119f63402690c693055d341e2f285e3094519863308d070565347e1da8453079534761da83ca878f0b241e34d1b872e0c8c1a74d19896a14ca68bc09102e134560b88091021d344e1da83c69a231b343654d0f87a611ba674c14d160d15061d98ce88a7b14f42a084a299d7117432c871519d533b62258cec82c7058c05b818c9a1b3114685c2b11a131b2c683c6cd0d3134163618d038e2e1c52680c45d0b7a0a843064cf1825633c267fc45d0b7a0a943064ced854633b267ec60d19f71c5438b8cf98d260ac267bc2df063933d6387870c99e71c441e186b58e021ad2678c44919df0ecc1fb83c318d2311238cc45d0ba6336c306870d0e1e1c62676c45d0ba6336c386870f0cb61c64675c17907b61832674c3c30d6a1c04329816e99cf134430c4b358be211bc59a870c8ca31c3c3284ce588a211e2671c5c919c31b2c366870299bf0a7c6258cdd8562196438b869299b7174c2f84cd982be312c0b7865919af1c5c3274cd58272314263fc46118fd06c601681b099a7114c16483c88cdf020c64044df80c219bc383862c89bb137c26e83f499a3142c2a54ccf810602b2666c4c3078a16ca665c0ed01591b9e37386669993136c2a5435789b6142c1ab81be998f130c2d54cc589fe08fa661c05307e93306268854a83df01f40f74cbf889a0f2a65ec08903ed0b1e15c82c6997706b42c782648d471b043514cb98ce6199265bc337069610f265ac5f9053532ce171801c996301ec04f4caf8cce1b9c12741eb834207ec0f54cad807e0f1409846d98df21b62655c4ff0a65059e0b48167003918e63848638995319f43138c7c994f12642a54ca581a60932651c66f0e0e328633f824c8c47188c0034c9f898214ca0c5c18b0189327637c86e2992b325412944af857212bc1df82c6987b069c61e4607868a0ccc21e46018c0210a430346e78e121a02315c62b0dcd19ce383866e8c4f189c3394c9b89f607b2281c5010a0610f264cc4ff0a95325e1278c958cde1c1c33f4c938b1e16aa648c07b03fa07aa647c6710cf71c2433d4c8d8a0a07da645c6790c6d322615d8041098e0b4a33cc7070cf10d5e00981f686a30d5c21383508c7b1b0431e4c878c76321637c86a099071b8c334c6f90cd11b4e31386d30909320628581f698ff1134201847698fb069402581bc8fd31c5c32c40cb897e17fa064c0c90026032a3e7c7cf0fd2168c3f74c7b809213340de4c798b6e173463bc2b518eb1bfc380869698e7118420483ab08ed31c6230839306460dca1bbc46306ed0c3e041821301590c16187830507e931be285854c8a1b14340fb45e98bd617a42514c6d98ae065418fc16300390b8617082e3037d0c6618f83e3063131ae2848507087931a636286b38e1e1aca633c651166b1c3c3624b1b9636075459a4c6594de075453843d587b60f543064c6388c60b7c191839106e50dde16f837698c3179c30e4c5f88c20e7c227847498bb1784302455186460d322a7c5510922153a62dc60d18b31984366871e851f143c21e428d851e10ec1464c57827a05840ca45478a8e031a62ac4b709ed314e28f852d0945312e22f815f189531460b2818e989f0fbc1f28c4d80ea0c6a625c29f188531262ae8559180d311e037815a988b11641fb844108dd310e09a817898830204042843c987f12742448c3d807a06e253fc11d04c928d60d081b0943328d40128021143128d653f801f1469) (ReplayFast.packedGroup 6 0x39560b0843c9b7f0fec6df4d4987f6352209fc5a3123904f609f813c9ca3113c7284dfb9bf617321d5c409075611f2729c5290c0139461d3847a9c9f122c5aa4e4d8cd218ea725c4f5075a0c62722ce451c9a392c5cb4e4d83f6081c5484e4b84022a6a722cb651c8a2d72724c1fb04122eaa723c203178939160fe8a7c9c8700f4682c4c503711356209846e86271844682846c86130c4c18483f489a7135426983f4878711041e14e279c4e11b2720c4c1046606e23ecc5b70b761f623e8c5a10fa138fe2e48e3d99c211b271dc2910a1a0a3271cc221191938de20a841318b538d60fa84a29c670fec2cd84471aa538c617b8b488cf719ec3404a6394c6287c06e8ac69c5f0e3c2384de5888a3792716c29f026a11641584e21888a38843664e2b8a4e1542714c5450b59389e38a86c298d331a46af468788ae149c1a6426f87861adc343826e9c4b166c2e44e2388923114710c6c50ca2379270fccf50be1387601c80ac9c37022400e4e1986d20ec264fc505193d385e04181f69c2b310c3614e13857e10f2708cd111889383e220846c9c1b15141b8450f8a1e023c0fb4e0b807206e2704c5b70b91381e27784f30945381627f84a2890b121435182c29c07179c1484dd38162374c1b04e01816205da6fec6a50cd9182e30c861b0a6a0a746fe8362832714dc2e98d030c16183c057829d0325172e2e583c09bff1b442e64dfd8d5e198c0bd4dfb8d761c0a6eacdd502ed37e625b8c551bef124c2d54df598ce11ba6f9cd1108dd37c62c685aa9bdf01fc0564ded8da217226f5c3ef063937a616f83709bcf019c09d815a9b33194467a8d989bcb057c0b7451b8a46146a6f1c3e507e6056a6f0c527075216226efc43906a5377601d84c305a5376e16984bf06a5376602a81be8aa30e542a84d9d8b7a36726ebc6ad0d9137561ec835e9ba7107c0bb460b9a061aa42e985370c160f5c1b14dd1858216546894dc3880a115429383a119a60b246e14d539aa60f0a6e7c43706a937162e985b71b8937361548dcb8bce186a6e4c5df0879371e1ed85c89b8b14dc3054d5d80fe35726e1c34d06a20c9c6e0c037015936fe6af85a11aa5314e6298325069936f620e860a99ff10843064c438fd2340c67f8c428ddb100c3764dbb8b2a34726dcc5d31b6f16dc3054db5851610f2312c3b3063a0c6416a82c10c4a1acc1e04db382ca06526d8c0891901116e32e86ab08b536be2db860c9b0316546c04dad85be0dca6d5c327069d36a616b835e9b4f12f42994da58bee10f26d1c44508de057c36187e902ed368622085a11a4d04f609e801c9b3f16dc6cec5d30c19366e0b2818c9b3335842f845b39a7a0f022d6c32306e1122e2d9848b0b591b9e51a86e704a9364e20f835e9a6712a451a4d2788da31a41e14d23827a0482635cc6b0a9932462ed861c8c5318a42424c6d8da231b464882c10b2a0f32687c04119df131c0dc4c9b99c211ca648c4e50b9d31b635386d109ca0bec1eb85cc8e13363430c46ff8dfe026a383c32306e51c06197843c8dff001c31d46f9806200d41e446ed889a11d222dc45b1b251506224854088b31164691465988b21962374c46718d91b862208cee8dbb116468741b1896606c2366c4591a6507be0d181ee86af06ac1ab41a5834a324234ec1a5193505ee22f817a88e7116423941bd834606f20f8c1a503e107b60d281ec85870ae416142c585720b120dac1a103690d7e22d835e87870ecc1e143c187660f02238c45908e1183622e860c82ff117c0bf417788be05da0bec45f02f9183e22e860e8c171174305461388ba184a1b2c45b06c90d8e22d836286bb116c1ae436188b60d820d9c1a1036506be0d081ae8d0f1a7434346bb8d9a1aea325c6cd0c9519563668654800f1be400346318df218c235ec7090d79188e38486228d3f1c2434f46678e12199a36ac7090dc10f7638083dc8da31c0437f46918d221bb2360c6910db91a9634886a48c8b1b0432246338d8218ca35fc7070dd119063838640890b1b5424246bd8da212121eec6bd07b91aee35f83dc8c4b1aec1ee40078c4a001a235c45908d505e622f817888db1164236411f8b1e047c13243c7880a114c1e3461188ba1842673c46519cd33962308d268e2f103438b4cd588ce335265ec46519c912be01584ae8cdf06ac65e42e1835619ba0d4c1a905c1365e26d8c6e8a1b06ac2864c6188ca31820dcc1a703710b4e15d82d282430eec09041bf835206fa23dc46108f511e6230847888ef118423b447588c211d21e6c3b507990f261da83c886e7118c1b9447d88c211f2174c2bd05d107de0d581f686eb118c1ba437188c60dc21bcc46306f1188623286208c33119430c461d88ca1872132c1ad04c929fe0d68a7e8327119c0c9418d88ce0632628c46718a1063e233818e8323119c0c8461b88ca186a30fc4650c3d32762048c9c98bf102462f4c5788ce315a6cac13702b5065623381949b2705dc20f835e9b230b7c1cd831c9b1f0c8c1a9470f8886174c2db870e99cf17046734d8d8b4e169429e451b8a3634e20b1c46702c533ce2d18cf2993b1184227839f08ed1a8628c8c9d0d41362e2d18d8a99e70ecc2258cf29a5311846944cf38be204ac67945cb9a7a172a6c5c44b0a8134c609c8d3088df1164237470f87fe1c3a6c4c5bb0b91361e230819919a9)) (q (ReplayFast.packedGroup 6 0xf5c697415b8246056a2a0c3fb0b4215027a7c5b70546174c67e454182be15027a3c5a111b53c6e14e82b49c5b0ffc716471585461c5263bc2d71bf52b565528a4901a22b5238ac5b70e2a0f4c63b4ded8496243a5f7c0af1e8d2df615185b71e360ac41e98ded0d2d2c265f78b0904ce2df2194c3291a71172e1fd85ca873310241cc847498ef31dc2e44f4d84960ada7a5c5e908793d261518d9e9e8f090c0874f458b3a166c4694dd18d2e0ada65fc403197d32ce15e8cb29193091446445cf8c7218ba17dc6d10d4e173c6e882fa9233092c48c4f4389ea160a7a0c1fb16f53cfe25a84f69e7b04d466e44df98f6012426f4f3b8b3617c279cc2a31229169e2d38d1c9e6f0a7c4724f3580e60c72799c48f094312842d54df7890e37da69dc495093e170c69d4f3189a613da785c495057a126c15f8f0a9e5f27644dd826713e13cb601e8f229e57069c0d582369e5313946124c3d898e30f26a2c3fb1a893c9e24484990b550f861f0843c9e4b163c7904f23898206e2790c4c50b55397e2448e5e9e3f0ac466e8695084233d46a34cf788120e6467b46618cc205f263cc2a30e2a0f4c63c4f1d848a0ada78dc2a319ba108467e47158b6e0a8c15a8d430d26108438a4d958fd2340c0bd84211b5d25e64bc859d0b3624b24bcc9350b4225e269dc2bd076e0fd25ccc407025a36522d9c3fb0b6504de09b820b03fa2eba09bcbd1040a2e62090c13702410fc61f183f080cb103403a815a80c70fec69d400180c6000403245c78b8e0f442e745b38b66173a6d6c39b1b593c662df826488bb117468186b91e2f10646d74ea5841a3a9270ac4451c2934b61fe8d2c9b430ffc6d04f1583fa3a5a693c4411a4d391e0fd8e4699db057c6764e7f889e39fa0d8c1a10361164e2c88499092615342c986208be7100c2f94f1387f633ca788c5371cde183a711c12b1c453c3e23583890d921bcc2b6435d8b8216fc683853d0c390c1e1be82d706b90146028830705d133ce6c5842119e53a7e0b284670bc23a7a786c403089a344a23cc44f08f13c0e1d18f0298470aec24f848d080e16ac6894c2198422f542ad8c229e17152c1bc4e819d022e9a784c3db02f10a16142843c9e0f0e543434f05880e0f22343c2bb057e1a1a781c2bb057a01c420683169e030e74706c2bf057a383277fc4411776383a66cc12b0892336277ec5b719c50cae05c832b06e517ce22683c88bdf17bc20985f29df7102c65e4ef985a60d32066c009001603323b0c7610ec6128a71cc1ad03560a524fcc0831c71276e4ed820313f131ee0d18c7a9def04044e84ef58d9631124efc9df040226ca064c0f501913bce1068a089de30174777c6310cf93bb64f689b303fa277a775c66b0c660172774c6330cd53b9e32080b49d4307f47504ee589f607c2771c53710313b8627c85189dbf0a8c15288de9dbb011c02e4edb8ce63afa76cccb91d7d3b5e6cb81e89dab0ff44af4ed388c2119c0cf4ed180923ae2767c07d03e13b3617c84e89d97033c0644ec988c611942a74ec789fa07c2762c55f1d87132c2744ec181c6094275fc04b1d713af602581bc9d7713ec332867903d93ae626781bc9d6f118c232856f0a9d3ad629084a29d67012c26681bc9d63118c232850b1d6105b60af844502d9383e1fb8e0e9d63136c2a94eaf8d8219da640c07d190209320d7c025035d3ab62058478990f009c1618c8701313aae0fd8ea9804228d2753c505042a19ba752c4ad1d46320e64185189d4301ec7504ea3804a28d2750c4fd04a2320633d81f08bbf136c15d81ab1902177c046808f1d3f115c21e4e9d88fe120c28c4e9b80c23a6635286349d2f01ec0f84e95881633960ce8ce49d270b5c1be835e93270ffc1fe89928a87150c17283709d23114c19183950a4a0b3c1a64dc988ae3722188c311097200d41694e8f87fa0df4236465d87fa1972746c3fd08e5375e6eb835c80db101c036812f02b53a2e54d8b65041a2f12744c2eb09ed3a1e0a781e89d0b2f245bd820715653a0e5ba8aad040e2f0a73ece7d16f53a065b982011555319e7408c671522080c53e4c67840a319a740caaf16ee08045d54d2787ee349a73fc39308e939f65598201175938f65b98aab040e2f02633c20d16b9003e27f84c1001e06e2065c4550b4e032c6894bbb98ce05c25d0c26916212db65b48a8304162e0a5b1ce3d0b992d6e5ad8b63177607ec5b64b6383fe080c5b14b95803204c25adcba1172a08245ad4e7b98821c240564dd9806e04c2007c00f002234e244dc4db1bb105ce7268a3482d705ac20a81728a47115429185a70bfd030e09184048183030c060801c912b226c2dd88949cf300f402083c89cef12242a64e758592392a739c29d0a6a318271bc1350b760ffc1528e371c2b3854237451b9b1a146c2c24c9b87fe0e2464d8d2c8cbb110c23644178cbe1ab432e845f01620b5c1ee841706bd39c6201844d08f139be20e835c99a713d418e44dd89ba06fa202c40519a50bbe17786b89cdb138c2e64709806e00ec1e4451b8bb6146c3844e6b896a07a2734cd390c3d390601c8e409ccf01fc0634e659a1e07a20c8c1650321398e1d183189cc30b9c05e83729cbf12642d74e4b80e6392a72ec5a30dc1348e6fe82c282c30584691470d8b921c342f94e5b88ae14c43014e5989d2018472bc6330db5) (q (ReplayFast.packedGroup 6 0x1aee29b88428d23056c47745238bb6148c1ae468d8b2a38222e5c07304ae1afa20ac457074601cc1e382c90b4a0c642778c531c0d0d761ae861a85df2d2c0bbc17703c60bba166c5db04ba10520bcc37d12dd056e166815b059a25342e584e502be100416a85db1df605e479b8d168d17101c6f383c905a200722e5c2cd0b96056e74a8cdf00de057c3458cdd056204cc1ed86991a221b344928959080e056c310468b99be057c1518f39124e11143668e210a821b0c36286cf024625443f486510d36101c4ad462199fa25ac15845cb859a337c2e5825d11cd172e1668cdf11ce0b3416a806f0b960b340af894d08020b5468b84e31bc1172e77d85db053a3cdc30d8e210246378a180cce71e7e31542ff4179993616d4272815f08021114366838919361b0c36286c70d9205e41ed83d70fd2194435386f3053a05dc1808621015e016c29a85cb0ad50b361668e95103917361c4840108aa31b228dc3890d2111762dd8d2e84e70e2423941bb88aa16dc2f0845d0df617342e484e30b2a344c68e85270c0a0a6428d8273037630f40f4451b8b6e1a3434586bb0e363c5a20ac3a90a363562166c94d00de100451882cd082a0be46858e8c8d231b0c74644158562105468b46778d2219da6bac2a3056105e636186c70fd21b446ba81789ad337cc34c4d17856233746ff8696939b115c05485311c49253674a894c92b3337c4ac494d939a398c68b4925929a15044924d17903a27364e68d170d9a1b0c3f486cf0d361b1432884451ebe057c206807112b7311c099895a9a5b04d414f817c8087103409780429a2f38b440949cd939a23fa68acd691a39273640b86cd0d861fa462588e093070ac42db8cfd12d71a543288d6092bf196415844158d3210546f9470d8b2a32fa146c1ad03560a3235fc3a31ec1172e1218d1487db176c6ac42ef815e0452176c2ed1eb20bbc37d42d59ef60b542cd83bd1c9d0bb61fd83b30b8a172c37d87030d723444176846c85ab07b422f8e9505aa25cc42283ff0886057c7ad86c30d8a1b1c3f486510da2345c1f68975139a1afc4af8389169a0e5c4b582d71eee24fa35fce9512e60ffc1d18071081a2d340888383015e25ac0bb8d9107b639b21f6c1ed1d2a0b54422815f12e6110c1ff8f5b0d8a194468b86c30fd20ea449f813502ee02bc037811085ab3a540f6845f08a60b541f686bf0896260c2008d2d125e25044be859d026a16ec6c484e50e1a1bf4288851519ea23042f880a9083237ec16b8e2512d934b620081ed1eb61b1c3688d2d16aa37e45a784e51f0934b62ce88d0930724ec4b083ff1eb624a4363859d0da2362235fc3ed05aa3a540f68f7d10920ffc22186bf0d8e1b4441985bb1a5a21021f6c3a307d91afe236846b06f60fb442042d59d2a07b422f83a907da3de422588ef08021afc49789410b3a361409a85bb1b12260c37d86fd19ea17c420c86b905aa0b5c714896c8d7f07b41d483ed1ef223bc200844b02be3d6c362865100de097468b811687db101409783ec89431b143288de487db0f1c35f83ed096e12826ebce6102cd0fb62038453076a101416480711bae04b418b83ed196631041938f708b670fc42d983169f0b36244a14f83973200727c0c1231bc93dfe2ce8d888d5f1abc33181769efb07b44234707872e1c1a7bdc1ed11f53de60f688149eef16ec09a86b896fb2df43814f7380de3dca7bac5bb1eb12df66888b7c9ee7097408b449d893a14ca7b8c3a305920d3a661c05719853dbe026801c9edb0ea408b4d73856635cc0b84ddb9bb60d3a48cc9190f913dae1d38c7e9ed30e5c1954f4f87520d42731ccdf11c93896191839706a535be1fd8e248b670b042d94d45812a05c25f7c247056d1be60398116859b0a7c4094043859a1be43848e790085253e1f7861883db07b44a788da96fb0ffc7ad494f9e9e253a5a9c4471a89253e4a781ed11b9256e0b88177056e02445f741ed9eae256c15181ed16a61bd44114b5385462d1c2db887102be0ac45a28b7d19fa1a5413a84130ca235bc59e495b929e07b443e8cdf12b51afe16480711cc507b62ce894f1eae2d542458f4f08a63c9c6fb8b4513a2273c14d81f91ed20ffc7ad8b350d8a1b1c36785d10bae33d4368869b0bde17242e382b7094a15942dc85190dbe19e435f81ed0a722cc45a9827f1a9e154a7b4cf391e3d3d9e1f3843c9ecb02a41a84f6385920c627b0c0a9022d3d7e0918e209ad7059c6b5494f929e233c66f881092af0e4c23b494f929e3d5c4ab8d5b0dea38b441f495792ae337c4384c4f9b1231d415842cf891610dc2148df1059e313a6ebc43708520f1c1648df1189f12f41a6494f8b3a3c7c14e829f129e2d546e5848b0b7e16ac16784b7189e2d3c27288e0929f3d5c2ce8f1f129e10046eb85b50b921c0c6888f5b1e6d3d7620e84111a8d3d6e221846e9baf0a746e5495385ae0df46eb494f9eae167478f829d053e23846e5840d07e60fbc2da85bf00ca048c71989531eb6253c0a78cd29eb70f1c16485ab096e0c524a9c37b0742254c2218f5987fe38fa63bc3b30b7604d463b4d5b853e23aa382cd5b0e093d5e2278eac9eab1a6c35b4f1f8b3a0ac434b86d11b8e3c7c20a8cdc9b8f0f4c6e34dd19ea2092c6e84dff87b637fa663c3c9198e34721d6c3ad0b113d4e12587bc9ea3139420086d105f6) (ReplayFast.packedGroup 6 0x322c0f84c0d835a06ac14b417f882e05fa5acc24b0f8d022e04580c692f329c40688a2c8fa308145ac47cf8f9e1f443e0493392f226244bb85a3126530267a28f4712151f462cd87d09187230c601cf57033221fc40588c119be22fa5bbcb7718922ffc2ab8c0096ef300c604856318192d9608080ed03192d765ae8e491c8e2e5a5aecb6516ee07fc5ae4179870e05e26e9c1971a6103260c380c89b7b055c0a383f49ad312b41068ea299ff04e40cc8d9a98ef16dc63b4957889e255a018c031026119666b482b28c4316f4150862088b3249c36143d18d26116432c8d0307a233fa6d5cc0f16f636961018bac9b47178414c860289ab0a8c26a8d2081570294055801c890b0ae42424ca9995207ba5f5c4fb1d9d2de617982c28d3b19e434e447d881611f25b5c07b1dc92c16295835083673b640d94b0192c20e044b64af196022bc45bc826b16d52c065f58b0104d22c125f5c26d04ce2faa564cb391592034c53b4d938ab63b82685c0231a160182002c1bd000a07c26c8c40908e935de0ce8eac80d31034659801d00d20c5a6a9c13b032e02ec0c6404380e2103422982c9080a0e8c0218317025a32cc0518daa9a9f2bac1338b3c97db2dec583826717d934f652982f717f934de25b85aa9a57005400c80c69a2f157c2b28c369a173ba40d84b6387fe2d8a673c3ff1b45187e2f382ef06460fa41a983690c3d338615481651b9631841f98db10329326e74c82c298ef0ffc272846b19c21712636c3bb076a04c22fec5fd1b4931a66348be10aba2f6a634c5610abe309262dc047003e03440304c55894a133417c856309d1314e2538a6918f530f634f86709777357c09586b70cae05aa1ecc00b018d0d961ec836496971de44f74ad38d360ac2493c6a91a0605f2386c1230e19184e2038453198d0f661ec8e8b040e2aba1ecc20d04122a6a1b2cb77124e3a2a08ac6a90fd204521b1c4550bb617fa1b0c3b5077216c20bec36306c20f5c6de417b82fa05ec1ec83db083e10841b28d370c2529f62f3861894d319c434f82c292d70bdc161496984363c8a4adc05300ae05441fa4959819e12844b0838d12f9254614f81351aed1b2e12586cb1c5d2536282866e9287111423746058b362cd21eac2a31a061fa41ea41798d521fa40bc43c387ee0f0a2efc3b51cf514fe75885de882f0e0420b416d88861b72099c3230bc238e429383950a7e04cc30284c302d91cde09a87368d5f02c4357836092830a7c47443d582f605f421083d4927f0e2c746492f8a560e841a9492d9c3e1a5226ac7e91a06183c30884211e11116615186930d3211646818d1109aa0f52493c20b14f9249653480dd15a51de61dd83b904c91dce30883d71e211896172837282ef18940bb89628c4b0e2431247378b7a316a29fc5eb0a7e1cda3b3c01700360af406283728e731aa43f480b102fa05ec1ec8d928e6f118c19183951ece16b215ac29f05691b261db8e1288e70e3c23946bf8cd23a8a348c7db0b670e144ae44a189421f6c1c789628aa32d845c18205150514961c5837d0fb912861c583890fc111061dc85ae881f0e5c1e4c32306e90ece298860486570c8c7b3837885f70c8c1ca835282b70ed42318323072a150c0ad42ef88c6353a176c6a90fd2108420e8dd485ab0b441e4413388c60c8c1ca85430aa2149428e8132859b318c27b41bb8d3e1b5a0bcc0b11ba60f641b1416d88c6150c099415b9d223d2a099c4a30bd234aa08ac0b11ba901960378064822316846af8d3d0b8d019674a86bf02220454032840102b605b4272813307120e5c0bc815f088a11b464d86c307b61fa41774179908a20cc41484410b423dd2099c4e5026605e43798c9b0b7624fa0bcc40108be21144198c77108505b60bc88488267100422f8923125631dc4964111822a019420082d508ae056c22f8407173204cc091812f02da0b3439c873703760e5c1918e61003a028c08842cd82b60194200811517320b5422f8133024604bc0b68445094211b20ddc40108be20cc4248843026a16ec27282d705f637ec363840f08d505b61bd838902ee21243bc8775064605b47308091003a044605c811082672e64203845707e2311c68f83c90266165415d81bb05da111439b82cd1ed21a2a176c4011eb211b42dd86c70b9a250a166c4011066212442185bb09ca0b5c71f840f1bf506ee20383c905760dec1c481770eea0cac345417992621bcc4ba4177871205e208ac06508020ea47b9809102ee0194200815b08be20cc41481350b76045442283b3088216841768062822b056c1d4825d022a0b5441981350e6e3dcc05380a30d0e0194200845f080e2e64166801d109a02f4152884305ae06ea0bbc15f088a2eec237416d888a37d40b640659d2a056c364869100e20e8c032892f128225cc2d083fb1b121bf43598d5f0b65019634883a300e21b2474a815b07fe16cc0af844508de1b0c36287e90ca23e04206807100ca0fc40998177063918961c1895c8b67103422f88291066211442385a1026a16ec1fd84411aa6189409184e30b651b2674a815b05aa101c364869100e23c0c1d183c70592165418b841505be1dcc3ba87670ede1cdc1ff85bb0706111471f46c99cea0b540ad89251d2a25844b4893b07fe1b22492c3a90d0e0b3473a876a8de731a462246c99c2a210235fc15b11e9)))) (q (q (ReplayFast.packedGroup 6 0x61c07a80c908c6067c143840b08ea109c21483710c320fbe1b78dbc86e30fbc30b837086d7118c1f3836b087912360c382aa87b7152c6688cc4850f10cc1f4842501ea061c0cf840b0c32350423a41f189fa3b4464781f0850b0a1c14243d5803e037c030439b9bda1f0a032c1651c05004616e8065072a1d7c032849b093e125424680110d0e1d82008c0110eb201945d0876505ba0afc15e83710a6a0ffc6dc871f1a22250c399401180220192139c40b08e9019616e80650726113c23d82dd00ca0e4c15d82bf089e0d3c15e8c7101d606643b340658eb60b7415f849b057a12543ac87250e9e01942a58d230eca0dc405780bf07361d0c3a883d50a35019616e872504e602fc3a180af0eb21d6c399875f00ca1b3467380f70d8e0f6c72486d11a5e1d42139c7330eb61c943a787591ba61d0c15f82dd1b5a1d4413986c30fd2312c3a540e584920392392c75b0eb21c943a78733088a1b2a712c6cf0d363d32706c07f01de0da471243d185460f42099c45702651d8e0168762858b00b41624b7989562de26fdc2071d450b1e25982c697d707fc5f54c9f8436327a514c4ff1451286602d8a189a6f162c69b4767857e1d9a0f6c5ed03d9348e78582dc9743383416e4b359e020b7257acf0705b91a2e229868a82673c1c099432b88c60caa3b3c76705b909ce1fe8272858f00b4163478782a607a23c0c02f1bdd1dfe017808301fe02b23b1c4b31a4606c23aac4ad14691d4e133826b170d0b5622982d48e7f119c21e83eb031d1cbe5d08af48e4712b4754471b957230a41068b7e8dff3dac2278c9d1df102ce03c80b30dfd0b7616e87330e9e337c3a546c988163192355cda31805039604a80e485bb1d0c23381390d560b742058d3a85bb0b743ac46ab9bf61d0a302c6ab0e361dca16ec74305ba37ec2338139080e34ea2d4c4551a410b7616e86c90ba234843b187550c0a1d7a16ec43f1bf605943af8753057e0edc74f82dd0ec6174c7158b3485bb127c24685a90efe1c8c3c087871c621cfc09c8b5505ba065c3974e1f9c3e06426fdc2a902ca37341f981950036005c6e980c686bf02bc49342dd87ee0e1423886cf0d361b1467a86b30d861aa41e08d270be217bc0158421083a175c2ea84ab1dfe37ec749835f05ba1212724c40d05760af403a83169c631e042cd87869c57166c3aa4e2997062afc1008bb480cb1d7c032874294e3066c728401180220ebe1d78a709c4f2eb45e481ff181d2c161d480a9160938461d0852b1bc1376e0cd8f6a9b1717cc7218f0c9b0717c467a8d8280230aec00882bf0036113c6948c5f074a100c6ed834d0a5602b26b8c1991ead34b67188b4e9a431784364c46702ca1b22611c44d18450fe61fc8d8a99bb0ff46b84cb988aa344a63ac44f08e9319622884748a07140c68c4c5389f63c5259bc0d315bd28460698a1087b304c400483d88787168c1e14b2d8b2a3d622c9c59304c92cae22b82ee88b30e0c29b84589653384438f441b84960a8420d8d20964716ec1258d2f18ea0ad2180c5db06012c8618e8319059632ca3b9c2d706fe14dc7378db682f70e1c0bd441b9a061aa429b83870ee505f60af8cdc82f70a8c29b817d016205ea20bccb91d5105fe058817e87bb105c1ee841b1c012c6e73c8d04962f16ec6968135082d2c4e1dd8e54851f0a3c14b4ac788ae38aa30ec3f30bb633840b282a91ba636cc30e82970a8a34ac78c464b87460d4a156c64b0559056e229815a958b05440a183f494e3067423e4a2d874a1bb2515c669036128a625a856f0a65287e50f8a2b040a07fc71381f9163e319470584c71635287e515820503fe389c0fc8a1f163e07545388e3f166d287e51581ff1c4e287c17b8a2903aa28b2514ca29162d29be2038d12943f28ac7138a1f004629bc5628a2983c228a2562c1d514df07fc58b8a2d83b628b250fca2b03fe389c50f84cd158e07547138a1f099a07245894a1f945607fc7138a6f143e2b1c0ea8e27163d29be5378a2b03fe389c63e8ac5158f2c5c0e18b22958b075458f4a6f895629a250fcb15145608140ff8e2703f2287c56381d714de2b1401780fd1bdd2b1e0fc8b1714e22b1c0198e28943f07e45148a2d1422287c01c8cca962b0bdc0118c529457392459584ab1c4e2c540ed81d503ba28ac5948b211659391e72386d69c93389c58a8cef808207e46774e478d3e25aa590cb2112d7008c4b54b218d461b6c5904e3f8976382a590c1c303ba2c8459684cd05ee15942744e2981d237ba665c07f1995389e1018b3089cf133427347219662080458f466394ee2ce40fe8b308cbf0674032417d8cc61c8432f86ad016214dc0be42c589660b146fecdfd0361389602a80c69c3f067c09c8db282ff04d42de82a502fd116622c8e0e9c2b0c847494d6187fe0df46b08e930d521ab4361871d08da104c6d74d6187fe16dc20e84111c4d18360af8d4305660f6c34986951a0619446b0860c9b47115c6d14db5851236d26d4c3811b51384e22a843c9bff059409c8197031d1bae375853a9b3704e40cb8d9a9b4714c46d14dfb815e034c78d81948c97192c34c4df586d2153a4b5c4a712d537ce0b285e705520a4a002c4cf09fa00120f7c6730cf231f424181ee89cf06f475784e69bcb297c61982f7183928660118a189bc3114c164834c9bab391411b88c09893) (ReplayFast.packedGroup 6 0x34c409c8467080e0ed4229808b07ea16fc3ad47858dc225042038467027205940cb8dd302c6255469d8d5300da1e146a5475d880a232a370c6e112110ca648b8941065224443708901123e1d7422288e90542234c3e3475d82ca101c09c84671a76366c0cb89551aa602dc036812d0eba00724aac139032e311a4a0ce6711d10ca619488b7088a250245bc8b719be2552194c2a90bce059460681391b66374c23286e11202101c1da8eb508aa16a421e808b07ea16fc7308f1914fe315c2d383289cc3179c72c8e6100c93ad637089011b9a16fc309895f829a34c24a0c88f02be25044af4eb384961f2a758c5e9051e128a757ccdf0f7936e6222815f1896196c32881710fd21b0c6dc895087a30f441584e9991060a8444940c3818619ea16ac12f05a934567a688e698af34ac62b4751833239c22f2c05706de179220fc3b5083e0c843a8843c99b310ac0ae8d14824304b409048d986e60b72370c6e111b233644744d01980609146804e918546223a370c6e1123d35662ca8d589d1b0a844724e8b85421ef273dc42508620d5273cc0110039232646487ca9ceb02fc6cd4e6f85423b7c4414d1b88ae346a306c2a30c1939b61c985ac9a030a8460182b31a121a4c2108d009ca735fc6014e2f874e3d9266cc12b0c412d6666f88ec961f38bc158491d96162c3c2b08afe8dc323643708cd911d11b863708e2b111d231e14c8e528dc3236448886e11c46223a370c8d9025624745ac8911188a1b8436285950ca205ac04a83b3118d2d666e987c6875b13d41d6491d91b22444709891c917322e45ac89508f63337c3d84e6b8a5e3ad2734c951111d399e66f888e96b32d6448b4e618532143a72ec2a918c139661548165052d39561988341087939260a98b44802f0afc00b4df3892637ca459cc5f116533ce3d98cf30f4938c614e82b0816702cc1764e2f8cf61a52709c12b1cb937ce24c854c920f14c46ab440f817e103a383c0bf0e0d2406483841b921223cc6f9840b1c263a543e08e2f1112066448688e30836255c4804e2f91e637cc70988891c5706646984e138cbe1f04125895111c538161548e1e9b07153c61b460b81620b5c1c0860a8a7b112c2ce8d8286bb14f41ae4df3903624126dcc0e108e135ce1c284709a1302541228d7291a734247174437885210dc1a7481b903636e44694dbd8b2a0eca469c8d3088a23cc4448df31ba636f43e04e03888a1b2c4734dfd84062f921d9c2990765234e6fe88d311c537f64798df31b4618744444df3921a24246f686f48c3b18746e64ded8542238a6dec6cb120d36e647988e318961fa436186cd121136b60cf8b4492173a144fc8baa91a7242c4848a7911a5369e1d08f42924f0e0c4934d79814635e26ccc33d048136066708df29aff02540b54d09849634221b5c44f05dd022e02b83e7087a0dac0454d139bfa0b1a674c5f3067a1bb22e1c58b0b85339e5aa826d15d518067918d050c01331e64a8eb2998b01242668e589983178414a439d857e0e7265cc1fd1751329e17b84de991f2f24548ca911759191605a86450d092eae5d68f4117912bce2c284d10b110e7615e839d05b92abe2d0886a952307f45594427884e2a4457981fd155d2bce5d58a91841607fc5484aef95e62bba645c3b51c2531c65cf820917692c6e5b08aa316d10e761ce83728fa3101c58d437186e21f422a1c3230a852c6e22a8d0f163632e25e2c45507992e0e58d8d12954707ec0ff8b82951f07ec1038a9894f72f145b4456f89fe15bc66047d1954629ec10687d094f729ec1018a8e95e72bb40ff8af298bb006400680ac978b2e7c1008aa497772f941068aa4974302545524b9580162e5257eca8316d207f45b04af9898a382a57bc20315f92bb657c8af704122bb25cec09517752e5e12180e301ae24925bec24316da08241038abe96cf124c65343b38bc2115c1d94b5f88aa31721eccd2b07b12cd61918d7e965f179c14b4aa386e22d9c5ce8201154529d6272838d0ad504c60fb850f02d210f208dc11b0261169e22a85a68cf7112c6cc40658552019230bc5571dc1185625580270585179604480c683e301ec10081f089bf007c26f430581da399a0c5ca1f14ea2cbc1008b1c810f114c177405389a213fc2a586170c2a3adc0c58053010e181a0c5c4b9060a13da029c0530315178e0ff80d717d619ec12842c585ee0b1229ec5e30bca14f47344a819bde0024733476792661d9a1bcc40b1a51005e15e82dd166a005c2a2837894f30ffc2ce8b7d1b11250e0918ce8925b12e425b8d128dbb111436e47678916304a3b2c407198d1d6e203875a8ec30bac162475f80aa13723adc14d198d1d664968f4c8ea3112c2e884290ca233d40b78d810be11d3e2608e6a8e97037405047438bf2369a399c431076a1094644830b06a51b96645809a89d31a8c37286db1d3a13a2392c1bb09d11a1e1f383df06360cf418e453b89521334274451b8ac209421dbc4d107720edc25a8e04893f15cc24dc4ff0a99125602380d700c100de01b8c6c86c317e41b0448d805e0edc1dd807f1edd0f861ef83e088c7133c75f86770a75109e5e28a9b040a2e5a1b8c371040e082c0fe8b5e86e30dc454081fb152d0dc60ff820914f10d8625e8360850f121c244854a802f005c00d80c481930a1c0c380c901ea0e4c0cf4287891a)) (q (ReplayFast.packedGroup 6 0x1a2436386d103ea0ffc6c485951812101c0a68d1e87b3030c29186890d9e1a6c0ba82b70ad60f62291c52304df09bc6ff452383ea1a24367869b056e148c36386d107fe232414c852911da23742dd8d8919c616545af890c8ad7033c1d745238d121b1c36881f507fe23b446e8f7f1241030e08880c31ba6245220dc54518ae32ea1cdc1111229030e08888e50222148c1cd82b70d2e1b4434a81f50b76030c4878d2f11fe23540fa85bb022236fc482895f0809030e08881f5119a266c6978991127204444cd81f51b7e106c0618da31339030e0fa859d0185148e291811111ca04e4158829d1b6602bc66a81f5022216ec48a87c311aa04443ab801102ca07d46df89051196244c2ce856b0df61bf43548cf501863d7447f815b1b52240a2b5c1f5022236fc4828d35080223fc0a684048a470444472811103ea16ec48a85231226232c4828dbf11a9148e08881f50b761a5c3688d6f120a235434b86d10d2a04440fa859d1efe030c20088fe889314dc49343d3853214a45af426f853a1a320b7c25b01523db2088c1f502de197c1e9811102de092c4a8826e8223102c0888d2911ad0e961bf82ed89ca0bb20b7c16f1aca0e921ecceb312350f4e08887ba875f0ac43e58893053a37fa0b7c16f19be09be08888ce82df05bc08888da82df09bc0b783a5822222020b7c1f50b3605bc1d243ab8b760a521d2c1991c9d0a5638285c884df05bc14a411182de04442a08294822307d40b7826f075e0e9420d81111b7e13942dd83ab07a606640ce87a687a711442dd8efb0fb231cc4a543ab83ea0ebc1d2816f083636fc2dd811109ca0fec095826f07563a5467943ab87a6066471583ab12950f4e71583d2875f09bc0fa816f0b6e36fc74a87c0874b0ebc228840b04de35946bb8c65074a1eba1e9c7f10fb238ca1d7c26f07a609bc0b781f507b211246af8d490d6a10843888d470f660ebc45d43d98f820ebc48043d3881605bc0fa8139033238ac6c3829d07a6357c56986b687a707d43e08999188e16740918b0e84df07d40b7826f08363d347aa8d5e84df033c0fa816f052a0fec224812b0b42357c6a4826f0d6e1ad40ae842104c21a6c32b87111a8e394c1e985e1053238c414843d38816122c1e98d2911750f4e205819919fe255c1ec8ae882fb05f444942ed8a6e15ac37786a91a061dca0b7c1f505da197c75782ed02de092c4a885a718be2382176c7511d2a1e8c0b787510b4e317c443417d8e82148a0b7cc5f080634a447384031a523a543a885a502de0f4c0be87ae82df1694150816f080634a43a883b30b2a0bb46218cf885db07d417688ae8b4b05bc20187511a521d6465e814d0b491d6666f88bc8b4b05bc2018d291d2a1d446d18ce919be300c12f87af0b4a2e82386ce350525169e1c685a6875b09741d64617894a185a37fc5e71cb11bd60108d3281d303a43c046e180462de236ec4a91bf515062a081f48d1b1bd40fa42d5880e0b52344c6cd03e9188607c8d408c230e9c37f460d9c4207d2302ca6312f2035c508417f880205fa0b7c16f1ce11696125888c88c7163c3b243d3854207d42db8d01082633f21ccc35b08c50bb62008c4e8567034c512416f945a05ba0bec2a303ea260c15883d302f905be0b788e719be0664446416f8dda0e7c0cc816f05da06743e483990dda0dec0af824b03ea1694151860d0566350c1e9c1230d2e0f4c65f86d10d1916962d3899487331bb41bd85a711650bb60b786ed06f606640ce84030732181473f8c5f0b4a113420184610b4e0bb44c7460598be06740cc816f03ea0e6422586ed06f622042ce85a70eb2174c45a45a783ea11342018dd0873311341cc85a50f950e6622581f50f4a1ed42ce8d8519b6100438587ab1a060e646e287ac82df06640ce816f0c0a092c2d388908c0b1ecc3eb891912a1169e4a888ea82df179c611844d080611841da82d502de101416483c7073e04b40a583171e660b8c6b58cb282df169c125819902de048c65f8595049607d415b86970da2171c27288e119be221a0b7c44b03ea0adc34a86970ca219ec368816f0b3a057c44a8d2f1131169e0cc819d0f7a337c3d1441f9ea21812194cd0f1b1507d60fa86e0852b102c694890083eb0a5420f88e903ea033c19488b8883f23a40fa824b1cd10bb6058844b02be3d343498695022a0bb4328841f0eb2165466c41f592821f1c6ed81f48b4b112c0af82a319da174c2ca8cbf0246335a1e8c65119ea05bc38685ee865328b40fa42958ea207d2138c527074201a46f041f58eb607d41e886e1116e23a474887b119be188415881230d32344420286dd116107d6474875b0c121b842038467027234ec0b283d1076a0ca42de82a1122211143b484550bc218841588cfb02461a4c34c84210b4e34743448d031a221694308847108de14d41bd83d307fa09c413087c71a121d7429482991c720a540fa84a309a609642c147698ed234943c1815a8ed3111415082b11a4a1a643f789971a2235ca1e8c75b0ed23a4445b84450f0a0f4444e47859cce1da63ad86090dc2101c233813902ca065c0b189551a76354c0368123025a007431087688eb71d6c3c288d311d21ec46dc888e91a722dc3adc7850eb6247a034c327080a0b241d0812d00d11d6e37083290eb6232e0b285e7055230342d485228eb7381437081650bce) (q (ReplayFast.packedGroup 6 0x2acc06e8e851e5614c428d8c1109a239ac2c78ccd17d91a3e5e48b7b00420d0c1a48c0517fa12cc1798763058607e45d586a50c6a125434746c994a62f245bd8021181e08243aa866b0c7a1b243a58ab28d932f246078b7b0412294c01087550cce1a043648c050ace3b02364cbc9181e2dec256820914a600843aa866d0c56364c608866b0d46199433c833d17fa0b0c4b582eb18161b2436b86ef15be2fac1708bac8ddf2dec5e4820901de0da460183b08daf2f246078b7b095a082401087550cda18ac6c98c110cd61a8c19e8bfd12d6302c26886c90c6608e42d38adf01ae3b72364c5550aea146427c8c108d77052c583464f8abe193a35bc0f516891ad607b8b448d5715a4663414982920fd234dca5317fa34f401184a7092a395c762468f929a2b7a346c5571d851a2600f80970b9e125233bce971759083e1078db08cbf0bc41614657975a01ec76346559566007c5e480dd16f63a1425981730141193e06e8ea1175a141417b84a71d8a1b5c36d86670c661b7462d8b7b15be086c337464985e2191e2538c868b9301ec03c85c9175918360758b44812f01e406880968b9b091c12288e7053e1eba039c0731c9613d473245c99d4e2b7a2d3c36918dd169635d884c8b1b34f4605456b902a092c3c645459822150677188248a6f02c440c45299006201427287fa88c708045594455839a2e42226c565094a139a210caef15da07ec57b441f943e2b9a1e9ca1f16810ca61038b1883eb07e412f417f880e05f66878b8282d70e5c1918dd705dd030e0be808b03ea030c0b5817f19d6005c468890102be005c294417f82fe06762018ce482ff05ac675817f19d6005c3f080170fc611441e986c882ff100c6be809502fe2acc4a18ce882ff07e4194840308c2005c2f082a71cfe06740bf84031cfe1f8c3f087dd18be1f6c5be83a4833b17e4786833b0d9105fe0ce815f002e05fc49e83870a7106760af8c430a6e193c2098d4482ff261420f88e702fe25ba08ec11d1bb105ae74a81f90536005c3b3840b18ea07e414d832905aa05ac5bd809515660d0c0568c0f010636920b5c15f002e1f9462c8420818707d4045816b0186115400b8199033a225c45487a9173a228a0b5c0c303f2005c14d893309162d0c00b8199112e22a44558f131145030e738840b03f2005c0cc819d11521ea404a80c3002e1ea46758c5f1cfe229c44f88a104920e92061c0171152225c226829b1156112c2e980c30b3a17c414e87130caa05ac0b8812302ba118c3b28cbf0b1a0a4229cc15f016203943238649022a19442088d4488c7101c2318d1c83eb05f435581f48a6f0a9439b45299a9223e2291c01711e111562058d7c883f317c4b141f5883e07d2210c9450cbe1f4a20fc08b002e23ec0af801718b2237a1ecc8f70a6e23c21e9c37b08060e7c1c987db083e1f721d7c5e90e190e7600b88f2855f005c47d42a1802e23da137c01711a1099600b88f883eb01940bec01711e9030e2ce844b0e31022e00b88fc80cb35c4442801781161a24367869b02fa35d4045868902fa183409186c30fd2312c132801711ce022c34486c30fd2312c367869b0d8e07d446787470a820adc4718f530b9a010c470401784ca022c34486c30fd205f462588cf0116183409186890d861fa462580650d1a15045ac829d11c6324400b874701850996045817d0d121b0c3f48c4b119e022c344817d0d8e1b440fa83ff0d1a2d6414e8d5b0bce34d42da861a82fb022c34486cf0d3601941588e6f04ca022c34486cf0d3607d403282b10d8a1acc4408d5f02fa220c032808b0d121b3c34d81f5056e1b1c36883ff1b1216544468247076621fa0bec893053a005c0be888884cb07d4032808b1102224453c888282232ef41338b68811701940888e6311150196032808b0d121b3c34d826f04ca355415b82450f7909961328e8b0d1909960fa86890d8e1b441ff8e090b2a11142db868d054222fc4678dbf1b0a1b2c6f688eb07a6239a045c0650116059408881f50b6e182409c82af032e058c1498d530eae23546df8264855f07d40888e8d07b20abc3498d031b5e10842098d090f85022e045806485270b7405f839d1a450996482817580de01b2045c08b1b46230a045c1111d1a0ac40fa81111d1a1a4c6818d9f1225019603282650d121b3c34d81750116033c6e983ae8117022c34486cf0d360a4c5f787c485271a24367869b1e39022e34486cf0d3607e4149808a8737133c0de86770a7101b60368f8284cb0e6c6e9839b00ca0aa408881f908aa381472e8dcd19c20fa42df86ff04ca315c1b68e9e88ab0a6c6c043d9848a1f0a153c4530bbd0a4e2f381650c3a0aa414d8ce10525030e2038d8d1a3d022e46482b680cb030c1ec8065054e374c0888e050d121b1c36886c50d6607d41ff8523011624046af87ba8117179c6e981650272119c1da840708aa022c21e83f51cc216d42df85c914fe36ea291c2a71c061a24367869b0d8e1b440fa83ff1b123d342ca83b311890a9e6e986890d8e1b440fa83ff0a5234c434486cf0d36148c68a40658552374c153861d19220a642a28dcd00ca315c78c42a7854e34c2294c7bd1b121eec2ce87c8854f1a2436386d10d8a33d40fa844507fe05d4291874911d6233c3a28d470d1a34d42ce85d70baa0a9c2dc85c70bde1a3c25286d28a47) (ReplayFast.packedGroup 6 0x12e0b9865518160ae45c881af000a303c0d08ab3003e012c56f807901a20c1404c404b835e0014607865518160684559801f013e083c5d6804b060b18ec163c62718f50ae60d781c1013f2dec0d78005181e195460581a1156600941068d690cd618f432b809f01422eb403c8adf036a301406f8172836b15dc31085a71bea135c6e641a1834207545bd41b3962a2ff20d0c007175a13ec101812714a6072c5c884cd000e2eb410184fb094a32a456f804d060a0da460285630a321b8c33487550052105a093c4a50dea19ac33686a30c5625ac28c8bfd0ac60cf4602404b80f6081404f40078a16193a002c1af1822001400381d714a6012c60581271722068455985c9003e2c547688bfd0ce20cec31c8c0501be02620d0c4cb14a60d0c1a48c0517fa34f42ae84a70e4a25aa093c1af0382001a025c1af03b2001e0028c11035e2dec00381b5181611545c8804b15be3a9c5d6820115660d0c1a484b1180a2ff4351855d05e21b6c29d404b96f606d46058455172212a40d08005182206bc0258ebf0ce218e434f84b11566172401281f1013206cc06a8c05168a0cec5fe82b9058e188c09386ba896312a41a18349180a2ff4016865e88ab30440da8c0b09962dec2548007000a11545d6820115660d0c1a48c0517fa157401682f10e4a0b0a22ac1b5000a06bc7538adf13f22acc0e581f0882f053c58341f19816294c068858f05f234f419d8c04836b001c5bd8005182206bc0e68b91036a2eb41008ab306860d246028bfd0c7e12cc016804905e629a475c41b5835e00145bd81cd172230447538adf036a2acc2e4802503e2026431d86271d7d07c6068863e836b27e40024031808e036405a400796f6001c6058031175a001408c81739c92294a08cc6f50cd618f4351865712d60462018cb7b000e105c018800482332ff404bc349156500c65bd8c0b095227e46468ab300ee00940b9809e800f2dec00281af000e2eb460881e5039a294c5c881f11da22acc33883490cce06c45fe4007835e00145bd8c111d4e2b7c04b81cb1722012c28d8ab30b92009404f863b0c6e19040038bfd067630141ad80d50169001e642866903420ae425982c7000e06d41de8119024e00c45834097800a2dec0d78ea715be3044529802109622acc04b863b0c4e3afc22a4417800a30440d781f9045a08545598bad0b9213f46248656800b06bc6078005082e145c5d6820303ae2dea28bc1d70cdd068e0d18557099613e475c84e70ce21b5435e85970a2d19be6078b7b041a146c5594417882e07540d74417800a07e46088c0f09f206bc5bd84ad041a2acc0e48b910caa302c2ab839983760cf420b8c0507322b7a32ac1e3035d105e01d8cca839307240d741bb94a606ec5fe4005981e06bc20b8c0b000a19540eb8a528cab001460886170dbe19cc32a8c7b172119560e081ae800b304430b86e30cd21b7c33c8673035e2dec37a8a530caa2eb40e580051721195e0128cb08cab185c371866916f61bd452986df0ce606bc32a8b911ad23afc5598adf042603a232acb7b0dea294c0e581ae8c9f084c70b4417882e07640d74417835e303c20b863f83ca294a28dc0fd005e0c3a20bcb7b095a30440d781cd172201242678417037912c60d78213101506be72481ae895f0864170437d990a12ba128c4db037d06be5e48a53035e09441be81f909623014071853f15662a44282851b18160be42c7866f15bd163e00f807918b6173c04c453f81c60d245fe802305e638fc6058569094e331429f44b183f20cec1a18bfd15662a4401180dd0a0a12c460885711b622b7c0238079013218ec31b8c850c8225ac60584d1016a13a61ac854c89630d0c559833b17fa193c0ee8c0a86fb09440d78a53179212c460280e309d22acc00f80a10c7618c41be8c0b05f20f54024853f83862e421bec1af04a22f2452984b109d22acc00f8c0501c6028431d86270c6e19e41be8bad1d2e120c0e38b91009206f21bec251035e2f2452984b109d22acc00f8c0501c6028431b86790a7e190410d8db115be044c023807918061ee4344837d016914fe5598c110cae30445e48a53180a038c10d894d15be044c1e4835b0f6d13a652984b1180a038c1a4823317fa0bcc2748319101913a601181c717220124030862d0c5e19cc34f82c308fe06f2258c33b06862ff4559802301ba028431d86370c4e3214318867912d6302c0e38b9100923b44608853f175a3a5c24181bc84a306bc5298bc9181e13a4559801f04160374050863b0c6e18fc31e86d90c4e18c433c862b0d0a314c5d68251180a159c74e81dd181612947664251841612c460880dd0a7e302c2b282508a7f037400f857509a2169c76e8ade89633b4430b84b089d3303c0d784e903f2389c1708c111a1e2ff42558a531c7e302c0ddcd3d12d606ec34644e990162f2452984e9180a038c054878c89d3303c0d78a5317920cf45fe84ab0a7e38fc60585651a7a13a44b5453f867a2ff425581af14a62f2410c8bad09f6146c60585650d4225aa28dc1dd035d12c65c882bb838e302a0d7ca5317922dec01086c90d1e2acc742865501ba2ff4050833b097e18ec31b863d180a19a431386790d0a1b7475481af181611fc24084b118260aec28d8c11145219dc4fd8db10a7e2b7c75e8b908a37037428d42bb8676301415d8bc90d1e))))) (q (q (q (ReplayFast.packedGroup 6 0x11427f84b51792294c56f80d7008e27f44fd802303a607bc0d58221094628a42ee8457026107be0228bc9000a005c5d681ef092a06f42418c8080472f242688045096a294c01184f68443001400b804503f2088410d81bd049a2acc5bd847f0d7e1a0a28bc045068607ba27cc457011909465298adf008e011419d8bfd1a7a0942273c021008a0d0c55982011d4619ac31e8596896303740718ab306863012256c33b0d350af64a682bd03f2084c5bd44a7956607e4143c0790c8a329205acbc9000a005c0228bad00fa02d4320867f050e093224ace4117550f8e02283431566294c06880450587137c19d8d3c837b328c0de428797563904548402385d60c2c1438bfd0c5a18bc01186730d3e3af423f82c287ab0be4024804518f62c5433a8bfd0c660d241ea8ab28737038c1634399979201140fc8db1175614fc54842cd896a1344166849e83670cec0d942c78ac2188a143c2eb061612540118bfc83df001400b8bad152207ba0e5c28703950af610d894c857713fc6644255959e08045654127824e285a129c985002e21d2128ce9b12d5093e232828483972ffc52682f717f1049e51d82011465027e093809f0395084e25480210dcd074e15e82bf11b1049e0938a6683972b4406a8bc0834314140d58d3914f90236282808c824f2a6c06d8aaa813f03840698ad8811b1784098404f813e28fc54d80df1781011604681c316f6303c0938bc9041202340d08251113601140278adf14a6035c28b41a1824e001400b8c0f179230442ad88f7181e049c5e48c110ab62dec1048005002e02342c081d314a632bc391412796f6303c09381a1000e2acc04681cb14a6226c3248ade834302340e68c0b181e30442ab84f9024e093c0d08ea5156506866088557000a005c10981a10a1e03b40828adf180a0dd41ad896e849f001400b825d04b2068446081bb841a2aca093cc0f011a06ec093824f1792159415d424f824e070404642198d0619a475541bb800a005c04681270382071c0e28bc91c4e294c460824f047a2b7c0dd8e0d0b123014071860d0fc106ee2c082a0824f303c5d684fb000a005c0468b7b0406230411f8239039a072c605812714a506d62c58f2082ab040c0c6404b8096055451f41a383f207da0d0c4a505c20c3c608803b005e06ea046c005002e2e44607808d181606845e4856503462acc10588c10482076c002801714a6037412a82c70d05068e724808d1816303c0d08bc90aca129400280171722294c0f48049007206d410c86210c02033c6638adf1b621604608877707c6261c27c839b03461c3c27341b5981e2f242b28005002e389c25341a183c2294c0ea81a1156602346058005002e2e446078b7b041a35a4460866d047e18ac360864918aa2b7c60281b50c2e30420d0c08d1816001400b8c0f04a603f40eb802f061e2dec5d68203118209640d08c110aae0a82129cc0b1722094c2ab81a11821094e15084a504b2068460884f90731093e5e48005002e303c5d68e2709f612c2046c005002e078c5e48c0f011a2acc10588c103ba0902046c1e31792303c04685550ab6159c6088c0503ba0cf45fe84d11792001400b8c0f16f608240d888c10cce08e434085a715be093406b8252811b07746078b911792093c56f8005002e2dec10488c104720234129c1e714a502362568209000a005c010808d0dce30440718c050aea1462127c005002e093c5bd81df14a6178c06b8bad04a61a0c3138ed1095e3042127c005002e082412786830d02189c36a8e9d1d7919561c487de8c9335a4335863d041a00842cb463f95ba07fc5674623992a3b420f7c1ef1941188604182191c3905560aa8bc0844b0894705459780f2034404d453b8bb6396a28cc4d10b4d145e0108eeb0e45140e3df84fd802e1e32150c2a1103d13363cd80170fc112c606b8c80811b156c04644a7992e31ea056c1f9015911560248118885310a46e744178856377a1f1c97d002e21b2182c8f50573005c40e4287850e2fec17c8a4a850f0bc41798a4e841f083c60341f183e23002107cb7504062ea20f8cba704062dca0aac0d915a105160aa814507e905ce2b5881e813f05cc04f41c988a624b20d7c13d032905ce07180dd1555012e0258a4d01b6288a050ce6d07c639fa04ec03900820d52001c09d0006028208cc01f00c1027e50b80e114b1023664b8ed080ef12b464187228097038c06b8ad8803706ac2f44005835e07545bd804b035e006c529809f180a00145d680771566009410086570c7619a451a84a903ca302a03bc1cb17222dec03b8adf03ca302c26684b1187a31f203bc22d01d100160258005035e27ec4fe82151d4e27e4646808d15be2acc03b8457068a03545148bfd0c92302a04fc04b000a06bc4fd89fd06760d0c19f8bfd156602345d682010cae39340d8408d89fe15cc10a81310bc2179c143853280372dec00281af0096016c0e48b91013e301400d8bad011a2acc100811903c6302a046c049004215cc1a4822d17fa12cc17982c30d4a18d403080cf04bd006e0258005035e27ec4fe81ab042a3a9c4fc8c8d0a1e2b7c559801b011a07c425a84d11b9228a204fc05b16f6012c19d834317fa2acc259809f175a080432b8e4d1d51027e025834315660cfc00284ff035e15cc4fd89fd042a3a9c646813115be02342f0850303e1) (ReplayFast.packedGroup 6 0x46437d870b0162057c00b81150802139430580450b6a248c4a3859d0b8904560af801712ce24a4225859d0be217bc20e8114837b00ac0328017089e102c23a837b1cfe34a46bb8c5f036713344b1896f0162011447341798bbe097c550406580ca00aa029c3570055011616b840108be04d42dd83dd08b500ae40a844f081611d41bd8e7f1a52358c6bb8c5f0056011402987f318be368c60181ef0d261a5c36881790f2a11743c841798232213c591883682331ce4739817880a71334401885510c2239c20080b1162d0116015844f081611d41bd8e7f1a52358c6bb8c5f054601146d18c03042a014c3ca8797074a1e82029c2bd17de1a5c36881d30b6e05ec697884e808b317c2278d771ac6102c6948e7f08ea0dec151802b10f2014c6d1880e8057113c205847506f639fc6948ead1ac635dc62f8119036606f41e082c7008a00ac15882868367093411687f5100e200c3fb824b080216741d5411985460464109879f03661e82109c2bd04261a4c34b8d0307a23d240e9c1d310b50f4668186a910b2218c3b9887c823321e443b8119105d0f063cf8859164620fa1cdc44f1ac61fca151c24d1006092c151439990f6005c4c440d395ca034c5f443778a822f9a1acc5a510910d5e23480c28617367c6ce894485db112c1e842c7802e15aa161c01710210af600b882b02f620c2158c14b08c20ed430985f3092616fc028c05102890a8e40487fd05da1fea143c01704a21f0441c8b2310a1094645180170ffd09363d480170f1108b644f80170ff5089e3ed80170f2908861ec88fc843322ac1528946838f1f8c3e085a10f9904561c381150df6371c0e385c6816716740af844b09ca0dfc2e38f510df61bf432987110cf605c42f88129024a02ca0e3c5570d5d057632d86fd0b8e371c272889f12ba057c7004045837a005c04b878d0bce005c12582b70d261a5434b8cf50da200ac022859d0bde171c27184e50aae057467b82270441057600b8835043214a2022c24b056e1a4c00b88270fea20b414f8f3d076a071c0ae836b105500ae15b86970da21a5467a86b3002e111c1fd859b16a601146b783c10bde0eac2e385d70baa16e401584ab0e6a13942424227873e3d8a110c7ff02f2217210cc29f1e3d085600b824704961e2a109c01705620adc151824b0f4107be15b85cd0561074e36884e5071a3d4455785c6838f0e1c39c40538546005c39e873b10ea20bc26685b7048a3c7438a8c7919fa135434985990b3e176426580530da602c437541bd802e207a0d9c0170f121e3c08cc2a31e3d038606d80e1141d02d606f8a64812f005c410407d85461fca029c2a31b2901162238f3a8047005c4094021802e205a002ca53000a005c0228021016a008c602895901be025c18c4023816a302c011804514a60084002801706862acc04a88c1044e2dec37a866b0d4625ac19d8bfc8043008c022807d1d4e2eb401081c116f606f4281402180fa008c0028017172206cc6028053182200845bd81d91816157435b87e08043294c011804500fa3a9c5c8805318223b4433a8633036630140248bad000a005c01081bd00c219543f0405383663014529804900fa008c022805318160be435b825f03f208b455985c9003e026c2e7811880a7011427f8ea7175a001400b89fb096a0764268856f16f606f439687e10e521f7c12f8d391a0e0e240fc861b0ec6014c5fe41bd800a005c12b80ed08c623020d9ca530092008c022807d1d4e2eb40028017068603e455987e103660b0c60541b3800a005c3ef8445008a0d0c559824314a6144427181d91e1e2dec3ed82010616342c5fe407d8046294c002801715be06cc5c881cd181601f460881bd180a157417c835b12c60ddc4b741bd804606cc5c881cd181607045bd8a530042094203ec02303662e440e68c0b03822dec2548a5300422b7c023804509fe136c2a68359038e2eb403e81bd180a0be40308ee70c59071e10a8356837b139c52941b3816a302c52981b307aa30120d9c3e315bd02d60f180239792294c02284b100462f245298005002e011405a8c05037a302c2b482bd036602d46028bc9037a302c2b48a53000a005c0e18b7b1756084a0dec1d1036702d460280231792294c0028017172201241cd8c11073223040d98221175906ce0248005002e011412681bd0d0619fc23f84830cd219e47558f1516f608cc55940b580461ad428140239792294c0028017008a2b7c06b8023181602d4602856905f21f844b1811306920c6205ac02318162f2456f8045016a12b460840b583662f245298adf01ae011c0028017008a02d46cb89f906ae0d6425340b589b6011427f8bc901ae011c27480b48367008c6058bc914a62b7c06b8005002e01145c886ab03663012011cadf1792294c0028017004630440e981c703de30142b088f683df01141a18b7b00422f2406b8005002e2acc7428079194a1a0431c809a83a72f2456f8c11008a294c06b8047000a005c4fe89fb17220b1c2678c05037a07e428b850509f23462011cbc914a62b7c06b8047000a005c02280231722071c0e98c0503de365c4fc81130fbe318c25041ef96f62f2406b8005002e2eb45d58c81049a120410c41d3808a2f24002801703a6365c4fc835915663a1414341d396f62f2400280171baa2eac19e824d17fa28ac341402389a2)) (q (ReplayFast.packedGroup 6 0xecc15142b3890e39da158c0110356386a0c5c19f0315034e0698ac2854f109c11ec23d054508fe11f8c6705450a966a78b1e8547202c00b88c084cb090c132826e853f0e1c1c08962852b31a45f38c330ad230aa149c21d1c2d0a4608786050a050a3e0298304850f0a1c5ea8bdd0ab22f7a143c2870ac615745f14287850e2f5a137cc210ac2159c61742658abe15a4613426387fe0a5212fc5f9029a0f2a119c9df13b108b64ec8ef31365089e68783a91e9e16242788e0a83ef08145cf41d386ca333c5ae41bb981e06ec5bd41d1963e2d441068a76838f114c537419383261f2a0d6c79100a61f520d4c79d00a61faa022cad5008a035c06e8a6a82cf158c5e1401d8bd2059c00e829104c60eba0c9c7a3054a1ef20bac5bb0459056e02980c2826710e4215834f04660d32095c37306ea0b94668412594c2295c1df8a2682330cec6cc40e59a72372a065c59114fd01a6061881c80cb0d344fc834e80a7022c02985e702ca021c06540538196014c233844508d2005c03280cf011604644658e05015e148c1c284710d861aa4072812b00d20492095c0cb0116179c0b283b508ce0c84229843c824b3a4c494893b14f2259a072c44500ca148c1c284710d861aa423480cf0116381405780cb00a6179c00b811902ca0ed4233845300d210f470a896480cb0b74065805300ca005c07288cb1ba61f943f187cd14f21f4a072c77d0571032e02982a30196176c0b2861d0552374c72e88c70532106c14840cb80ca005c4c5897b0de624da029c0530116179c0b28087011603066e685c11cba374c154816518de097c5974053802e240402989850de624c2029c01700a60e3c48083f7088a11b436286b302b5014e0458dd300a5022e032808a80e7021c173831e80cb059403280730196030406782650bc2074c6e182991c71032e032807304ca103409c816508ce17846458609002e10141e38087064a0c9c6d18e430a9e0f6446081f7170a2edc10081fb15822f9c5b282a6818301cc304801704de16a43a682b480e7206c62286c50d66005c0ad406580e601941da860906463a7c137406580ca01cc13285e1019e059422b832305de0f9c0608ac70266149c1ca829905f635741b940c1802e0194039826508ae34842f0816505de0f9c1dd80c1088a049409c80cb065636cc29a829d062616f446f40cb888a11bc367864d015e368c00b88c101ca23da060c32308ae11a41bd838b12b20dcc3b58ac70a4e030401d8d8e80e701940678017053e0994065844508e21b1c36886c50ca223bc47c83fd0b6e01cc09188df1afe36246de88c08197005c47980cb00ca04ac132415b83a223e2095c5270bc2033c00b829f1aae16540958d26819711a403280cf0762005c14f86090a9e0f6461540658c12005c0658175044e019400b8e7502ca1ca40ad4175802e1d3416e8609002e0ad403240cb802e0ac43048445002e05dc065876f0ed61ca43ba8e8f1b3608841af86c2819706a40c9801702ee11a42f08407076a0b7409c846702ea032c3ed87e107621f8c7988f288327005c0bb860902721114159876f0ed61ca43ba877b1d1e065c0c986c2835318240324073880e2cb468f406580e639d40324073802e1f043e681c719e101960328467027201c40b28d530e2e10340d48d9b015e065c00b85cb00e606b2032c01700ca1f8c3e087cd053e0a3a032c0171b3637fc057829d073a23e41498d611252019449d426f8116099600b88fb04ca354413742b982ea1f9a159c017044e0acc15ac7bf02eb059409c819702c6354c0ba42b3802e0acc4c5897b1292019449b42b3802e0e741598399126a01944a342b3802e2ca43df8dff053a0c2a158ce750f7d0a8e00b88f311a2384c47d4069881a074c1d0845305920f1c034834f059e3844153429f8a4a1a42149c0171256019449e41d19abe2342095c12b11a106a60e881a909ba0c6c01f8c6c851f04ac6d042878aae2f62138ca311672037453b4087876a021a12fcc570b25094e22b870707ce0bba116c38909ca2d8a113c2930e5908862aa8220842b03442c7407384ba01ca034c2bf00d1084e0158c0a83a72bd40e941ef894a1a32034c2d500d1074e16a8270837b17ac14741b380562f220d6c2a111fa23cc22c88f082f7202400b88ac82f32df45dd8b6c82e329ec5478afc82bf2a641068b6082bb229400b8800826b10ac6a6412980560c12092c3f71da904660d681ab0dfd045601582b88167091432c40b1943e2d42049c1fd176901962dd8dbe808b0acc50e402b808a005c01588f880a7005c3df4045902a113c6bb85030736102c73f8d29008a218441b824b026a0a7c29b8660808b01141cd802b089e102c23a837b1a52094c08c869304960ad441e4045902a113c6bb878d0736102c73f8d2910320a840bd88248057113c6bb850300a601140158065089e102c23a837b1cfe34a46bb8c5f08c2005c0af85db03660c046d188c1012a092429c892b12ba3524272817912010116015806502be014c00b844f081611d41bd8e7f1a52358c6bb8c5f037a179c14d81f9008a089c3ee87cd0e561c9c3f283f901661f02022c15f08be005c0228971125625743b68771127a112c789859d080213940ae81350b7624042e3853d0ca20bb433d86fb083217542eb81710a26049409486b901260b6416d8628808b) (q (ReplayFast.packedGroup 6 0xcec118814d163e344c5a4428793b2344c4ff426f93e227641348a0c84cb0cfc380411182222bfa129c231014508f60c3814d05a9089e16a8098830f0af45b7818717ed085604c81bd99ce2c7a0c6cb7f1616099c5f8418996fe30b41368b0a830f09b4581417788661de414b416382c60e3c1c588ae82c71eac1c487ae82ab0264711881a827b05dc00b8264825b08ac11a8112824b26f44da82671381048e4df89b704ce270a08ac229143e193c13c8489088e028a077c0231d31028e15280988047028c01140b7825a39e2051c1151c5a025a04cc2c311a1022e5cb892501a22a7a036c4c107a1010e0de8130801b056c05b82a1001a14d42078540804f1304255400d904a003405b81a702ca04e4150808b0886026435886c308d6065c6a9818d02c602bc05f854f004e010c1138851185603cc03640438746010c0aa8c2a8133174c681860f053a065405780bf08922062045ca711039009e22c884f0e2e048c1e1882a801b29c400681871045003653880270312022c111848101520f340068017016e0a8404c80a30a9e0dda051c017019e028c55f800300f618dc33c8ec71b05028e067855b09f6153c560800300f6312204ccb9f176a15940ee8bb2804f003400b80b705420624067824719de028c2f0816501de094c0928b9f154a27ac5e98205004e01ec74f8be501320c9420a84730c762bfc1be8be8824b33bc15080cf03ae07642a7854115822edc60e8c331bca01ec32340a3816e1254019800481170f3405482570479003618280b705420624029884d0146104c20e85d102ca112c1298cef10860e0c077813d082a10640068033050e2f14045826f08b2049417583a3042a2ae2143c1650bf232ec660413d8542014c426845706a217fc1d18595108231dc42540ef890a39046ab40a388ae02dc0d3844b19de0a1c05180a7088e390409e8487091212ec59a854901dd0a1e0298d1b10960ffc42682a106b2210c6db83830e3a1c7c3568d111c1e11b4422841107360c1c4204189816e062424082170542153c0ad85448313115c22285e11d3e0fac4fd844504ee33bc6d9818901ee0192137c08b108e210c420835912a6383a132c22710be0dfc429422787120e0c427415587062172077c2a102ca2d9407580ef02a9022e422808b12e505be1e684a881d70a1c132856504dd02de05b8d9a817721c44398d25107502de05b80eb07b2128c05d845702de0a6c07a834b191d05be07583d901760d2c26083a904ba045c01981b881db13841af40eb8176114c0b78457053603b407580f51e9e0a9c64484051b4d03b605d8453075203b41a38c8904ba1be2076c3a90176115c0b7829b06a203b42c2840507a5061e00b8053130105be05d845308be0eb464440bb896209741d480bb03ba160a05dc3a90962097457984b1075202ec11381b704ba02fc0d385530b120d740ef818702dd089e12e8226869b33bc1a640bb816e02ec2848507074912c605b83d90946149c12e8e410536323a1d2c4671626069c73c83a500820d3a256caa714da09ac56143c195fe2ef41358be883f307e41e043bf83f20efa255c1f919550c860fc8320844f07e4113417d83f205f20e9c1f903a50a8e49782a28023004415144a99c5e0a8a099c133054502ae05582a282330464151408d83f20232253c53b054505fe0fc817e894b07e46e0416f82de0a8a1d5c3ab0545128e0fc8c8c8943241c151449d9cb60a8a24ac1f90c01123e0fc8e3e890b07e457c448383f23872098c1f9026103a60fc80e889032734151447f83f2317223ac1f91a3111ce0fc874287b70f6c151447183f22a02234c1f90efd118e0fc894c88bf2c14151445d83f2187222dc1f91969112e6d182a2888f07e4705444583f2143a213c1f91a09106e0fc8e3a883307e4791441583f23cb2205c1f90fa1003e0fc800e880b07e46d843fb83f237ba1fcc1f91b850b860fc82e087ef07e428643e38a420a8a1eec1f9187d08c611882a2837307e40dc422b84560a8a111c223054508d611a82a2845f08bc151429985320a8a10ec21d054508a611482a2843f087c151421b84360a8a10bc2170545084610882a2814b0294151425b84b60a8a12cc25905450f6629582a284830904151423b84760a8a1eac52f054506de0db82a2846f08dc15143d183f214ca14dc1f90535095e12b82a283e707cc15143cd8a620a8a1e5c867002e25d2054c0a905450f066e08037172a114c62043bf81fa359a1d9ca1f16390076285835e8023004400e4073802201ca055c0110155039600880e4834300440d0401b8022006a0b5c01102d506be00881ae80db004403643af80223ac21d5c0111cd50e960088d7886bb00441ae413d802204f21cec0110d150e6e0088414873300447034387802234e21c2c0110dd10d7e00884a282bf38a42a8820302bd0cae526855d149d0c9e061886e8643123c24e431f86aa04141a6417782ee25844b6837f12f90c4e25089590fbd0c2e4ee89eb03fa26c2180cb8704022b0a0c8cabd170208045d9418983221cfc0c48c5085f728741058a4885df099c59d42ed9712082c54242e7826e2a4a16ecb8d17a22c545ee42d98b560f3216bcb31163e080453b42d5963e2cf41348b54858f389423942bf8e9a005c39842bd8ea61cba15cc1ab034e3cac72282a2847308e45ae82a2856b) (ReplayFast.packedGroup 6 0x21a400b897682eb20cc4258175108106961218b7d007a0694559804319de080c55b81b909762af40ed81c3044e287201ec243041607f46078bb50132010c61c82cd007a09e413542cd841633bc60d81b9097630c40ed81c314ba0b345c94203813200f413c84ac832733bc101819303fe2ad40ed8a1b03862a2c58a81dd1575064e1018cef152e076c0ee81c30325080e0fe820b04050bbe21e82c304da26e211ac0990056229445487f90de60942101ccef175e076c51e81dd03862ec458a8b8a831f056c151802b0406063c6868304822b0a6c11a811507da07d20c5c45d03e9045611a81d5053600ac2fd8115031638140b286ff0552187c6958cba822b0a6c11a81d508ca178404c802b08fe07e465d86ff033e045420f82ef076508d6232829b0bc20264015834d008608d423f81f9197610845ad86ff04ce067c1d9434d853617846ab42a385461e8206cc0d917ca2f9c2ac8bda866328244f6820913b10bb60878605060e008c17642c589160ef45a482c5163e1d846fc42c5963e2d2451882c5169d05462f0827704f20542194c49d079a10a2180c30117710a7e14f896f071a257218acc610c3613fc1c34219843226320c7c315031d0c961c38618862b2c041c585b284d72fcc1358b0c861b2e8c57d826b17710c1e15187e685db0a8c3da42e7970a2edc1008ac085ab00ac14d819f06623a7a151c2a309fa0b54029824d0fa638dc3f142d589fa1e4a151c02b0c12030c3cc409b83aa0b5426382ed0bda0ed421883b907ce10941ef8cef0b6207740ed82e70d0e0c74151833b073e27ac04d80990b4628144d7899f140203742b284cc81371f041e5824b01350bb61da82d519de0bb41dc84c7086616bc25042ed85aa27ec677822f086210940008353061a1ccc32582a30446280c50389eb134226c42b280dd0fd90b9e1f383df07463cd216ac3e707be0b9c16a84470976313216ac2e705aa0e840d3843107720f9c21283df06aa1064019831b03b20e6428f8c9f06150b9e218842505ce0d5400089fa85cf08bc4fd42d587ce0f7c18b81df06290b3606e8ca6824b049472082cc824b26f44e28099006e0a6c09289b504f209b450f89cb0bf22722166c621143e2722161c9d713b210f215ecaf101310a3e20c834c84e712f46f88cb680d300ac034425584aa299a134c4450509094e16188288483033c05642378946002c4b4407d80fa205200ec1ab003908d61b8823a846315cc166422b8a820a8210fcc8f046d08561b28240840721741c08850816b274c4fb820913c102764ee89f70406274a045c08b14b2027405a40c5889e09ca05ac0c5144101f600b807d1049022e04580b482ff2ccc1948a7281c3022420d409d81c22e5c52c40939096014c4bf4043853605fc2428427006602740e181dd0bea17ec0218be5090a05fc2138033013a070c0ee85f50bf6010c5528205173e12142138033013a05fc0e181dd0bea17ec02189ed13d6111421e4043812609e402182fb14b9010e677809304ee010c55f80dd172630c46538c1a8087085410f8042844f2c54546421f841626ac4d38b151345085610589a513522c544d641eb93ce27a421e4093834a082c04941a5953207fc55f419794ee2d441058b3881c32e5c070417f82fe17e4229848a813b10ac04e817f8bf205fc245419383fe0bb41738a95162a284a04ec427085610e404e401d89a200720c7c7df00a61e4a0b1c44506a5054613f8042825b118c08940db813223e453c88de81b303642b08567186d036661480d58ab630aa05dc02b0175032e1c38a7c818b036c06a8a148117036404540b5924a038c05a400187b20002016cf2f013100060168001018a08c411580990056032c0cb812d028e0a3c0b9402d8002031410f82310456026437f82a102b604440b9802d031a15840b181511709058e27f854b0a9e0b943834151923a099c5fa413f813217e40c3407b96c201ec57d40cb800203141188099004a06f203dc26d1771009608f827b04ea063a000c00102a601bc03a80cb005a2d32000c0c5043e08c411a822b013200ac0008151033e033c0888163027e2bec536802500f5058e04c822b04620314088821f046a2d845418a37003e01ea09fc099045608c40628111043e08d4133802917462a9c03dc07b0dca0692000c001025b17e425e8c92800302641158231018a051c0158163033e033c0ab821f046a04b417582990002347c09f400197722b0c53080011dde06920a3cb6915fe09b45f4412d82c6055c0628d1f0056051c0b1819f018a08c414c8193025a04fc5884193827e2e1a096c2310362055c115809904da2834016812d0ebe1e1c3a78f3082c703141188214828f0314118814702a2047c10a4151818a094a065c02b0626008c0b1815c818b05440a6814f0286087c1188235045603141b082911662274453b8b1f167228c43af802500f6037459380491de207aa062c14d029e08c411a822b0362089c13a827b04fa032c66a8dcb13a209940628117008a064c5a340c5829a053c132860712b6045c0e38b950189089e1188226836302645a589d704d2282a04dc81b12e500b619d83cd043e08c411a822b00560af4245813f183e2ee45c38ac3036201ec01687630cca19ac17586790c7a3b1c04d8c3b019e3864069413f8132302409f8908857b0cfc19d8f05077a)))) (q (q (ReplayFast.packedGroup 6 0x24006815f0a4e147c2968018804b115c2f082bf1a3600fc636816a80330a6c004815f0bf208cc03482bf0032032c1c381b1093e1364562401980120a842a7822105cd0056006829b0012057c2fc80a30a4e08cc03484570bc200a404c802b027e09ec1778323065e0ccc1508189027a078c18c400d83aa000414d8cef1a3617840148009057e01541858eed00860164296851f082a005413d827504ca0394089800d01990056004803d013100060168025001200ac0cf800102b6005414d805300320552029c05d000209ac00a824500a60a6c016802b033e056c01280091e3a3bd434c82031a22102c49f815f10ae17e41e3405d800209ac00a824500a60a6c016802b033e056c1ff8f1d1dea0b1c34c82a11a2224fc02e886b07f2216a02ec053000209ac00a8f1d0d2e1b441ff82c705420a6c2f08d591c11014e00a829b005a00ac0cf800102b609ac012800901320c9c42388731e3a16dc34b86d100c6219400cc40b04be057a00ac299005a00ac0cf800102b6003e0078099104a20846a88822801f00ac05d8846800300b4015819f004a002415f8001001e057437f8dcd1cba3c6400a80190a8e06dc1c3400f80120a6c6e68e5d08ba003c0fa81dd026d0006016802b033e0094034800103160a6a000c02500d2090c016802b033e179c76980290012000402e816502ba0aa437f8dcd1cba05dc78c8c5704b20da41b681e3049a10f421f805302ea0adc34c8d11025211bc365899280a700b4015819f002e014c0498313121e3ca44b0405d805a00ac0cf80990f7e06a40d680170b761e646718a7904c61f043cf859506c500b6012800914ee2cc401682d7163e00045a88b6b0cfa19a46b4402d804a29dc0148a3100ba037459c802d044501761358d3100b900b6012800903aa198a012c08f00f600b40148099139e274403b8de307e20a94012811f04ea0fd40bd8407018501de58f80291462002459880e300020a645a88ccd09f601dc2aa82c481c7274400480ef0161023e03d802d0012023c0008b31163e2d4475d810e811f01ec016829b08fe04942f08d57066e0d2474f81c71bb206f203dc22f090a39041a6402d829a00b403d802b033e3b4c04783b508a63c1419e833505320594167843c811f0a64245407b805a0004114802b033e3b4c0048099011e05940a68157030e01ec0a38d1f04fa06c472a81890222038c3e78b87187213ec2b38076822300a404c8a37144e09b4530408f853200b6769802b033e026414d81650bc2115c0fc802d030e17fc1308337169617f2016ced3053617840fc84570056067c0b2847f0052002415f8099005a015c0ab811503c632ec1288297011e0b54595829d015a2c840c68709031d043e0148a3100021c8c5a840ef853617dc0fc405780122c6c02b8c708053054c0ed814f001207840f38b3116722d3c5758b1f005207ec69980010cca1a745a84069801205c403440a380120c02034c0010475016620c805480af002458d8aa31bf9015600481a517ca07dc552403d861a12b40fe83c0805b17e41b082728013048c14c8277024609e410b8099021e0024584802d02720152004c277024600f42458df7021e170c00480a303ce09fc13c8121076a0ef40f98217043a084415f814d195a02dc66a82ed050e256a016c277024600f424584071bee043c2e1800901460ed413c82170002084404c8b09022200b41fa80551b66056c4aa85e500ae16140b9405581de01a406d8218801309dc091803d0916101c6fb810f0b860ed40f9827f04f2085c10e8211057e02640e781bf001204ec02a8059035e0bb41fa814d1e5d028e091821704223a1c3c3812304f2085c051410f824600f413b848b1b9616fc10b821d076a0fcc69b84070422043c309415184ce30cc618855b17c104be04c8a0d058609b44dd41238246116c01e4123807a0a0413f84450246109c262800b034612642d585af0bf60f840be4123888a0a0413f827704f2054415f8099053617ec1f081790c9e122424884991cbe04bc1d78709061e0c7c08083c5024505e614d85fb088a0a0413f8279045a322c72f81a3172a023e04c8f2f04a2023a0a8c03d08b600f40218179007a054472f829282a30a6c1da80430bf217ec198815082f7378c6e5403d859a085c01e83dd05460a6a01ec2cd042e08dc0bd8279013200f40ea83c082f70b341408279013205ec6ab8e41095905ee0bd82cd84f208f404c410f88ca05340a78e871a621d7c08742679a2e2f942ab856517cd094604c89ef13ae099c4dc424d87ca37aa115c50507a1019622280648443088400b822a82eb211c0ba8848846b06945e441bd813200ac0cf81bc82cf08d42b38166846b2ffc2b28bc0840b2ab465c8bc283873274644419380661062087c10f0c0a01720bdc29b042d03b61f383b901d905760158e04826f33bc0c981db0386057409b8aa1153a285458a8a86826f081409b8b8917362c5451c415d85ba291a061c0990056030c0aa802302ba20140bd8efd04a10556126884a8187005c061815504690a8e15181a2823729bc08d411d94de0472151c40b172903f607e8e7c82d30404058408f82d2310421e808f02bd04be1da8440816f04bc05b405780ae0c241b382e884d70a8c00b8306849b0264015884504d6213202ec24d00461efa00fc01f00b909ae77e88468407) (q (ReplayFast.packedGroup 6 0xec08281010146020400384b9066a1842003c05d03f2001c0f88563041d013e005800d0146317c0ce8c88806f04340e8400b8016013c01481d50009002e01b833b097e12ac02783490052002c093817d03b20844150400b80160b2401082d1067612fc02783490052035c0ec809c81af06e406b40ed812e038e272821281af071c17c8190809f002c25f8029006e0b24199833b045604b475383b5011a1184232808d0256038c0b5400b869212fc0278c8905a6002c19d84a3013b008401481c7024e0be40f18190809f0cec01b8345009d02560fa8028809f36440514037803600a60278029069200da03fc31b004100de03f80370145024e4b6801710bd00de014804f068601fc1508001006e13bc2688021012a08ca01bc00100fe00a401b84091e7d00de672803680ff00dc014809d024500de014804f0a0600dc025807f0906024a01ccc5f004100de0148343009d00a602780ed007200a431083fb00ba04640148503006e035c03b40ad885a0a3a014c05d009e04c409e82a1015a059c2478028827b04c400c822d0247392c0104119824607fc08c4131875204f2027c04f001104b622880a2809f080c027812d026204f40274131828e013c0988113080a161a0a3c04f08c6044c2bc813d874e028a04ac03f0ac2023a027c503045e013c091813d05f60914124809500ba2124098c33b0af2030a06ac3a10041030e1d08215004100ae696802a816b006c10a40ad815a159c2ac8186815b03540a340a7828e0554178818e813b08d410a400186320002040cc7f038501ee16f802080d7122c087405988120082021cd91004100060008020804b30541798c168033009428e83490036006421d842f086a10ac0988202804b006c012800880530b840b84025803600940b8833d05c21612012c33d003601ec2c2401b8032009401d808100350096012801906f2105c1d4816500b1009600c83490a3a07542178435087610ac09880a680370974056401999de009400c801a804b006467780a70516009419d852719de0264167823c804b006401281d50011009600c800c8037030c00680430c0d00660358349067a097400d84c7097200640b8401b869201ac012833d04ba1624276801b005101ae0358621069200a40ea806b869200ec0e9834900760c3c00a402586920cd419e803b068e0f840ee83e707760ed40ae809d016a06ac04180251cf237740358cd2816b077405a815d876a026c64440b5869202d4080815c83bb0d2419a8347087a33bc1988ef719de0cc401d81b1061e0772038c071004108e618c8020846f080c0048c9f00a901d603a8020812f025c47c416f864637a4010c02111dd01961d3845100ca05ba11ac579045908ce0a3812305e6063a0afc15f04da043a117c07701ba0452116c1a5001e0bcc01f4229817632641e44223812603b210fc45701860014021808c81db01dc0768176843b01740888557011d072e2f38314800300040e541678002059a10cc00104a908160008204816b000405a421780020ca20bfc00102fd0276000809c8097000402541278002049a107c001041d07c600081f081c30004070421580021632108c0010655082e00082b883a700040e9401180020042027c001009d027e000809e8413000425342038002323a0fec00107b507ee00082a683f300045bb41f7800208520f9c0010519077600089da839f000474141c780023a020dfc001043d06f60008a88837700045ab41b1800227520d7c001155906b60008aa88353000456b41a580022ff20d1c0011749063e0008bbe831b00045fd418b80022e3a0c4c0010c05061e0008bc682fb0004528417b80022ac20bcc00113a505de0008b7a82eb00045b84173800208fa0b8c001047105ae00089f482d300044f9415f80022c1a0aec0011389056e0008a4e82ab00045e1414780022f0209fc001155504f60008a16826f0004539412f80022b32094c001164904960008b328247000451f411f80022b6a08ec0011595046e0008a668233000451d411580022aca088c0011815043e0008c1281fb000456f40ef84160172076c20900b903960008bc9166e2aca071c13d054102ee1918624800b000405d844b1b5639f45d585270202394400240bb800202ec2258dab0a4e07d206dc001043e0d0c11c40c3800227f205dc03d0895001600080fd0009029e0008e7c8147000400240938002242a047c001182101ee0008235095e389a03bc001179101a6000811880630d6c018406385e6326c62d405d8002303a02cc0011b59015e0008e3c80ab00047424053838a0fa40764043800227ea01fc001180900f60008baa806f000431f8ad0805b000459f402b800228ba014c0011c4d00960008dab0002003404184a5057a0a0c1bc844507ee0a240128341072a11c470f819f024a271c21e4025801a0b842c2800d05c2078c2bf402380022d1200cc2e10b0500560008daa801f0004529400d800206ea004c2350003003400480010532003a000c0151ba6000200ac00d0fe600340118814801b00ac18280170012036c14c82ae80130a6c2f0809908ae00340048e41066e17e400a813f04f604bc65b82ef14150056006800906920a6c2fc8e410002029c22b85e1013200dc08e811b04de32da004c001001a0a6c2f080091aae12140b48056801b000414d8015004a) (ReplayFast.packedGroup 6 0x131c0978df71d12084a094c4d31d11049604c82c100b601bc0eb81c500ea04bc01b813b06f60cec182893f07fa1b1c36886a702620bf41eb82db1a6a049402e844d025104ee037807503162d3200dc01b014504c617f83cf060504660908e78820307ec044808a81eb0214054407d852a0a8200bc01700f9000e00b800281d7005c40940dd802e1fca06cc4bf0261010e08a800f01ba2fa2000c12f1bee000426881e30085000600b80010542094c0978037012e167401f8c350ac630e202cc0590806048a021c00101b20a82018c0970b3a043a000c3790a862bcc00d8001008603d2000caf30132124c243812f020203ac11280010062124c243812f08a60b62000c0eb029e0002075c0eb15e5010e021803e806316c4018410195e60d44075c01904b1010e1c08042810b005c04240938712024a071cb990739035e0168407024502de00b8814810b092c40a4017831a021400b80b50275021604b8191010a0de405b80d7197e17cc6fb84c31d12038a06bc08506f20a8405b84e50806035c0e4821281af035c071c08506f20a8407180b681af02dc1da808508c2100c1bc8e890286134a05bc3b5010a113c230818d0bce35b40c88403057e04040758f2702320e1c06b80b6823302140758119015e113c0c384030392052c11c4191816a06361ab8084827724cc03540358646363c1ea834f006a048a080c1191e1903ae08c85f281af04ec0754085802e035c47a40438716024a00ac0430686063401d8014808704040c6804303220a8400281d7077e03a403a803f002a02141c583810ae60dd4049419182021554027404386f2113c1508043031f0e3401f418d8a3600120a3c4c1028e086a0c5c38b060906260b88349037d03e607c82a0808702bc021418780b202bc23b41278646049a0c2c379054106061ec82a081d703ac1fa417d84b20a82093c07b06e5033e0678126818f033c063417b819e067a08bc1170a050416082850280e301c428140a98152140a0bcc3a90a0505de1d3850282eb0e5c28140f781ee140a081c1030a0504360868502820304042814107820e140a079c0f30a05042608485028217042c28140ff81fe140a0b5c19b0a0505a612b8502817b02f428140bf817e140a07dc0fb0a0502e605c850281e303c4281401b8036140a0afc065046d02b621180ac82ab07cc0e5414780ca08aa09fc065042d009e032802680db0194036413d80ca12aa09bc06508e904c603283d0825f0194225412d80ca0c82095c0650799049e17583b082470bac1694021863a008208ec3170041046e1c8802082330b24010411385960082082c3a3004103e627a802081eb13ac01040ef89e60082075c2e30041037e7648c6a81af005c46f8099012e0ffc3668a790d8e00dc36880651b12165415a408f812a153c04740c398be30ac1bf802080df01bc28140b580ca0822057c39f004102760b3805c8053160c014408b8116026e0898502812b0884150406580ca00140c9821e8103077c1f3809b091a0dcc0108081048a0a7c0b44081886a10cc4f189e505e207aa003c3190042020404a80071485025617882f91481020618c8081004102360d68175040e063a03cc18100f102065ea8a4505e62f3a03cc183030a0e12032c4570bc20622031c37f001501860d680ef031d017e0aa80ef035d01262c482a08077075c0024037855e208a018c15f02ed00b62068020802307cc0084025804a2952014c0eb0541006e12d8023020e0012003cbcd05ee2f52002c029000a001c00d8001020a030c0fa401b83c600a2005c52310310016003800f005a286401d8037009201840318175023a002c00d8001038e12d400282e705e601e402380d10062190c318805e8037018c016800b0092003c030811d01a2140c0408028801701240078061005a018c08e80d10a0600ec014800b006e1414016806302f206c4003803b0002006c23a4063811a00ec003802900c6002c000406380c600dc04685050076001c23a80650145018e024800f00c200b410c80d10a06080400381a3096628640148063038e0206086872080c300dc0148ea7009200ec01681f501ea1c82024c0290092046c01d81f501ea04da024c03b00520124027c0cf03e9001600284aa809300a42818081001e00b400381ad006e28640148001027e0bcc02380af039a06f403082310c5a3b6c0bd40378076003c003802d143200a402e804f006e000438d86e105e61a9431a8095039a07d40de80cf0092018204ac05d0dc21a9431a82f3041a037c0e68455037500de016803b005200dc0fa408d80760252040c10d026d013e0d6820d02e900ee016800d000e00ec014402d800e00a4040802d007715f42bd8000805b0454014800f007600b40ec8007005200040fa80cf01f206a408f8ca7025d00b6007803b000e00a40688503009e0004086808d0252034426f802c811b00a42818007011a0002040c00f0076001c027802900ba0004040809d011a07d204ec09d035a062c0c681f5019e137a04ec1f5019e03e404e86150d4a18d405a8455025d02d630a86a50c6a316a04ec227035d0236086802a8103001c0278001005215dc02e800f016a0694088808f1c8e07ba027c1d9005100ee0e0802880170434005401b825a0232005ce510145001e0038029003607d2003c0290036002c01482a1009e))) (q (ReplayFast.packedGroup 6 0x6da004c0090045004e0f280a28013002c00481530145003e001804300020254067854f183a1d8c5c2400b8002000c1ca83d9001609640fd400b84b20394117804b001d00260008379015e0e4c15080090016003404b84e5002601347448491092e1344065401386f200041c98009001600340608eca801b02542a78ac114be034457181991d95002e057800106f20a841c980b70016025404b80850802139453a86f10da235ec075400b816a00dc04b81ed1ae20372004c44f02a63ab2002c051001d000e0008003009e15f4002800d002a008a002c03b000700141118033034e000400b822303be002c02d837b000605ec09c80090406024412080e900260e1414e80e7055a02da00bc245016d0026000822303be002c0bd813908d2057c00b833f0a0a13042b880530011005e000822303be002c234815f072a012c00c844502f604e409a806106aa065421f829d0446077c005805f0002035417a8305016602da004c44508ce09a46da816501c201e2001c00301b611a40bf40038002002400183950cc6012c56440098002090404180088017019401b800106f202bc15082490a2a025c272801706862f72004c3430161000e0cb81470cc50006001800b000205e41508175020a006c0048045067601bc015401b8002006c004c10b0011006e00d800102f20a84005804100b9006e00180010686006c0ed829080370004079833b0006002c01581048007000408281790542000c27280968007006c000810301ee0424005815b035e047c001863b0c62011c00f401b8002040c0bc810d02bd005e102814700bd002e271800102f205dc0ba810506f6005c095803700160c1432e86c70d4e337402d80a2802f00040bc817700ce00040bc8017015205dc01881f6802f138c0008179054204140bb837b00ca00dc06385150ada1bdc688865d060900460f08004800300440f0800080230004004c00502d10006049801d0012005c008844f08f6008425f801b0a9e04f415d856f0452000407881e88037005c0498011089e008425f807118ea1bb4050807d00b20c4400d4011802e00740048011004a00a403b807d0b5a0b9474440258012007400b80930416004402a854f16ce3b24044800104520dbc1d58345057615bc0f484d7006a05641da8148802f0074049800900220d4402b83e3007e01a42a7854b017602fc00b806f004901a6004801d011600fc150807b002e01a2045c03f003a024c004844f00e20d3c00b83230a9e025460c403f8126029400e8009054200fc0df808b08c2113c14283230a9e0254061800a811700fc02b801d0556002400e809300f6153c0fe80bf017501ee004801d002201dc05f83c880ef0a8404a808b185500fe004803f003a01c4155405781260d440048057002101c60b5847c803b0024049807101120f5400e815480e30024049815e80af080c2828147026e036402b40098126018c101800900de118c04d406387b2022200ec09302be02240318071028e007403e806f0136226c0f4401d81260224038820b07aa0f8c1c3806f034200741db846501360fbc08b4071812606fc01fc031007e0a82031c09302be02241ea83e30542082c0088c7507be025c2728071037e0004099843706d6018c192407180220a8404b84e518ea0f7c049844f02be01c4127832300c700740318c2480e3024c105808907aa0f8c065402183f6058c044401b819a026a008c0210bce008404980770036022400883d507c6082c192402180ee00440b78093003602241ec808e802301dc049801b01120f641ea820b011a049c191807b017a02e4016807101560084000818902260d1426883b70ade093c008408d803601dc049801d00e208e40008ed70311006e00d81070045006e01c801a803b0acc6f984d1003a126c0468350818f091c05b40938152024c002407780e2001201fc077022215a401f40ab805a01c408e40a5884a10c41a7408981120d42049c0fb00450236000817281170dfc04940558012009c02a405780ae023417881ce811300040fb407d8b0e01f2034cc191796158460b4029897e12e4014405181fa034408a404380a2010c057405180e602240284043800201a4039804301130964051407988ce0a146d9407382a6008a033c10b014501460008068809b2af457080d114b5010e02181848097022402680c6808b15540fb817102a203fc76b4043800201a40f180ec808304442b280768063077c0514001825e00dc04c80970b3a043c000812f0096122a000c12f00020cb419c833d067604a4263804102ba069c12c817901aa048c02281fb006e026404b859d02f6119c0288067006210f46f8804280a3119c03c843d051637c409082b101a50116000833d02520494138403180ce09c40bd818300890006000812f006e00c404c4001825e122c00083d9009704a409784c71be206d46fb805101450006263812f199a122c6f881b51e4a0754000805108a604a4263804101ae05740398de7014a330c045804b01510296233842d02f602a41a94051825201bc092805108ce05ea039c1a700e602a405280ab01c605840bd4073834e105c080811880a304a4020815d034e01bc092814500a201cc0bd412986f20a84230812f006e0264263804101ae057404b859d0072048c27281311a7e11e40a08129186904c6150809709ca) (q (ReplayFast.packedGroup 4 0x2f6a004c00701e9000600180c50002001c0be4001800600040c780750011001e008801b0006001c009800b00e608e2005c0070026006c00180a7002e0002003c0030036001c000824902ce2f92003c00f13f200f400780030002092400d8349000e00bc19b834b0016003405680150a023104120400f8036000c04e80030002007c00781bf080a027a00fc01b00060a5200ec023003a06640a98008803b000c000817b02ae31d200dc00103c6006c0c280b7049606ca00dc1e7025e00dc27180010132025c2ce85c70e06344400480f902da0c12002c001071e0e3401c83048007008c0028099025e00dc1a08003029a025c2ce8f0500d5000e00180428033018c15040158aaa0202009c0190541003e2aa8026801b1554036400b8aaa04b2004c555014500160058009001a12dc002800307aa06dc0b984870b4e004a006c009000a000c1ea81b702e607dc24385a70086000426481e501de008c0648c61001a0e4c051400d801a033a002c003008600241ea8e7b026a000400a81f70016003c2278393090e037c00981e50009004e10e82a0801f000c00483d5002a07dc0058013000600241ea80150016010c214801b023601d401682b3001e253c03f401b8006010c00a800907aa132409f800b000204d421480cf010e122a00ac0090006) (ReplayFast.packedGroup 1 0x18001000e00740be80188003000c00d8001000e00140c08048800b00040018009000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20668 : (runProg 6 (evenMask 217) (s20668,get4 s20668 0) p20668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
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
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h30 h64 h76 h78 h84 h87 h90 h92 h93 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u20 := (R u84 Z989 84)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u92 (R u84 (R u76 Z1447 76) 84) 92)
  have u96 := (R u92 (R u84 (R u76 Z1456 76) 84) 92)
  have u124 := (R u92 (R u84 (R u76 Z1459 76) 84) 92)
  have u29 := (R u93 Z1466 93)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s20668 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5068 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1101,Z6682,Z1101,Z1101⟩,⟨(R u43 Z2250 43),(R Z7783 u30 30),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u65 Z225 65),(R (R (R Z5222 u23 23) u87 87) u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u93 Z1501 93),Z6942,(R u93 Z1501 93),(R u93 Z1501 93)⟩,(R u49 Z2491 49),Z3546⟩,⟨⟨Z393,(R (R Z5566 u23 23) u87 87),Z393,Z393⟩,⟨Z1862,(R Z7239 u30 30),Z1862,Z1862⟩,(R u113 Z2712 113),Z3861⟩,⟨⟨Z751,(R Z5781 u96 96),Z751,Z751⟩,⟨Z2056,(R (R Z7482 u64 64) u128 128),Z2056,Z2056⟩,(R Z2888 u128 128),Z4692⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z5112 u23 23) u78 78) u87 87) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1131,Z6736,Z1131,Z1131⟩,⟨(R u45 Z2311 45),Z7833,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3263⟩,⟨⟨(R Z273 u38 38),(R Z5270 u96 96),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1579,Z6977,Z1579,Z1579⟩,(R u113 Z2519 113),Z3635⟩,⟨⟨Z455,(R (R Z5586 u23 23) u87 87),Z455,Z455⟩,⟨Z1890,(R Z7307 u16 16),Z1890,Z1890⟩,(R u102 Z2770 102),Z3886⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z6026 u64 64) u128 128),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u102 Z2087 102),Z7584,(R u102 Z2087 102),(R u102 Z2087 102)⟩,Z2962,(R Z4767 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5148 u78 78) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1147,Z6822,Z1147,Z1147⟩,(R u45 Z2330 45),Z3382⟩,⟨⟨Z341,(R (R (R Z5421 u23 23) u87 87) u96 96),Z341,Z341⟩,⟨Z1731,(R (R Z7035 u64 64) u128 128),Z1731,Z1731⟩,(R u113 Z2555 113),Z3756⟩,⟨⟨(R u76 Z592 76),(R (R Z5667 u91 91) u96 96),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u102 Z1984 102),(R (R Z7366 u16 16) u30 30),(R u102 Z1984 102),(R u102 Z1984 102)⟩,Z2818,(R (R Z4198 u23 23) u87 87)⟩,⟨⟨(R u84 Z1016 84),(R Z6250 u16 16),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2176,(R Z7654 u30 30),Z2176,Z2176⟩,(R u107 Z3042 107),(R (R Z4820 u23 23) u87 87)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5174 u78 78),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1254,(R (R Z6883 u64 64) u128 128),Z1254,Z1254⟩,(R u109 (R u107 Z2409 107) 109),Z3465⟩,⟨⟨Z369,(R (R (R Z5523 u23 23) u87 87) u91 91),Z369,Z369⟩,⟨(R u107 Z1818 107),(R (R Z7166 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2626,Z3811⟩,⟨⟨(R u109 Z657 109),(R Z5756 u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z2020,(R (R Z7422 u64 64) u128 128),Z2020,Z2020⟩,Z2850,(R (R Z4414 u23 23) u87 87)⟩,⟨⟨(R u92 (R u84 Z1032 84) 92),(R Z6458 u30 30),(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,⟨(R u107 Z2227 107),(R (R Z7681 u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u109 (R u93 Z3141 93) 109),(R Z4864 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5072 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1108,(R (R Z6700 u64 64) u128 128),Z1108,Z1108⟩,⟨(R u107 Z2273 107),(R Z7788 u30 30),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3211⟩,⟨⟨(R u65 Z232 65),(R (R Z5229 u23 23) u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1509 93),(R Z6950 u30 30),(R u93 Z1509 93),(R u93 Z1509 93)⟩,(R u113 Z2507 113),Z3572⟩,⟨⟨Z397,(R (R (R Z5574 u23 23) u87 87) u124 124),Z397,Z397⟩,⟨Z1869,(R (R Z7271 u64 64) u128 128),Z1869,Z1869⟩,(R u113 Z2719 113),Z3868⟩,⟨⟨Z761,(R (R Z5786 u96 96) u124 124),Z761,Z761⟩,⟨Z2066,Z7489,Z2066,Z2066⟩,(R Z2892 u128 128),(R Z4751 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5117 u78 78) u90 90) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1135,(R Z6764 u16 16),Z1135,Z1135⟩,⟨(R u109 Z2316 109),(R (R Z7839 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3325⟩,⟨⟨(R u102 Z289 102),(R (R Z5274 u96 96) u124 124),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u93 Z1614 93),(R Z7002 u30 30),(R u93 Z1614 93),(R u93 Z1614 93)⟩,(R u49 Z2526 49),Z3680⟩,⟨⟨Z476,(R (R Z5608 u90 90) u96 96),Z476,Z476⟩,⟨(R u109 Z1930 109),(R Z7320 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2775,(R Z4010 u96 96)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6076,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u102 Z2091 102),(R Z7600 u30 30),(R u102 Z2091 102),(R u102 Z2091 102)⟩,(R Z2993 u124 124),(R Z4774 u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5153 u78 78) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1217,(R (R Z6828 u64 64) u128 128),Z1217,Z1217⟩,(R u45 Z2336 45),Z3393⟩,⟨⟨(R Z350 u87 87),(R (R Z5430 u23 23) u87 87),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u102 Z1768 102),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u102 Z1768 102),(R u102 Z1768 102)⟩,Z2574,Z3761⟩,⟨⟨(R u92 (R u76 Z599 76) 92),(R (R Z5671 u91 91) u96 96),(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,⟨(R u102 Z1988 102),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u102 Z1988 102),(R u102 Z1988 102)⟩,Z2834,(R (R (R Z4375 u23 23) u87 87) u91 91)⟩,⟨⟨(R u92 (R u84 Z1020 84) 92),(R Z6278 u16 16),(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,⟨Z2203,(R (R (R Z7659 u30 30) u64 64) u128 128),Z2203,Z2203⟩,(R (R Z3075 u28 28) u64 64),(R (R Z4824 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R Z5180 u78 78) u124 124),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1316,Z6895,Z1316,Z1316⟩,Z2435,Z3491⟩,⟨⟨Z380,(R (R (R (R Z5529 u23 23) u87 87) u91 91) u124 124),Z380,Z380⟩,⟨Z1833,(R Z7186 u16 16),Z1833,Z1833⟩,(R Z2651 u20 20),Z3818⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5760 u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z2032,(R (R Z7433 u64 64) u128 128),Z2032,Z2032⟩,Z2859,(R (R Z4502 u91 91) u124 124)⟩,⟨⟨(R u84 Z1038 84),Z6476,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u107 Z2233 107),(R (R Z7687 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u109 (R u93 Z3150 93) 109),(R Z4891 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z5102 u23 23) u78 78) u87 87) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1123,(R Z6715 u16 16),Z1123,Z1123⟩,⟨(R u45 Z2299 45),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3236 u64 64)⟩,⟨⟨Z247,(R (R Z5233 u23 23) u87 87),Z247,Z247⟩,⟨(R u93 Z1515 93),(R Z6962 u30 30),(R u93 Z1515 93),(R u93 Z1515 93)⟩,(R u113 Z2511 113),Z3613⟩,⟨⟨Z401,(R (R (R Z5578 u23 23) u87 87) u124 124),Z401,Z401⟩,⟨Z1879,(R (R Z7292 u64 64) u128 128),Z1879,Z1879⟩,Z2734,Z3876⟩,⟨⟨Z774,Z5810,Z774,Z774⟩,⟨(R u102 Z2076 102),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u102 Z2076 102),(R u102 Z2076 102)⟩,(R u113 Z2934 113),(R (R Z4756 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5126 u78 78) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1139,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1139,Z1139⟩,⟨(R u109 Z2322 109),(R (R Z7845 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3353⟩,⟨⟨Z309,(R Z5282 u124 124),Z309,Z309⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R Z7006 u30 30),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,(R u49 Z2531 49),Z3707⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z5613 u90 90) u96 96),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u102 Z1973 102),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R u102 Z2780 102),(R (R (R Z4134 u23 23) u78 78) u87 87)⟩,⟨⟨(R Z906 u20 20),(R (R Z6098 u64 64) u128 128),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z2100,Z7623,Z2100,Z2100⟩,(R Z2997 u90 90),(R Z4781 u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5159 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1224 u20 20) u23 23),(R Z6853 u30 30),(R (R Z1224 u20 20) u23 23),(R (R Z1224 u20 20) u23 23)⟩,(R u109 Z2358 109),Z3452⟩,⟨⟨Z354,(R (R (R (R Z5511 u23 23) u87 87) u90 90) u96 96),Z354,Z354⟩,⟨(R u102 Z1775 102),(R Z7109 u30 30),(R u102 Z1775 102),(R u102 Z1775 102)⟩,(R u113 Z2602 113),Z3767⟩,⟨⟨(R u92 (R u76 Z607 76) 92),(R Z5697 u91 91),(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,⟨(R u102 Z1992 102),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u102 Z1992 102),(R u102 Z1992 102)⟩,(R Z2838 u87 87),(R (R Z4388 u23 23) u87 87)⟩,⟨⟨(R u92 (R u84 Z1024 84) 92),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨(R u43 Z2213 43),Z7669,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3105,(R Z4836 u90 90)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z5185 u78 78),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1383 u28 28),(R Z6920 u16 16),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R (R Z2459 u16 16) u64 64),Z3500⟩,⟨⟨Z384,(R (R (R Z5544 u23 23) u87 87) u96 96),Z384,Z384⟩,⟨Z1849,(R Z7193 u30 30),Z1849,Z1849⟩,(R u84 Z2667 84),Z3828⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z5772 u96 96),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z2043,(R Z7454 u30 30),Z2043,Z2043⟩,Z2869,(R Z4563 u96 96)⟩,⟨⟨(R Z1067 u29 29),(R (R Z6532 u64 64) u128 128),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u107 Z2239 107),(R (R Z7722 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R (R Z3181 u30 30) u64 64),Z4903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5108 u23 23) u78 78) u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1127,Z6724,Z1127,Z1127⟩,⟨(R u45 Z2307 45),(R (R Z7816 u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z269 u38 38),(R Z5238 u90 90),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u93 Z1554 93),(R (R Z6970 u64 64) u128 128),(R u93 Z1554 93),(R u93 Z1554 93)⟩,(R u113 Z2515 113),Z3618⟩,⟨⟨Z406,(R (R Z5582 u23 23) u87 87),Z406,Z406⟩,⟨Z1886,(R (R Z7298 u16 16) u30 30),Z1886,Z1886⟩,(R Z2757 u38 38),Z3882⟩,⟨⟨(R u76 Z810 76),Z5862,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z2080,Z7571,Z2080,Z2080⟩,Z2950,(R Z4763 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5132 u78 78) u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1143,Z6806,Z1143,Z1143⟩,⟨(R u109 Z2326 109),(R (R Z7851 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3373⟩,⟨⟨Z330,(R Z5307 u124 124),Z330,Z330⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7026 u64 64) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2551 113),Z3716⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R Z5646 u90 90),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u102 Z1980 102),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u102 Z1980 102),(R u102 Z1980 102)⟩,(R Z2809 u23 23),(R (R Z4152 u78 78) u96 96)⟩,⟨⟨(R Z934 u90 90),(R (R Z6230 u64 64) u128 128),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7632 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u43 Z3007 43),Z4808⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5163 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1240 84),(R (R Z6873 u64 64) u128 128),(R u84 Z1240 84),(R u84 Z1240 84)⟩,(R u45 (R u43 Z2383 43) 45),Z3460⟩,⟨⟨Z360,(R (R (R (R Z5518 u23 23) u87 87) u90 90) u124 124),Z360,Z360⟩,⟨(R u43 Z1792 43),(R Z7139 u30 30),(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u113 Z2613 113),Z3795⟩,⟨⟨(R u92 (R u76 Z611 76) 92),(R Z5701 u91 91),(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,⟨Z1996,Z7411,Z1996,Z1996⟩,Z2843,(R (R Z4404 u23 23) u87 87)⟩,⟨⟨(R u84 Z1028 84),(R (R Z6348 u64 64) u128 128),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u43 Z2223 43),Z7675,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u45 Z3119 45),(R Z4848 u91 91)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5189 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1497 93),Z6933,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R Z2484 u128 128),Z3517⟩,⟨⟨Z389,(R (R (R (R Z5548 u23 23) u87 87) u96 96) u124 124),Z389,Z389⟩,⟨Z1856,Z7223,Z1856,Z1856⟩,(R u49 Z2682 49),Z3854⟩,⟨⟨(R Z747 u16 16),(R Z5777 u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z2048,(R Z7459 u30 30),Z2048,Z2048⟩,Z2878,(R Z4576 u96 96)⟩,⟨⟨Z1095,(R Z6588 u30 30),Z1095,Z1095⟩,⟨(R u43 Z2244 43),(R Z7776 u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3202,(R (R Z5063 u78 78) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5069 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1102,(R (R Z6686 u64 64) u128 128),Z1102,Z1102⟩,⟨(R u107 Z2269 107),(R Z7784 u30 30),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u65 Z226 65),(R (R (R Z5223 u23 23) u87 87) u91 91),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1503 93),(R (R Z6945 u64 64) u128 128),(R u93 Z1503 93),(R u93 Z1503 93)⟩,(R u49 Z2495 49),Z3547⟩,⟨⟨Z394,(R (R Z5567 u23 23) u87 87),Z394,Z394⟩,⟨Z1863,(R (R Z7247 u64 64) u128 128),Z1863,Z1863⟩,(R u113 Z2713 113),Z3863⟩,⟨⟨Z752,(R Z5782 u96 96),Z752,Z752⟩,⟨Z2057,(R (R Z7485 u64 64) u128 128),Z2057,Z2057⟩,Z2889,(R Z4722 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5113 u23 23) u78 78) u87 87),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1132,(R Z6739 u30 30),Z1132,Z1132⟩,⟨(R u109 Z2313 109),Z7834,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3319⟩,⟨⟨(R u102 Z277 102),(R Z5271 u96 96),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1582,Z6978,Z1582,Z1582⟩,(R u113 Z2521 113),Z3639⟩,⟨⟨Z459,(R (R (R Z5588 u90 90) u91 91) u96 96),Z459,Z459⟩,⟨(R u109 (R u102 Z1918 102) 109),(R Z7308 u16 16),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,Z2771,Z3970⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6046,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u102 Z2088 102),(R (R Z7587 u64 64) u128 128),(R u102 Z2088 102),(R u102 Z2088 102)⟩,Z2965,(R (R Z4770 u23 23) u87 87)⟩⟩,⟨⟨⟨Z87,(R (R Z5150 u78 78) u96 96),Z87,Z87⟩,⟨Z1201,Z6823,Z1201,Z1201⟩,(R u45 Z2332 45),Z3385⟩,⟨⟨Z344,(R (R Z5426 u23 23) u87 87),Z344,Z344⟩,⟨(R Z1754 u38 38),(R (R Z7036 u64 64) u128 128),(R Z1754 u38 38),(R Z1754 u38 38)⟩,(R u113 Z2556 113),Z3758⟩,⟨⟨(R u92 (R u76 Z594 76) 92),(R (R Z5668 u91 91) u96 96),(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,⟨(R u102 Z1985 102),(R (R Z7368 u16 16) u30 30),(R u102 Z1985 102),(R u102 Z1985 102)⟩,Z2819,(R (R Z4200 u23 23) u87 87)⟩,⟨⟨(R u92 (R u84 Z1017 84) 92),(R Z6252 u16 16),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨Z2178,(R Z7655 u30 30),Z2178,Z2178⟩,(R (R Z3047 u91 91) u124 124),(R (R Z4821 u23 23) u87 87)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z5176 u78 78),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u93 Z1299 93),(R Z6885 u16 16),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u109 (R u107 Z2419 107) 109),Z3467⟩,⟨⟨Z372,(R (R (R Z5526 u23 23) u87 87) u91 91),Z372,Z372⟩,⟨(R u107 Z1819 107),(R (R Z7171 u64 64) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2628,Z3813⟩,⟨⟨(R u109 Z659 109),(R Z5757 u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z2021,Z7423,Z2021,Z2021⟩,Z2852,(R (R Z4416 u23 23) u87 87)⟩,⟨⟨(R u92 (R u84 Z1033 84) 92),Z6466,(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,⟨(R u107 Z2228 107),Z7682,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u109 Z3143 109),(R (R Z4865 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5088 u23 23) u78 78) u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1111,(R (R Z6710 u64 64) u128 128),Z1111,Z1111⟩,⟨(R u107 (R u76 Z2275 76) 107),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u65 Z233 65),(R (R Z5230 u23 23) u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1510 93),Z6955,(R u93 Z1510 93),(R u93 Z1510 93)⟩,(R u113 Z2508 113),Z3575⟩,⟨⟨Z398,(R (R Z5575 u23 23) u87 87),Z398,Z398⟩,⟨Z1875,(R (R Z7282 u64 64) u128 128),Z1875,Z1875⟩,(R u113 Z2720 113),Z3873⟩,⟨⟨Z767,(R (R Z5787 u96 96) u124 124),Z767,Z767⟩,⟨Z2067,Z7497,Z2067,Z2067⟩,(R u113 Z2921 113),(R Z4753 u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5120 u78 78) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1136,(R Z6766 u16 16),Z1136,Z1136⟩,⟨(R u109 Z2317 109),(R (R Z7841 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3328⟩,⟨⟨(R u102 Z292 102),(R Z5275 u96 96),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R (R (R Z1623 u87 87) u91 91) u96 96),(R Z7003 u30 30),(R (R (R Z1623 u87 87) u91 91) u96 96),(R (R (R Z1623 u87 87) u91 91) u96 96)⟩,(R u49 Z2528 49),Z3683⟩,⟨⟨Z478,(R (R Z5610 u90 90) u96 96),Z478,Z478⟩,⟨(R u109 Z1931 109),(R Z7325 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u102 Z2776 102),(R Z4011 u96 96)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6082,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2093,(R Z7601 u30 30),Z2093,Z2093⟩,(R (R Z2994 u90 90) u124 124),Z4775⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5154 u78 78) u96 96) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1221,(R Z6849 u30 30),Z1221,Z1221⟩,(R u45 Z2339 45),Z3397⟩,⟨⟨(R Z351 u87 87),(R Z5478 u124 124),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u102 Z1770 102),(R Z7073 u30 30),(R u102 Z1770 102),(R u102 Z1770 102)⟩,(R u49 Z2576 49),Z3762⟩,⟨⟨(R u76 Z602 76),(R Z5679 u91 91),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u102 Z1989 102),(R Z7383 u16 16),(R u102 Z1989 102),(R u102 Z1989 102)⟩,(R Z2835 u87 87),(R (R (R Z4376 u23 23) u87 87) u91 91)⟩,⟨⟨(R u84 Z1021 84),(R Z6286 u16 16),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z2204,(R (R Z7666 u64 64) u128 128),Z2204,Z2204⟩,(R Z3076 u28 28),(R (R Z4825 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z5182 u78 78),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1317,(R (R Z6900 u64 64) u128 128),Z1317,Z1317⟩,(R Z2456 u64 64),Z3495⟩,⟨⟨Z381,(R (R (R Z5530 u23 23) u87 87) u91 91),Z381,Z381⟩,⟨Z1837,(R (R (R Z7187 u16 16) u64 64) u128 128),Z1837,Z1837⟩,Z2660,Z3821⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5768 u96 96),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z2035,(R Z7435 u30 30),Z2035,Z2035⟩,(R Z2865 u64 64),(R Z4554 u96 96)⟩,⟨⟨(R (R Z1063 u23 23) u29 29),(R (R Z6490 u64 64) u128 128),(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨(R u107 Z2234 107),(R Z7703 u30 30),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u109 (R u93 Z3151 93) 109),(R Z4895 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z5103 u23 23) u78 78) u87 87) u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1124,Z6718,Z1124,Z1124⟩,⟨(R u45 Z2300 45),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3237⟩,⟨⟨Z249,(R (R Z5234 u23 23) u87 87),Z249,Z249⟩,⟨(R u93 Z1516 93),Z6964,(R u93 Z1516 93),(R u93 Z1516 93)⟩,(R u113 Z2512 113),Z3614⟩,⟨⟨Z402,(R (R Z5579 u23 23) u87 87),Z402,Z402⟩,⟨Z1880,(R Z7293 u16 16),Z1880,Z1880⟩,Z2745,Z3878⟩,⟨⟨Z775,(R Z5811 u124 124),Z775,Z775⟩,⟨(R u102 Z2077 102),(R (R Z7563 u64 64) u128 128),(R u102 Z2077 102),(R u102 Z2077 102)⟩,(R u113 Z2937 113),(R (R Z4758 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5128 u78 78) u91 91) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1140,(R Z6784 u30 30),Z1140,Z1140⟩,⟨(R u109 Z2323 109),(R (R Z7847 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3357⟩,⟨⟨Z318,Z5283,Z318,Z318⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z7008 u30 30) u64 64) u128 128),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u49 Z2532 49),Z3708⟩,⟨⟨Z512,(R (R (R Z5614 u90 90) u96 96) u124 124),Z512,Z512⟩,⟨(R u102 Z1975 102),(R (R Z7334 u16 16) u30 30),(R u102 Z1975 102),(R u102 Z1975 102)⟩,Z2782,(R (R (R Z4136 u23 23) u78 78) u87 87)⟩,⟨⟨(R Z907 u20 20),(R (R Z6100 u64 64) u128 128),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7626 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R (R Z2998 u90 90) u124 124),Z4782⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5160 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1226 u20 20) u23 23),(R (R (R Z6855 u30 30) u64 64) u128 128),(R (R Z1226 u20 20) u23 23),(R (R Z1226 u20 20) u23 23)⟩,(R u109 (R u102 Z2360 102) 109),Z3454⟩,⟨⟨Z356,(R (R (R Z5515 u23 23) u87 87) u90 90),Z356,Z356⟩,⟨Z1781,Z7112,Z1781,Z1781⟩,(R u113 Z2603 113),Z3769⟩,⟨⟨(R u92 (R u76 Z608 76) 92),(R Z5698 u91 91),(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,⟨(R u102 Z1993 102),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u102 Z1993 102),(R u102 Z1993 102)⟩,(R Z2839 u87 87),(R (R Z4396 u23 23) u87 87)⟩,⟨⟨(R u84 Z1025 84),(R Z6314 u30 30),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u43 Z2214 43),(R (R Z7672 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u45 Z3108 45),(R (R Z4839 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z5186 u78 78),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1385 u28 28),(R (R Z6923 u16 16) u30 30),(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R (R Z2460 u16 16) u64 64),Z3501⟩,⟨⟨Z386,(R (R (R Z5545 u23 23) u87 87) u96 96),Z386,Z386⟩,⟨Z1850,Z7198,Z1850,Z1850⟩,(R u84 Z2670 84),Z3829⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z5774 u96 96),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z2044,(R Z7455 u30 30),Z2044,Z2044⟩,Z2870,(R Z4570 u96 96)⟩,⟨⟨(R u93 Z1076 93),(R Z6578 u30 30),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u107 Z2240 107),(R (R Z7729 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R (R Z3184 u30 30) u64 64),(R (R (R Z5059 u23 23) u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5109 u23 23) u78 78) u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1128,Z6727,Z1128,Z1128⟩,⟨(R u45 Z2308 45),(R (R Z7829 u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z270 u38 38),(R (R Z5244 u90 90) u124 124),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R (R Z1571 u78 78) u90 90) u96 96),(R Z6973 u30 30),(R (R (R Z1571 u78 78) u90 90) u96 96),(R (R (R Z1571 u78 78) u90 90) u96 96)⟩,(R u113 Z2516 113),Z3619⟩,⟨⟨(R u65 Z437 65),(R (R Z5583 u23 23) u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1887,(R Z7300 u16 16),Z1887,Z1887⟩,Z2762,Z3883⟩,⟨⟨Z812,Z5865,Z812,Z812⟩,⟨Z2082,Z7573,Z2082,Z2082⟩,Z2958,(R Z4764 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5133 u78 78) u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1144,(R Z6809 u30 30),Z1144,Z1144⟩,⟨(R u109 Z2327 109),(R (R Z7852 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3375⟩,⟨⟨Z331,Z5308,Z331,Z331⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7027,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2552 113),Z3718⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (R Z5663 u91 91) u96 96),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u102 Z1981 102),(R Z7349 u16 16),(R u102 Z1981 102),(R u102 Z1981 102)⟩,(R Z2810 u23 23),(R Z4173 u78 78)⟩,⟨⟨Z936,(R (R Z6232 u64 64) u128 128),Z936,Z936⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7639,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u43 Z3009 43),(R (R (R Z4813 u23 23) u87 87) u90 90)⟩⟩,⟨⟨⟨Z141,(R Z5164 u78 78),Z141,Z141⟩,⟨Z1243,(R (R Z6877 u64 64) u128 128),Z1243,Z1243⟩,(R u45 (R u43 Z2393 43) 45),Z3462⟩,⟨⟨Z363,(R (R (R Z5519 u23 23) u87 87) u90 90),Z363,Z363⟩,⟨(R u43 Z1793 43),(R Z7140 u30 30),(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R u113 Z2614 113),Z3799⟩,⟨⟨(R u76 Z613 76),(R Z5707 u91 91),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z2006,Z7412,Z2006,Z2006⟩,Z2844,(R (R Z4408 u23 23) u87 87)⟩,⟨⟨(R u92 (R u84 Z1029 84) 92),(R Z6416 u30 30),(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨(R u43 Z2224 43),(R (R Z7677 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u109 Z3134 109),(R Z4859 u96 96)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5190 u78 78) u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1498 93),Z6934,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R Z2485 u128 128),Z3519⟩,⟨⟨Z390,(R (R (R Z5549 u23 23) u87 87) u96 96),Z390,Z390⟩,⟨Z1858,(R (R Z7226 u64 64) u128 128),Z1858,Z1858⟩,(R u49 Z2688 49),Z3858⟩,⟨⟨(R Z748 u16 16),(R Z5778 u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z2049,(R (R (R Z7460 u30 30) u64 64) u128 128),Z2049,Z2049⟩,Z2879,(R Z4582 u96 96)⟩,⟨⟨Z1096,(R (R (R Z6598 u30 30) u64 64) u128 128),Z1096,Z1096⟩,⟨(R u43 Z2245 43),(R Z7777 u30 30),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3203,(R Z5064 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5070 u78 78) u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1105,Z6694,Z1105,Z1105⟩,⟨(R u107 Z2270 107),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3209⟩,⟨⟨(R u65 Z227 65),(R (R (R Z5225 u23 23) u87 87) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1506 93),Z6946,(R u93 Z1506 93),(R u93 Z1506 93)⟩,(R u49 Z2505 49),Z3550⟩,⟨⟨Z395,(R (R Z5572 u23 23) u87 87),Z395,Z395⟩,⟨Z1866,(R Z7263 u30 30),Z1866,Z1866⟩,(R u113 Z2714 113),Z3864⟩,⟨⟨Z753,(R (R Z5783 u96 96) u124 124),Z753,Z753⟩,⟨Z2058,(R (R Z7487 u64 64) u128 128),Z2058,Z2058⟩,(R Z2890 u128 128),(R Z4726 u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5114 u23 23) u78 78) u87 87),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1133,(R (R Z6747 u64 64) u128 128),Z1133,Z1133⟩,⟨(R u109 Z2314 109),(R (R Z7836 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3321⟩,⟨⟨(R u102 Z283 102),(R Z5272 u96 96),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1591,(R (R Z6981 u64 64) u128 128),Z1591,Z1591⟩,(R u49 Z2523 49),Z3641⟩,⟨⟨Z465,(R (R Z5593 u90 90) u91 91),Z465,Z465⟩,⟨(R u109 (R u102 Z1924 102) 109),(R (R Z7311 u16 16) u30 30),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,(R u102 Z2772 102),(R (R Z3996 u23 23) u87 87)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6048,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u102 Z2089 102),(R Z7598 u30 30),(R u102 Z2089 102),(R u102 Z2089 102)⟩,Z2978,(R Z4771 u90 90)⟩⟩,⟨⟨⟨Z88,(R (R Z5151 u78 78) u96 96),Z88,Z88⟩,⟨Z1215,Z6824,Z1215,Z1215⟩,(R u45 Z2333 45),Z3388⟩,⟨⟨(R Z347 u87 87),(R (R Z5427 u23 23) u87 87),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1755,(R Z7053 u16 16),Z1755,Z1755⟩,(R u113 Z2557 113),Z3759⟩,⟨⟨(R u76 Z596 76),(R (R (R Z5669 u91 91) u96 96) u124 124),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u102 Z1986 102),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u102 Z1986 102),(R u102 Z1986 102)⟩,Z2821,(R (R (R Z4373 u23 23) u87 87) u91 91)⟩,⟨⟨(R u84 Z1018 84),(R (R Z6258 u16 16) u30 30),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z2201,(R Z7656 u30 30),Z2201,Z2201⟩,(R Z3073 u64 64),(R (R Z4822 u23 23) u87 87)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),(R Z5178 u78 78),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R (R Z1304 u90 90) u91 91),Z6889,(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,(R u109 (R u107 Z2420 107) 109),Z3488⟩,⟨⟨(R Z377 u16 16),(R (R (R Z5527 u23 23) u87 87) u91 91),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u107 Z1827 107),(R (R Z7172 u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2645,Z3816⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5758 u96 96) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z2022,(R Z7425 u30 30),Z2022,Z2022⟩,Z2853,(R (R Z4420 u23 23) u87 87)⟩,⟨⟨(R u84 Z1034 84),Z6470,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u107 Z2229 107),(R (R Z7684 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u109 Z3145 109),(R Z4866 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5093 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1114,(R (R Z6712 u64 64) u128 128),Z1114,Z1114⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z7791 u30 30),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z237 65),(R (R Z5231 u23 23) u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u93 Z1513 93),(R (R Z6958 u64 64) u128 128),(R u93 Z1513 93),(R u93 Z1513 93)⟩,(R u113 Z2509 113),Z3578⟩,⟨⟨Z399,(R (R Z5576 u23 23) u87 87),Z399,Z399⟩,⟨Z1876,(R (R Z7289 u64 64) u128 128),Z1876,Z1876⟩,(R u113 Z2725 113),Z3874⟩,⟨⟨Z772,(R Z5788 u96 96),Z772,Z772⟩,⟨Z2068,Z7508,Z2068,Z2068⟩,(R u113 Z2924 113),(R (R (R Z4754 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5121 u78 78) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1137,(R Z6767 u16 16),Z1137,Z1137⟩,⟨(R u109 Z2319 109),(R (R Z7842 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3351⟩,⟨⟨(R Z294 u78 78),(R Z5276 u96 96),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R Z7004 u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,(R u49 Z2529 49),Z3684⟩,⟨⟨(R u76 Z489 76),(R (R Z5611 u90 90) u96 96),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u102 Z1970 102),(R Z7327 u16 16),(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R u102 Z2777 102),(R Z4012 u96 96)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6084,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2094,(R (R (R Z7604 u30 30) u64 64) u128 128),Z2094,Z2094⟩,(R (R Z2995 u90 90) u124 124),Z4777⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5156 u78 78) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1222 u20 20) u23 23),(R Z6850 u30 30),(R (R Z1222 u20 20) u23 23),(R (R Z1222 u20 20) u23 23)⟩,(R u109 Z2356 109),Z3399⟩,⟨⟨(R Z352 u87 87),Z5502,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1772,(R Z7086 u30 30),Z1772,Z1772⟩,(R u49 Z2579 49),Z3763⟩,⟨⟨(R u92 (R u76 Z603 76) 92),(R Z5693 u91 91),(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,⟨(R u102 Z1990 102),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u102 Z1990 102),(R u102 Z1990 102)⟩,(R Z2836 u87 87),(R (R (R Z4382 u23 23) u87 87) u96 96)⟩,⟨⟨(R u84 Z1022 84),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z2206,Z7667,Z2206,Z2206⟩,(R (R Z3077 u28 28) u64 64),(R (R Z4828 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z5183 u78 78),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1327,(R (R Z6916 u64 64) u128 128),Z1327,Z1327⟩,(R Z2457 u16 16),Z3496⟩,⟨⟨Z382,(R (R (R Z5531 u23 23) u87 87) u91 91),Z382,Z382⟩,⟨Z1838,Z7189,Z1838,Z1838⟩,(R u84 Z2661 84),Z3825⟩,⟨⟨(R Z693 u16 16),(R Z5769 u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z2038,Z7440,Z2038,Z2038⟩,(R Z2866 u64 64),(R Z4561 u96 96)⟩,⟨⟨(R (R Z1064 u23 23) u29 29),(R (R Z6492 u64 64) u128 128),(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨(R u107 Z2235 107),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3158,Z4899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z5105 u23 23) u78 78) u87 87) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1125,Z6719,Z1125,Z1125⟩,⟨(R u45 Z2301 45),(R (R Z7802 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3252⟩,⟨⟨Z261,(R (R Z5235 u90 90) u91 91),Z261,Z261⟩,⟨(R u93 Z1517 93),Z6966,(R u93 Z1517 93),(R u93 Z1517 93)⟩,(R u113 Z2513 113),Z3615⟩,⟨⟨Z404,(R (R Z5580 u23 23) u87 87),Z404,Z404⟩,⟨Z1884,(R Z7294 u16 16),Z1884,Z1884⟩,Z2749,Z3880⟩,⟨⟨Z776,Z5816,Z776,Z776⟩,⟨(R u102 Z2078 102),Z7567,(R u102 Z2078 102),(R u102 Z2078 102)⟩,Z2946,(R Z4759 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5129 u78 78) u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1141,Z6786,Z1141,Z1141⟩,⟨(R u109 Z2324 109),(R (R Z7848 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3359⟩,⟨⟨(R Z323 u23 23),Z5284,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z7018,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,(R u113 Z2549 113),Z3710⟩,⟨⟨(R u43 Z531 43),(R (R Z5615 u90 90) u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u102 Z1976 102),(R Z7336 u16 16),(R u102 Z1976 102),(R u102 Z1976 102)⟩,Z2787,(R (R Z4141 u78 78) u91 91)⟩,⟨⟨Z908,(R Z6170 u16 16),Z908,Z908⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7629 u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2999,Z4783⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5161 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1227 u20 20),(R (R Z6862 u64 64) u128 128),(R Z1227 u20 20),(R Z1227 u20 20)⟩,(R u109 Z2361 109),Z3456⟩,⟨⟨Z357,(R (R (R Z5516 u23 23) u87 87) u90 90),Z357,Z357⟩,⟨Z1784,(R (R Z7117 u64 64) u128 128),Z1784,Z1784⟩,(R u113 Z2604 113),Z3773⟩,⟨⟨(R u76 Z609 76),(R (R Z5699 u91 91) u124 124),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u102 Z1994 102),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u102 Z1994 102),(R u102 Z1994 102)⟩,Z2840,(R (R Z4400 u23 23) u87 87)⟩,⟨⟨(R u92 (R u84 Z1026 84) 92),(R Z6316 u30 30),(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,⟨(R u43 Z2221 43),Z7673,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u45 Z3111 45),(R Z4844 u91 91)⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),(R (R Z5187 u78 78) u124 124),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u93 Z1493 93),(R Z6928 u16 16),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R Z2482 u128 128),Z3505⟩,⟨⟨Z387,(R (R (R Z5546 u23 23) u87 87) u96 96),Z387,Z387⟩,⟨Z1851,(R (R Z7201 u64 64) u128 128),Z1851,Z1851⟩,(R u84 Z2673 84),Z3830⟩,⟨⟨Z724,(R Z5775 u96 96),Z724,Z724⟩,⟨Z2046,(R Z7456 u30 30),Z2046,Z2046⟩,Z2872,(R Z4574 u96 96)⟩,⟨⟨(R u93 Z1077 93),(R Z6580 u30 30),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u107 Z2241 107),(R (R Z7731 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3191,(R (R Z5060 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z5110 u23 23) u78 78) u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1129,(R (R Z6730 u64 64) u128 128),Z1129,Z1129⟩,⟨(R u45 Z2309 45),(R (R Z7831 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3261 u128 128)⟩,⟨⟨(R Z271 u38 38),(R (R Z5255 u91 91) u124 124),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1572,Z6975,Z1572,Z1572⟩,(R u113 Z2517 113),Z3620⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5584 u23 23) u87 87) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1888,(R Z7303 u16 16),Z1888,Z1888⟩,(R u102 Z2763 102),Z3884⟩,⟨⟨(R u76 Z821 76),Z5868,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z2085,Z7574,Z2085,Z2085⟩,Z2959,(R (R Z4765 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5135 u78 78) u91 91) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1145,Z6814,Z1145,Z1145⟩,(R u109 Z2328 109),Z3378⟩,⟨⟨Z333,Z5309,Z333,Z333⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7030 u64 64) u128 128),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2553 113),Z3719⟩,⟨⟨(R u107 Z551 107),(R (R Z5665 u91 91) u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u102 Z1982 102),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u102 Z1982 102),(R u102 Z1982 102)⟩,Z2815,(R Z4175 u78 78)⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R Z6234 u16 16),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z2155,(R (R Z7642 u64 64) u128 128),Z2155,Z2155⟩,(R u43 Z3018 43),(R (R (R Z4814 u23 23) u87 87) u91 91)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z5172 u78 78),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z1246 84),(R (R Z6880 u64 64) u128 128),(R u84 Z1246 84),(R u84 Z1246 84)⟩,(R u45 (R u43 Z2394 43) 45),Z3463⟩,⟨⟨Z365,(R (R (R Z5520 u23 23) u87 87) u90 90),Z365,Z365⟩,⟨(R u43 Z1801 43),(R Z7141 u30 30),(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u113 Z2616 113),Z3800⟩,⟨⟨Z618,(R Z5754 u96 96),Z618,Z618⟩,⟨Z2017,(R Z7414 u30 30),Z2017,Z2017⟩,Z2846,(R (R (R Z4410 u23 23) u87 87) u124 124)⟩,⟨⟨(R u92 (R u84 Z1030 84) 92),(R (R Z6446 u64 64) u128 128),(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨(R u43 Z2225 43),Z7678,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u109 Z3137 109),(R Z4861 u96 96)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5192 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1499 93),(R Z6937 u30 30),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R Z2486 u128 128),Z3521⟩,⟨⟨Z391,(R (R (R Z5550 u23 23) u87 87) u96 96),Z391,Z391⟩,⟨Z1859,Z7234,Z1859,Z1859⟩,(R u49 Z2694 49),Z3859⟩,⟨⟨(R Z749 u16 16),(R Z5779 u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z2054,(R (R Z7467 u64 64) u128 128),Z2054,Z2054⟩,Z2882,(R Z4586 u96 96)⟩,⟨⟨Z1098,(R (R (R Z6600 u30 30) u64 64) u128 128),Z1098,Z1098⟩,⟨(R u43 Z2247 43),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3204,(R Z5066 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5071 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1107,(R (R Z6698 u64 64) u128 128),Z1107,Z1107⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z7787 u30 30),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,(R Z3210 u128 128)⟩,⟨⟨(R u65 Z231 65),(R (R Z5226 u23 23) u87 87),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u93 Z1507 93),Z6947,(R u93 Z1507 93),(R u93 Z1507 93)⟩,(R u113 Z2506 113),Z3570⟩,⟨⟨Z396,(R (R Z5573 u23 23) u87 87),Z396,Z396⟩,⟨Z1867,(R (R (R Z7264 u30 30) u64 64) u128 128),Z1867,Z1867⟩,(R u113 Z2718 113),Z3866⟩,⟨⟨Z758,(R Z5784 u96 96),Z758,Z758⟩,⟨Z2059,(R (R Z7488 u64 64) u128 128),Z2059,Z2059⟩,(R Z2891 u128 128),Z4732⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5115 u78 78) u90 90) u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1134,(R (R Z6763 u64 64) u128 128),Z1134,Z1134⟩,⟨(R u109 Z2315 109),Z7837,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3322⟩,⟨⟨(R u102 Z286 102),(R Z5273 u96 96),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R (R Z1598 u23 23) u29 29),(R (R Z6991 u64 64) u128 128),(R (R Z1598 u23 23) u29 29),(R (R Z1598 u23 23) u29 29)⟩,(R u49 Z2525 49),Z3654⟩,⟨⟨Z469,(R (R Z5597 u90 90) u91 91),Z469,Z469⟩,⟨(R u109 (R u102 Z1925 102) 109),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,(R u102 Z2774 102),(R Z4009 u96 96)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6074,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u102 Z2090 102),(R Z7599 u30 30),(R u102 Z2090 102),(R u102 Z2090 102)⟩,Z2989,(R Z4772 u91 91)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5152 u78 78) u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1216,Z6825,Z1216,Z1216⟩,(R u45 Z2335 45),Z3392⟩,⟨⟨(R Z349 u87 87),(R (R (R Z5428 u23 23) u87 87) u124 124),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1756 u38 38),(R Z7056 u16 16),(R Z1756 u38 38),(R Z1756 u38 38)⟩,(R u113 Z2558 113),Z3760⟩,⟨⟨(R u92 (R u76 Z597 76) 92),(R (R Z5670 u91 91) u96 96),(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,⟨(R u102 Z1987 102),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u102 Z1987 102),(R u102 Z1987 102)⟩,Z2827,(R (R (R Z4374 u23 23) u87 87) u91 91)⟩,⟨⟨(R u84 Z1019 84),(R (R Z6260 u16 16) u30 30),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2202,(R Z7657 u30 30),Z2202,Z2202⟩,(R (R Z3074 u28 28) u64 64),(R (R (R Z4823 u23 23) u87 87) u124 124)⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),(R Z5179 u78 78),(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1315,(R Z6892 u30 30),Z1315,Z1315⟩,(R u109 (R u107 Z2421 107) 109),Z3489⟩,⟨⟨(R Z379 u16 16),(R (R (R Z5528 u23 23) u87 87) u91 91),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u107 Z1828 107),(R Z7184 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R Z2650 u20 20),Z3817⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5759 u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z2029,Z7430,Z2029,Z2029⟩,Z2856,(R (R Z4474 u91 91) u96 96)⟩,⟨⟨(R u92 (R u84 Z1035 84) 92),Z6474,(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨(R u107 Z2232 107),(R (R Z7686 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u109 (R u93 Z3147 93) 109),(R Z4867 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5098 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1122,Z6713,Z1122,Z1122⟩,⟨(R u45 Z2298 45),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u65 Z239 65),(R (R (R Z5232 u23 23) u87 87) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1514 93),Z6959,(R u93 Z1514 93),(R u93 Z1514 93)⟩,(R u113 Z2510 113),Z3609⟩,⟨⟨Z400,(R (R Z5577 u23 23) u87 87),Z400,Z400⟩,⟨Z1877,(R (R Z7291 u64 64) u128 128),Z1877,Z1877⟩,(R u113 Z2726 113),Z3875⟩,⟨⟨Z773,Z5801,Z773,Z773⟩,⟨Z2069,(R Z7532 u30 30),Z2069,Z2069⟩,(R u113 Z2928 113),(R (R Z4755 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5123 u78 78) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1138,(R (R Z6770 u16 16) u30 30),Z1138,Z1138⟩,⟨(R u109 Z2321 109),Z7843,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3352⟩,⟨⟨Z300,Z5281,Z300,Z300⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R Z7005 u30 30),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,(R u49 Z2530 49),Z3688⟩,⟨⟨(R u76 Z500 76),(R (R Z5612 u90 90) u96 96),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u102 Z1972 102),(R Z7328 u16 16),(R u102 Z1972 102),(R u102 Z1972 102)⟩,(R u102 Z2779 102),Z4048⟩,⟨⟨(R Z904 u20 20),Z6094,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z2095,Z7614,Z2095,Z2095⟩,(R (R Z2996 u90 90) u124 124),Z4780⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5158 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1223 u20 20) u23 23),(R Z6851 u30 30),(R (R Z1223 u20 20) u23 23),(R (R Z1223 u20 20) u23 23)⟩,(R u109 (R u102 Z2357 102) 109),Z3451⟩,⟨⟨Z353,(R (R (R (R Z5509 u23 23) u87 87) u90 90) u91 91),Z353,Z353⟩,⟨(R u102 Z1774 102),(R Z7098 u30 30),(R u102 Z1774 102),(R u102 Z1774 102)⟩,(R u49 Z2588 49),Z3764⟩,⟨⟨(R u92 (R u76 Z605 76) 92),(R Z5694 u91 91),(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,⟨(R u102 Z1991 102),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u102 Z1991 102),(R u102 Z1991 102)⟩,(R Z2837 u87 87),(R (R (R Z4384 u23 23) u87 87) u96 96)⟩,⟨⟨(R u92 (R u84 Z1023 84) 92),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨(R u43 Z2212 43),Z7668,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R (R Z3078 u28 28) u64 64),(R (R Z4835 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R (R Z5184 u78 78) u124 124),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R (R Z1330 u28 28) u30 30),(R Z6917 u16 16),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,(R (R Z2458 u16 16) u64 64),Z3498⟩,⟨⟨Z383,(R (R (R Z5542 u23 23) u87 87) u96 96),Z383,Z383⟩,⟨Z1843,Z7190,Z1843,Z1843⟩,(R u84 Z2664 84),Z3826⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5770 u96 96),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z2041,(R (R Z7443 u64 64) u128 128),Z2041,Z2041⟩,Z2867,(R Z4562 u96 96)⟩,⟨⟨(R Z1065 u23 23),(R (R Z6530 u64 64) u128 128),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u107 Z2238 107),(R (R Z7711 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R (R Z3180 u30 30) u64 64),(R Z4901 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5106 u23 23) u78 78) u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1126,(R Z6722 u30 30),Z1126,Z1126⟩,⟨(R u45 Z2306 45),(R (R Z7807 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3255⟩,⟨⟨Z268,(R (R Z5237 u90 90) u96 96),Z268,Z268⟩,⟨(R u93 Z1518 93),Z6967,(R u93 Z1518 93),(R u93 Z1518 93)⟩,(R u113 Z2514 113),Z3616⟩,⟨⟨Z405,(R (R (R Z5581 u23 23) u87 87) u124 124),Z405,Z405⟩,⟨Z1885,(R Z7295 u16 16),Z1885,Z1885⟩,(R Z2755 u38 38),Z3881⟩,⟨⟨(R u76 Z808 76),(R Z5850 u124 124),(R u76 Z808 76),(R u76 Z808 76)⟩,⟨(R u102 Z2079 102),(R Z7569 u30 30),(R u102 Z2079 102),(R u102 Z2079 102)⟩,Z2947,(R Z4761 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5131 u78 78) u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1142,(R (R Z6792 u64 64) u128 128),Z1142,Z1142⟩,⟨(R u109 Z2325 109),(R (R Z7850 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3372⟩,⟨⟨Z328,(R Z5304 u124 124),Z328,Z328⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R Z7021 u64 64) u128 128),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,(R u113 Z2550 113),Z3715⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R Z5616 u90 90) u96 96),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u102 Z1979 102),(R Z7338 u16 16),(R u102 Z1979 102),(R u102 Z1979 102)⟩,Z2795,(R (R Z4150 u78 78) u96 96)⟩,⟨⟨(R u84 Z922 84),(R Z6172 u16 16),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7631 u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u43 Z3005 43),Z4806⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5162 u78 78) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1239 84),(R (R Z6868 u64 64) u128 128),(R u84 Z1239 84),(R u84 Z1239 84)⟩,(R u109 (R u102 Z2363 102) 109),Z3458⟩,⟨⟨Z359,(R (R (R Z5517 u23 23) u87 87) u90 90),Z359,Z359⟩,⟨(R u43 Z1789 43),(R Z7138 u30 30),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2612 113),Z3794⟩,⟨⟨(R u92 (R u76 Z610 76) 92),(R Z5700 u91 91),(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,⟨(R u102 Z1995 102),(R Z7402 u30 30),(R u102 Z1995 102),(R u102 Z1995 102)⟩,Z2841,(R (R Z4402 u23 23) u87 87)⟩,⟨⟨(R u84 Z1027 84),(R (R Z6346 u64 64) u128 128),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u43 Z2222 43),Z7674,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u45 Z3113 45),(R Z4847 u91 91)⟩⟩,⟨⟨⟨Z194,(R Z5188 u78 78),Z194,Z194⟩,⟨(R u93 Z1494 93),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u93 Z1494 93),(R u93 Z1494 93)⟩,Z2483,Z3506⟩,⟨⟨Z388,(R (R (R Z5547 u23 23) u87 87) u96 96),Z388,Z388⟩,⟨Z1853,Z7215,Z1853,Z1853⟩,(R Z2675 u124 124),Z3831⟩,⟨⟨(R Z746 u16 16),(R (R Z5776 u96 96) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z2047,(R Z7457 u30 30),Z2047,Z2047⟩,Z2876,(R Z4575 u96 96)⟩,⟨⟨(R Z1091 u87 87),(R Z6586 u30 30),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u43 Z2243 43),(R (R Z7732 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3193,(R (R Z5061 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z5111 u23 23) u78 78) u87 87),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1130,(R Z6732 u16 16),Z1130,Z1130⟩,⟨(R u45 Z2310 45),(R (R Z7832 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3262 u128 128)⟩,⟨⟨(R Z272 u38 38),(R Z5268 u96 96),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1578,Z6976,Z1578,Z1578⟩,(R u113 Z2518 113),Z3633⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5585 u23 23) u87 87) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1889,(R (R (R Z7306 u16 16) u64 64) u128 128),Z1889,Z1889⟩,(R u102 Z2768 102),Z3885⟩,⟨⟨(R (R Z827 u78 78) u96 96),Z6022,(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨(R u102 Z2086 102),(R (R Z7577 u64 64) u128 128),(R u102 Z2086 102),(R u102 Z2086 102)⟩,Z2961,(R Z4766 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5136 u78 78) u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1146,(R Z6820 u30 30),Z1146,Z1146⟩,Z2329,Z3380⟩,⟨⟨Z335,(R (R (R Z5419 u23 23) u87 87) u91 91),Z335,Z335⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7033 u64 64) u128 128),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2554 113),Z3722⟩,⟨⟨(R u107 Z556 107),(R (R Z5666 u91 91) u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u102 Z1983 102),(R (R Z7365 u16 16) u30 30),(R u102 Z1983 102),(R u102 Z1983 102)⟩,Z2816,(R Z4188 u78 78)⟩,⟨⟨(R (R Z988 u87 87) u91 91),(R Z6236 u16 16),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z2175,(R Z7653 u30 30),Z2175,Z2175⟩,(R u107 Z3037 107),(R (R (R Z4816 u23 23) u87 87) u96 96)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5173 u78 78),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1251 u87 87) u96 96),(R (R Z6882 u64 64) u128 128),(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,(R u45 (R u43 Z2395 43) 45),Z3464⟩,⟨⟨Z366,(R (R (R (R Z5522 u23 23) u87 87) u91 91) u96 96),Z366,Z366⟩,⟨(R u107 Z1815 107),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2617 113),Z3810⟩,⟨⟨(R u45 Z622 45),(R Z5755 u96 96),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z2018,Z7419,Z2018,Z2018⟩,Z2847,(R (R (R Z4412 u23 23) u87 87) u124 124)⟩,⟨⟨(R u84 Z1031 84),(R (R Z6448 u64 64) u128 128),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u107 Z2226 107),Z7679,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u109 Z3139 109),(R Z4863 u96 96)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5208 u23 23) u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1500 93),Z6939,(R u93 Z1500 93),(R u93 Z1500 93)⟩,(R u49 Z2490 49),Z3545⟩,⟨⟨Z392,(R (R Z5554 u23 23) u87 87),Z392,Z392⟩,⟨Z1860,(R (R Z7237 u64 64) u128 128),Z1860,Z1860⟩,(R u113 Z2708 113),Z3860⟩,⟨⟨Z750,(R (R Z5780 u96 96) u124 124),Z750,Z750⟩,⟨Z2055,(R (R Z7478 u64 64) u128 128),Z2055,Z2055⟩,(R Z2887 u128 128),(R Z4588 u96 96)⟩,⟨⟨Z1099,(R (R Z6652 u64 64) u128 128),Z1099,Z1099⟩,⟨(R u43 Z2248 43),(R Z7782 u30 30),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R Z3205 u128 128),(R Z5067 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20668 ok20668)
