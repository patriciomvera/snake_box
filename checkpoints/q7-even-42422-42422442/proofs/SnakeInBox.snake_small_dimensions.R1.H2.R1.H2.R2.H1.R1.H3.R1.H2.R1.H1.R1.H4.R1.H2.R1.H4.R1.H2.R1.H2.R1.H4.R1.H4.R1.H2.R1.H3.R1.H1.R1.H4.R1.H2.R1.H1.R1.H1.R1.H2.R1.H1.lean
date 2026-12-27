import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s37203 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309867) (lf 8560172045895129923620) (lf 57349)) (node (lf 1384489) (lf 864770298393133072) (lf 1384489) (lf 1384489)) (node (lf 1441187619047702576) (lf 1080963974583681078) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1585320401457348688) (lf 7010609499510527197192) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 110512261111943) (lf 3473761) (lf 9003074050948594499626) (lf 110512261111943)) (node (lf 11611234469) (lf 8855274908481676066840) (lf 11611234469) (lf 11611234469)) (node (lf 128106595147973) (lf 1008916274136842312) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500509225) (lf 104463537258516) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9731956873) (lf 89620399243288) (lf 936853188446388286) (lf 9731956873)) (node (lf 106114751766697) (lf 7822284265248361283614) (lf 106114751766697) (lf 106114751766697)) (node (lf 62127843418185) (lf 950349691261059092) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722499121) (lf 134151559610406) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1269787) (lf 1080977171206242382) (lf 8781695128555888640080) (lf 1269787)) (node (lf 864792845495894168) (lf 116559507521576) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1630359) (lf 134154580066420) (lf 1630359) (lf 1630359)) (node (lf 8523833403) (lf 130855843250256) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1597587) (lf 3277119) (lf 7674638259462424887334) (lf 1597587)) (node (lf 101716705222823) (lf 1008885487811264528) (lf 101716705222823) (lf 101716705222823)) (node (lf 9445602264933595545776) (lf 927843785873408058) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1925351) (lf 1153051256106614792) (lf 1925351) (lf 1925351))) (node (node (lf 1171595) (lf 3244399) (lf 7010609521500759752752) (lf 1171595)) (node (lf 11879669903) (lf 1008889885857775640) (lf 11879669903) (lf 11879669903)) (node (lf 7969930299079227113608) (lf 13422805064) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449976939) (lf 6494019607249497178132) (lf 7449976939) (lf 7449976939))) (node (node (lf 7748434236364146507923) (lf 13087604776) (lf 140753059119208) (lf 7748434236364146507923)) (node (lf 837769598262853778) (lf 113260301500446) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 132506252353737) (lf 1827000) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057856689) (lf 103365904662576) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 120958896783508) (lf 1597566) (lf 120958896783508) (lf 120958896783508)) (node (lf 138001394393267) (lf 105564659515436) (lf 138001394393267) (lf 138001394393267)) (node (lf 14564368537) (lf 93467615510536) (lf 14564368537) (lf 14564368537)) (node (lf 3195139) (lf 7674593222366639472676) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074183301) (lf 3408201) (lf 8560226090190170095654) (lf 11074183301)) (node (lf 6789194545579406164104) (lf 9664708624) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 117111478853765) (lf 7600959383852160712768) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693637) (lf 134149948997646) (lf 7315693637) (lf 7315693637))) (node (node (lf 17043571204107) (lf 3219847) (lf 1153035865627951152) (lf 17043571204107)) (node (lf 16040386703) (lf 10201579544) (lf 16040386703) (lf 16040386703)) (node (lf 12249052440094493458500) (lf 123159127523406) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 110016382146554406048989228) (lf 9002857866071852417044) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3691192343) (lf 1080963977066709046) (lf 1153035866433257532) (lf 3691192343)) (node (lf 1387172460931465236) (lf 7084387486198430908456) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 64327672045589) (lf 1004396186398179364) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577896691) (lf 130853829984306) (lf 16577896691) (lf 16577896691))) (node (node (lf 417827) (lf 711647914015047696) (lf 417827) (lf 417827)) (node (lf 4362575917) (lf 11543756844) (lf 4362575917) (lf 4362575917)) (node (lf 1810643) (lf 828752500516749320) (lf 1810643) (lf 1810643)) (node (lf 3440913) (lf 828759099465662500) (lf 3440913) (lf 3440913)))) (node (node (node (lf 7305658333200028598407) (lf 3424597) (lf 846777896424407082) (lf 7305658333200028598407)) (node (lf 8633913990596238000266) (lf 7822176175558769311768) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1646665) (lf 927847084810944576) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 8707709957593427836942) (lf 7449944167) (lf 7449944167))) (node (node (lf 13892706443) (lf 1008913528579162128) (lf 1153024870645727282) (lf 13892706443)) (node (lf 62126769446953) (lf 7084369466302363254814) (lf 62126769446953) (lf 62126769446953)) (node (lf 8191291231262545068174) (lf 1080987064327864416) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192090831) (lf 107763145932836) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1261056275853262868) (lf 105564056043584) (lf 8707908142365311565886) (lf 1261056275853262868)) (node (lf 105015642841239) (lf 8265042157312772997160) (lf 105015642841239) (lf 105015642841239)) (node (lf 778263) (lf 122607895887910) (lf 778263) (lf 778263)) (node (lf 2023543) (lf 129754989428796) (lf 2023543) (lf 2023543))) (node (node (lf 10846928731713944436742) (lf 94567664025616) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 69823216672799) (lf 864791192469504054) (lf 69823216672799) (lf 69823216672799)) (node (lf 6241820749) (lf 7231889363602151653384) (lf 6241820749) (lf 6241820749)) (node (lf 3522847) (lf 936849888569327652) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1106053) (lf 3211569) (lf 8707908128071660404772) (lf 1106053)) (node (lf 26940786663433) (lf 864770301345923088) (lf 26940786663433) (lf 26940786663433)) (node (lf 175926223011888) (lf 8265006138411358617658) (lf 175926223011888) (lf 175926223011888)) (node (lf 1013431976714764496) (lf 8707709954294892953608) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 110511187370117) (lf 3162467) (lf 7010564485504485965872) (lf 110511187370117)) (node (lf 103915728511141) (lf 7379562404179991855128) (lf 103915728511141) (lf 103915728511141)) (node (lf 128106595147913) (lf 8855365006862502707272) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404841) (lf 129752305074196) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 114910844559503) (lf 900827138461597726) (lf 140750240546878) (lf 114910844559503)) (node (lf 106114751733905) (lf 864777998329970718) (lf 106114751733905) (lf 106114751733905)) (node (lf 62127843418129) (lf 14966620196) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577312604388730732592) (lf 12349423658) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1269899) (lf 14228676692) (lf 1153052360450097232) (lf 1269899)) (node (lf 34638710399019) (lf 1008898683964227624) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510288981) (lf 140751650029648) (lf 6510288981) (lf 6510288981)) (node (lf 14093884496544902529118) (lf 130857453863016) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 2483101701) (lf 3440961) (lf 846777896155971622) (lf 2483101701)) (node (lf 128105521160359) (lf 8265069165716397735952) (lf 128105521160359) (lf 128105521160359)) (node (lf 1153027620096901296) (lf 116560715481146) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1990891) (lf 90169483231246) (lf 1990891) (lf 1990891))) (node (node (lf 11476787339) (lf 3457393) (lf 8781496952580097933360) (lf 11476787339)) (node (lf 16040468647) (lf 927825094175735832) (lf 16040468647) (lf 16040468647)) (node (lf 8560262142083443753096) (lf 113258154016844) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846266603) (lf 8560081965106489327636) (lf 16846266603) (lf 16846266603))) (node (node (lf 5704458261) (lf 927848737165393964) (lf 7231979464182001549372) (lf 5704458261)) (node (lf 8929061901273685835922) (lf 1008893186406088734) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1080987069898670280) (lf 14161674320) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 141303419314385) (lf 127555160834096) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10551960982613777399822) (lf 7084234350616960499728) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 138001528610987) (lf 94566053675052) (lf 138001528610987) (lf 138001528610987)) (node (lf 778333) (lf 103363220307976) (lf 778333) (lf 778333)) (node (lf 3482023) (lf 9002758795676143108132) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1006706695) (lf 3391821) (lf 1153051258119880742) (lf 1006706695)) (node (lf 8560118009301034123400) (lf 7379409281792660979736) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8412670170696942895236) (lf 900825486644019264) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906709733) (lf 6936714440123032567822) (lf 15906709733) (lf 15906709733))) (node (node (lf 43432789794827) (lf 3408255) (lf 8781713125362212110384) (lf 43432789794827)) (node (lf 1071953479747289230) (lf 756691603917439006) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1695823) (lf 113258154360910) (lf 1695823) (lf 1695823)) (node (lf 131957302051044) (lf 8560172037099036901396) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 10671562903) (lf 107214598553654) (lf 1153049060572987452) (lf 10671562903)) (node (lf 11437512784544503578646) (lf 7379562412976084877352) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 102762974726248130400632852) (lf 1004400584444756004) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880243) (lf 12752191550) (lf 16577880243) (lf 16577880243))) (node (node (lf 1466531) (lf 7379454313390888255504) (lf 1466531) (lf 1466531)) (node (lf 12953559213) (lf 7600896327959819272246) (lf 12953559213) (lf 12953559213)) (node (lf 2056415) (lf 8707601867903835865096) (lf 2056415) (lf 2056415)) (node (lf 3195157) (lf 8560081973902582349860) (lf 3195157) (lf 3195157)))) (node (node (node (lf 22541666230281) (lf 3408215) (lf 8560136020396645777450) (lf 22541666230281)) (node (lf 59926672416811) (lf 7379472332187444281368) (lf 59926672416811) (lf 59926672416811)) (node (lf 57729796874311) (lf 116561118134336) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577798375) (lf 7674728318260832927758) (lf 16577798375) (lf 16577798375))) (node (node (lf 13892837519) (lf 10939924496) (lf 1153035865762168882) (lf 13892837519)) (node (lf 11216124835161333661712) (lf 7084387480700872769566) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1712209) (lf 16107110512) (lf 1712209) (lf 1712209)) (node (lf 16040943823) (lf 130852890460196) (lf 16040943823) (lf 16040943823))) (node (node (lf 84122774184073) (lf 109964249989192) (lf 8781713133058793504830) (lf 84122774184073)) (node (lf 9076653869361651925158) (lf 927833887450169384) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038938879508502) (lf 1004406082405629994) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577880247) (lf 107764890763326) (lf 16577880247) (lf 16577880247))) (node (node (lf 10847144912192639614982) (lf 8855256889685120040976) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 106115691405471) (lf 927841584031563830) (lf 106115691405471) (lf 106115691405471)) (node (lf 794719) (lf 1153014972222357512) (lf 794719) (lf 794719)) (node (lf 3309861) (lf 1098979475154960420) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597573) (lf 3391797) (lf 9003074047650059616292) (lf 1597573)) (node (lf 57727649128485) (lf 7600959357463881646096) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115691389105) (lf 900822185156345914) (lf 106115691389105) (lf 106115691389105)) (node (lf 876647) (lf 8560145008904202862600) (lf 876647) (lf 876647))) (node (node (lf 110512261243017) (lf 3211625) (lf 846777896827060272) (lf 110512261243017)) (node (lf 130304812916909) (lf 864774699795087384) (lf 130304812916909) (lf 130304812916909)) (node (lf 128107668906181) (lf 8855392028460266979400) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789159081) (lf 6272631656766815633428) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 114910844559497) (lf 13087522846) (lf 140750643200068) (lf 114910844559497)) (node (lf 8855301943827363070096) (lf 900806794946347038) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 62128917192721) (lf 14966669354) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192107185) (lf 114360618450986) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12550660251) (lf 123158389571680) (lf 1153052362060709992) (lf 12550660251)) (node (lf 67624059232299) (lf 92367433433128) (lf 67624059232299) (lf 67624059232299)) (node (lf 6510288969) (lf 6051171642093026263048) (lf 6510288969) (lf 6510288969)) (node (lf 115457101795695841518534718) (lf 134156257230956) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 1062950678270148646) (lf 4630814725)) (node (lf 128104984289445) (lf 8855391997673941401616) (lf 128104984289445) (lf 128104984289445)) (node (lf 1614019) (lf 1008908579568877626) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 97866064740366) (lf 1990819) (lf 1990819))) (node (node (lf 11611021451) (lf 3375481) (lf 8707718983484380266544) (lf 11611021451)) (node (lf 12819194023) (lf 954846691940007960) (lf 12819194023) (lf 12819194023)) (node (lf 5167996939) (lf 123153758814284) (lf 5167996939) (lf 5167996939)) (node (lf 16040943819) (lf 6936777493816350752788) (lf 16040943819) (lf 16040943819))) (node (node (lf 14295408787) (lf 13087637548) (lf 1153025970828460092) (lf 14295408787)) (node (lf 3422855189) (lf 10604183582) (lf 3422855189) (lf 3422855189)) (node (lf 8855446076609906933904) (lf 15839420524) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 9445818464107210014928) (lf 17181311024) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 999886538786652302) (lf 684626316250775568) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 9224227824150620029098) (lf 113261241024556) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 680011) (lf 127552476479496) (lf 680011) (lf 680011)) (node (lf 3211529) (lf 828755800930730020) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134560903) (lf 3408207) (lf 7674638261661448142890) (lf 10134560903)) (node (lf 10994736873683535806474) (lf 711652312061558808) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 5302181895) (lf 1008911876090331200) (lf 5302181895) (lf 5302181895)) (node (lf 16443613413) (lf 8560036925811680657422) (lf 16443613413) (lf 16443613413))) (node (node (lf 113809185431691) (lf 3539327) (lf 1153055656837546032) (lf 113809185431691)) (node (lf 1450033) (lf 756691606870229022) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929465358) (lf 123159530176596) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 130307833233580) (lf 1153055654958497812) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 12282159251) (lf 12482797626) (lf 1153052359107919932) (lf 12282159251)) (node (lf 101717107957927) (lf 8265006128515753967656) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834406084) (lf 1004406082002976804) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121131123) (lf 15839199340) (lf 8121131123) (lf 8121131123))) (node (node (lf 95119098552453) (lf 8855193839290336739344) (lf 95119098552453) (lf 95119098552453)) (node (lf 35738356244511) (lf 837769594302578742) (lf 35738356244511) (lf 35738356244511)) (node (lf 1728667) (lf 6494001586253917896712) (lf 1728667) (lf 1728667)) (node (lf 3473689) (lf 1153018272636338212) (lf 3473689) (lf 3473689)))) (node (node (node (lf 79791760533807327459983364) (lf 3539287) (lf 1153025969620500522) (lf 79791760533807327459983364)) (node (lf 33538393350181) (lf 819738700165857304) (lf 33538393350181) (lf 33538393350181)) (node (lf 57729259970569) (lf 123158187999296) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 1153051256509267982) (lf 16040911015) (lf 16040911015))) (node (node (lf 44531361898505) (lf 837759151089598488) (lf 855787295641944124) (lf 44531361898505)) (node (lf 11879686289) (lf 7822257243650597011486) (lf 11879686289) (lf 11879686289)) (node (lf 44535523155985) (lf 1004393985495842824) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129856946281) (lf 96768163708966) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 119309428007061) (lf 116559171977292) (lf 8560226106682844512324) (lf 119309428007061)) (node (lf 106115288719529) (lf 11274911784) (lf 106115288719529) (lf 106115288719529)) (node (lf 2023641) (lf 950367285326413872) (lf 2023641) (lf 2023641)) (node (lf 1693419988264583272) (lf 17181425726) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 100616656707719) (lf 7379535378184181071888) (lf 100616656707719) (lf 100616656707719)) (node (lf 12819325111) (lf 8265096208204882935862) (lf 12819325111) (lf 12819325111)) (node (lf 1843423) (lf 8560081958509419560968) (lf 1843423) (lf 1843423)) (node (lf 3227943) (lf 8560136017098110894116) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597575) (lf 3424567) (lf 1153014974235623462) (lf 1597575)) (node (lf 97318121824421) (lf 900799098364952592) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197728441) (lf 900822188511789114) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925349) (lf 1153035862943596552) (lf 1925349) (lf 1925349))) (node (node (lf 7379454317793767399558) (lf 3195245) (lf 1044936280431722544) (lf 7379454317793767399558)) (node (lf 15906349229) (lf 900803496411463704) (lf 15906349229) (lf 15906349229)) (node (lf 119311039013001) (lf 123158724870216) (lf 119311039013001) (lf 119311039013001)) (node (lf 1049465172316979368) (lf 6936714443421567451156) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10134659219) (lf 900812295390167080) (lf 140751448506448) (lf 10134659219)) (node (lf 102816619585683) (lf 1008893184392658974) (lf 102816619585683) (lf 102816619585683)) (node (lf 114912858284177) (lf 14966734898) (lf 114912858284177) (lf 114912858284177)) (node (lf 141303419363505) (lf 134151828045866) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1548443) (lf 1597560) (lf 1548443) (lf 1548443)) (node (lf 105016045559979) (lf 100067101294636) (lf 105016045559979) (lf 105016045559979)) (node (lf 5973286937) (lf 81372987424776) (lf 5973286937) (lf 5973286937)) (node (lf 17248813248) (lf 17181868148) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 13221568645) (lf 3293509) (lf 8707709970787567370278) (lf 13221568645)) (node (lf 101716705222793) (lf 131951059927056) (lf 101716705222793) (lf 101716705222793)) (node (lf 46734412161093) (lf 12483231802) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 107761669537806) (lf 7852597349) (lf 7852597349))) (node (node (lf 1417361) (lf 3473785) (lf 8560172052492199690288) (lf 1417361)) (node (lf 16040583339) (lf 131951596797976) (lf 16040583339) (lf 16040583339)) (node (lf 1053955576127045770) (lf 8855392031758801862734) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9224444023324234301610) (lf 855785094202769428) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14295408773) (lf 900827140072210486) (lf 1153029269363392572) (lf 14295408773)) (node (lf 7852236837) (lf 819747496258879528) (lf 7852236837) (lf 7852236837)) (node (lf 1728707) (lf 2097235) (lf 1728707) (lf 1728707)) (node (lf 9445818464106941382832) (lf 107764085456946) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 8191210140077751713934) (lf 6862900443329807499280) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9224227823600260169882) (lf 131952938975276) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 614427) (lf 17180983304) (lf 614427) (lf 614427)) (node (lf 3293455) (lf 8707628904894762926116) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11208351879) (lf 3539279) (lf 1153018273038991402) (lf 11208351879)) (node (lf 15772000427) (lf 7084306412609045069848) (lf 15772000427) (lf 15772000427)) (node (lf 13490512007) (lf 7822347334334842257472) (lf 13490512007) (lf 13490512007)) (node (lf 16443547813) (lf 1153014972625010702) (lf 16443547813) (lf 16443547813))) (node (node (lf 113810124972175) (lf 878296495001272336) (lf 1098979476094484530) (lf 113810124972175)) (node (lf 35737416605713) (lf 8855211861385427648542) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912858300559) (lf 14228062292) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826438324303) (lf 97867541135396) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1253401) (lf 1080969474624847936) (lf 8707746012778725933118) (lf 1253401)) (node (lf 135802505339063) (lf 864783495888109608) (lf 135802505339063) (lf 135802505339063)) (node (lf 778329) (lf 140751649669156) (lf 778329) (lf 778329)) (node (lf 16443654356) (lf 104466221613116) (lf 16443654356) (lf 16443654356))) (node (node (lf 8412490009117514285188) (lf 7379472327789397770256) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 69823350956063) (lf 7600923349557583544374) (lf 69823350956063) (lf 69823350956063)) (node (lf 9224371956932425629850) (lf 8781397851398063046664) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3408159) (lf 9002812838871671652388) (lf 3408159) (lf 3408159)))) (node (node (node (lf 92918464454791) (lf 3318163) (lf 1153035865225297962) (lf 92918464454791)) (node (lf 11068316686594672508964) (lf 7084387477402337886232) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 99135754527523827993837576) (lf 12885884992) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1908841) (lf 96766955749396) (lf 1908841) (lf 1908841))) (node (node (lf 1225023080250851336) (lf 10200834072) (lf 1062952878501363772) (lf 1225023080250851336)) (node (lf 16174686377) (lf 102265185058846) (lf 16174686377) (lf 16174686377)) (node (lf 62128917192783) (lf 140746615840776) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856913457) (lf 114360350015526) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 972878684850667668) (lf 131954482479180) (lf 8781695121958818873412) (lf 972878684850667668)) (node (lf 864792845495894168) (lf 113260972589096) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1827015) (lf 140752455073840) (lf 1827015) (lf 1827015)) (node (lf 1693419988130267224) (lf 134153572876356) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 15503646887) (lf 837748703581650960) (lf 15503646887) (lf 15503646887)) (node (lf 864796144299327646) (lf 8855446061760190873654) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 53332555800657) (lf 855785093397463048) (lf 53332555800657) (lf 53332555800657)) (node (lf 3457321) (lf 1153024869706203172) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 90117) (lf 3326251) (lf 1153029267752779812) (lf 90117)) (node (lf 26940786663461) (lf 7600923328666862616592) (lf 26940786663461) (lf 26940786663461)) (node (lf 175926223028284) (lf 12214796342) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401457315920) (lf 7231970428395444469768) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 84122371432581) (lf 3490145) (lf 1153051258388316202) (lf 84122371432581)) (node (lf 130303739125925) (lf 837753101628162072) (lf 130303739125925) (lf 130303739125925)) (node (lf 110514274869385) (lf 1080973869248512072) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807751488355205487820840) (lf 107762072190996) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 11879456911) (lf 107212585287704) (lf 1044939579503476798) (lf 11879456911)) (node (lf 132503030833321) (lf 8265006123018195828766) (lf 132503030833321) (lf 132503030833321)) (node (lf 44535388905489) (lf 1004392886789505044) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129454063665) (lf 17181229094) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3959676955) (lf 13826023502) (lf 1153049061915164752) (lf 3959676955)) (node (lf 105565532782744) (lf 8855446054063609479208) (lf 105565532782744) (lf 105565532782744)) (node (lf 2023575) (lf 17181597880) (lf 2023575) (lf 2023575)) (node (lf 16846315707) (lf 134154378182736) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 8560081975002093977638) (lf 7158066364012550996100)) (node (lf 97318121824393) (lf 1080943082922934288) (lf 97318121824393) (lf 97318121824393)) (node (lf 1153027620231151800) (lf 113262180548666) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990887) (lf 1153055654153191432) (lf 1990887) (lf 1990887))) (node (node (lf 1269899) (lf 3285391) (lf 7674692308155511570480) (lf 1269899)) (node (lf 16040468651) (lf 83570937397272) (lf 16040468651) (lf 16040468651)) (node (lf 8560226109437932765320) (lf 1008919572671742028) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315742763) (lf 8707628896098669903892) (lf 7315742763) (lf 7315742763))) (node (node (lf 1220629) (lf 94568939356204) (lf 1099008063799459948) (lf 1220629)) (node (lf 1089973376620322978) (lf 927828393113272350) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 123709085524113) (lf 14161510460) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303419347153) (lf 104465416306736) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1302559) (lf 5829855753602429288464) (lf 1302559) (lf 1302559)) (node (lf 138001394393259) (lf 109962706092076) (lf 138001394393259) (lf 138001394393259)) (node (lf 15101272265) (lf 96766150443016) (lf 15101272265) (lf 15101272265)) (node (lf 3227907) (lf 8560036937906308562980) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221666949) (lf 3424585) (lf 1153035864956862502) (lf 13221666949)) (node (lf 8560118009301034123428) (lf 6198817661073102192664) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1026937276696404162) (lf 7822320312737077985344) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7315693605) (lf 17181032462) (lf 7315693605) (lf 7315693605))) (node (node (lf 43431850270731) (lf 3416479) (lf 8707908134668730171440) (lf 43431850270731)) (node (lf 16040583311) (lf 6862945487022662680606) (lf 16040583311) (lf 16040583311)) (node (lf 12249124497688531386436) (lf 1008919574685155406) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13429720636300764741676) (lf 1153024868632461332) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 2080563219) (lf 1080971125167358006) (lf 8707908141265799938108) (lf 2080563219)) (node (lf 1387172460260261908) (lf 8264979106917989695528) (lf 1387172460260261908) (lf 1387172460260261908)) (node (lf 64327135043605) (lf 950356289404665892) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846332147) (lf 134152364916786) (lf 16846332147) (lf 16846332147))) (node (node (lf 1351843) (lf 86871082516496) (lf 1351843) (lf 1351843)) (node (lf 106115557187757) (lf 7084387493895012302902) (lf 106115557187757) (lf 106115557187757)) (node (lf 1810635) (lf 6936714436824497684488) (lf 1810635) (lf 1810635)) (node (lf 3457297) (lf 6936768495413189017636) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1122313) (lf 3473749) (lf 1062950678538584106) (lf 1122313)) (node (lf 1417261) (lf 756688308335345688) (lf 1417261) (lf 1417261)) (node (lf 44535120453701) (lf 8265096213702441074752) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274535) (lf 1153024868229808142) (lf 7047274535) (lf 7047274535))) (node (node (lf 10671480967) (lf 1080971122617221136) (lf 8560145031993947045938) (lf 10671480967)) (node (lf 62125695639569) (lf 8264961087021922041886) (lf 62125695639569) (lf 62125695639569)) (node (lf 8781650092566125297806) (lf 15033368672) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194347) (lf 114360215797796) (lf 16175194347) (lf 16175194347))) (node (node (lf 10330573011789929414664) (lf 109964249628744) (lf 8781695118660283990078) (lf 10330573011789929414664)) (node (lf 135802505322675) (lf 900812292504485928) (lf 135802505322675) (lf 135802505322675)) (node (lf 974919) (lf 1044957720237375526) (lf 974919) (lf 974919)) (node (lf 8523817079) (lf 130854501072956) (lf 8523817079) (lf 8523817079))) (node (node (lf 10847144912192706764834) (lf 6863008529720864587792) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 11732417495893935570974) (lf 8265042165009354391606) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 15101305045) (lf 7674611221371986198536) (lf 15101305045) (lf 15101305045)) (node (lf 3178789) (lf 1044936279626416164) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138821) (lf 3244337) (lf 8781695104366632828964) (lf 1138821)) (node (lf 57727649128487) (lf 105562780467216) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115691421881) (lf 8855301948771138011194) (lf 106115691421881) (lf 106115691421881)) (node (lf 1153045214564942040) (lf 1153024867827154952) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 92919001391241) (lf 3195235) (lf 8707664940288851722288) (lf 92919001391241)) (node (lf 11879686309) (lf 864774696439644184) (lf 11879686309) (lf 11879686309)) (node (lf 119311039013061) (lf 113263120072776) (lf 119311039013061) (lf 119311039013061)) (node (lf 132506789388489) (lf 130851816718356) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11879456905) (lf 1008913529518686238) (lf 936856486981271620) (lf 11879456905)) (node (lf 132504104607913) (lf 7600959365160463040542) (lf 132504104607913) (lf 132504104607913)) (node (lf 62128917192777) (lf 14161330214) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107241) (lf 103365502009386) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1532059) (lf 123158389522528) (lf 1153055658985029712) (lf 1532059)) (node (lf 33539064487979) (lf 131952670539816) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973385289) (lf 140752455336016) (lf 5973385289) (lf 5973385289)) (node (lf 14093884496544902398014) (lf 134155988795496) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4630585349) (lf 3473729) (lf 855785095410728998) (lf 4630585349)) (node (lf 128104447402121) (lf 8855364976076177129488) (lf 128104447402121) (lf 128104447402121)) (node (lf 1597507) (lf 8855446063959214129210) (lf 1597507) (lf 1597507)) (node (lf 1925315) (lf 91268994875406) (lf 1925315) (lf 1925315))) (node (node (lf 13624270987) (lf 3482023) (lf 9002857881465015205936) (lf 13624270987)) (node (lf 12819243151) (lf 113259898847256) (lf 12819243151) (lf 12819243151)) (node (lf 1663051) (lf 14227767372) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 8707655917696434176020) (lf 15906726091) (lf 15906726091))) (node (node (lf 10182981044251920580612) (lf 1080958479508570156) (lf 8560145037491505184828) (lf 10182981044251920580612)) (node (lf 4094058533) (lf 1080950780041494558) (lf 4094058533) (lf 4094058533)) (node (lf 1008921229322158224) (lf 14966980688) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 141303419314353) (lf 129754184122416) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10551960982613777367054) (lf 684626313297985552) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 102816351084699) (lf 11543347244) (lf 102816351084699) (lf 102816351084699)) (node (lf 761931) (lf 104462731952136) (lf 761931) (lf 761931)) (node (lf 3514795) (lf 1153012775078117412) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617319431) (lf 3440973) (lf 6567833617236861780010) (lf 2617319431)) (node (lf 8560118009301034107016) (lf 711652309108768792) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1026937276495052932) (lf 109964048269376) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443580645) (lf 8560027918612425900046) (lf 16443580645) (lf 16443580645))) (node (node (lf 9961593089371192508422) (lf 3441023) (lf 9003074054247129382960) (lf 9961593089371192508422)) (node (lf 1071961176731369614) (lf 7600815249972386922526) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 61028331806735) (lf 13825458254) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080994218402152620) (lf 1153035863748902932) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10268893319) (lf 1008913531397734458) (lf 8781713131959281877052) (lf 10268893319)) (node (lf 11437512780695877238806) (lf 864783492532666408) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 102762974708232082422267924) (lf 116010826104868) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16846315699) (lf 13154844740) (lf 16846315699) (lf 16846315699))) (node (node (lf 1351717) (lf 756683907336044560) (lf 1351717) (lf 1351717)) (node (lf 105565801365676) (lf 7822257256844736544822) (lf 105565801365676) (lf 105565801365676)) (node (lf 1826971) (lf 8781388844198808289288) (lf 1826971) (lf 1826971)) (node (lf 3375385) (lf 8707655926492527198244) (lf 3375385) (lf 3375385)))) (node (node (node (lf 40133852274697) (lf 3424599) (lf 8707709972986590625834) (lf 40133852274697)) (node (lf 33538124898341) (lf 774702703892070424) (lf 33538124898341) (lf 33538124898341)) (node (lf 57729259986953) (lf 954868682575216704) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 9002947934765865107470) (lf 15638257863) (lf 15638257863))) (node (node (lf 7600770206283894702214) (lf 13087408144) (lf 9003056040948131495986) (lf 7600770206283894702214)) (node (lf 11216124835161333628944) (lf 7379535385880762466334) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 44535523156041) (lf 16107159664) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040911055) (lf 134151425392676) (lf 16040911055) (lf 16040911055))) (node (node (lf 101715094462601) (lf 13423108168) (lf 1153051259730493502) (lf 101715094462601)) (node (lf 9076653869361651925142) (lf 1008898681950797864) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777875) (lf 122607895969840) (lf 1777875) (lf 1777875)) (node (lf 16577781943) (lf 114361960628286) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282306727) (lf 100065222246416) (lf 12282306727) (lf 12282306727)) (node (lf 12953575607) (lf 12214435894) (lf 12953575607) (lf 12953575607)) (node (lf 778319) (lf 6936768480020026228744) (lf 778319) (lf 778319)) (node (lf 3326245) (lf 140749837729828) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138823) (lf 3424565) (lf 1153051257985663012) (lf 1138823)) (node (lf 57727112224777) (lf 7822320286348798918672) (lf 57727112224777) (lf 57727112224777)) (node (lf 141300197744825) (lf 7822320309438543102010) (lf 141300197744825) (lf 141300197744825)) (node (lf 843811) (lf 8707718961494147710984) (lf 843811) (lf 843811))) (node (node (lf 6198790635083801870468) (lf 3309929) (lf 855785096081817648) (lf 6198790635083801870468)) (node (lf 15906250925) (lf 7600959361861928157208) (lf 15906250925) (lf 15906250925)) (node (lf 119310502109321) (lf 954873080219074632) (lf 119310502109321) (lf 119310502109321)) (node (lf 1080992019110461640) (lf 6493992585651732906004) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 936845489248256136) (lf 107212987940894) (lf 1044949475108126800) (lf 936845489248256136)) (node (lf 1466419) (lf 109961766567966) (lf 1466419) (lf 1466419)) (node (lf 101553901283135817486237712) (lf 14161412144) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 141303419363561) (lf 127554758180906) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12550627475) (lf 16107462768) (lf 1153055660595642472) (lf 12550627475)) (node (lf 34638576115755) (lf 11275321384) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120967257) (lf 6124958618387998687240) (lf 8120967257) (lf 8120967257)) (node (lf 141303419248833) (lf 17181802604) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1122437) (lf 3178821) (lf 7010609516003201613862) (lf 1122437)) (node (lf 101716168319113) (lf 116557896908816) (lf 101716168319113) (lf 101716168319113)) (node (lf 1630403) (lf 1080966173204283450) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 12349194254) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1417355) (lf 3408249) (lf 8781505959779352690736) (lf 1417355)) (node (lf 11476983951) (lf 116558433779736) (lf 11476983951) (lf 11476983951)) (node (lf 5302214667) (lf 16107044940) (lf 5302214667) (lf 5302214667)) (node (lf 16040943787) (lf 9002812830075578630164) (lf 16040943787) (lf 16040943787))) (node (node (lf 10268876933) (lf 94568939765804) (lf 7674728343549600366652) (lf 10268876933)) (node (lf 7852154917) (lf 10604232734) (lf 7852154917) (lf 7852154917)) (node (lf 1080987069898621072) (lf 15839518828) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 9445818464107210014896) (lf 12349489202) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 999903581552459926) (lf 83572547584016) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 9224227824150620029082) (lf 116559775957036) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1007699) (lf 129751499767816) (lf 1007699) (lf 1007699)) (node (lf 3293449) (lf 6936741473815424745508) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208302727) (lf 3440975) (lf 8560081977201117233194) (lf 11208302727)) (node (lf 10994736881380117200906) (lf 86871619387416) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 98531217785703672605851654) (lf 105561169952832) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676933) (lf 6936741461720796839950) (lf 15906676933) (lf 15906676933))) (node (node (lf 87420906365063) (lf 878285499884830736) (lf 846777896961278002) (lf 87420906365063)) (node (lf 35737416605737) (lf 92369580261406) (lf 35737416605737) (lf 35737416605737)) (node (lf 100949364644900102929432590) (lf 1008922873220038740) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 131957302001836) (lf 91270471270436) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 10671546503) (lf 13087752250) (lf 1153055657642852412) (lf 10671546503)) (node (lf 101717107957911) (lf 8855301938875533361192) (lf 101717107957911) (lf 101717107957911)) (node (lf 8117540287063797563540) (lf 1044957720103157796) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8121131093) (lf 15973417070) (lf 8121131093) (lf 8121131093))) (node (node (lf 125905692598437) (lf 756683910288834576) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823350956091) (lf 102266795671606) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056395) (lf 6936723444023752441864) (lf 2056395) (lf 2056395)) (node (lf 3490073) (lf 828760198977306660) (lf 3490073) (lf 3490073)))) (node (node (node (lf 79791760605864921497911300) (lf 3359067) (lf 7674728333653995716650) (lf 79791760605864921497911300)) (node (lf 59926672416805) (lf 8855256894083166552088) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874249) (lf 1008911878103760960) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 90169885884436) (lf 16577781927) (lf 16577781927))) (node (node (lf 44533509398543) (lf 900827138058944536) (lf 882808893406216252) (lf 44533509398543)) (node (lf 16174686381) (lf 8264979101420431556638) (lf 16174686381) (lf 16174686381)) (node (lf 53331750412361) (lf 950356287525617672) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856946257) (lf 97867675353126) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 119309428007049) (lf 116561319460940) (lf 8707800059272789360708) (lf 119309428007049)) (node (lf 106115288719513) (lf 92367433072680) (lf 106115288719513) (lf 106115288719513)) (node (lf 1777815) (lf 1044957720908464176) (lf 1777815) (lf 1777815)) (node (lf 1693419988264583256) (lf 114362363281476) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 127005875314855) (lf 837748700628860944) (lf 127005875314855) (lf 127005875314855)) (node (lf 105015911309471) (lf 8855392018564662329398) (lf 105015911309471) (lf 105015911309471)) (node (lf 1827023) (lf 8707655911099364409352) (lf 1827023) (lf 1827023)) (node (lf 3260711) (lf 8707709969688055742500) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204363) (lf 3506487) (lf 828759099599880230) (lf 1204363)) (node (lf 101716168335525) (lf 109960827043856) (lf 101716168335525) (lf 101716168335525)) (node (lf 141300197728433) (lf 927843783054819386) (lf 141300197728433) (lf 141300197728433)) (node (lf 1990885) (lf 8707908112678497615880) (lf 1990885) (lf 1990885))) (node (node (lf 7379454317793767399556) (lf 3244397) (lf 1062950678941237296) (lf 7379454317793767399556)) (node (lf 8707709976289488486564) (lf 109961363914776) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128107132035209) (lf 131954818023496) (lf 128107132035209) (lf 128107132035209)) (node (lf 1080992019110232232) (lf 8707601874500905631764) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 12013707411) (lf 954855490918711336) (lf 1062977067757174888) (lf 12013707411)) (node (lf 133603213631667) (lf 10603823134) (lf 133603213631667) (lf 133603213631667)) (node (lf 132506252353743) (lf 1507411) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507191877809) (lf 17181261866) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1548437) (lf 1032227) (lf 1548437) (lf 1548437)) (node (lf 138001528627387) (lf 837764093791649836) (lf 138001528627387) (lf 138001528627387)) (node (lf 8120901657) (lf 6936642379230459625480) (lf 8120901657) (lf 8120901657)) (node (lf 141303352131776) (lf 6494001601647080685604) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 1220741) (lf 3342661) (lf 1153024869840420902) (lf 1220741)) (node (lf 128105521225897) (lf 1080943083862753296) (lf 128105521225897) (lf 128105521225897)) (node (lf 97926681079912863791333380) (lf 102263038083130) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 114358739402766) (lf 7047258181) (lf 7047258181))) (node (node (lf 1417349) (lf 3506553) (lf 8560226095687728234544) (lf 1417349)) (node (lf 16040419471) (lf 1080947481909264408) (lf 16040419471) (lf 16040419471)) (node (lf 44535388921925) (lf 954876378753957966) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941613) (lf 1062950677062189076) (lf 1941613) (lf 1941613))) (node (node (lf 954846693886673028) (lf 107214598144054) (lf 8560226102284798001212) (lf 954846693886673028)) (node (lf 7852236821) (lf 8264961092519480180776) (lf 7852236821) (lf 7852236821)) (node (lf 1990867) (lf 2097363) (lf 1990867) (lf 1990867)) (node (lf 9445818463007429755056) (lf 114361155321906) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 303139) (lf 7084261372214724771856) (lf 303139) (lf 303139)) (node (lf 1548349) (lf 1080958477025542188) (lf 1548349) (lf 1548349)) (node (lf 1007643) (lf 6125057697579801018376) (lf 1007643) (lf 1007643)) (node (lf 3326223) (lf 9002776810074652622884) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13355835527) (lf 3244369) (lf 6936777505910978658346) (lf 13355835527)) (node (lf 129205167038635) (lf 7379454317788934766616) (lf 129205167038635) (lf 129205167038635)) (node (lf 15503843527) (lf 8265069192104676802624) (lf 15503843527) (lf 15503843527)) (node (lf 15369543845) (lf 6936768483318561112078) (lf 15369543845) (lf 15369543845))) (node (node (lf 13892722831) (lf 878301992559493136) (lf 140749837844530) (lf 13892722831)) (node (lf 62126769446957) (lf 94568603549726) (lf 62126769446957) (lf 62126769446957)) (node (lf 131405666967695) (lf 116556689244244) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826438291535) (lf 12349374500) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 13745439023113) (lf 1080971125838446656) (lf 8560226103384309628990) (lf 13745439023113)) (node (lf 101717107859607) (lf 900812289551695912) (lf 101717107859607) (lf 101717107859607)) (node (lf 729159) (lf 140752454975524) (lf 729159) (lf 729159)) (node (lf 134706416615636) (lf 107764756545596) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1026913085091496068) (lf 774698305845559312) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 34638576148511) (lf 7822284278442500816950) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810525) (lf 1153012773199069192) (lf 1810525) (lf 1810525)) (node (lf 3440927) (lf 1153019372147982372) (lf 3440927) (lf 3440927)))) (node (node (node (lf 110510650499207) (lf 3375457) (lf 8707908131370195288106) (lf 110510650499207)) (node (lf 11068532865974057410596) (lf 7379535382582227583000) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 99135754527527676485877768) (lf 105561572966464) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642313) (lf 97866467393556) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1225023082331250702) (lf 10939990040) (lf 1071960077756121148) (lf 1225023082331250702)) (node (lf 12953460881) (lf 837756400565698590) (lf 12953460881) (lf 12953460881)) (node (lf 53331750412305) (lf 140752454746120) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856716849) (lf 127554489745446) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7969822186296669536392) (lf 1335372) (lf 1153051260133146692) (lf 7969822186296669536392)) (node (lf 105565532897448) (lf 927833890671411240) (lf 105565532897448) (lf 105565532897448)) (node (lf 2023647) (lf 127557510299752) (lf 2023647) (lf 2023647)) (node (lf 2056315) (lf 17181474884) (lf 2056315) (lf 2056315))) (node (node (lf 15503515783) (lf 102264245534736) (lf 15503515783) (lf 15503515783)) (node (lf 1581121) (lf 123157516910646) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517712) (lf 1044936277747367944) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162411) (lf 8707718976887310499876) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 90119) (lf 3391789) (lf 8560226089090658467876) (lf 90119)) (node (lf 22542605918217) (lf 8265006115321614434320) (lf 22542605918217) (lf 22542605918217)) (node (lf 1441187619047702576) (lf 12214845494) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 141302345474257) (lf 7674692286165279014920) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 92918464454789) (lf 3514795) (lf 828760199782613040) (lf 92918464454789)) (node (lf 12684992683) (lf 102264782405656) (lf 12684992683) (lf 12684992683)) (node (lf 128107132035271) (lf 13422395464) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807456308923179341512744) (lf 114359142055956) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14026940559) (lf 819744752982736926) (lf 1062953978012991550) (lf 14026940559)) (node (lf 106114751766673) (lf 8855301933377975222302) (lf 106114751766673) (lf 106114751766673)) (node (lf 62128917192781) (lf 1098959680724262932) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510795824) (lf 96768432144426) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1302683) (lf 1080980471888609364) (lf 8781713142954398154832) (lf 1302683)) (node (lf 1531963) (lf 1008898683561574440) (lf 1531963) (lf 1531963)) (node (lf 9076798002143725928598) (lf 140751649865788) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16846250171) (lf 17181573200) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1089541) (lf 3375425) (lf 8707655927592038826022) (lf 1089541)) (node (lf 128104984289447) (lf 79172890886160) (lf 128104984289447) (lf 128104984289447)) (node (lf 1153027620231151792) (lf 8265096210403906191418) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892547) (lf 81373390077966) (lf 1892547) (lf 1892547))) (node (node (lf 1400971) (lf 3309935) (lf 8560136023695180660784) (lf 1400971)) (node (lf 12819243175) (lf 10201169944) (lf 12819243175) (lf 12819243175)) (node (lf 8560262138234951729288) (lf 1080977167783411788) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449960491) (lf 1153014973027663892) (lf 7449960491) (lf 7449960491))) (node (node (lf 1677893651) (lf 107213927055404) (lf 140753327554668) (lf 1677893651)) (node (lf 1089971177395601554) (lf 116558836432926) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 132505178546321) (lf 14966816828) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419347121) (lf 107763951239216) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10551960965571011592206) (lf 6346364587667236257808) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 105015911276715) (lf 927836086473424940) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272217) (lf 97865662087176) (lf 15101272217) (lf 15101272217)) (node (lf 3252619) (lf 8707610890496253411364) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221798021) (lf 3457353) (lf 8707908129171172032550) (lf 13221798021)) (node (lf 8560081976655523119240) (lf 6715326495137909162008) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 954873085387358340) (lf 8265042170506912530496) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7852564549) (lf 6272631653468280750094) (lf 7852564549) (lf 7852564549))) (node (node (lf 17043571204103) (lf 3359103) (lf 8781695110963702595632) (lf 17043571204103)) (node (lf 855780697633505422) (lf 7084306415907579953182) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 12249124504285802504266) (lf 131955220676686) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 132507057873069) (lf 8560145015501272629268) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3691241495) (lf 12215148598) (lf 8781695117560772362300) (lf 3691241495)) (node (lf 1499191) (lf 102265856147496) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 1004399484933111844) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443662515) (lf 17181327410) (lf 16443662515) (lf 16443662515))) (node (node (lf 1368227) (lf 711647914417700880) (lf 1368227) (lf 1368227)) (node (lf 12953559227) (lf 7379535399074901999670) (lf 12953559227) (lf 12953559227)) (node (lf 2056413) (lf 7231862342004387381256) (lf 2056413) (lf 2056413)) (node (lf 3490065) (lf 7010555471708161441828) (lf 3490065) (lf 3490065)))) (node (node (node (lf 40133852209159) (lf 3539285) (lf 140749837778986) (lf 40133852209159)) (node (lf 26941055131685) (lf 92369177608216) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729259987013) (lf 8855392024062220468288) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927719) (lf 8707718964792682594318) (lf 7449927719) (lf 7449927719))) (node (node (lf 113810124955783) (lf 79172890550288) (lf 8707718984583891894322) (lf 113810124955783)) (node (lf 62126769446929) (lf 100066161770526) (lf 62126769446929) (lf 62126769446929)) (node (lf 8781650092566125265038) (lf 123153759010912) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194343) (lf 127554355527716) (lf 16175194343) (lf 16175194343))) (node (node (lf 1261056275853262856) (lf 927851487487967304) (lf 9003056047545201262654) (lf 1261056275853262856)) (node (lf 135801968418983) (lf 109962437656616) (lf 135801968418983) (lf 135801968418983)) (node (lf 581655) (lf 140752454991910) (lf 581655) (lf 581655)) (node (lf 8121147447) (lf 134153036005436) (lf 8121147447) (lf 8121147447))) (node (node (lf 10847144904496058220550) (lf 7822239221555506102288) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 106115691405495) (lf 8855337975369133785142) (lf 106115691405495) (lf 106115691405495)) (node (lf 1843421) (lf 8560054936911655288840) (lf 1843421) (lf 1843421)) (node (lf 3195173) (lf 1062950678135930916) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204357) (lf 3162419) (lf 9003056033251550101540) (lf 1204357)) (node (lf 57727112241161) (lf 864770301748576272) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115691421873) (lf 105565599039546) (lf 106115691421873) (lf 106115691421873)) (node (lf 1153045214564942032) (lf 7231979435594699227144) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 110511187435657) (lf 3309923) (lf 9002812845468741419056) (lf 110511187435657)) (node (lf 130304007577765) (lf 864774699392434200) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107132035269) (lf 927851482857455688) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789388457) (lf 134150351650836) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 14026940553) (lf 1080971123556745246) (lf 1044942878038360132) (lf 14026940553)) (node (lf 132503030800529) (lf 8265042151815214858270) (lf 132503030800529) (lf 132503030800529)) (node (lf 53331750363153) (lf 14966636582) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419363565) (lf 104465013653546) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10671579283) (lf 15033720928) (lf 8781713156148537688168) (lf 10671579283)) (node (lf 33539064487963) (lf 1080956278002286632) (lf 33539064487963) (lf 33539064487963)) (node (lf 8120901717) (lf 140753327775852) (lf 8120901717) (lf 8120901717)) (node (lf 14093884496544365527102) (lf 17181769832) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 2483200005) (lf 3506497) (lf 936849888703545382) (lf 2483200005)) (node (lf 101716705222821) (lf 927820696129224720) (lf 101716705222821) (lf 101716705222821)) (node (lf 565315) (lf 1008908579166224442) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 93468018163726) (lf 1925283) (lf 1925283))) (node (node (lf 13624500363) (lf 3506545) (lf 1153024870511509552) (lf 13624500363)) (node (lf 16040583345) (lf 8265096191712208519192) (lf 16040583345) (lf 16040583345)) (node (lf 5302231115) (lf 1080987063388209228) (lf 5302231115) (lf 5302231115)) (node (lf 15906726059) (lf 9002803822876323872788) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268876947) (lf 1080971124496269356) (lf 8707718990081450033212) (lf 10268876947)) (node (lf 4094058517) (lf 131951999451166) (lf 4094058517) (lf 4094058517)) (node (lf 1080978823360086160) (lf 15570985064) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 132506789224625) (lf 130853695766576) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 86441664369572064459407374) (lf 7600743184681767469072) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 138001260109995) (lf 94566456328236) (lf 138001260109995) (lf 138001260109995)) (node (lf 1007709) (lf 107761266884616) (lf 1007709) (lf 1007709)) (node (lf 3547567) (lf 6494019616045590200356) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617368583) (lf 3457357) (lf 828759099868315690) (lf 2617368583)) (node (lf 1400875) (lf 7600770210677578252312) (lf 1400875) (lf 1400875)) (node (lf 1630279) (lf 900825487046672448) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 8707601871202370748430) (lf 15638241477) (lf 15638241477))) (node (node (lf 87420906365067) (lf 3473791) (lf 1153051258790969392) (lf 87420906365067)) (node (lf 1071961176731336846) (lf 8264898036627138740254) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 100949364644900102929465414) (lf 8855446078252865290324) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1080994218402152620) (lf 9003056024455457079316) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 12282175639) (lf 12482723875) (lf 9003074060844199149628) (lf 12282175639)) (node (lf 11437512784544503480342) (lf 7600923341861002149928) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 134704738771093) (lf 122607895871524) (lf 134704738771093) (lf 134704738771093)) (node (lf 9224480056519836713138) (lf 13960151120) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3020234789) (lf 7600815242275805528080) (lf 3020234789) (lf 3020234789)) (node (lf 1564735) (lf 8264979114614571089974) (lf 1564735) (lf 1564735)) (node (lf 1728715) (lf 9002749773083725561864) (lf 1728715) (lf 1728715)) (node (lf 3408153) (lf 8781442902787499622436) (lf 3408153) (lf 3408153)))) (node (node (node (lf 40134926016521) (lf 3473751) (lf 1153024870108856362) (lf 40134926016521)) (node (lf 59926403964965) (lf 94568200896536) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874309) (lf 8855446067257749012544) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257831) (lf 8707908115977032499214) (lf 15638257831) (lf 15638257831))) (node (node (lf 1187857) (lf 107212048416784) (lf 1153051258925187122) (lf 1187857)) (node (lf 11879686313) (lf 837756397210255390) (lf 11879686313) (lf 11879686313)) (node (lf 53331750412365) (lf 1032312) (lf 53331750412365) (lf 53331750412365)) (node (lf 1080995317913796814) (lf 17181212708) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 101715094446217) (lf 13423370312) (lf 1153052359242137662) (lf 101715094446217)) (node (lf 9076653869361651826838) (lf 1080956277062467624) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827033) (lf 950362887279837232) (lf 1827033) (lf 1827033)) (node (lf 135805928259766) (lf 127556100358206) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 11342766215) (lf 819734305474789392) (lf 11342766215) (lf 11342766215)) (node (lf 106115691372703) (lf 8265069186607118663734) (lf 106115691372703) (lf 106115691372703)) (node (lf 1040479) (lf 7231916385199915925512) (lf 1040479) (lf 1040479)) (node (lf 3162407) (lf 7010609514903689986084) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 1153052357497307172) (lf 1204359)) (node (lf 57727649128457) (lf 8265042144118633463824) (lf 57727649128457) (lf 57727649128457)) (node (lf 141300197744817) (lf 900822188109135930) (lf 141300197744817) (lf 141300197744817)) (node (lf 106994141370981130044981282) (lf 1153025967338799112) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379382255801213173892) (lf 3342697) (lf 882806693846089776) (lf 7379382255801213173892)) (node (lf 12684992677) (lf 7822320290746845429784) (lf 12684992677) (lf 12684992677)) (node (lf 128106595131529) (lf 116561655005256) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992019110461608) (lf 6567779561946705330196) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1204243) (lf 878301994170105896) (lf 1062963873617641552) (lf 1204243)) (node (lf 3959873587) (lf 900806795349000222) (lf 3959873587) (lf 3959873587)) (node (lf 123709085573321) (lf 14966718512) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192074417) (lf 129753781469226) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12550627467) (lf 16107724912) (lf 1153052362329145452) (lf 12550627467)) (node (lf 94905178124558541550665754) (lf 819749695282135084) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510288921) (lf 6936615357632695353352) (lf 6510288921) (lf 6510288921)) (node (lf 17248944352) (lf 134156391448686) (lf 17248944352) (lf 17248944352)))) (node (node (node (lf 10000343173) (lf 3195205) (lf 7231970444888118886438) (lf 10000343173)) (node (lf 128105521160357) (lf 8855446040869469945872) (lf 128105521160357) (lf 128105521160357)) (node (lf 1663171) (lf 131953878499386) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 103363622961166) (lf 1876069) (lf 1876069))) (node (node (lf 1187973) (lf 3424633) (lf 9002866888664269963312) (lf 1187973)) (node (lf 16040419495) (lf 1008889887468552216) (lf 16040419495) (lf 16040419495)) (node (lf 15772278987) (lf 983116) (lf 15772278987) (lf 15772278987)) (node (lf 16846250155) (lf 1153019371074240532) (lf 16846250155) (lf 16846250155))) (node (node (lf 14295441557) (lf 107213927465004) (lf 8560172059089269456956) (lf 14295441557)) (node (lf 7852154901) (lf 94569274638376) (lf 7852154901) (lf 7852154901)) (node (lf 696403) (lf 16376291444) (lf 696403) (lf 696403)) (node (lf 8892402629997261095088) (lf 103366038880306) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 999903581552459918) (lf 6198817656675055681552) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 9224227824150619963546) (lf 123156845821996) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 679963) (lf 130851011411976) (lf 679963) (lf 679963)) (node (lf 3326217) (lf 7674611236765148987428) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355786375) (lf 3457359) (lf 8707655929791062081578) (lf 13355786375)) (node (lf 12550774955) (lf 711652312464211992) (lf 12550774955) (lf 12550774955)) (node (lf 13893181639) (lf 12885524544) (lf 13893181639) (lf 13893181639)) (node (lf 15906676901) (lf 8560054940210190172174) (lf 15906676901) (lf 15906676901))) (node (node (lf 9731956871) (lf 878288798419763216) (lf 1062950679075455026) (lf 9731956871)) (node (lf 26941055115281) (lf 756691607272882206) (lf 26941055115281) (lf 26941055115281)) (node (lf 100949364644899552838074382) (lf 131955623329876) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1957999) (lf 93469494558756) (lf 1957999) (lf 1957999))) (node (node (lf 12282224791) (lf 105564055633984) (lf 7674728344649111994430) (lf 12282224791)) (node (lf 135802102669491) (lf 864783495485456424) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002018649834406036) (lf 1098994318561935396) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 134706416615636) (lf 16376070260) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 774711505958748292) (lf 92368640737296) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 35738356211743) (lf 837769594705231926) (lf 35738356211743) (lf 35738356211743)) (node (lf 1663131) (lf 8560036922513145774088) (lf 1663131) (lf 1663131)) (node (lf 3522841) (lf 6936777502612443775012) (lf 3522841) (lf 3522841)))) (node (node (node (lf 79791760605869319544422404) (lf 3391835) (lf 8560172049193664806954) (lf 79791760605869319544422404)) (node (lf 59927477755949) (lf 100065759117336) (lf 59927477755949) (lf 59927477755949)) (node (lf 99135754527527676485877828) (lf 131954281152576) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15503777959) (lf 91269397528596) (lf 15503777959) (lf 15503777959))) (node (node (lf 44533509398537) (lf 107212584878104) (lf 936852088934760508) (lf 44533509398537)) (node (lf 12953460905) (lf 8855274911780210950174) (lf 12953460905) (lf 12953460905)) (node (lf 62127843434569) (lf 1004399483054063624) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856946225) (lf 12349390886) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 828746454143238280) (lf 123156241842252) (lf 1153035866970128452) (lf 828746454143238280)) (node (lf 101717107875993) (lf 7822347321140702724136) (lf 101717107875993) (lf 101717107875993)) (node (lf 1728711) (lf 1071972721602969648) (lf 1728711) (lf 1728711)) (node (lf 13872496543863466164312) (lf 127556503011396) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 127004935774343) (lf 8264979093723850162192) (lf 127004935774343) (lf 127004935774343)) (node (lf 12819325087) (lf 116560447045686) (lf 12819325087) (lf 12819325087)) (node (lf 1826975) (lf 1153018270757289992) (lf 1826975) (lf 1826975)) (node (lf 3309863) (lf 8781496945983028166692) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335435) (lf 3359035) (lf 6936768496512700645414) (lf 1335435)) (node (lf 92919941079177) (lf 900799098767605776) (lf 92919941079177) (lf 92919941079177)) (node (lf 141300197695665) (lf 12482871354) (lf 141300197695665) (lf 141300197695665)) (node (lf 1876163) (lf 8781695088973470040072) (lf 1876163) (lf 1876163))) (node (node (lf 1138699) (lf 3342701) (lf 1098979475960266800) (lf 1138699)) (node (lf 11879669927) (lf 900803496814116888) (lf 11879669927) (lf 11879669927)) (node (lf 128107668906121) (lf 1080973870188331080) (lf 128107668906121) (lf 128107668906121)) (node (lf 1080992018976014504) (lf 9002749779680795328532) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 12013723795) (lf 1008913530189774888) (lf 1071984267011932264) (lf 12013723795)) (node (lf 133602945163411) (lf 8265069173412979130398) (lf 133602945163411) (lf 133602945163411)) (node (lf 123709085573265) (lf 1728696) (lf 123709085573265) (lf 123709085573265)) (node (lf 141303419347177) (lf 97868346441776) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1810581) (lf 1335422) (lf 1810581) (lf 1810581)) (node (lf 103916399648939) (lf 837764096744439852) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101272277) (lf 90169080578056) (lf 15101272277) (lf 15101272277)) (node (lf 141303352131776) (lf 828753601907441700) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 1351813) (lf 3293511) (lf 8707718977986822127654) (lf 1351813)) (node (lf 128104984289417) (lf 9664659472) (lf 128104984289417) (lf 128104984289417)) (node (lf 97926681115941660810297348) (lf 12483280954) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 127552879132686) (lf 7047258149) (lf 7047258149))) (node (node (lf 94567664795780) (lf 3539321) (lf 8707800048277673082928) (lf 94567664795780)) (node (lf 12819161231) (lf 10201530392) (lf 12819161231) (lf 12819161231)) (node (lf 59928820162629) (lf 116562057658446) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722466349) (lf 1098979474081218580) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1237015) (lf 954870335600754742) (lf 8707800054874742849596) (lf 1237015)) (node (lf 7852040213) (lf 100066832859176) (lf 7852040213) (lf 7852040213)) (node (lf 1728659) (lf 2097375) (lf 1728659) (lf 1728659)) (node (lf 1990771) (lf 127555295051826) (lf 1990771) (lf 1990771))) (node (node (lf 319523) (lf 7600770206279531741200) (lf 319523) (lf 319523)) (node (lf 4362575931) (lf 11543707692) (lf 4362575931) (lf 4362575931)) (node (lf 104576584825608356753915930) (lf 6272631650169745866760) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3375377) (lf 1153014974101405732) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208417415) (lf 3375445) (lf 8707664936990316838954) (lf 11208417415)) (node (lf 12550758539) (lf 756688305382555672) (lf 12550758539) (lf 12550758539)) (node (lf 13893165191) (lf 927847084408291392) (lf 13893165191) (lf 13893165191)) (node (lf 9003074085041038983332) (lf 1044936278150021134) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10671480971) (lf 837759150552727568) (lf 8707709977384637136946) (lf 10671480971)) (node (lf 62125695672337) (lf 774706005782396958) (lf 62125695672337) (lf 62125695672337)) (node (lf 113813078204559) (lf 14228111444) (lf 113813078204559) (lf 113813078204559)) (node (lf 13503584177088541573222) (lf 103365099356196) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1261021641035644936) (lf 12886237248) (lf 8707800055974254477374) (lf 1261021641035644936)) (node (lf 135802102669479) (lf 7600959370658021179432) (lf 135802102669479) (lf 135802102669479)) (node (lf 974937) (lf 950356289538883622) (lf 974937) (lf 974937)) (node (lf 134706416615636) (lf 114361826410556) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1026915284114751620) (lf 8855211853688846254096) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 69823216705591) (lf 8855301946572114755638) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321749) (lf 6494019600652427411464) (lf 6510321749) (lf 6510321749)) (node (lf 3473695) (lf 846777896021753892) (lf 3473695) (lf 3473695)))) (node (node (node (lf 92919001325703) (lf 3408225) (lf 8781695107665167712298) (lf 92919001325703)) (node (lf 11879686315) (lf 837753098675372056) (lf 11879686315) (lf 11879686315)) (node (lf 99135754527527676485861384) (lf 12885934144) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642281) (lf 12349243412) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10035389090457605750792) (lf 10201096216) (lf 1098981675520393276) (lf 10035389090457605750792)) (node (lf 16174817457) (lf 864777994974527518) (lf 16174817457) (lf 16174817457)) (node (lf 62127843434513) (lf 14161182740) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722695761) (lf 129753513033766) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 972878684850667656) (lf 1597516) (lf 1153055658179723332) (lf 972878684850667656)) (node (lf 105565532897432) (lf 8265096200508301541416) (lf 105565532897432) (lf 105565532897432)) (node (lf 1826967) (lf 127558315606120) (lf 1826967) (lf 1826967)) (node (lf 8523833459) (lf 127557308317776) (lf 8523833459) (lf 8523833459))) (node (node (lf 127005875298439) (lf 837748703984304144) (lf 127005875298439) (lf 127005875298439)) (node (lf 35738356260913) (lf 1008906380545622070) (lf 35738356260913) (lf 35738356260913)) (node (lf 12986944728738600517712) (lf 1062950676256882696) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195179) (lf 1153025969217847332) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178801) (lf 1153035864822644772) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 8855301925681393827856) (lf 57727112241189) (lf 57727112241189)) (node (lf 175926223028272) (lf 864793388137316410) (lf 175926223028272) (lf 175926223028272)) (node (lf 9445746397716005191888) (lf 8560136001704948105224) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 92919001325701) (lf 3539297) (lf 6936777509209513541680) (lf 92919001325701)) (node (lf 15906218155) (lf 837753102030815256) (lf 15906218155) (lf 15906218155)) (node (lf 114912455614601) (lf 109959619117128) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789404873) (lf 127553281785876) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 114908697059465) (lf 878301993499017246) (lf 1098982775032021054) (lf 114908697059465)) (node (lf 132504104607917) (lf 105563719991326) (lf 132504104607917) (lf 132504104607917)) (node (lf 53331750395921) (lf 14161313828) (lf 53331750395921) (lf 53331750395921)) (node (lf 13577312605488242360368) (lf 97867943788586) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1269907) (lf 14228414548) (lf 1153051260938453072) (lf 1269907)) (node (lf 34638710399027) (lf 123156577386536) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777753) (lf 140752455172156) (lf 1777753) (lf 1777753)) (node (lf 138004951548090) (lf 129757942218856) (lf 138004951548090) (lf 138004951548090)))) (node (node (node (lf 1409359877) (lf 3408193) (lf 1153018272770555942) (lf 1409359877)) (node (lf 101716168335497) (lf 9664299024) (lf 101716168335497) (lf 101716168335497)) (node (lf 1153027620231119024) (lf 8855392020763685584954) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1892515) (lf 7674512145478718750734) (lf 1892515) (lf 1892515))) (node (node (lf 1663115) (lf 3342703) (lf 8707709976285125509168) (lf 1663115)) (node (lf 11879637135) (lf 83571340050456) (lf 11879637135) (lf 11879637135)) (node (lf 8560262142083443769480) (lf 13825065036) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040960235) (lf 828759098391920660) (lf 16040960235) (lf 16040960235))) (node (node (lf 46730922074131) (lf 927836092177694764) (lf 140753864425588) (lf 46730922074131)) (node (lf 1089973376418857106) (lf 123155906297886) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 132506252353681) (lf 14966833214) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057660081) (lf 114361021104176) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10551960982613777399830) (lf 6715299469142098378768) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 105015911211163) (lf 1080958476085723180) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564270233) (lf 12349145096) (lf 14564270233) (lf 14564270233)) (node (lf 3350935) (lf 8781397866791225835556) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3375437) (lf 8781695105466144456742) (lf 1105927)) (node (lf 8560118005452542083208) (lf 7084261376612771282968) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1026930679425286276) (lf 8855337980866691924032) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6778560549) (lf 828752500919402510) (lf 6778560549) (lf 6778560549))) (node (node (lf 43432789811215) (lf 3383707) (lf 1153049059767681072) (lf 43432789811215)) (node (lf 1071961176731369638) (lf 7379454321087469649950) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 12249124504285802504260) (lf 13825409102) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 132507057823917) (lf 1153025968144105492) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10268893331) (lf 13087719478) (lf 9003056046445689634876) (lf 10268893331)) (node (lf 34638307680295) (lf 837761898123837480) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762089264516544363790356) (lf 950357388916310052) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16846348531) (lf 12617973820) (lf 16846348531) (lf 16846348531))) (node (node (lf 1400995) (lf 7084306408210998558736) (lf 1400995) (lf 1400995)) (node (lf 12685107373) (lf 837769591349788726) (lf 12685107373) (lf 12685107373)) (node (lf 1810587) (lf 8560027915313891016712) (lf 1810587) (lf 1810587)) (node (lf 3522833) (lf 7674638258362913259556) (lf 3522833) (lf 3522833)))) (node (node (node (lf 40133852209157) (lf 3359063) (lf 7674692304856976687146) (lf 40133852209157)) (node (lf 33538393350187) (lf 756688308737998872) (lf 33538393350187) (lf 33538393350187)) (node (lf 40136939708425) (lf 954868682172563520) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 1153025967741452302) (lf 16040927463) (lf 16040927463))) (node (node (lf 13892706439) (lf 79172890812432) (lf 1153025970157371442) (lf 13892706439)) (node (lf 11216124835161333661736) (lf 819742002056183838) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8781650092016033906830) (lf 15033417824) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194319) (lf 129753378816036) (lf 16175194319) (lf 16175194319))) (node (node (lf 1261056275853246472) (lf 1080973874818842696) (lf 1153049060707205182) (lf 1261056275853246472)) (node (lf 7010591510958326464662) (lf 900812292907139112) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 974871) (lf 1004399485335765034) (lf 974871) (lf 974871)) (node (lf 8523800631) (lf 17181409340) (lf 8523800631) (lf 8523800631))) (node (node (lf 88859811120682653817520134) (lf 8264961079325340647440) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953575611) (lf 109963377180726) (lf 12953575611) (lf 12953575611)) (node (lf 1810645) (lf 8707628889501600137224) (lf 1810645) (lf 1810645)) (node (lf 3227941) (lf 1071957877390688292) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335429) (lf 3375413) (lf 1153049058962374692) (lf 1335429)) (node (lf 26940786647049) (lf 900799095412162576) (lf 26940786647049) (lf 26940786647049)) (node (lf 141300197744829) (lf 864793391492759610) (lf 141300197744829) (lf 141300197744829)) (node (lf 1153045214564909264) (lf 7674701293364533772296) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 110512261177481) (lf 3178857) (lf 1153019372953288752) (lf 110512261177481)) (node (lf 12685025453) (lf 105563317338136) (lf 12685025453) (lf 12685025453)) (node (lf 114912455598217) (lf 8265096218100487585864) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108474212521) (lf 17181081620) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 14027202705) (lf 10940039198) (lf 1098986073566904388) (lf 14027202705)) (node (lf 132504104607889) (lf 8855337962174994251806) (lf 132504104607889) (lf 132504104607889)) (node (lf 62127843385361) (lf 14161362986) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192107217) (lf 107763548586026) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10671579275) (lf 15033983072) (lf 1153051262549065832) (lf 10671579275)) (node (lf 67624059232307) (lf 11275272232) (lf 67624059232307) (lf 67624059232307)) (node (lf 5973385241) (lf 78074452492296) (lf 5973385241) (lf 5973385241)) (node (lf 14093884494345342271550) (lf 130857722298476) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 4630683653) (lf 3522881) (lf 1044936279760633894) (lf 4630683653)) (node (lf 97318121808009) (lf 113259361976336) (lf 97318121808009) (lf 97318121808009)) (node (lf 581699) (lf 123157785346106) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 96766553096206) (lf 1990851) (lf 1990851))) (node (node (lf 1187979) (lf 3252619) (lf 8560145030894435418160) (lf 1187979)) (node (lf 16040468623) (lf 8855392002071987912728) (lf 16040468623) (lf 16040468623)) (node (lf 7181279307) (lf 15033172044) (lf 7181279307) (lf 7181279307)) (node (lf 16846282987) (lf 828760197903564820) (lf 16846282987) (lf 16846282987))) (node (node (lf 117108257235091) (lf 11544059948) (lf 9002866895261339729980) (lf 117108257235091)) (node (lf 7852236851) (lf 1080950780444147742) (lf 7852236851) (lf 7852236851)) (node (lf 1080987069898670224) (lf 15571083368) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 141303419117745) (lf 134152230699056) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 105014032031887) (lf 7822104113566684741648) (lf 105014032031887) (lf 105014032031887)) (node (lf 7010609527555859234970) (lf 927836089292013612) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 761883) (lf 114358336749576) (lf 761883) (lf 761883)) (node (lf 3178761) (lf 6567806592340562624548) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9597689991) (lf 3359055) (lf 6936768498711723900970) (lf 9597689991)) (node (lf 10994736881380184383522) (lf 8264852997332330070040) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 5302198343) (lf 927847081589702720) (lf 5302198343) (lf 5302198343)) (node (lf 15638241445) (lf 1153011674090078222) (lf 15638241445) (lf 15638241445))) (node (node (lf 9731956875) (lf 3506559) (lf 1153052358302613552) (lf 9731956875)) (node (lf 1071961176328683662) (lf 8855193846986918133790) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 100948774286038799349235726) (lf 1008922872817385556) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 131957302050988) (lf 9003074038853966594068) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 10671546515) (lf 12483584058) (lf 1153051259596275772) (lf 10671546515)) (node (lf 105015777091763) (lf 7822284270745919422504) (lf 105015777091763) (lf 105015777091763)) (node (lf 134704470204565) (lf 950362886474530852) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007157) (lf 15570763880) (lf 2007157) (lf 2007157))) (node (node (lf 88255274378863047984037892) (lf 7822176171160722800656) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738356244535) (lf 8855274924974350483510) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056403) (lf 1153011673687425032) (lf 2056403) (lf 2056403)) (node (lf 3424537) (lf 9002803831672416895012) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40134926082057) (lf 3490135) (lf 8707718980185845383210) (lf 40134926082057)) (node (lf 59927477723179) (lf 774702707247513624) (lf 59927477723179) (lf 59927477723179)) (node (lf 44535120437257) (lf 1008911877701107776) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577847527) (lf 1153049057485979662) (lf 16577847527) (lf 16577847527))) (node (node (lf 26939175854089) (lf 878288798956634136) (lf 1153055656971763762) (lf 26939175854089)) (node (lf 12953460909) (lf 7600896314765679738910) (lf 12953460909) (lf 12953460909)) (node (lf 62127843434573) (lf 1004392885984198664) (lf 62127843434573) (lf 62127843434573)) (node (lf 1974385) (lf 93469628776486) (lf 1974385) (lf 1974385))) (node (node (lf 119307280490633) (lf 113262784528460) (lf 1153055657777070142) (lf 119307280490633)) (node (lf 9076653868811560468630) (lf 92367030419496) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777863) (lf 1004406082808283184) (lf 1777863) (lf 1777863)) (node (lf 13872496543863466164312) (lf 134153170223166) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 15503532199) (lf 7084387473004291375120) (lf 15503532199) (lf 15503532199)) (node (lf 12953575583) (lf 113261912113206) (lf 12953575583) (lf 12953575583)) (node (lf 778271) (lf 7674638242969750470664) (lf 778271) (lf 778271)) (node (lf 3211559) (lf 7674692301558441803812) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335431) (lf 3408183) (lf 1153055656032239652) (lf 1335431)) (node (lf 10920940892388331913224) (lf 8855337954478412857360) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 106115557171377) (lf 109963645616186) (lf 106115557171377) (lf 106115557171377)) (node (lf 1892581) (lf 8560226073697495678984) (lf 1892581) (lf 1892581))) (node (node (lf 7379454313395251101828) (lf 3178861) (lf 936849889374634032) (lf 7379454313395251101828)) (node (lf 15906218149) (lf 8855337958876459368472) (lf 15906218149) (lf 15906218149)) (node (lf 128107668971721) (lf 8855446071655795523656) (lf 128107668971721) (lf 128107668971721)) (node (lf 8855486620552901755048) (lf 828752501322055700) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3422724115) (lf 837761900606865448) (lf 1098992670636671056) (lf 3422724115)) (node (lf 92487031319406406267060242) (lf 927828389892030494) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 132505178595529) (lf 14161428530) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419363537) (lf 130853293113386) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1269909) (lf 1335416) (lf 1153055660864077932) (lf 1269909)) (node (lf 105016045559987) (lf 7822239236948668891180) (lf 105016045559987) (lf 105016045559987)) (node (lf 8120901705) (lf 8559928836122088685576) (lf 8120901705) (lf 8120901705)) (node (lf 17248944320) (lf 17181818990) (lf 17248944320) (lf 17248944320)))) (node (node (node (lf 11074084997) (lf 3227973) (lf 8560136018197622521894) (lf 11074084997)) (node (lf 128104447385737) (lf 123154966773776) (lf 128104447385737) (lf 128104447385737)) (node (lf 1613893) (lf 1080966173606936634) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 104463134605326) (lf 7315726437) (lf 7315726437))) (node (node (lf 11611021445) (lf 3449251) (lf 7674728336952530599984) (lf 11611021445)) (node (lf 12819193999) (lf 123155503644696) (lf 12819193999) (lf 12819193999)) (node (lf 13893197963) (lf 1032268) (lf 13893197963) (lf 13893197963)) (node (lf 15772246187) (lf 846777894948012052) (lf 15772246187) (lf 15772246187))) (node (node (lf 117108257235077) (lf 837769597188259894) (lf 8707746011679214305340) (lf 117108257235077)) (node (lf 4093943829) (lf 7084369471799921393704) (lf 4093943829) (lf 4093943829)) (node (lf 1745107) (lf 16376389748) (lf 1745107) (lf 1745107)) (node (lf 9445818464107209818288) (lf 104465550524466) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 999903581552427150) (lf 6346391609265000529936) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 9224218816401005428890) (lf 1080958476622889004) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1007691) (lf 134149546344456) (lf 1007691) (lf 1007691)) (node (lf 3211535) (lf 8560054952304818077732) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10134610055) (lf 3490127) (lf 9002803834970951778346) (lf 10134610055)) (node (lf 11611234443) (lf 6862945483724127797272) (lf 11611234443) (lf 11611234443)) (node (lf 15503794375) (lf 105561572606016) (lf 15503794375) (lf 15503794375)) (node (lf 16443547845) (lf 8707628892800135020558) (lf 16443547845) (lf 16443547845))) (node (node (lf 10671497359) (lf 774708755769425936) (lf 1071957878330212402) (lf 10671497359)) (node (lf 62125695672361) (lf 7600833264370896437278) (lf 62125695672361) (lf 62125695672361)) (node (lf 131405666967755) (lf 1080980467258097748) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826572574799) (lf 96768029491236) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12282159239) (lf 927847087293972544) (lf 8560172060188781084734) (lf 12282159239)) (node (lf 105015777091751) (lf 105564391079976) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002017000365523092) (lf 1099000915631702052) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443654372) (lf 2097336) (lf 16443654372) (lf 16443654372))) (node (node (lf 1026915284316102818) (lf 756683910691487760) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 69823350956087) (lf 864791189114060854) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056347) (lf 8707610875103090622472) (lf 2056347) (lf 2056347)) (node (lf 3359007) (lf 8707664933691781955620) (lf 3359007) (lf 3359007)))) (node (node (node (lf 84122371432583) (lf 3490139) (lf 8560226092389193351210) (lf 84122371432583)) (node (lf 59927477723173) (lf 819738703521300504) (lf 59927477723173) (lf 59927477723173)) (node (lf 99135164195684672269221896) (lf 1080969472141819968) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9076870068535266164902) (lf 93468420816916) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1225005488064806920) (lf 954870333587488792) (lf 1044938479991849020) (lf 1225005488064806920)) (node (lf 11879653521) (lf 837756400163045406) (lf 11879653521) (lf 11879653521)) (node (lf 44535523123217) (lf 1044957718224109576) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129856913489) (lf 103365233573926) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 972861642219094152) (lf 123158389325900) (lf 8707908145663846449220) (lf 972861642219094152)) (node (lf 106115288604825) (lf 8265069178910537269288) (lf 106115288604825) (lf 106115288604825)) (node (lf 1728663) (lf 140751649767472) (lf 1728663) (lf 1728663)) (node (lf 1693419988264484952) (lf 129755526299716) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 12282290311) (lf 8855274904083629555728) (lf 12282290311) (lf 12282290311)) (node (lf 12819292319) (lf 954863185017077814) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 846777894142705672) (lf 1843297) (lf 1843297)) (node (lf 3326247) (lf 9002857874867945439268) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597579) (lf 3391803) (lf 7231916401692590342182) (lf 1597579)) (node (lf 128104447402149) (lf 927820693310636048) (lf 128104447402149) (lf 128104447402149)) (node (lf 869299194305118384) (lf 8265069188806141919290) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876131) (lf 1153049057083326472) (lf 1876131) (lf 1876131))) (node (node (lf 2885804043) (lf 3162479) (lf 140749837828144) (lf 2885804043)) (node (lf 12819243179) (lf 927825091357147160) (lf 12819243179) (lf 12819243179)) (node (lf 8560262142083443769540) (lf 13422755912) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1925227) (lf 1153011674492731412) (lf 1925227) (lf 1925227))) (node (node (lf 12013756563) (lf 11275624488) (lf 1099005864776204392) (lf 12013756563)) (node (lf 133603213598867) (lf 927828392710619166) (lf 133603213598867) (lf 133603213598867)) (node (lf 132505178595473) (lf 1507423) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507057856721) (lf 12349472816) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1810621) (lf 1032259) (lf 1810621) (lf 1810621)) (node (lf 103916399648923) (lf 102266124582956) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564368585) (lf 91268592222216) (lf 14564368585) (lf 14564368585)) (node (lf 3162371) (lf 6936723459416915230756) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1613957) (lf 3375433) (lf 1153025969352065062) (lf 1613957)) (node (lf 128105521160329) (lf 79173293899792) (lf 128105521160329) (lf 128105521160329)) (node (lf 125908377215173) (lf 900825483691229248) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852630117) (lf 129751902421006) (lf 7852630117) (lf 7852630117))) (node (node (lf 1171471) (lf 3187075) (lf 8781587024572645507120) (lf 1171471)) (node (lf 16040583335) (lf 83571340410904) (lf 16040583335) (lf 16040583335)) (node (lf 100344827939109294114947140) (lf 8855446074954330406990) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429734148749317144620) (lf 140749837598740) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 2080579607) (lf 1008913531129298998) (lf 8781587031169715273788) (lf 2080579607)) (node (lf 1387141673934684180) (lf 819747499614322728) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 1744981) (lf 1004393987374891044) (lf 1744981) (lf 1744981)) (node (lf 7986913395) (lf 129754318340146) (lf 7986913395) (lf 7986913395))) (node (node (lf 352291) (lf 8264852992934283558928) (lf 352291) (lf 352291)) (node (lf 4094124077) (lf 94566456688684) (lf 4094124077) (lf 4094124077)) (node (lf 1827037) (lf 6493992579054663139336) (lf 1827037) (lf 1827037)) (node (lf 3408145) (lf 6567833613938326896676) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13356032135) (lf 3391829) (lf 1153019372550635562) (lf 13356032135)) (node (lf 15772115115) (lf 7600815246673852039192) (lf 15772115115) (lf 15772115115)) (node (lf 8486430125394151096454) (lf 113262583201856) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 7674692289463813898254) (lf 1892455) (lf 1892455))) (node (node (lf 113810124955787) (lf 900827137522073616) (lf 9002857882564526833714) (lf 113810124955787)) (node (lf 35737416572945) (lf 6863008537417445982238) (lf 35737416572945) (lf 35737416572945)) (node (lf 8781650092566125297862) (lf 131956428636256) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13503521126143666995278) (lf 104464611000356) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10330573011789929414664) (lf 13087801408) (lf 1153035866567475262) (lf 10330573011789929414664)) (node (lf 105015642841255) (lf 7822320299542938452008) (lf 105015642841255) (lf 105015642841255)) (node (lf 729111) (lf 1004399485067329574) (lf 729111) (lf 729111)) (node (lf 16443539668) (lf 127555966140476) (lf 16443539668) (lf 16443539668))) (node (node (lf 1368103) (lf 774698308798349328) (lf 1368103) (lf 1368103)) (node (lf 69823216705567) (lf 105565330604086) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510321741) (lf 6936741458422261956616) (lf 6510321741) (lf 6510321741)) (node (lf 3490079) (lf 855785095276511268) (lf 3490079) (lf 3490079)))) (node (node (node (lf 110511187370119) (lf 3440993) (lf 1153049059365027882) (lf 110511187370119)) (node (lf 103915460059301) (lf 7600896311467144855576) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912455614661) (lf 927851479636213832) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129453998121) (lf 103364025614356) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1225023082331250696) (lf 13087473688) (lf 140750106329148) (lf 1225023082331250696)) (node (lf 16174686353) (lf 7600923336363444011038) (lf 16174686353) (lf 16174686353)) (node (lf 53331750395977) (lf 14966489108) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722695729) (lf 130853024677926) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 972878684850651272) (lf 13087260748) (lf 8707908152260916215888) (lf 972878684850651272)) (node (lf 101717040758936) (lf 8855392010868080934952) (lf 101717040758936) (lf 101717040758936)) (node (lf 2023623) (lf 129756533555308) (lf 2023623) (lf 2023623)) (node (lf 8523833451) (lf 129756331606096) (lf 8523833451) (lf 8523833451))) (node (node (lf 8486322021408760414342) (lf 7379562399781945344016) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1441187619047702576) (lf 131953610063926) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1585320401457348696) (lf 140749837500424) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3244331) (lf 7674728330355460833316) (lf 3244331) (lf 3244331)))))))
set_option maxRecDepth 524288 in
private def p37203 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c368d28022a61705541fb91b0a61301ac6d1530781ba008a982c51f09c94c0e2b1847aa37f17d48df53018b2214342fe51bf87d246fa96ac825105a231c44287d711064b540d352ffa55a04fc44381a70fc320c43f052fd86723f6a97dc7db25f30d2440cc8b710314bde0b092f590fe4bce45b87cea5e317942aa529188061e040c18825118e4a42942d285034d4bbe412882d118e22143eb8883034e16bc2ff52ed865e4bae463881506914aa61eb92a925754a0694088c4a5d317d41fa91bea5cf17d493fc3f524fd4b060a083db25814b4696887d6a58316542f4818325b6069a3efc7df25821012972c0d909c1155629b8554a5c7192436552e18a6e154296fc88511054b7608d8320a5b70ec40b052d9827e4a8204dc4590b09026604c800901354b5e36a8706a5ab157c2ff52d382fa028402792a4a59b17b496652d1918e21ea948c5ed25214b3e2fa83ed02aa06ca966c5ff10f6231c948c7d7118a4a42595c15316554b2e0c780cd03614b262f281a0a52b163c29a9294a58f46cc962c4032587220c960c88510591f3629a858f027e04a40b087cb0f9a231c46187d710be069c2d78548a57f21ec95ec8c711894aee2f6876707ae1e2a95cc12303414ade0c885f5237e0ecc0a7815506494ad609a81a0a56717b43b383e10f154ac612f8632a55f0fcc0aa91bea55b16542ff52ab8f164aa646288c7254f209420152a5826604b401152a388aa129a94bc58f0a6a177494b52a18bde0f440c181a6a52f04a494b529f88fa4a7642f929b91862102430c8b710c14a6629a8589252f15248ed91b2a52b15240b0929390be230c3e65291834e159c3c5528f829205e2946c0c701f94a2e44287dea5131dcc943c883110a22ea942c40325071f5c940c8c7104949fe0a491be8da717c436941cf8062073a93ec59f0bce154a93dc59b02c949e633a86730b0949de92f8745004218ca924c1c50cea492293ac2590c6549ce45d9271910a1f4a937c6490d29120632684810d3149b60e380a5050a0982935c1bb072609b491952698d5a02941438260a4cf194436842258e42192433682250d2922760e4889ca4cb1a94931c09f04a149863fd87e2a4bf07243a28324a4bb07243a58324907321e441c525b8fda1f8a92cc6510ead495e13e8260a49f1bc492748898de2222292ac4590045494e2168543087949460e4801506494676352919ca49f1a8435f524d8dde1a52925c59f0b09492602f81fea3cb010c8f24195832a064c011524787ce0eba922c70d0d95490e32781dca483231c458479f8f3e001a3d0c7a1000d48fe33086838df21a0a175d22b05d5467e0e1919e901b22fc406523d82ca1eb63d687d491131a84330888883b7070c0ed48898d7e185444b88bf1111076e32781daa477195491cc1c303b548de02d8584889710c422541d5838600f414a81d4a46b19640ebc1c303ad227608d92148f4f1e9c44e47ed917e1fb23f8c1c3008a196c0ed47a58f4a1fc2919c6a3049d48c6364922f8d521aac2ec522d85ce48ae3f688bf100d07f6319802303fa18cc011876b02ae0db2914c7450ead1ff646087fca44f1c9436552258cb2488e0e1922283bb070c0ee5223807a0772910c431008a196c22341e3837a078a90fc1c30c9e075a3fdc8bf0ff548762b9836ca437005422c813b0b4e129a90cc59f242f179c2aa4837915e20da90ac745064d484e116921183860752907c1c3008a196c0ec47e7915e1f9a906c6b7015a0982369c5e30b3a1822367c6cf0c321b4a905c1bf009a0792904c7bd240f231c3eb52058cce1a4a901c64d0d2547fe2b487db116e21aa8fec7450eb532261a7837c98ff31fc8ff91fd0a0213ac5154c7f98fe47f450b84ef142131fe63f8c8309e2322263fc50909fa31fa900c1c9030e062c19351ff8a1e140c27b8ca4a3fb287c51184f5141d366e19c833d1b3547ee025866303c947e6325875496231d8c3bb8b0f880e2b4645a88b710511eae5688ac7162219f458747a9917222ec3d487ab108a1f4c23d856502c547de4558844a3eb17c42d185230c112cae06991ee95a32cac568867b159d2cae33f868116551a76394869b8d3a185c34d51f38be214dc2ce8584a3e3082c1018dc6a3df06140d851ed8be64732240c491090216123a3c0a3014e1d1a357c6af0dd91d1e2c285d90e8e1db28f5c3b723d31e143c18632a3cf470c0dc84a9831e008a251c4a90ade128a8f2c4310a9e195c22551e38386196c0ee46af8d621abc2ec51e1896a176435784e6a3bf061c0c48022a3bb169c0be51db90fa4766461885ea3af12b426051d5896e139a8e9cee1045a3c92123c1c3038a091a42bc7ab10ad47461fa8b468ac3159c2b0878aa39f17c428a91cd88aa13928e5c4550be2145427051c98bde166c09f81ab238f05941d8c7d7118e1f2a0bfc78b0fbe2214467417582fe15cc0ba43af8762175c1d751c58cc21a9436f51c3829e06340dc51c1877a100a8dfc191036546f618a8348a37704a40b151b9812212928dbc59b0ee546d61ea91ae8b531bdc37991428ab314d42ac85a90a9146ce2f485890bba17fa8d8c185036546be0a281a6a35b177c28384c0a35717a428885950c0546a62ef85e90a0e469e2ca85faa34b028c8d1c0a70bb146863168619233f01040ee519d837e0e24127519b82360c928ccc1bb039d) (ReplayFast.packedGroup 6 0x17bc0d241ab8bde06aa3c6c5ed0f191e262f687888f2317b43c844d58bd61352269c5eb09a513362f584cc89a317ac26845bd910a16f241ec88510791f1644287c4800f22bc0034871918221c23d0c8c10f4120d646088348f9323043e447e591821f9243cc8c111312136455884c8f8722ac3e147f991561fe2434c8b710d121de45b88b4902722dc409486d918621b2424c8c3109120464618810900b230c402486f918e21ba40ec8c71039208e41188a690eb208c44a483b904620ea229c87908a51ee643c87b88f6721e43d94821914620823cfc8bf0f3d21ce45f889e8c2b223430a4871911618522dec8770b7921be43985bc90db21d42de456990da15a2435c8710ad121a64358568907b21bc2b447a390d215a2229c83d08a5001e3d18006a7a31d8c9abc78103064d5a9e7c66303cf06f40f345fb8bd217ea9e6c64b0ead4f2e0a281a78bde069a9e4c5950bfb17a42fe53c780360c9a9e2c745023a0d4c19253c3830a4f060a481b28f1f17b43c753bf8eca46da8dac5ef23694e162d39384a5bb072496e527d8a6e49f2932c1bf24c92cae2fa8b2aa3df17d48f75215839248528eac5f323a9110e2188442889310c4224474d8a761d32090c53d024107660e181d883ff07140ff460d8be21832305c5f10c1518262f886088c0f17c430345578a6e155a2a9c5370aa512e621a84b8888b10c422244478862111a270c5f309c1183e2f8860e88bf10cc22f4261838e0982271c5f309c5137e2f984de89cb17cc27244e78be6139a193c1c9064d0ca60e48328864b0724192432183920c82191c1c90645466e0e4919a836f17d40db41b18bea06c20d9c5f503654d561f99354a4d3071c934520d838e48328e1c5f523854ef605a80af2777008c952814702ed4de62819378a633179498c53b98bca17c42d185210c114ede04c869b1be14ed60c293b382aa0fdc0dcc5f503714c2e2fa930aa36317d48d853b1827e04a40b053af88ae16129d6c1a50b72133a9d5c4550a32129a9d4c0150275469e2ca85e902ca4bd48d3523da47a221a9d3c0d7274b06441fa81b58bea06d29d1d32d0ee54e860fc8676a73f00cc049539d8c461a529bac12926e94e6e3b19350a72b179c0d0813902624b2a069c68101a54b2e0578022a55b17cc22a8584a53b0cf47ee529b841a3e7a097c17902fa04bc99d48838bea4b2a422c43709411f4e22791d708ee4a6c42447cfa53a11d22a8c5e9255a220c43f8885116e22ec3e7937288f34cf43bc40d38a6e01bc2cd93950ace158c0b287d10fa622ac4428845117611e43bc84370e9e1542066c0cd01a6008a9b9c59b00de1a049b945ff8bd217fa9ccc525011a05dc2c084a6a72f1d943b953958a6e166c34093930eee159445c88bb1156221442287d308f2057421b81230aa54e4e2cd806f0d024e460b292730eed4e3e2f7813f034d4e36091815ca5034a04203538b824615523ebc55f0fad210e45b8842a7134bd40ae53878b3205929b9d37302c94e160a4808d02ed4d162f6878126894e0e3bb88b1118b231c2f688c50f154e069438776a6ff1e042f683dd0ece1e2a966d2cd0abe15740bf53198be24c629bec5930f020f7c96652e58bea115428c92e4a6f71d943bb53798d0201b421c847c907f213c41f51cd8bea03a48e645478a6a151a9bbd36908114dd63a99294a68717bc9a147d78bde101c4128829118e22dc3eb88b5034e4dce2b38776a6e3113c23d47bd909e1ef29aec43908e94d3e1ec87630bde04fc2cd935d269d4bfe2f792fea6df04fc0b0536d84063c7a9b5c08d0a4a044a8d7c06902c937662f783e1235d372e0ba8a6982ee05341bd4831a3ee1f42383c7770dae1c1c45c47c790621f1a3e0c15d25e61f024eece1d1b96081c6ec484f918e213a4ecc2e105be27724d2c06900da29a20b3c9d900de26920aec1670abe05723eac7d50bd613444188858a4ff17c493f536982c24d9e9798828a6cb221c4178408a6c70f5c20147078e0e22a645588a8a6c33dc41fe8f66a6bf2094203535d918e209445887cb080e1ddc10a8164a6b7145c8f652858bde4a129acc3d1027e4a0e201928325414d5e1ef817f8bda05fa99bc59b266d4aae2f692aaa6ab17d40aa819103714d4e2c0857f06d54ca69948772a6a3164c8d9875325114d3e3eb88c5034e16ec3c54369a4e61dca1b3c3670b060da2981d3030edd05fe0bf81a6a69b04d49a5c14d0b4205e29a4c5c50b8e0eca957c5f5255d4d1e06a8112a68b1d8c1e992aaa687069c9418406a68302348ee533f8be21e4c98c533da3b222ca99dc08300ee008a99cc7530ee5486629b9218a66f058493991b6902f0d241ca8817103f230c40f53358a6a10e42a25333806602f2920d24106912056463881490bf217c461933191661dca969c5e5030a17d40a485a5236247bc305840f08264b4c0d052b58bce4ad2997c7732483490440a532da57a22c2995c44f10cf231c4338568a6530cec0b05327a586101a90bc537242d4c962dd92b2a6471d3c3b953218be214842d18606a63f0cac76d52998bba1d4c94c482f906220ba98ec8cd10ab22ac42a531b80d605928dec76523794c66293860ca62f165c33d8776a62b17c498552b1a3d24ac2989c3e5078a107a967c185259d17ee2c8850b0bf54c4629d85d8a5630fc41d983b506364ac2987c06b1b5d)) (q (ReplayFast.packedGroup 6 0x10e42a35159887245625fbc7630eca2fdaa95c7732a534a1c2fe4a778ec61d9453b55278ec61d945fe55258b3621dc97987770ace0582a91c749233554863a2919aaa3f0f1417a8424aa3b01ac6db551b86563baaa8cc3391db15456a8a8f34aa2f146c306551586663b72a89c5af0b5a05fa877c32b21dd54462f2860aaa1f09541da550d84aa0edaa85c4190c15542601d813aa9fb53f455e54b1aa123014a588ac0aa1316343b194570ee6178445892bd17d64dfc60e55078b46182aa82c7531565540e305840b0ae606caa80c4711ef553fe53a8abd15822a149d1c7650b1a1d4c9d154fd980633b461c92f9a6fe0f740a083150ece4be2a7dcab317ea3374a7cccd918520504a7bc76526fe0f7418a92f9a5f2232a3fec7fd101153d62c6876527474e8c9bf54f38832102c76354f188aa145c25354ef8a221802a76c3d5028a479c20154eb81220dd40a691dca9d3110409c927ca9a7534c24f54e7918a21eaa72c06902b9538e0058094897f162c25f54e185ea4f4aa6fc0a90045537628d86e70e71536e3488248a9b34c9443d54d7869220543e554d580a64e7aa69c0390895534621a85d8a99f11943ba4421878a0bf41f38420a99b17742fe54cb8ade137a968d2d123655326035867b2831531e1ed818310f6481c9e554c5903620649458dd991963762966c18307be1e0496654c38caa488aa60c7630ee552fe0f58242a97b07b412054bb80d2469a30ac615107210eaa5cc069291e22ec9388164a8cf031ca3384d0a96f097c1da54b5818e03e2a59c0c7034951560c19454a9631d940a09422a95f20ec3f554ad8ca6111aa55c18f01be06c2a54c0bd29364692a53c45f0b094f860a293e0a94b1b3c7bb54a3818e500a9f9c5e123ae4fcc2a254a18a8a4cf43b7483d907a22eaa36d46d0349527e3f088bca93b4b7c2ff549b8e861d5aa4cc8770ee5525e0a6817ca92b0ce476d549388aa137aa48c07d029605daa47c67d0ef152362db84c4a91702340ba5489807e1112a43c58302f1521606381a8a907113c97753f18bba162427f843927e152060dc947f81ba038c0115439889e50e2981c06d0d024c0a453c6e7114d51f60458174a8f705244418b2b254951e618d874ca5af02fc07792d709cd51de0ee8244a8eb196c22554738eca4d42a38c14923dd51be42a8880a8db1594267447988f21522a35c3db03064f2aa34c14b2775519e2dc81a4a8cb0f6c8de54638b12048c9ec546180a6090aa2fc4370e9e4b82a2ec5370aa6516e01f9426a8b32154466878e8fab04fc06387d502c14a7e21c85e1253e151aa2bc85f0a9151561ef938ea8a700fc22354518e96466aa27c6e709bd5136266931d0f11504e9799412a89703948f75449814202f2a23c517281151160aa83f70365510e421847aa88316643a78557086e5046a08847683e707cc3b58676a87f0e141e55323a64615529f0c18327c150f60278094a85f1d8ca17543b827e50e606391f0a86f21543ee409b80ae026aa03c595280d50d68ec87530a8950ce0b094318ace1dcaa17c6d70f1150b62dc84c0a5274a4c0ae542b8b6e1e22a14c5bb0f15509e8d280bca84b1f2c992d207257a37669928dd8a8471d4c0949336a437167490d54218c6612d437084de90f321e4448541f8ec61e22a0ec3ad0bb1506e29a84a70946113421b87a323b21512a0cd40524e64deaa0bc191037150563118754a8271f6c42991f0908b21142a251bb8b1e46eaa08c56502c9503e01980bd00260252a06c78128171d8c3c5538b8e9e4e2aa04c45509c1501e09493d8a80b05040b25403889e133a438c8711121500601c8444a7ff17948fa51fb82ae47ea9fec0db09c54fee06d8112a7f31b9c27151dba3b615129fbd2bf0bfd4fd62a391d910fa17fa25fc4390a8e12fc9f9c84d10c54f662ee93d8a7d72cac08280af016a4faa9f8c54723b24fbe43e85fc8f9f178421c87cf0a8d16f62de88ce915b215c45653ed8c461d5a9f5d1ef27d3053c01153e78b2a180a9f2c57323dd4cc632b84468ebf4cf42a247598ebe186c3ac52958a924a548ec856726614f8e2f28608a7c31e041ed817ea7bf12b426753dd8b72133a9edc63d23314f662fe887d23b24b529ebc5fd23b61522437c14f02410e3e1c7886ea7ab19342235399a526057a980c87726024e6421b874f0aad4f4e0f58248a75b1acc130537d82ca4bcc9be53998cf61de29bec87f0c054de6903930590f6180a980c84310ee19ec23a85630eed4bbe25684cca5ab1d4c2a4529d8086111a93bc0d726a9498e36b84cca4af009c09380730f421ec2927c0350072154a919c0550b09486e2f18606a3f7054401151f18bd64eb2097c5a1025d479e2f492eea3c717a496a47a98b321ea28f0c009243527662fa91e6918f169c9cc48c383064df2460c58b26f11f362f787cc917f072493b48b78be6478245ac03d23c522be19d929c91570b4c4ec48a78be64c12451c5e92601073e32381ce913f18dc9274899838e495a44ac1bd24c5223610491f0911708348fd4885837e48ca0d4c5ef035107860de81e08c0717a4301431783820c5a0f2c1bd03c907a60de81e884a306fc128424f837e093a129c1bf04a510ee216843a887b10b421e454b8a6a152a267c5eb099d152629a85488a8b14d42a246018bd218023c5c5ed0f1506b62f781ac834b) (q (ReplayFast.packedGroup 6 0x4f5e2c493d6abc71f1c44355e185de0a6aaefc03d242157761a0837eabb71acc9364fbb9f7640441348fceabb30ccc76855d785ea109a876c26d1d11423e1068f9aa097164c33e93810bfd3f5e11792109f7f423c7ed827321d93ebe7d78fbf211609947eb4fbf84d209b47df4fafa0ba412c1398faeabab4364757833d1fa5574e32a81d6aba3178c2ce860aab9f19a43b655cd8086008aae5c5930bfd572634894f0ab8f15ccae2c3ef2361570e2ef85fcab83177c28285fc81cb2cacac840df81ca037c01155bf81de390aadec0bf027a06c2addc5950a1a01ac30192f5280956e60e281c3048956de02080450aa50216042803d048956d62f392e0aa2705143b2859307c2544ca6cd4d90bfd4e2e43b92f3271507060de81c106955466a8c887cab67048cad8c5e72ac556be34486e50e7120c63ee88550fb617bcad7447d8b3619ec0358165106211f2ad7c0c7089e21a42d884ceab5b166c0b055ab8b3653229c5c59b27164efaad4c5b709994e2e9c58160ab4f1d1492c5307aafa563c8d88185036a04e40a99306ab4b1d5c32b8552ab4717142e383b4a6471d942cd946b03061f6c96d887702464c8aad0c2550535567e3b9932d0f11567625b8022ab371aac25c55998b3e129aacbc46910cd565601d803f0aa50336abe80cca8a30ed4a2883aeab2719241225591a3be4e52066c0cd095355f40db81b502a612a2067c0cf01aa008aac7c5e7236255f40c2857302a606d42a980a1007e008aa9fc03d2a7d56361ed916eab170b747955589916a0912abfc5950bfd55e630d8322aab721d43f553ef887217748eb884927dd54de3c094e6a5a33c74790838b1e094a560c881b497ef15cc2c084a494ef4b449e547b7906a1eda4d3c63d2332496c0f24341aa6e55e41bb83410eea2fdc4d387530bba04a494a49a7aaf22fdc2ee95370ea60ddc1a0877506e2556c4d38a770ee622cc8ec8545154a10dc28284ff153652c455c555b8bfa21fc43b8a770ee5269ea398a710a0e269aa58c08f2ab52fde1bb83412a6e55e4a58837117ee55faab0c32d06912fde3ba8bf6a9f753ecab08331065a3b72a7dce7b1e6a0cdc76c4bf797ee104c2058ab317ea53ec0a095630bb6561c7b35585828a53daabfc37106ee52c4abc953706821dd45598bf502821d944c389890eb253ec1e2818b2ac656142e285db2a760ed4ac391b12afa55fc0528e7f02a6008c19e803d1db9561e2ff887f10ee4bcc9945537aa6e3362ac2ce811eb20cec7b7553786ee2af4abc85dd0b120dc40948c03028254da965c0b5259555e61a0957919c5560ea57843a90df0634437508784ca421aac0c3e90369053e0a791beaaf355e41bb8341156d55fe0c283c507d246fc3ac81b502a6053c7468f650142008c19b803d1dd555e61a094b12af23342abec14f236155e63a99578aaf706140d0557982521d647465289a51217faabbca75062a2a12abac0732ae71ecc449557189b614baab7c4ad09a1559ea32956728d555a612a83aea5db4bb43e553e982a64fa2931c501095a113c931555f81ae06d2aaec58d0b2e2a52a81c3e7084946f61e691bca9ff0fbc06b81b6907b20f43bb54fd8bd64caa2b4d1f70ad134162d185210c1d203e21c8f7a86830dc41bb94b12abe53f4ab4955d0b1a1d94a8185e52ac61d4c18a94ff025205043ac8d051d660d042a58321101e061c40a81a1237a10641ed9507162555b621c885f90be1512a32c14528c953fe2f2956329fd55762f295630eb21d4caae8a84aad7061c25c85d8aad352c42f2956306ee0dc4a7d5567a516206aa7eccd906ee52c4aaf95030bca558c55e81290b1e30e4a7e8b3086833acc1a08321077655960c381a0aabf0dc460183712abe2fd2a81c5e5030a068420c9502aac7062c1e281a0aac339fc1958e72aabf1d4ca58837706e21d6453a955d82523a32a8fc7591f3154763a9951ca9fb060c1ed92db828a4b6c9e554b1aa3e0ddc1b894b129f9556e3488525094552c61b8951f06ee048ca5894faaab31d943b18c04a9631d4ca58555781720772aaac26504e609c4835555384d609b485353a980124ea2aa8c0412a9f19640ee554d8016006c09d4aad8ea6334a3bac5931559152e29a854b10ba21948ec88670f5a22cc0b1846b0ee9533e09f92db271d1566021844a8a9714d42ac854b2a9a058c3e587ad10ce22f4a67554d88ce11c443388b10ee9552e2d685feaa9305140a08a50955b16342cd8aacaa8f17842a45545892e12142c255438cd619a42c255418dda0b22667cab10b2a333aa8dc5e1267a1522a8cc84909894bf6135827120b143be877951925fa4382a8cc32f06663fe2877d01721de454aa8ad5152a35539ea7385fcaa2b54541979518aa7f195414b81dc93db1d8c3b289ecaa7b1774a2b551f87ce547aa9ad2f7235154ce0a08160aa3f547c20e953506ee0f1401d813b0232046c8df83af04aa54caa8dcf652a363d0aa99c75906e254cca9d87531eca3d0c797832b1dd6086c0ee8f010caa0d1c7c88275173154ee5fa8b2507c23372a9ccced07c22cc2a99d5331ede0cbc79b553586e254e45988ced2a6a300aa9cc37703160fa40d9814f2a1154de0b092f50bfd54d61e28767028a0f84a6283492a660cbc1f387591edd54ce7ac84131ecd54c62c6952f8ea61784a2b552d8bc21d4c3b294568a8f) (ReplayFast.packedGroup 6 0x57962f2966ca9ab088ca6a555d8cce57927ebc0371fad073e2cd955c837706ec0e75699a40e4e3ab4bc149237d4bfe2ce92fead2b1e041e9940aad270dcc0a69610ad231b5cad4878cab3b1394271845d2b39492e29b924a910705240be888326754f66218862f0c3a179c9ec44cd8f021332b47cf4907fa3c7aaafc1852abd5a360c296169f4f10c421986250c3a167c7d35679a24643e419c8fe4ac430f24b3c4969817258844b4947cad170f14b44c3e7083d588621895f92c2a266430e862b0da218bc3ae8e1d2c420c3c8919687926225f435e8994ac43248430e801103ba5882b0ac6250c3a1a646e886949c3b1d4c4c44969824610c4afc898912d2177470e898e92d325a44cc87530a92476443e8e1d131e5854274967512da4fc44be4e1d8bca25f499f91f51c3a26524b4c5890b1a162c4c58969277245c2b42c2dd214d57e62f395f8ad0716742f192e0a2f310d4219851d01b613828b8c4310866189430e85a30a463e9e24f84a1011e1a5270ec9a1133210c431586250c3a1a4c4b68501087219ec8b8851d13061bb436b917893bb38744ee820d04263e9ab39c4310c5e18742d093d98eae4b828c0c7870bb126168bf90bb0dea46024b3c593130a25e49ec93f109d259d44b355e98b264f62a9bc7632a6d411e1f091649c3b38748238205201537562ef95e89ba31494b3a488d9ba259cc4468fa3041e3752b40c4310866169c252567f87be59f63c5967b8ace069ab3cc30508510e9e1d385d8a90b426c83182732099426e132826d213546e66bc8424a10f421c7ea496f8b4e10c42198691237125961ef948492c7258c27684ff12c9258e4b784f312c557e62d095f8aa33177c27684ad2a325332b3bc84d110159d62188433011a169c25056739ba237c47e48205204559c6118921ea1f7179c2a950d79cf60ccc7394fe7a1ae3f9c19590faacdf077418092389133029444c40d181a212dc270566d8a3a1832b0ac5890bf94c8e36a86790e654bfe2f185529b0f07ac1f8836c9adf1794b114d6987b64c8a6b3d379035535462c996149a8b16b42dd92fe9a8335146a88d6904e235026a8c2671aa135166b78d4504d6359a6bcc3e724d134fe69f8bc09acb002400980bc966f2d6456283e1166d358e01f8d5b8ca6112a6a9cd5b1b0e09c46bc46e38dca1b8c3194d3f97621b5c5dc4cfb8be617c42974cf78392071c1db4cf19a2a34941388d08911706f44454cef99de1cac6b28d5b040a33ea677ccf11a7e354c1068cee99e3358c678820719ed358e10282131ac5535608594d49aa309946a8566b9a1234541328d10acd3342469982731a29599e92d81e0accb060c9c7508f8b2e423ab2dc64f046e076601b81d8845708acb2d47e980e61ecc3f445cb8b961724a87564b84b2095cb2e964b03fd598e336965eacc319c40ff565f8e3a49bab2ec62503f6008ab27c66d03fd35ae029804f059127f64e283d113f9303e2fa964f1ad62ba4584cc0f161135aeb2785f515c22f845e1c3df178535866b58d6104063532b2dc66d2cb3014c0ff56578d460942b2ac5dd11854e4609f93909abf59546af8cf5040a3512b2ad65504060824677565599e2083c69f46c18d421b02b29c4cb23891ff601a809685d31ff41744d739ae6594c69f82111ac5594e10582031aa535ce6a28d73040e357a9f0c04900e50e3e3b393e0871b0e341c7564f8bea593cb28c3d907ae0f4c56f564f8bea593c5ea83d115cd593e2fa83cf07aa2beaa86c5cb0b9217d4a8683f8ac97006431956378bea58dc2fa964b158a59361ef8b58ac9717d41e8964987a62b52574c3e107ba2ba2b1ac04b2c69303e1ed8c0eac8f027c12856458096079ab12c5f30bea0284b1256438d4a0942b12c1012c49590637c963f8cc21a12b1ec3a507f158ee0269634ac7313b4a73563796822b0c5a3c3d9168d58d633281e4ac6702840755631809a198c0f2562f8c02180c2d5855b099d53362c494ccac5b2d445a684ed169558ae0f296298d0a589e43a87f6ac4b013c0755261a4c209426becd7d1ad608446a656238b4a182ab10cfe9223e084484e561f84ca587601491988507195414186d0ac37123c910561980e620ec3da4eafac323abc19b8fd2ac330cb41958e96ac2f0fbcaaf5615818e13ec9bc81a8ac27113c27984ce92e325cc4b88022ac2316940bc560f81d24d52b06c2fb083d43567f2833121a9582e35386c8a96b13c4a5a56098b0212240bb56078b2213cc2fe56058b22180a444c63711110fb60aa83ed036d133627c86d72c061e242ae85630bfa51bc2665603919a233c42a92df099a156c2fe54598dae498c3b39458826f1684041813702ed580609a85e70b42154c2aa8657016a02bc223808d28d205daaffd2c50bfd57f601c864d092a111aafdcf8f1e5a1bfc7c4559f8ec6567aafcc1350aa557de180837eabeb3f8c6fd8205205d57ce1878424a7df1184349508f89fe4fba6e8cdd10422082c10a8dba9ba3423c10982071ba1423e8478dbea0a7414c8348ff104ca4292829d05304ce09c47db50539f9209ac82955f19b623bec1028ee4abdf3b6477982071e7957b608d8328abd7040c08784e0abd3164c282952aabcf452483f826b201d5796385926e9ff713ec7c24fc59f8a57947fd82751fd95796138827322593f167e290b104ee4282838c38b20e1)))) (q (q (ReplayFast.packedGroup 6 0x177c2c98cd71502141c27689ed12ce03644c0947a9503164c2fe94e710fa1e048ec8c2694e7337c4a0876514e65b2c64d885f19a929ce2c985df2d2e4f0c1e69385186a33ac51c89e98f02250e28394e692835a5c96793c3079a2fe44a08943179e30042ef85930ec61e04a7384ff0a0e2f944f489f7a8f64e124c9d2af1326302a072d72301ca31d24c9c593079a54dc63b40e593ee337c5579735132a264c5398aaf2e6e335409c87650b26177c08c83cd07d2039455d8a972e3a2a02072c1230b26050465c80e4ae731d8c600573794e606145578cd519362ae44ca89930bce563c27f95bb0342103c2058a3927d64462539c5930bbe326c518c75323b527de66f8a7314622abc4fb9735878a2ae461a814125cb53dc67549f78b264b94b9a40e5807604641f480e5147653dc4fb573599aa26544c98a3929d20392972c123157232e60a09534946329cc518874f24323352539c753146104660c28119236128c62c985df259e5cd45188cb9024629cc3b2877311764b7cae185072d1a28e208cc1b501420462539d2cf14e646f62c985ff10fe21dc97994329973164cab18aaf0eca1dcc4588815157226544c98cd5186a05048de958e955f4b3c5ff4a318b26170c2f38aaf17e64efc45d92df2b8646a42768a3125ca32e2b9ac53f259e1d64aee8f54ae475c8c63a5733a9d629a2b98c5072bd15cbe2838f82ae5b04d4afc85e70b425a94b3992b5007e195ca3487572d5618c48ef572b8066107c1b6810b0446014c04b51db89fe10e48ed85fca5131d8c94440d188aa4ab406891faae530ebc1a882c6ae4f138c27384550a655c9621b8556ae47337c596972315725c941b9934d19aa053466f85930bbe17fc43e91d90ea6551c2a28123087205e42d38c9aae4b177c5ff87650b2617fc43d920728d630d41e2818b256a4d4466a572399be164c2ef971110fe4bccb80936f19aa048cad88c35259a33aab90d49b0eae0c6c1d9571fa442155ab8ec78109fe539aa96c08d0b4e5aac9de4cd7980254b466b49ed946227b4a984a1789fe285a613d2d5184d5c6e3a797198b425a92b8bc3eb2c1953861b894e0ae2b1164b66425d8b3605943bb80630cf209220fec1c704be09740fe57139a8a1e2ab88c5df2afd5c3e1b8830926255c362ef936f2e174bd4abf57098bbe230a6c3c5710ae6361ab83c13528d2493c0bb5705877a4d12b81c13f26ad59463a996b497ab0f541e88bd495cf59445738afaae035a6c2b39374a547168c28a92a296230f64462855f16211f5e0c183d10fae5bcab7fc8ab05b22cd2b7ec4ad018e0694a1b84ceadf70b8416d8b34adf30ef49ac5329827e1d8c1ec93292ddf481c95e96eeadef0f0416c8408adeb0f6494285bb25554ace0a0816125b61f2c2dd92bd25655bce0c183d1268552362d6948ca65320949948402a6eb17849ba56f1826204e401153298b3622c43e59328918b1d8c1ec8407268620942dd88c4addf0f64b76d40b0b764e3ab75c3d325025a521d8c3d1027e59941d8927aadd3481c95e81a90b76502ab73c6bd18695b962cd8776a723166c9c855418b2e178421c875329415426256844f2d3d43960e380a500454376a8481a0a0ab3f2caa99054a0df1d943b18be09cc31d4c6344e5783160f1ca874e4d9cc239341358e56a0d7189c0e3862d2a81417682e906f21ca0e2c896505da1ba41ac1c3905ca1bb0e4c1c490dcadc7098430c81dcadc310cc29c8584aad7006c29e956a8e0b1af438256df8c3e189c34995b88ebf16343af56ddadba431c38f90ccadbb1ca439190c2adb7438c762833522c951a6afc85a126625a92840c57328d1035606a81f72d9d415e2b5857702ed3eee7dd905704e609948405057a19609b482b56d98c32188434c56d7828e0482b6ac56b0aee05e2a43c571290d522eb2e81fe94d3169c0468a6929155b4e17f851f27f55b463b1885ea1434284700821522555b3e22c8060ac2b0234b0a968095cf0f4457356cd894e1284326844aad97179c2d096a8ad93013cb63c033012d2cee2d3817702f202441bd49e796760b7c4f350e9a0f243a41c59140a673163499c4a298a1214142778a28ad8b232440f8394ad87182c30485210f2d5b0629a85e110d91c1e3b18706908b16343a9952f0ee6048c459817723b2160442247718ee215743bc56bf8a0219ec94f56bd8dce524ab5dc7630dae1e3c98e956ead73326cb588bfead6b17842c696b4ad6f16342f087532d665ad633d84390ebf1d7c3bc56b38ea616345f38c17265f1d949979464993b32746008cd72d631d9442f56af829a022c1ba817c920f03848ea4905920a241c01156ad921e244401156ab829601fc0bb56a9abf25a9432b9595088d5a9e12e82550179217e2cb85e108721d4c42f56a5826a485ab51cc2f29ee2feaa04c0db0a325022b50c6e723d95a7e3b187810dae5132b4ec5a30a2a1822b4dc59b025254ba042c2ff03d60212aabc6d709de1c126afc51d0c1215bc2b984e10baa06c22a3c5e10a8d04660a9811900452b9e1e783d315cd0216348808f29620914042865b2aad33be6778d5eacdb166c8d754198b36506294fc58b253d1f3e2c587ceacbb0714b2e4ae987ae2ba29ebc5dd27ad0a0e3568282ac3f083cb0f56098ade5822aa9c2652aa5333e3ba8ccea6f7166c9bd44538b365012217c42f08a5) (q (ReplayFast.packedGroup 6 0x62c1e285e7027204c433b8c9927262e1c1b881fc8cef167c970843f25621dac22b81f90dca19da0fecd8703d64b841b382430636196c0fe86e3058d4ff60fb82cca6eb196491c44bb882e3d5a068c0d1164e12ec0689374a757179c90c971ea70b19443aa5375956e166c0a2876519ce0f8495994c51bb20d2443b8335277d37663ed8dd8a51341b482c82711f7948763ed91f1a5e659b28d3c45d09cd2a5eab38c2e8977034425d8b26903f179c2ec44bb81a22adc0688bfb1f9e339c3b1969b103e04fc2cd8a3719a22a5c64c806b272605945c387ad06e222f43b9874f09753f3e6738c2f1f531d8cb81481f903e56c46e6cce713c6334240fc81f027e166c67387632d3630bc1ef87811b9a502c46588770ee61d3c90c8cd09b9b1d8c05780b503060f7c3c0940b1196233c43b928b0ee61ddc0d6874f017e263c4c68c9919a247ec3409591242e2e1c03c81f10ade018240fc59b07760f146738c2f0ec61e040c183df28162324465881f10ee0e543b9833529e60fac75c4cd78a3e1b9c9fe4ccd84aa0b1a600c5e7179f569490b4a97a43249f421f8bce8bd31a042f084390ebd16c637384e4885f039c01140d181a210bc52987650b26177c2f4969b152e30042fe85b110f5300627f8b128bd31d94b4d8a970bd24efc3a79219164917a645885b1a57a3002217c0d1085e33342c9971110fe4bcc229887726f61d940a2887b10fa21242ef94d90bd2328427f85b0999b5c4443f8877277e1d3c90c85930bbe53646134c658bce155a600caf926fe2cca518ca8526fe2b02217c5930bbe536456040d1885e294c21780e501a2164c2ef8a31061e2b9458984ff12b217f443f8877164a2ccc2f387630ee61ddc3a786790d02155c569922106e252fa54bd5b1164928c62c985df162613fc2fe887f10ee4bcc51887730b26177c27f85fd10fe4bcc4218a969463164c5184a9793862a5c03585e7288128c62b3876326362712217c0e501a2164c2ef842f1462179cab18a9b09fe17f443d92bd150a30045604abb853602f2452c8a5049528c654d8ab312b3164c2ef8a30885f039406885930bbe04fcb88887b10fe481c43b92f312b210bc0b2806318ca56c466b84ff0aa233343b194550eee2aec5a24ccd97260dc47ab8f4d0e525382632d7112e0221ec90385df18ca5c3c5c08551192910be07280d1085e333266bcca128aa305a217d71110fe4bcc09f859302ca21dc43e884910f6177c2f4842f09fe01ac52087630eee16c6235847110ce16c4260442f8bce286cb88887f10ee164c65087630ee61ddc3a79725085d3336b88887f25e604fc2c981652e0231b664a806b146512ee6c3921681a312ec0688a5292b721dc99c40d189762b94636853729d2167c90c927d086210fc4ad85250e9e164c2ef8757166603443b18b210ee613b4a94495b98da48643a785930bbe4a242c985df138a141c8d4887f10ee1dcc3b885670cf252ec8d3895b15a931b6592969b17cb1d8c5994a97964a2a5c4e149e38ec65a6a25dc9e30a4a25645f284bb0a6e53a42cf921924fa56c4218843f0b26177c542875715820f7c3c080d10ec6539c2768aaa81a31da431880d0932747ec95644bb98da2b043b185930bbe17a45428ab32a0a060c1ef87811326539c46491d909765b02636c30f078a558c1f2970f26264d243ac80b5015e02e40e4831906a248445328ab311fe29b40e680230ea63ea47e7807b041237325f2c525061e164c09f971110fe21dc9798be50bce53a42cf921924fa4f643a7843f0eae526c318862902ca1dc403186790226129c9d580a10af21164ab5802297cb5c4443d920717ca319661394552e0230a2613d70119b92f96b88887f25e621dc43d884f240e04fc292830f0b260f14ab183e5262610942e19349016a02bc0e4831906a60594031811317ca02fc22584a30cf21c4c3bb94930ac61d8c66584ed23e12f9630e80d5004525665f295b112b130061ef899292b3177c4ac4be594ea5c045fa4bc982521d4caa349e38bbe278c5e4859f243249f421f8bcf11861d3c2c9813f2e2221ec43f9207109e21dc97981650ee61dc403185630ec619e4a788a411996141ca1d4bcf878a062c1f2972097932f245e74bdd8a2e5a825e7cab327362b0225dc4bb0a892f264f18593027e5c4443f92f326ea0594519806300d22e0434894e0957719e4a7049e3957629d42ef89e3078a25624f1c59f243249f421b843f0e9e177c2c985ff10fa212443d92071792278ca2a8c0497931d5ca4d8745179d278e09f85df0b2617fc43f92f310ee21ec427920713c6141c0b287730ee2018c2b1867929e250ec5e44bcf83160ecc1e689eb271e16e48d64abb94ea27ac5fa8a978a0e501a540c1c7053529ce362863293db15c490e48a5a8c20252217c5df0bfe21ec95e813f10fa212490385e90a0e46b48eb85b90b6e16c425781a50f12219c0628661085e229436f49938ec6502cb898781150926061ef940c92cf0fac20f48c3950a230c560495b80c653824accbd315ca230c60249418a2e5af2072d72301ca25044ac8c6d12b6259c091813528f63194b988a0692cf164c2ef93c30292259c2fe887f10ee264c5ee876516764ce4b658c6492cf13fc2838c47270a281a4a0d2cf2d2e25043b28a73024604d44b395311999259e09a81230eca4f0c1e6814923de) (ReplayFast.packedGroup 6 0x5d941e48bb486c70fec0d180d10dde1e5437784292c425dc45da825f8d7a449204dc5e70a6e3f3c2f8859d2ba21b4c9ec879301360f140c595630272097c8a68413083a1214059836303860a04b7883af28a2055c1aa97770b0a11742964363878a179c29b85f10b3a1b4cae887930316558c09c8413083a121405981230e920dfc9fe947706c61a6cb4e84d886c7048c1b1867d0ee222e43e186d309d216749ec85f10bce542cb4e96df111a018c1b489b315560b8c94656df838a0d6c1ae97772de1542e29b852d013222340e2835b06ba5bc422e85848e930f142f395d10316558c09c841306e25a9ca2843698b360da40b141f580ba07d48f9876d0f061d241d94485824602f4a708013075e51441aa835306a20dc42c2921101264ff41b1888d090a1a6a8a6c09b2d160bbcae8809b04be5a2c2f395630f265c3409182f527fa4534a3bd74715714ff62b3855d0ec633ac5608b932972290293ad55124425a0a8a6cf510d7a5d1c53644d98be214dc9ea96832e86192c25c949b0bb10d8eba38a6484bf179c04d95630272048c1e2818b0da657443c9859d27b24ffc05c851d021e0434082836308261364808837f28a25b7cac8825f03da0b3437686670c2e51da808d5d10826179c1e286d3020a0434087851d01724ffcab181390f2616749ec83710d3648445189011038e5a0cac8825f03ee111c16686170dd940460c586d3020a043c28e81390b3a4f64ba197210c2e187c37693fd2b2128c61d78351111a2cd45b2867b20a51366675973f15710d8e04d83c52eaa1b4a04dd5d10f2616749ec86d30be2179c29b83632a16104c20e977b2f16026c091813914620dc480880b309b25a0c3f8914d0536071cb7891fb2e2610fcbbb876b0ed249d2b89c52d013211742c2835d01ce01828a6c5e70a6e5d5a26cc1390bce14dc86a973b2e864dd414d81c7032e1364b7850118d9e4844bc486bd2e26453480890caae27179c29b973b284d026e2f3859d06c6542cae8841d08264bc497f81a10cae56540c38189088e4bfc369847f0bce5a742ce92f10cae57443c993d90be214dcba187570c4618c43a086ed004647cc04d9712af1757443c9975301721b4c28e93ff09d25df435e978b2d0645348659221202309c4808578ba7fe02d49a986d30a6e5e2a9a9c59d25e24cc497f4363aba21e4c1b1841b082a4d4cbc7c2ef0d9e5e0c5368ac1150a1af41ef9699877e44b29a9cceb224730d41ef8f4886c74d4c1b18123146328c4ad28a7494635564ba34363a2464d4c2ce95d10f265dec36984e90bce4bc497f84370cae0d8c51883c9083e06841e694532d3a5a644d98ac115565e3606396baad330604aac859b2d3128c6bc18a6d14ea28c435e88c91092130abc1c13f2f055dae247924f088d448eae887932ef61b4c29b93ff0a3a5dac09c9753017213a4bbe86bd22465e2eb9d97432e895dae369851d27fe13a4ae887930b3a4bc497f80b906c65daa9a9d5d10f265dec9a9819b12cd4276891909d0dfe447abc4d78114d95e1eae887930be2179c29b90d52d065d5ebab86530d921aa4bc2c1970bb15e0609f9780a6a7259c2ce95d10f2614dc2f892f125fe0d8c32b83c9081e1d5c3a2874126a6161409e97839ea21af4bc0cbc127a22e7abb5d76b2ef95dfe32b9452aefb2f045cf8ba32a122ec2bbdcceb15723ea461a57798f2a1092b9ec2fb2d153f3e7e78123156e04fcb9e8ce682c7166c09f8162aeef1164925577584e2404abb9c32b1fd13f3e2f395631f9d5dc61e486ce898f1af47c944c3898616ac263576faede0f7c1ed8bfcaedf30c41f08bcc9d8f3b1c19b8ffcaedb07b4164549fa77e527ca35576b8d7a3d42bb4c67b23053f3e7e78ab6ad331dccb4c88b0aecf0f7c1f08bcaaecb1e542145763aeae194c2ec87850d914f5624693d4aec3446c34d859f25c21fc421f84951fca1a546fe82050cda40c2bafc59b027e52e2baec2f508515d6eb53829a89b307dc2ec84b909b2135c166575989b21762babc6530d561b22baac10f2d115d4e05c86ceaea31884364574f9b7256feadf8f30ae9b1e4c1838428ae97123c446574985de259aba3c13f266d5d162f285f1032e46942ec80bd0a3a12e2ba1c6190c521d5aba0c0c7099d435686a9258ae7f04fcb9ec763266d5cee3a187870c32526ab9cc04f01254cf699e948eae6f1d943b18b3eae6b1d94b9c573183da0922146c28d0d9d05461b3836d02a20c9ab92c2d721855c8e13e94e0ae3f195cb8ec03f089552ce09f94b2ae27017416643638cae43543ab436186c60d842c2570d85261b3ab5ec56d0bb153c632886530aad435630d86290d913aee86a8eba991f16342cb8c8e83fb1a043d440d181a207f4a78812329e65a86a898ac0ab4b559c542552989da570aa79c1452e224bd4ad654f1956e03440fe81230b36230c67354bf8caa0772461c3e1256507f606881fd297e230c53a546184aa5142461c0e501a207f4a5f88c30246177c560876303160f142c9946106e254c455985e70bfe21fc43b87730eee1d3c47f88fb14ca1a0433b8a9aa9c3029405e48c3a97e177c46154bf8b26048cb86547b8e9e19de33b868b0d0e4ac20fec1fd156d518617e931283fb03940688fcf19ce2fec3b1813f0b36048c0b093370f5a1d3c45e87770cf207f4b4d8cd083fb26344c782fd07ca))) (q (ReplayFast.packedGroup 6 0x26ba02fc341060210a2021c04300be07f418585e515821d8c18293ff2d3a26cc5558509018e1b5cb5d956f079a0f7c42a8a85119a0f140c595630f121dec01d96a707690c16021805f03fa2b043b18ab306162a6c33d954083fb07f418585e506d20c14a8386ef05ea026434d951b0cfa3e32182c36905a207f418585e5083a0bd43ea85a32d3a182427488c9146204fc9e887630b360c12518c59b13aa3dd451748c994822e4c33e80691e9e126c6d347d58dde522434d88c90ec61f5451c8b650cfa3d3a3eacc6d192a16f633d939086d307f418586ef0bca0da4a8385bd01321a6c6fd45bd86823d5a1b4c1fd0b360c2c2f285bd1462168cb4e860909d20da43b1969b25650c161828b79168a12b436b956302461f52959ca33170232f41718f758cfa1c1a1b4ca4117260b8c33e806906d23ca2518c6ef01321a6ca4488c90ec628c451c8a1b16ca0b8c0348da294632e04636867d2721232666e8a3919411d7e4ea8b932f1a2de22dec1fd061617941a0875f0b465a7430484e91192107c1e689e30a6a17841e68a3107ce04fc2de93d12f1a308a2dec5ef13f616f45174cc5808a51d2518c3cd027e290466580c71e3e38cc0d58a3105861f6c7a988770df24dea4f1ca3319ba5e3465e48c98dde0f141e49771081e5e0435e958b2e7e44123afc341027e166c3af89e3083e0f344648ca127a2305c989956317ce048c95948c9919210e47a54a3187d63012464c59b146633743b194c92c424c4c5fa41fd85f60c2c9ff94890dde232434d859b0bca07f451c8a3083fb166c5c08c9519ba19f403785010ec640443bb81fd1852048cab14a398cf610e47ba4a3194622d92464d3ff0682278c20f83cd1472325465088c907ce305a464c7630a6a04fc2cd85ef03061e04a0588c91196233cb608869251612ac256844d035a322c05f851d09c128e69ff834113c6594420f8cdd14720f9c6144a398cf6166c80849e3878a28e464a89e3194128e633d96510b362306614901119b91d7e2228443244200e4326824a86174e0c3af88c10bca2ae44d9879327720c2c3068a9b14ca0264396868100da387a460c30f15711d7e09f938305a21794a1a875f28ca28e466a8b8b00d259b43e891f70f86230464d85a32d3a182466284e9251951962f287932772183404c872d1bf7546ca5f946514351d7e18793ff0ebe33545c5869b19361a040378439221a50046fd543585ea4e0e9c194770bca2ae455989b30f264ee4a8b858d0bc2183454d8aab09d210e425680c7089e133ca1a8850a8ef179499f8ab88b7b060c3c084ad0b7a502aa32c0691b714e0ea329383068251dc3b1966f2d363352b37c7932cde0f14a81566f8ec65a6cb10c13f26ae30a2a8dc9d516ca542e0358db8a97f1a040378e1ea8ef29046758b930f264ee403480991b7151969c1875f8682179499f93ff19aa2e2c64d85e108721a043a9875ea707166c2f28c2727060f149899563083e10a409183cd0f264acc5ff5383aef61e4c7ab50118ec61e041ef938294631d4c094951b291d2066020923886c753141f0834886531dcc4589207257a50a49c743058cfa01a49c841f589361a6a068c1870651026e02094be80bf010c6e68ab6808714dc2f3809b0e9e03442f8859d2ba21b4cb4192170f26010ca3b830503165d8c1b1841d0826206402f81f52eb61fc4140837128a107d60c5804327aa22d405e94e100260ebca28835306aa0dc42c2809308fe28c202fd5d1082610740c586d300864f542ce93d927fe02e4086901124ea111c1bf861f048a564402f81f49033574420e86d32d06167490b804327aa048c3c98ceb15721d8c2cd813f02c24bcc3d68dd9117a2ffc3bb83710fe22e2ca8a868106a25d2c64d4363a8ee20643a7968306c60a2cb374819a8ee5a241824363916a59ba182c74f2d06167490b94772a165884ae88305083a5cc420986d300864f543c993d90be25a140598363150a2b043b183df0f02502c465887710324c5ca328a9b14ea123c1b896df0fe222345324363a42e048c2cd813f06c61fc41b8816125e65c4c61e8dd917a55c4eaac93572d33559c60243638166485c02193d90a6e0a6c1b181c706e247ecb7897132eee0d54a8a5685ad0a5e0435e958b13f65a64b9fca4107be27eab98c0430da614dc9ff80b9088e1864b51d14d2e890c163a794772a165a0c2ce92172c420c14ae896a3082a1b4c9ec973f016659bc02193d50386586c3f897312de15cfebc19685950a29b44d983bf0d7a5a12182c59d242e1b4c27493ff0a3a02e493a83052ef95a8ea3b96212ba21e4cbc7841eacdf52547a35621aba21e4cbbd550b8e9e1674bc39216a8ef1d3c9fec59d0336485a8a6c6190c361e1a7e7c11b064d1d26ab38bfa89b33fac832826b21fd12162f38557243253c4a294363a5ba5452182c6bd2cf103461fd81a301a21bbc04d874f0bce0d8c182841d082e0bec51b85091f0a3d9c299859f29d24b8421f83392cde3bb2182c6ef0e9e179c1828a370a123d5c7a6841b0a663d1c2cf94e906724b8476d843f2cdd0c16377830506121b3c5da8b870d7a19f4bb043698936368a1b1c3fb034603443778363078a1e54a81436386c62adc09f859b07f6068c0688ce7185e1d8c3c083df2816232c43b87770cfa2e1c1b896a286c70fec0d180d10dde0d8c51b8f1f05ba) (q (ReplayFast.packedGroup 6 0x16943c992c9030e0c840b488c12d561d1c768855923be00f4a7d47478b4a5aac9648189030e175c2e88d6f0f261d1c019803f12311d1e2f285f10e8e509c01190e50c3e070c3af491997ee05da460cd6f0f26044404387d50d1e0ddc34d84192592061c190875908265adc64a8ec50cf65b6a3afc62d0d920a6a0b4cd6f010e106496481890faa10741bb81110f2617942d2860927fe02e408680b50d3648440bb87472102071444697371232217c48d4087822217942d286091ade021c1e2818b2ac604cc3af8415021e05a23afd68b010d091e3a98cd482d35c8ca284087822217942d2860909d235bc3c98087048e048c09a813302d247d4b4e819b0ebe5c3475682ef0eb24844a32475f883e0f343af8dfa916f49e40ff45598c3a189434a41699ade091c09a80870f2604442ac81330336169496e88b701663ab47ba85f102d21a6c09688c09af7185cba848c19afe1d6446081c32472008c30b861b00aa1db46bd8584916f1a6c9088ecf116d15666b78793010e091c09a813303361a6c08892dd0b4a05f409e814b0ab202cc7568ecd1d9f3dd43ac88c09d9b070c91c861d2775230646090eb228e0cac8064ead826a048c6fdd735270515663ac86cf242222dcb3c86bd17322e7ca7b8bc0848f021c08885e50b4a18242748d6f0f2617c40bc81752daa051c0a583210ab247d4b4e848f09360224afc82472592175ca138747135f43948ef861f03861ff631686c92bc11d1e30e923929f5091e3ac87930792106c2079771048e26bc3a3875313c51d1e7568ecf0dfe3b32123d211048d156604385a502f2052c0ba85592d8d1a3eb9a8cd510be5aca2acc5a502ea17940868608848f1d648a987fc810f04442f285a50c1213a46b787930be2021ca1a824702d20244045807d0a5a35fc2ac80b3060237ec952455985ea0c140918091116e1b3c0b48d7f00fa022c96e8133083e37ec25b91df0ab24bac34785d88ab322dc3a385589aff1894317876d2dc11d1e45b86cf0d1f35fc35e8b99173e56145e04559817a1b3c3ac9427229a07741219279057e1d1c22696791fce1af43788bb30f9e2e8a123d4350222021c96e8133060a17942d28d6f0f2617c40d1817d027a15dc0a591d523ea5a74123868f0ab202cc18080eb1a7e4eec0cb8a609a7f07148354a618c5e18ac21a91808ab329840ee82f50eb2107c12082bf0d9e59e47f386bd1a7d091e0a585770266091cb408bf7254a1564059914d284d47562d2817d029604cc6b787930bca18242f89475291e4814a3b92a50a5a02cc8ea52058c3e189c34951d58b0215dca1380bd229a028490291d4a91f18743128692a8ef05f40a58969277951d62d2817d029616040998d6f0f261794304824728ea02cc18093bb083e092421a89690a5a0af415f84e6a8eb16940be85770266179430482f5049607748d096a2a86b066c04344b7886a12dc95252eb8b9e4baa972d5430d25278e4f18ec5834654ea530cbff25ca30d245bd6b919a9021e1828759022235bc3c985e50b4a18242f8817902ea5b54a3e94910b02051c031808701220c8429688b72592175ca1383011bf6477c70e8f54916f1e4c2f285f10792106c207977114c21d640cc94e1284e02f48a680a103ba22dc3c386230d26454ca3a8c95286a19ec76254758ea65afc7dd8ba2a86b5d9c66e51538eb2575419a909c94c31d643feccd50ea63d52088cd6f0f2617942d286090be20dcc0a6934d2d2605f43ac813314c20f140c583e526260444b869723075e0ed42e791530ffa5a7424385850ed60d94357972305de512416747fd82221ff400982ef0179454e1f283c506e64c4cb9183af0392062c1da934d029a53ac180822f047a5224b9580bd0cba1dac00f91e894c35a4c099812d02460dcc9a68759029a16940be85e50c1213a46b787930336454ca1a84150222298402980972d3a0bbc3678fd7135e51963af96790d7a2f041ef8b9ea86b5a4c0cd837312cd1d7e4f1858d0ea6551c8ec88b3291e1d7a9c1d53119a9454e2d28d6f2d26066c096814d06e605f48a98966a5d7550c8a68692a2a710541118a6091831d4c64a859711813dd633d867d16c926be3ac8cd5186a26bc6754ed18c3e189c34a4dfb8c3e189c0e281c30d26090a518c58d28ad0c2e1858cd119ce1d8c51881232a6128c65188f7506161d64668875322a61d8c0218ed11bf60cb41b9933917f622c40a283e125d54ace2db84c09eeb0c2c66887530eb217842c68a310086339c3b192b31bf6048ca2b4dfb8ec60c2c3ac8cd11462010c7ba8dfaa5671d8c3a9858d06e6104c99c952f17f622c40a283e1102a55848974f758b4e1d8c3a9858d02f204f40a68bfb267254bc87e83e118d937ee668885f193131b6196924094630c2c02183c50eb228c46368373081633446178bfb0ea65632636ca3106161d646688753224d29861b683670ed20c9a518c40f08320c2c3ac83c519a230bc67389af8ea60f7c88348c9abf21684b5286570bce59cc3ab86312c011f5620c972c8617010c18295f9131a0c2c3ea8a372e5a2e1c1e487f1176a073416a8feb082e3f423eac98d06d3179cb3996008617179cb398135061654b4b9685a12d4a04d4ad885e707921064b9d81790afa5172185c1352bf251a4b968039083205d2182c1352bf20ddc0ba8091007251a20feca6100da) (ReplayFast.packedGroup 6 0x2e22835d0a12a4e339c4f1818b18e6169ca3b8bfb07760f040a28dd906c62ed443b831304aa4ce41db8cd10f0657e483596a4a14331cc2d390a1275f1d3cb52945ea143010c3cc8ce713c6062c63983d928ee0eec1f8916f2e421d6421f95f899c31dac9d74cc3818e12b48504bfd81220dd434893d297f33274a938773161e21dc1728bf91bb233825c4c8b1240e2e245fe8cc32943051406381aa971321dc4588dd92dd2031c5f649e7993a549c0768773161e21dc16f89e71bb22e22a34c28129c122f62f385a1026a51a492794a08faf22c445e8815105e0d24196840285c30b843eb54a38ca6110aa50c14d06ea05eaa4cc4550a325b32a3dc3f11cad51de1ec87632dea100c2af94991051231e5348691118d51d61ba947ca8cb010c3cc8c73146e23243ac8f9928bf1d4c66854398b425a943a7943583060f441de93910abe4a129c8c3d103060ef48e09285272220a267bc58d294131ce0218cf718e51c1616d8704a6bb07ac12253538a024d72939c7632a6133de97d80d3286a26cc67b8ab905ca1424560879724e5181e2d185150c0d49ce1ec96eb118a49cc542814522be0fc453a527387b2101c58888c5104a19ec2b2884f257a2a6cb4885151555131614d86bb0989473e3b1969526ae232c2af949899ef4bec069943513662b0467b876307b22acc99c885f11622a6c95e96e90f1e02fc06386d5239e2aaa67bc59d01a64beca1a89b328722a140c588fb11fe1794560876307b233dc3a7968325e204e49a98aab018e5ba441296f7080e100c53682d107760cbc12a92730cee29d40a28362a4e74884939844699ef4bec0698ac107b21d8ca1a89b328722a1467b8aab095a031cb7488b10ee6157c2ad90a1835650dc9c14cf795821d8c47d88ff28be4d4c8508cf714ea0eec0a296f4a8bf23ec47f9353208d50e6b828ac0a86b50d40698ead2a0950d606993ff1536165c5608ead0ec62acc2f0956ca7db19f43b84b0f961e1dca35bc6b709714eee1728408a723159ca4c538389e2133a9a9c1310272146c373959d01ce0384b78533d8a0612b4a5152fb81a62a3a92ac67b26f548161a98584a3031af44f04ecf8b3a4bc2636c5a308aa145425040d3a5b6034a347c43324a911f616d83c10811034e347813f01a6460417288c50a12309c23e8ca081a71a3c069932918da3012069cecf0d1e481409f91810bca167482381232b5a1f2c9799207109e5bbc41480d2a4e7194c14d40d3827e328467596f707e2140c069943917822e4c665825505e64bea8c0d181240b4ca461351819d5a4ca45204ec5ad9a00fc250468f9d8a1a3c37785a327fe17943cb860709d2145409f8a0b18fa317c06391808d1f1a3cb808c688d1f3b149398ecf027e1a3c67b81232b5a4bcc63e8dd917bd33dea7493ff03164bfc90c843f29361d5c3a296a7076d1a3e2d185e527b2062c09f859b0d1e048cad687ad117a257463e8c750ec651ec3b9468f8b464f64a748537031617942f892ff243210fcba1949b0eae33dc8d285d90e821a3a823c5e524093b168238ec5189631f4505867b00d61d8c9c852fb83d61b9c16352058b3a56549a950479d8a04fc2cd85e5141631f43b192050e9e3984b41859d18ea312c90b80d30a0601ac09c8b5702ca4e4422387cb0cf2194c903884f2872411c62f52eb8d9e131c5d05273a4e64b6e2d185e52d8549f63a792191cc149ce762813f141631f43b192050e9e4ff473052058b361dcc45d927102ca01ac62551d58ec65bd28c0c6d72ade216442a87e1119a06942dd941ea2cb145422a85a329a64a8a8a9c6530c92127a3bcc23b070511d643b88430ef2517c23a514794360b9464d4ecf9d9e5be49948c3ca1d720a420343298b361d8c1ec8328a1cb02cc8fd50e385be3c7a850d4e90b3a4f6422a86e7120e473c8fd80e723e65bc43b492ff243241ae21f8756a08f0be428d900d8dce1cd27f3d20901f53dd643687d888fb11f47ba84370e9e5a0a7bac59b00d619ec0b292730ee13b3e09f8c0d27a231f2766c2651ff13b1663e8ead0ec63abeb4d8c689d5b57443698dfb8a4e1e5a3ebc67d0fad32761ec83d517f93246169840898db0f5409f816108061d9409f8c6d06760cbca6b95ac98db1d9409f93bf18da5d1a639cc73156d10061e0840098e7278c604d32919cd2fde1f882cc97e7481c95e96ec93c7010c6384993827e4b6c9e5832d25f505863b2859b104a20a440a887725e60d249df833502c1246e42a88629233246460483d9186124661e883df18e5230630f86310ead07c600a81f102ae48541b747d5807a4dd23afc61727d91d1e2cf927d243210fc9ec97430eae526c318874129d21d1c0c491df23f65dda3a3d4e90b3e179c29b85d9234a1a3e4c984b8861743f419b8fe882d33abc7ee90d306623ada088c61d0c5e1d5a043d3d92b2a477a021c043061635bc3c985e50222021c1bb841d0832104c3ea81690316558ca28812302661a3c8fa96a68d1f1a3c3a396a7034602e43679211176654ec7e2468fae6a327434d8759048e54c45c58c9117e61a0482341699ade021c3ea8413083210741bb81110bca169430484e90f2605a409192dd02da1a3c8fa969d1bf6278c3a3c58d0bc21d4ca988549267a5cda347c7590d361a3c7ba96b717023b1485090e3065e45920b4cd6f010e106420e83770222))))) (q (q (q (ReplayFast.packedGroup 6 0x17dc04481a70f3a3e643a989e6834f02243ac80430bbe164c2ff887f10ee21ec40a88bd1622010c2ef85930bfe221c3e3887f10ee21f48ec87530a92069c09184e90a2e14942a241a78086177c2c985ff10fa47641fd8549034e048c46348bd81121d6402185df0b2617fc443882f117a279e61489e587a2470245ec0430bbe22f43a985930bfe21f48ec85491a6e34d409189e4917b010c2ef85930bfe21f48ec83fb117a1d4c0d345bf85be101a0d3c5932e5e4e444fd40898eb2010c2ef85930bfe21fc43b887b102a0fec2fb80890f3a3e6412381a70ea62c420d3d4eb0ea62e0466e87632095022602185df0b2617fc43f887710f6205404485bf0b82069c5568b110a4a145c27480430bbe164c2ff88870f8e21fc43b887d23b24b54091854587f62cec2c085a713ce2d0c0488691094a10dc3a9854496870fec1bd817500c652d407f82df16f12ab629285df0b2617fc443882f29d62ab45198b8119ba0b7c1ec8406955b13a4a3189e5829a169c0bb84870b0a1d849a841a78eb2010c2ef85930bfe21fc43b887b102a069c58880430bbe164c2ff887d23b20fec96a8123118e2ab20d3c08900860fec4f281a7033a5cca0d3d4eb0eb2177c2c985ff110e20bc0d38a331702141cb9782df1d0a0cec20449e5829a02242e085a70eb2010c2ef85930bfe21f48ec83fb13ca22f645e9732961f13b49ef49e58bbe164c2ff887f10ee1d4c99c972f1f061d8427692ad145d02260c580430bbe164c2ff887f10ee21f48ec887b102a02242928b0f13ca2d0c0d04b8987aa52824f2c0430bbe164c2ff8887105e0eec1e38a6913ca177c2c985ff110e20bc43f887713ce5bdc5cc4b0f8112149428b84e90086177c2c985ff110e1f1ca758b0f02462e245198b81197a031c16f80fa971357a40214b0f811214940c580430bbe164c2ff8887105e06841dd83c708060f6452096f71781022602185df0b2617fc43f887710fa476443d881501122c3c5a1c12325aa2c462c98bf512331d941ea8145069224645344b0f8112062c3ac80430bbe164c2ff8887105e0fec0d088c707760f1c5348aad13cb2e5cb7b89e4955b177c2c985ff10fe21dc4f387532e5d29a62c994ec93cf27ac4f1c765267102262d3804329d6278c0448133034e0234a4c80b924222e0465e8bb309da073477141a7a9d61d642ef85930bfe221c4178a331702141cb9781a705be1fc420483391dc5278e02185df0b2617fc43e91d9011222f609192d4834f141c16f8f4d1f0a3c9c0b6872b09450226a75814d0316169c02185df0b2617fc443882f07f629a40d0817707760f1c04480bd0806029c05083d9288e0fec2fb879919963fec520404398e6069c2d280430bca5aa42d281352bf2179430492f10cae5dac218853729d216940bb814b0bca17c445e45e98cf64042021c0430efe17a46344919865e1dca45ed49b0eae18c48ef91a321011dfe0218c73034e35bc3cb88bd0efe31cc0d385a50bca182428d85210a4e17a4b6583d9192a28cc5fa8cbd028a113c66148bd98e6069c2d285e50c1214842f496a919b91dfe63981a70b4a179430485210a4e17a40a6970719ba3254519877f2e0a30a23bfc3d90efe226e1ba83f11e911dfe18b8b808c270f845e145e9808631cc0d38d6f0f2e010c30985e920de31cc0d385a50bca1dfc30445e98bd21d8c6398613034e16942f286091ade010c3cb877f8b1a14fc2908e610ee622cc8ec85450872312a2f4c61318e6069c2d285e50c12010c3a9877f141a148cb578527189a59442f4477f8ea6010c3098c73034e16942f286091ade1e5c290851b189a318421c933d12361512309c7530c26226c2c688bd0ec61dcc45991d90a8a10e43bf8be6917b1dfc602489b834e179463985a500865b0a309c04318e6069c6b785a50bca18246fd804318e6069c6b7879718e6069c2d285e50c1214843098a412da2286a309c7530a7e31cc0d38d6f0eb216942f286090e5e14847aa8f2f06ea0b7c2c68b9316ca0f6430945e9988e17a45a94811895a4e0a406c3c703411f5e8d284b88eff0f543bf45458b1a17842a2477f828a1d942c685e128ae1f5c3b941a7834e1dfc61889e318e650e43bf81a71862278c669875328691dfe0d38c730efe1d3cb8c89e68eff278c0d391cf185d184e28187630bc210e43098544834f069c673461390ba218c95e884d25661e2a0d3c1a7123231cc309874f2e32517a309c9e307b21d8c63996cb191e1dcc45888b310ee4af48ec8dd90f162fc45f185ad26690d0e1f881eb05f20b320d3cc73034e278ca32891919320c5c5c388bd28bd0c5e16f86811621069ea3289e307b22c3c16f82e505b20d143b18385123231cc5c388bd191e1dcc45888b3240e4af4b74881110921e3c3c580c7018a030407985bb0b5a16dc3bf877d291a069c2608143085a190435f88971136203443987e7062e1b7c0dd8613068600bc3cf491998e6169c48c874f2d4a2ab463985a712321d3cb528b8913cf278c3a99705184924660218b89123251944f18c7317f22ff42d389e7239e2c3c2af855b05ca0b7c6618c2b1686307c04895c897f32e244f18bf917fb50d46184bf993c631cca328b89008624648e78b0f05a20b9416f8c2b17fa2d0a587c763118a157c5874b8998e6169c9d7906a93cf3274a9385a713ce2fe43b980912b92) (q (ReplayFast.packedGroup 6 0x100aa3bc9ff09f63102a3ac50d09e6280aa36c3bf1819519e30e862f0eb5519618c96d6a8c71d4c9cb52d58bba4b52a2fc75317e9515e2a18bf4a89b0b6416f8b34a6fb167c24f53018d22127a892d0ff224a09bc832499b8a1a01ac9be442f8b2619ec8e7850b10fe266c98040e181c210baa23c2771fd550e60fc82cca8631a1421d88351121506e06394670aca134a9ebc12927ad4c4631991e926214f7e25680c728d94f4e51384fb194d4ebe34384a2a7232cf433e8bfe86531d4ca6692870651385e70b9005040a41029a3c2f7268d4c362bb814b26194e0e17895a09bab1d4c6ea53358bfa4a1c9f6532f87163c4a97dd38b1bb14bc63a794c0a5d7140493186d7095a113c429944d0b6621a2959c5dd02521d4c8de41638246058a93ec26d1e1547d677682031e052fde0f58bf6a3c31e6c7b347cd8ea61f328e7c50b0c0546d612482410d1a07728d1c56f09c1279e45889e71175464ea67936f0b5e5c2a850c8230fed2d1e1e88b46a0df154c9988554a0d7010c5b54ffba93a20b27f3c0412421334e2c98cd29d5b05141ea81aa99ef4b0c8d94cd3904a20b44f3d2bd25be279a64ec1c9038a0dba623c58d0ea64cba5eac3d917a930661e883d9183130961be8f5697071d3c76748c78df63d32453c2092c691df6b7d82d317051d1eb7892188a93164c1ea94ed0efa0cbc3a340d580f6055c06a44798392071c1d7446380824dd2042c065188e31a42318c75010a312c64e8c54810b019423c8bdf188e31a40428a8f0a9247d42ed8e6118491526032847917be1d946238c6926a231c2231c06518e6019423c8bdf0eca05146238c690b1a14d42f785dd0a92312c730939708c611d4acb88b0908b036c453454980ca11e45ef8765188e31a42c68085151e398446381232a7911e60328c4718d20214547854918aa17844228c7508f2312c64ece612d6921162d296af16ae31a462a85e10a4e31f43b18845189610e43408e6119ed21162f0808d108915260428065151e311c6348c710bba152463a879d08f2312c33d850b0eb23984af49193024651d434d4479829a31a42c6808d0b4e53ac0bb8b571cc2048c33e84788a9331a42a48c4b12b231522a4cc690bba05342c6895d12be02342d3852502ee3984091854923b222cc3b8867923c24ef2639c04318a9311e0428065188e2a3a626c3510599311e4ae836888c7163429a876f19ee22c445d886725be118c2fe4c2b8b4a149c9f14c25811a148c2c685350b4a17bc0a2876528361dcc33c8c24984f113c2758476984b33dc458843710ce11342504c1f85962ff602c81fe97f3194c32892e088d71e647ab41a590b21f840d2408580ca05640428c7125f63152042c0650bee31540428c750f3a02e4975408580ca3154b88887f25e621dc43d859b027e05642f7808517be4efc9bd94f308a61d94091837d1a36219c235927d189502160328c552e2221fc43d85f70b3604fc2f787991a7231f43b1886705fe3cc497988770b3605943bb846b042a312c0428b5697e314942534be384263bb25e1c6210d952e5e09f91c703492db620b841b1ead2d0e0278022962304fc0a28a74955b28cc50d8439144d279eaa5940a93cb170c8e549d19fce06a24cfc61d0045266e091952492cb20bc20248ab91565bfcb7d89d09233060c4b248fda6ce102244dc4eb290515162c983d90ec604fcb778d4503c321ec2a2817e80cb019444d970507f607843cc83d91ee223f4a898c1d07e22faa47ec1e100ca32ba44dc065196d0c5e1fd81e10f32019418b87591f321d4c655431791920c5a194c6810ee10c5e0328317265232da18bc3fb03c21e647ab837d15820f64b828f7107e22a120f0c32900ca289c65b876307b24ca4b828aa5183a07843ac8cab0ea64ce47b7887707e237645f541e18b4a019465b83d907f61b4cae885e309d21e5cb61851b190a329c18b81e116e2226c5f548f987e20df2194c3fb1d5a01946558cb70ea60ca455288bd8b4a17946b78dfb0c1120c64188c830d022db2418c67d0cf62d6a40dc5230da51dfe11981d48e8f1d940a2834910364b7c94587468efb4e5c45888bb240e4b7c3a3d1b50a8b16bc2ff44758b2654aa0f0c0c70b2e1d941ea8145106206aa044c55f2861019603280890efe164c2ef85ff10fe221c43b882f13ca30f43b193290ee65c6c54241258a4a1cea033cf311b72083c77640658efe17dc1fd87991eae177c2c985ff10f6205443f887708ea221c41792f30112062c2f387470a8a5b2c1c182010efa100c2048f6707b20f1c4cf899b158232845e0813f24f656b427f81eb05b20b6c031806700ca04947c28f03148233acb6981e1020a332c3f78e4301921e823bec5df0b2617fc43f92f310ee21f4424887b257a0eec1e081a102464dbc54d8ac111f223f427f876307b21e3ca0587770efa2224a464747aab20df4b8d87728a8b3d5c69e80890e8e048c09a936f15821d8c1ec877308063dc4197834f1e8911d62c98918834f19ec2cb887708ea158c98b4089834e1dfc2ef85930bfe21fc43b887b102a151458888bd0112325245ec5df0b2617fc43f88770bee0fec3cc8cdd1eae1d8c1ba87770d022e020d3c1a70efd02260218089034e15162ef85930bfe21ec55996ef184d069e3ac875307f617dc3cc8f9881131d6402185df0b2617fc443882f07f6) (ReplayFast.packedGroup 6 0x1d6e3dc875b1de522163fd88848eb73acc3ad4d0b8b4a183a3dbc5a72c1216123add0df1da6342c6868ec105231a6c32593c50e8a1a54aa1859f0eb5011e3dc90df008e3b4c77e8291066e3bda240c2630d99089668b83512ad9011e153866d044a3b9c79f8d311a6638fc01683512e6608acb279735090236cc14e82a9002a011c7bf8f771e2a3e3c92f846f01e2191c04f84cb1f22032c3db92528f73437c7398e7b1cea0d443dc9736a4d73a747ec8ff721be5cac7398e7524d65cde1128e888a271bcc289526b8f720d5c740864319fa33fc3369733053a0aa473b8e8b04da49ac40187a719fa33fcb9a84811d0a3a0c25e86c08f730a9c7128cfd19fe19b4b99822b2c9e366414e82a9008e39dc745973504da3a1407884cb0f715cae74e8ff721be5cacb98866d0c961a5439583311dd9144e2658512ae6b1cb4aa2869aae6715cc1ad805cae630cc419a8eea9d633c347ac838707263c2a5e1ceb51dd90a4614886490e422f0c758572b9d3a437c1988ed2acff59fc91c4f0d870e0e2c7864ff79d3a3fdc86fc64f007a48e202ed24903fe01742c24ff79cf23b5c7788e9d1fee0d441988f1c9fef39e433681ff06fe592c34c864b067a3cba7ecce9d0ae2160c7ec835d2e5605dc1bf4fd99d3a39d47788eb30cd21a54327864b1da63b0619e8f009d671cac7814eb18e4249ba74ec23b04523bc224ac4952e21002e009800b012d3a6679082031ded3a5674a90df1d620ce41958eb29d2b3a5474c8ff7066a3f5274cc32d06763f6274ace951d320cbc74e4eb1a1be3ac41998ec0a1bf0cf419b833121bd5cbe009800b01255cb61ac823f08220dea360c6f30d815cae1ae822a900305cc24e80988f73027c93280cb0f722002b90c7f7100609460f2800504a15c6e7b3840d9ee2103479857118c9a1a6298dc59926355bfe3c995169237151c48d84cea8b30f84a2c56c18dce1cda441c8492d8106360a4817d1106041c0c681b0adf739f496e8f32addf0554b76c0e9036d36b629f8439291236b2949d2930a8d138628e84e0adc35c64afc8657026a179c2d081752ed61b4ab6fc3f727855b6e09a95b086c71d9c1b14fdb9d7e0cc486d4ec3840a083c8134eb59d1e0cc47a24e9f9d863ad474f832d1fb53ad619b832b1d693b0e7fc8ec306624382b68ce0b08e244e2b66c01f002202f2b64c01d001e02f2b63c6f90dfe4652b5dc4ef2d75357e1f38d5eabc71b5cb49538387864e0aa15c5070f224a1eaf180fa8edf50ac76d45fb8b2619ec2fd92870edd267e0e1899f24715b0e3a28322ad8310e426056bf8c76222c21d88350fdd59ee32388352cf55ae676e82651e1511ee2af856508f55ade03685031b5d5aceb4e869aad5f1ad413050fda1b25dcc87e56ab9a5234ac2ec56a98bea0614a6456a5ad464afcb4a56a38b26180ab49c84f257a13425c1c12317054d361b9934cad234f0cabd840b251d5a2e0c2944903615a2635686a907695a1601b81daabd33f047f1820b1f393a5e74b83351fd106d60c281b4a8573c7c1088f4ea8373bac73985431dc14c7693c94a691f30f9c47c51ff8032005c00a800901ce033c295434d8ece0d326afc2ef0786107a3c8c5df0a0e18022dcc5370a761d722dac18507d2053c1e2956321ba04e408c44d189a613442b1942a89c303646af85c30b8e13842c081b089ab192434c41ad86e64d020d5c1ab0f16232c4678869251616d40d641ab8b7616cc8ff81ac834b13eca0d887b2bd206920d4c1ab035215942b385b90b76135498e8790acff003400483250c4607fab3dc129087959ce006800b073a09fc13095dd8c520c9aa5fcf571e3e106c7a34eb79d6e3af419c8e9687630f440c1859307624e3ca5f920701ea4c12a32c18307a206a22b0c3d9257a481c2b0541b909e481ca0d41a58c02180c2d581a48ab713ec9ee887b0ab54de69bc966497ab57741be4ae797aa2b9a0c9c19328c951e63b49478991f164c64745478b16151ab37c1012d91592e2d396aaab0f1654ac35621838a592a2a5c5990a954b5e07892d6a8bb179ca2e54b98b3652e2981c597260550ce2cd9432ab2302d4ac8553d8b1a54f23e9c4eb0fa54ade23c92b6ab43158c3c8552f83064af490387812cfd50de0a2952e8ab7031c27d95a10c0616bc2d5855b035250dcba041a58abe0692af4c5af0c01069606381a509a125964b28886ab1b4c94ac655e189f64f722b0c1a9035616ec2b055c98a1a5812ad0c4fb0c024f7443d52f7a5ee180a3c7d207257a1e343c785bb2cf5565e1ec8825105a479c95e92df2a961582ac6c87b0c012d7e01080110275273e4e7806b16bd467e327919e82bf4bd40af558b99da05fc601558593a601ac5b1556d8a7a14ec19255618f1e158cb4855478b2a53b2a6cc7cb25e6481c43f94d8aa831f2c0b2553ba5be4a2ca6cd57f0b5e4e3a0bfc595027e0f843b394d91a8a16bc0bf552f8ece05fa9eec84f240e031c0d581a90aca4f72a95c13f0355549e0919218a5ab164c96a551ba586180a4f3c59313cd50e61f894392561541e138900697e721fc97994f283c3351409f85930ec62fcc0f05111adb21cd23b6d11108e24482337c66f0ed951a601e9468a9e7164c9b754d78ae60dbaa69c3d5080d53462d08c00a99314e4a6854bf827e5bcaa50c753185152663a98cbca91b1444301548387b2))) (q (ReplayFast.packedGroup 6 0xe843778f1b0eb21e743d8c19b25fd0e8635d97a1025609b41398f050c86072cbd28471042600a493e819b21da0e841108eef0cc6012cbce86848743105c1c195f90eb104ae13682731e0a190c35d97a724fa098c1d0812b02b2067c78484170f623c6432b87792f421f241be8383068a0884777866300964f3c3fb88750d0a497e23094528f93195c01f8d110dfa3c4408794a88f631aec93e819b067a43b21d0c19b2f6904ae13686bb24fa5e5c136803f005209cc7828d110d765e9c93e826306620cf4bd88f071e32105c1d0819f025646940248e2d020602f2095c41707424f140e4803f0862018c0cf91a52efe5c7c05e84610a7e040c03a87b10f9204ac08a925f25961a3c1a8806087430e841e557b58426081478980471e115e96bd28ee0af673b6cbd8c26d1e115ebe1319224af5b20d443a843b0d7a1a12bd5ced51dce09bc76e57a986623c1abd3cd0f04da34c2bd2cf7704da3c3a876d0ed1ced5e8e2a18f7aaf433c4c1368f86af3f00fc2239219089549f6bcf827724f95e7e78a826b1ec15e7644888932cf61ecc03a579b847205b41c157999e320ce419e8f0b2f2f066c73b47af8f5e5d663f6888aad7308b478454f1ae861b42986c6290da134ce6998263261a59acbcb97992d72067c0cc94f1245e1b42b5cd75904ce5ae2a78c19f29e15e6668982651a0d53c60cd94f11cf2099473954f18ca253c4797833d1dad53c613186cf033653c4329865104ca506c51997991b3a00ccbcd579981ea5e62bcdc263033653c4329865104ca506c51986cf017a028471480f32f333b8c3918eecaf2f4c34b3582631a66343c7828ed504e23c2c0cd819f033239dc91786d10ca20cf478c530daa7e34ce131930d2f2e34cc6988f1504ce09947b08ee70336067c01e8e89284e02f4aa7801b1f225e6419a8f3eaf2f098c13a827304d23b546888f0b1a1e00f40cd819f017a509c00d954f2f325e5c783579987421d2c19357979cee0cd478c530d84c63c147958d151a2609b41378ed71e4200f40cf80bd284e006c0cd8e79007a5e5c911954f0c363cbc193930caf2f066c73c803d0742553c78e83351e5d4c760fb931caf2b11ec98d416182820582bc9c7972a214d9e0a0938a87ff4d9c1ff57658ae65d92bc8c3d90f1d13463f088d10fba215406386d709a152be323843d295e06eabc7c3d90f1e4d7abc6c55d02c95e2e01980949137226c2a357899e46106c7ac53b581ae4ed2b09c06b09ee03e2a73d3e90b0905ee09a85a102f516ae417840689e7164c27985ab2c26213c42a887b119a17f42d6940a8b57164c3b185b70b56539abc3c1492ec95a462f381350b425a42bc1c5f5261635fabc0c1850bea14e4b54839b14c150760a480e923dd246e256891a90d304fc434489b90ba213c44d43ab87565072bbed36702b95dee2f1969caee70b7c07e544189ee500a9c6d38d28815dae23084390a0652247b953df89e24f7abb3d2870c015d9606b91eea79705248f782ab278533de67b83bd2795533e09494ce918b04fc46257618ca21b22358c6b1097143ae97990eaaeb71e5c6b747c58f8a20b2b23c185078a0fa4b235073a10205f244ac585091205f21b3c1c9038a0d9a128c6650d4a0942308c7ed0ff6482c30888949c2f41cc7d0820d1c2d41ce0e582131c2d330e1ec813f1985378e83984711bc55d667828f2104d63b5ababc76314615d56a3f82b72af9512e0a5944aa7134e242ff4a318ea628c2383c4fd0e0d5d461de8af8a8bb04d4a2e56f3828a5bcaba5c53b064d5d1e2f08a30ae8b1a6c11d823d02e95d060a481b0ae7f31e4b9bcc5500862c1ab9acc79010a2c1a7d9cfb313bd5cae4e18043144d281e6748065165922ae4558ba1140e2d4c16e89c6940f0b5416b8a06901b062c4064a019376010c50056ef9c3a2662aa9c1dd2a2942ce59890b18ea62c92857d0af21661bc4858483b8c5a12e2038c83b0f6a01c299cc14b246520c60218830a61b0cd478e47d78fae17628e3ca3d0ea628ca8a2ce6118f144fe0e281c70591091e1238ce8a27b051c986504f8ec64ce27d9c065136d06be0d797588b533ecc2d4913b0de244f27d9d13f228a1bf48a54eb79d6e5554aa9904e9d6f3f0c7f982691f6522be034858f238e5992185ceb7115e0c2a7e9c3391fa55b1619790fca1a73f7419990d2ac8b00a4b22925b23315a3e1448fd6ac9f0e7419352ef909e4af497785630f1117ee3b185faac8f17940d0960980760462acbc373262555b61f48422aa3714143004d058f263412a4ec3ef083d50a63c083dd062a5b149bf440d881a1064207841b21254fde2ae949ca7970f4c2015283877a4a0a949c5a527c549ae2c993f72d293fde412959723c64af47ecc55d28513b061f993c29d6705548d84e9d87ee5bba73dc3ef278501fe0a5807f23b934368a78ff904da41b254ac5952a36100a3efc7df2795284e09492928c2b10b430a49cfad1e3d1a3dcc3e704c11ede7a38e7d06763d520fec1fd139e01bc0348a1283fb07f454a475b8d46591a112c4bd08de10ea023ce9d1fb23fdc86f926b0f72011c3ad82a9044a0a9c33687b71a1238a476c8ee92e665cd41a88ee3249208ac1bd84cb0de613946ce82fd05f603c451547b7844a19b419e83371a1a0e0c1bd814d06a234647a1864b0f6e1a62686c41705fa53ec69282911ec9) (q (ReplayFast.packedGroup 6 0x3bbc7a5400b80ea009c134826f00aa1aec131800b2f563d6c790822d241d002e005922303aa196c8e9400b808e18dc76b8ee1082e00fc08a80cb1dc602f40cf819b014e0284005879f04020884769866311161fdc43a812708c21a1437787971dd9049e22293311d9e41bc299852b0ade1c6c273400b9dc63674247800a8197045401f8d091a0e032c6ce82392c32049c769805329aa025c0b98483046316141ae88b6824f08e420b88931c520c4437e804d0cc6049c0f487f71046594c1188ee8824f08e420b834506f5032e37e863708e6032c7148127054e3b4c10e82af1dd1087633086852eb2223a093c20d024d032e03180bf013e012407880ca822b18dc076810b0206043c6ce8e291dc6027c02486fd0197045477484cb238a087406541159b3a38a4239811505523b4a118c7191dd90456331820d0d0a589c9054047822a08c477280471dc1087641187ba808f3b5c20b823b0d46011c10e8310808f3b5c20b823b10023b8c03180ed020638a404f8049047a1bbc38a8ee90996032c3dd88230dbe19940cd8046847b08f411d841703365d142488dca847b105c3bc4231a1da22d47924075804e09a402a8263046201d411e87c904a643b4a548f28a1db08b40ea4253805619043518ed71dca105c11d88011dc6089441987fb043a0c440818e29013e50fc12948018e5a043c18847c98f925eca038c04900561904237822501e201c23e4c0751e9e185613194a8847b01d4118802704d2098c11e86151b4659c46d8461584c6596cb478f28847b01546ce805500ea3b941318027046209a476b823d02161f2430a83108f9301d402a8ee5004e09a476b821d8e563bb208ac1151a0e342476b8d9d1dca105c11c80330216586440083111126087404c809700a61f2499c421d882e5e6c9e740758462009c134805504c601d4230847108da0874005c00b022b075411682331b45002e76b8d9d022a08e4019800b017939de2d092e0843b0874bd9473d8e5e1e7210ec07508e208c401382691e3e5a3c6d341158216043c6d740758462009c134805500ea04540ea8ed6822b01d411881d50462009c02a81151da608741538e29013e190435182a505523b7c77486f10cc21cf425e8ee3036a39dc41987fb10e6094c36e8eed07a60f7c20d872f160939de0cd821d086e10f429f875928351e7e20b83110e5e3bb239ec64108761bc44198873238a3bb4265841b0f2e1cbc771461588363bb208ac055022a3674111c20d21d90456111866300aa009c03a86790462098c76d810b082e224c7148311006658640ef8d091a0e1904351819f033647bc7398115097a02f4a138ee300161c6c24c8487059e16141ac839b07f10456026809f03be10b40df861508761cf441987ed0f3e482c0f48115022e57bc1a28324912700cc085944884470154118821d805e5cba03ac231004e015403a802b005e5cbc10e8269045e39da10ec2692426368a03ac02704d2015403a86632e5a01d4331962b00aa01d433186612d7101d6013826900aa494cb9692532c56015403a92531c52049e1538ed280eb0804b1482310c8210b40138269037e015404f920b2e3e223c4488893106a1ecc21e821d0446012403a879f024e4f8410c972f833639ca9f0c19b1ce90876100802704d2015476b8ef11a66087407693e11b455c7e10086410d0a1bc4b8f972d9dae3bc410d8f1eae3f58acb5cced305523ba2b15c22d04323bd2111c2231b3e08646ce4223844608bc76956298c821fbcbd687f6a4a70804876802704d2015473b9213045e08e4bd952139dae08cc78f4e779b3a368c1168da68463009c134826f00aa1aecbd58f211cee08041178231043236a47af8ef721db198c238802b0c825afc44586bd2c5139de35d805510725eaa31fc2632421079e3978310804f01541318ed51e12009c785803d04ea484c78240279e1243b4787863f00aa3b5413197af03ce08cc1168da1004e5e5a0f3cf190c82118490881d7001a010401b861b0c9e39dc6d08f13248620cc3f681e6a48700bc92950ed80aa3b54777c263116918fe02a8ed50c7e5ae402a8ed51073098caef41e7866a3c1c192834506a23bbc0258663041a079a31fc0551daa098c01e92111e0a09d4785819b00aa3b548768da11cee009c9108f0e804f098c02a8ed5007a3c14aa78f190c7e009c41c889324863c22a54c64f2445490e100821b046a3bbc789866308e21bfc3424027804e098c02a8ed5007a553c78c863f24a611c49218f12a1db015476a8fd704663c227ebc2631a2300dc908412b84c63f5a02ac6bb24fa5e9c139864304da3444782812b1b4200cc08597b1082e08e4b0c94a9012e026402a816d02e61614876833106f60d5478347c98e2a1f22a54c0331e0a042c13194a901795866028816b012552a62308f050472042c131927d082e0c443778d112f4e004c050972f1c5a05ac0b6817321da4f3cbd083a11dde22dc1a897a8a79f1c5424480470b0a077c3e4d72d059d0e861038663009a58aa095d7b104e609b478286bb24fa105c0e5812b2f4a098c1d0823b279e0c443e4810f08de3c423e4c0290c860c440768103021e1f247168f11040a089425e8eef106e0aa442d85131e2d4f3e3958f1a874309b41d097988f9303b4081810f1c5a3c44024961904490e8635d827304da3c1493e84170256) (ReplayFast.packedGroup 6 0x180c43d887f110e5a4c43b87c70dae1dccb098bb90e9e19dc5d144658bee0f6c5cc8127259e11945cf80d5177911965e083db17324b3c56d812714da04fc9e88bbc87b72ef40938a6d08d22ed42ca846515b603545cf818328d60f6ca4f92c10fb6481ca6c8a770e9e048c43b887b08a62ecc90c937b0c0611cc5d14469977a1d942328adb024e29b40a09423176616742f1892d178111960938469176a0d14268837d174229b45de859b0eca05041ae84651a3e346c49384e111624cac5d844d1824e29b42348bb502822ef43b29423176616742f1938b10a60d74ae88bc10f262ee426895ab13c111a60938a6d126224bc2ca846917425a344f087bb17662eac0948cb888d3049c536814117822ef423494f7173d11a65e083d707f6049c2fb83450f320df41fa910888cb049c5368bbd0b361d944f0814106ba4c6cad5806b0f961eb45dc9419257a11a42d9886b089e2ec428d84648b6716cc95d8bc088d317b45e044658da6118423484651b5e50047b94927977a1d942cb9463262e2ecc5dc88bd8a4e1b4a093c8bd1732249c4948bb523662f0443d92bd26fe2e7c09392e715b522f60938adb2786049c1fb8ada86d71da418d836a824f249c4948bb5236621fc43b8589024e2e64a318bbc824f24a449a8b9f117a049c5de48bd924e24a45da88bd13c246cc443882f10f62e845e083d90ac25e4405f86d5080e0b445fb944c926b24a45da89270bba26da493c8bd13c224a45da8bb3124e2b6c5d5879110f6276c5cf893517625784b6d8ba107b22f0249ac929176a22f44f0892715b62eac3c8887b176624d45d185a10a6e2f049928b99029a4ab43b485a1026a30024edc929176a249c56d8bab0bbe26de9668bc0924f2ecc45e8926926b22f44f08929176a5724b8c874f10fe210c43b8929176a164449a8bbd2e321d3c09a939726962e6249acbbd117a27844948bb50a1a16449819397166a0dd45cc49278bce04d4b8c85a10bea4f0cabd945d07365cea45ecbbd117a2e8c4948bb5125e249c4ac8baa917b24d409188bd1742169c04689b7173224a45da892f06d22ecc5de87530eca54f24dbc373292d24d6498892f2a5922f645e83fb274e2b6c0428bbc92532eac4948bbd0b4a17dc2f2892300862f041ae8adb0ec6217c0a49707176524ce2d287932a2124a65de85f7126224bc96985bd8b7a2b6a093cbb517821d8cb6d93511765035656d8bb5024e2f04536813f126224bc3b1854502fe2e845cc942312522ecc0c583c5272a2eac06a84ff1745049e0938a6c925b04fc97d4127a566049c5d945bd80862eaa093c9e115b629b42de892d06ba1b4cae891d3024e1e5a496cba1176a15145e045bd93c22b6c2de8bb5125a141c5d5492d8b7a24a45da45bd94da0d74ae88bc100d61e4c3b185bd177124ae3e5931a925329b42cd860310fe4bcca0394f32b662eca45ec3fb117a2ed4497893106d22ecc4948adb029227dc06c8ba317622eac8478bbc92532e7c498892f07a258041de92c71765249e1b48bb2869b0514a62834c923321ec43f881525e60d24196953281b303648f748d987ae4c949af48d789fa24ca268c4e106ba2ec49318baa89834af442786d709fa55821aecbc109822e8c1ae8ba1126a1794b4e93ff277213442f293ff14d62b6a268d29309d22ee44f0893317610d7649a929309d21794b4e93ff1ade17dc49588d706ba2b6c46c892709a224645cd80431739249e4938ba491b324a45d6435d82924f0c207835c91af17dc46c88d7125a4b4c4db4935831617949ff93b9252616942f889351742558c1e296db0d9e1d6409996cd2d9202f4a7080a713b60f9ca2849db86e60534a7583e523ba48441da848f0936173c3c2865d19c24c4249ac3fb124524ce1ec81a8925b276c02189de925717dc9dc8bb7174e24ac496804325a62b62494c5f7126a24cc5df92d300862b72493c5f71252249c5d792d300862b5a535c14923de0f2cabd81332891248e9dc975a83531b5c26880c703511f260b08406898313045d1454181d24e92260ca6d12461f249ff86ef0d9e13044ed918117423ecc9858a6a8983168c2f2969d17562ea45d08bb109822e649858adb01a62ef2260c4ad05ca179430484e9080e209c4148849177a4bcc43b814127164efcad68bb30a82150c2604ba997422f041eb83d917322e569858ada94d70df47a84925a4b6222a491d3b917711f265d1920b259e1f245d48b9514d624944918bad0282591ca7b8b9a8f93482c2f293b9259e5a745e0892f12622ef45dc8bb12c8e1f24b5d80bf07de06d2905cadb175617dc0218bbc9987113c66151d3818e13dc227813f28264c6a84bd5b72a9d40b684b902d04063f82876cf33263e3d1a817c08d268201fc0ba81472b990ffe1ff931aa03740bc108901aa0df01bc9c347d388721f4a6e5ced304223bea5cbc20f1da5284e29e85370ba2437201ac035027526960a0931a81970f843b381410f020c5406549939dae205e1958f1c900305048d747c997320f745cf47bb87de4c1a3cfc2fd2a051c5628b94928923188c34c435d830a5a2c1adc03b0341094e09492d4847b0d6c1ae931c844301a40c18b9682cf26940b341278a362ec208ac06b1425032e0c18993102d01d6ae8834080ab192438586ca804f0e5c191400b804e002cbd940478c9a514a013c00b00ea)))) (q (q (ReplayFast.packedGroup 6 0x23dc06382208a53263c1c6832911fe26841ef81e088a3265446987a308a2260c27c81c1086218ac30e86cd0a521b2446a83c92d0e04447c88bb72ddd23561c2862f00420c9c08880b917511b36315861d01721b34b438f7e91a7260c3d184f9071a114419481a3003e0064075852f1c76031c46984f92d4621ec9038adb11d51e8e4c78451865207045cf8385002218bc010861d064e519c5af96ef1e863a34b988f55068248e2194c38d038210c4312861d2bf211443d1896906ee1a54b0a9467065217dcb7788311f150ca621895f903821e8c4b483772c2a0dcc228838d1306263c4c48c4717fe245449c84f906511e8e1c681a31306007c00c80eb086257e4a3396ef11d61dc60638e4088a30e340e0898308a21dc43d1837312d223b23d1c8d5086257e4b7788eb0b2610c4afc8dd10f4624f449d89390bba476a3d1c5eb0eca05144be89890f4625b23b8c019071a068c00f80ed01d6260c06384312bf2519cb778e4088a3070449984312bf20e340c1898307be1dc42288d5111ab24cc4c74771838224cc21895f9071a37444b48c8f06e61dc4ab3893e8ee326dc4c092bf12151146470965514650e3648884510382260c1c68771259e06142fa83850a72298456c85db0bce1dd44d08763128e263c4be83dd2c71219e833905104e23ed23b8c1c10f2612ceae3951088a30e1429c84510be217945d8891088a324441c681c1259e11441bf87951ead1146259845127b112ce0e0879506820fbcaeb4451ab8e07021c6ce7b03810d260218cb683832eb40e092db131d070647a8999175a257c4c185931206070447183490b4e2ef4301887b110e20bc1c68905121a2354215c2e5080d0e3690383d128d6578446d434991c62ee44a341c1920626642c9895f11ea2eb44c180ed0ee20704b51952909f225e20e0c46103822e944c441c1885623fc4a385dd0a6a221c417887f25e621dc43d88150b2617ac3b283cf26f60504229953310ce4b1c20381c106920854228838d0966495a3b8c593086257e404689b72d0219e4485887f10ee1dc43bb87530eca24f2485d5c3299a25ca482c0110042007c00c83cd079e4f0c4824903920626644af898311ea244c471c4fb09f2238a481c95f13325c14042890291eb260c4af8bad1332242c48e88f511d6260c4af8999123a13ec489d6a5134123d66e897050b2623d465b952910f6481c96c8903a616244a47ac8f5120613b4b52491d975a2e9c4cc8bad12be4ee44b78dd1123a23844c882df2dd5242e5d6895f12e22e9c2d393b912de374449f891d11c20b7c5de96f312152ef62fa81491afd2e9e4c78b9da7fe2e724b8c999175a257c4c18ba7128e25c45dc84fb11d52ee61e787650b26180c43d887f102a21dc979939711fe0504a99833506912ede2cf95b492e31d942c9843100220084219801f003214945db8829105a21dc96f8777236654a433c937d12e12ede1e791c0974f26645d6895f130610c4afc896f1ba22e9c5db882d25be46ccb5184fb14652ede1e7840711d60b7c4904ba7886257e40088021003e006449e891511b6177427d82df0c02221c4178bb70b7e0f444824b9d8862004421980190b462e742908ba6976f4f0c2d5c3cd0b552ed62ae878a9767242c4bbc04312ed2ec60c28a60975b2eb44cc85e50c5e0e1431587872d5217dc0088021003e00644be80432d592eb64b6898f12fa260c4af85912a5221ec95e89992d2a26825d5d06d215a09a48a74ba98c3a0044aa94ba781261282110c59b04412e962cf93d897474bfcaa89682973f16749ec4b9d886210cc2d1852126012e6e0c1813f2df92e662c491da972b23fc035896c95bb3d647868f3689a7031c3c084fd09a52b6e0c194b293c32784aea83331d2d234687e8fd321a51f860ff82ce8fbb0fbc9e044d38fc223443ee88550dae0f7cad084d295b31e044d04ad7a3c6100a53bd5011f1929ce3c086d70f1929b62f885e503165322535c18b07f127de2d281492f052786aea8ebd06623fa24efc2372d09276e93e97aa936f13a4b3a8962926b173c2e4858492630f141d7492f87a230da144c289246924ae3638a729253208c401492784664dd245cc58b2732151a435cda11b4a0e2c6d4483f87925d32267c44f087212b4613883f099d15a62278569184d1f6e0a095ad25ea572a3e4c79326311e8e275844f0a6a178421c87a31092475a33bd579247116f66e182091f3d063e2fa80d7274e585ca7f82fb0b7a17440c785730b060174310867104c20b2a2dec0d7274e585c17d82c5059a063c9d645b382821306035859921d60592234c2e507ae13049af446587ae1f221edc13f264a24aa1d8c44f09ea1b5cad4941e824f01ac33d850f262e22e445d91f724e25e5206ac12714da2f045de876301aa2e7cb8183b115b5035606a8bbd07b62e6495785bc87630f6c9858b9881ab0f6c5cc80d5173e2ef45ca84651742049c53683b1010a278206ac4651742049c53685950bee0f6c5cc8931125e0fc45de80d52566557cb079355176627845d880bf01c6037427d96f10c0621ec43f888708d221dc41783bb08120b441728bb917821e643b196930ee65b9436a874f0cf24864268c52b0e7111a60938bbd14da4acc5d985e7024e29b41ed8b9907e2062c2ca85f7126224bc5de80d52abe583c9aa89e1176202fc5e084fb0ec6) (q (ReplayFast.packedGroup 6 0x99477351f9a3f259cc0ee522ba12e4b82909c26504d2404a905d4851f6209a47f24e9b9d2209a474d4ebb84e63aea7edcfdb1fd54216b5785d89d4f3f047538331210947e630c861b278e098284dd093220a09cc7ef4eab86460c84314801b04c13a8e1368eaa9d43426c8264e919d463a841398e90897f12b425f51e39f0e3ddc2368f7ea3bb185ca0a51db83160ed28e7cef51e9e081c76d51939b3a081c6cf518180d62b1a8bcc511250e46aa7d0d5d11ade04ea44ed0ed1f4244bc44e913e9f433e84876cf471e6643b4196832f1cfa118c7aa516f875e49741da513f9e8e3b6c19b8e7ca25f3d1ca4a8f549f433ac43db9215001a4dd2758c0411f9e186c91c4add95ba3ac47d083891e0d441e2f2860ca1fb020c0ba50eb8f2e1832870c5ad2b3d434e0a4817691ab2354a6650a18de61bec7955099adf63b6c1998f54a11f3b4c76f83471db12b5e0c183d115ad41460aa83f729014106b41929d1d9d23f647e8164a0431064798501b8b32210c97994109fef3fdc07980f51b1d3fde6d180f11c5d2c5650e8c8d018e2c527f4c4db0a593f8e31e821323313f4e27c8f849f6b174c2e28ccfa99618223bacccf0eea16242c78ab49f670c2c7e785129f433ac479a4f95a2623e548704f9d838a071c1634f95872641b268dcd1b1ba53cde8b79107083244ba75ec1290ea63af2786c64d0c964b8274bc5930b12336270ecbff0a2227aa0d6c14d0359346e68d90369ba316745e74d7f83d60dba6a8c5a1179d347e32a95929a37084c7cf4d0b82aa035c0dc4ce18a7a5d2a65cc78107a6100c95593f7105921e624794008d0721e43414c8f868a0e02641c5dd08e91a7624d869c986f14dc2ba856b1ab6528c01c84a6984f1c3cb054bf3846a076a5e0c7230d912efe01c8d5a977b18f410386630d092ee62308098806b05b401a49b788e226da5dbc53b0a6e47e25d8c04901de01ca5d6c7230a652d0e07a89c88a7300cc29c853d01422d0a5d4c56b2d792e9e0cd802303320482112c0f1097a08925d2c6652c762e7685086de973719442dc4b998a1a1444641481f8a6e207a5cac30b072e27825afcb5f0a12141450a4b5f941e14446404ad98b86137a26ec5f30aea13742ec48d190ee4bcc9b9485b989610e463445138a26434c87e4513ad8a23421d4c6652c890e9e1d483a6844b0894237883710b6144a536c0bf036d10f6238843c94c31c6cab84a2b87b23fda4fbc5832e6526de01596be933700b4b3d49918b32266a488c0311221260e2cd9532930300c4a57497f878a55b2112c641044925e62ef8b988eb709a43ad4977882601d202ac6a700a9009e1a780268c8b191492149738e824f324b8d17900bd249e01b892692df0a2cb3846b7852e574a056c0ad0d6d25a689f943892c717b4975494b8b2a54d24a4c595197124fe1f89728927b13bca84493b8b2a464a1b1c14506c512fe2f084be927316448e7491d8b2a4dba03cc079268d184e1ec8612826f07e41b640cd829204dc06649158f0651e2489c23526e9112e2f3844a9223191cac181ba800b001400196672331242e01f8d632b3252b21cfc6432331047e1cf811f242924160e68dc11fc6240e1068f9c91ef0cc419a901691eb23d447b8fc70416401247bc207040642ea47ad041204208447d048f391ea23ccaf448f5a0363e72479c203040e4262476c5f50bb215dc0d948e389da28aa470c6432c391dceb6c87328ee357ec3b886f50df23e1a3b8cf2b0de23ca20f1c2e72456078a08cc1850082070cabe85f503664f042b9813b0232179c30e84312992526c97047559f2e3e143798f9288a3186c9ce405f91c61d54470805f133211443b895b127b2048c2cf896312fa23fc2ef8bf327911dc64cc84510eaa260c70e898912fa23fc27693d688a3114402f897713311d56228898f11c25b6c4cc84510eaa25a41a09615191e38741b989b7121621fc43b87730eca1d8c4a4475591c2017c0d189991306007c00c80eb11d618bc30e96db0eaa38743b8445180be26644c1862b0c5e189430e85f7173e1d5422889331c3a1bb40218f9512f21b5c4bf4451973e23842f283c503161142471c95f00be01944cc48d38b46544202fc05f11a6254a46fc53914c1234e46f898f12224abc4888191130623b42b988e30bca544453686090ef613a43cb9581017e251c4d089950dae234c46688552ade25f2471c8e311da15cca88879312bd238e47188ed0ae6004401088f30bca4f6430485270276004400f880d017923ce1fd88ed0ae65e4a476d2e91221238e48892e71222237c02f89f712950ec642988cb0761238602f895291bf017c488895311be26644c183f52abe26844758763086257e42c984fb0c0621fc43b92f311fe4f642cf85e7086257e48db874f0aae048c5ca815c91bf26644c1898907ea557c9e188eb11fe13eca0341a989fa06a246dc0eb05991e260058f2a8bfb177c256960325de1e2443d855d0bf9235644387c701f1234e36b87670f1122be33f93708f471c947c246cd8f26149c68545299e660cc476d4451804243721c6c0692ee5017e02f899886531e04a1741c187de109202fc1c1070a260c29c838d0652114429485f10bca2e745cf8793263218342748a6103325b34183805f084a24841e686cd0f4623cc46f813f115d1e8e22788ff12fa2e6c47546cd9466) (ReplayFast.packedGroup 6 0x10c55a4ea395f24dfc5724e9385ba0f7cbc446b58d6a1e1a748ce931d220994751538b80163d829c4c2091f5534466889211008205d2986c61b2619425e0e682d51dad1dae2d088b5212e39da09bc76b026d4e1e55c86bd15494e0e63a86bd18a935462d08d510aa94df61f09436a6f719fc6d849ffa6f6271c03789fea6f701ac0348b48a6e710747b353718ea633b29b4c413082a42429b2c06515f52fc60468bf081fb0ff407e536384c60994a618edc8b6f16dca2048558dae21529b0d5450d2507be0f79066a6bf0f5c0b0936295a3100c56891b6a6af01ac0368a6694af01ac0368a568bfb13b42fe434d87c20d329a5c6650dbd16d6b4b85b4a0433eb4ace4a61882e4082112c02b044910f631d843c82130424530418f87de063a9a3c6f72ca5284e2e08a1293ef15dc4fb4fe380523f8a685c3f71a154d0601f93d491071784441533f8a7e5daa44ac5a7112936b62308dac835717b40d5421d841a0872817c431205d4cb62c794cea27b15f489e41af8be606ba0c7d3b5031d0e8631e83a0a6571944a784e1780c6385a98fc1c72ea928c60948a30a6031dac980468f8d1e129a6a8c7451aa12e0e2cd887725e653045c194e4a63b2b049a28a84950f2a1c1e88a54a60749e483353018afe1da4a1052fd89962e92972c69911e53c3678692e4974722d45d147bd80d613dc07f46e196625be455e44b5915e1ef4b09425b8dc2096c25a48af895a4bf2219c433086a22ba60fc255183d4bfe09f9284a5fb13aca014a7394e6035297dc0991c154b169628790a5df4aac20185670aba4da25fcc53717f248c2267c58b09d6133a975c6d71135033e02f80ce9237113c275891a8ccf199c164417d829601dc0be52e995d610e457649e593ca181a0c8c19107ea543a94dc6bd1969307e60f8ccc8f9f113c27587ce86070c0c94d52e1a6c23cc28e1d1c306494b6e73f8f5b0a863d92322cf5b1cfe19147b252c19de23ca41068da2a57f437c14d47df802a051ca5344f587aa1f7a194c4f506514a6e363868d0e751f1699694c081ef01a420487c501ed1f063e080f8a50f19f4b3685672dc91ae62ef859313d112d625a86b8a503158ca21504185263e4a7fdc14b02f9335635e80d494e71af466a49718f8603fa4b2d7270a5d258e2e985d50765206e2c9881a927b531ca46455faa5e21eca46855f0aba4d5a2cbc59729dd233619d94c0915f139c02f485589f25a4a429c0e905950e9e1eb85950806214c95441658b2a4aec1d381411196233c97992df02ca03d430148538b5a3fea40dd48d0f774b0c215459785ca25921f6c2e526c90e9e94092ba834f02b41d340cd8da614742f1933f1036069c64f8ced19d232d466380cd157a16641f68c030ece258a1f6c3ed276a2cc21f6c6d309d2206c64f85e3267e33a428e8cc719da32d4931885310862af41948b8f10aa23341f6970f18710fb61ef8a728653166403788ae819b178c99f81a719d233b465a86d30a3a331c40d8c9f031a25c4ae8859d019a2cc4a2c934d1805069e369851d09d2178c2ce881b07da0ca465b8c85034e329a194c5e3267e206c2ce86d309d21474194929b250e41049c1881b0bc64cfc2ce86d309d21474194929b07da24f42cb869b250e25c42fb80d50b6a010c3d58ad3021e1eea2cbc5e312e21b4c28e881b0bee16d4b8780432ab22ccc5898b2115ca294c2cb89638282258a820c81b244202e45d1493d8bc64cfc40d859d0da613a428e83292db64a6a3ddc6bd2e490fb62f1933f1036167436984e90a3a0ca494d85f719664e9c1f643298bc64cfc2fb832919d632cc3dd92f917fe4ed41f647bb8bc64cfc1948cb30bee2ae4b4883ed80862cb2194c81b0da614744b8818d06520fb465b85f700865a3459943ed8cf6165c80887bb12790ca6369851d09d2206c2fb8ca1190a322c36b8329095a5a7c466856510aa53dcab78be7017e0fb40218b12831b187c4609040819b0334209818c927b2c6c49e8b20a53730f460b8c351846069e0d383b0a50f167486a8bf9208116d62da83c507d211e2923c5a521a549160e381c9248d436e316861f248943461928e94a0ab4a6c6e150178392070c74a4fc789fe5812711ce0b1ff2084c8a44d578b2a4e226aac5c7076d35268689017041e388a433c8671a9209ac82a4d499f8e3fba6a3d28721b534066808d47066a3552681cd491a060cd46ab44918c361242956c37728f94a7605a808d0b4e4ef41b49714a5133e6419e8e8ea50f3fac19991269bbb37ac1358ddc85d70bacb1850678dc60b1a7e3c86704ce3f1a82ad06704ca428a7dccfb920aa09ac1388f04a0ab3b5c1338ed49f733b7478582651e413b369448fb91d9a42b27dcd2fd04ce3f427d6c433086a137c02f4eb79d6e41547d6826704ea3ee27d6cfcb04de3eb282aceb72aaa09dc82a4b29886610d402f851f289d2b8ebb78ae315e60f74594527d814a0982826d04d1fba41841329090a09b49f482682711f6149f613582671f813a6e39b86670e75279e4f394c08dc71b9c02f86e29d273a6c749474d8c621da43a68022a4270c741b7474d863a1d328fad1f51e61482e7de92131fa13a869058ea0a4bb0b74a5f525b80163d42254d47f09513a867508fc0a4af073416b8fc0a1fb48447f390fca4a7140421c84c2a46b002c92192351e55490e0058f14a46b))) (q (ReplayFast.packedGroup 6 0x10c1ec8a2718ee329a0b3c79301ee1d8c5d083bb02ce2bd406a4ba1a772149c04286d316262c9442f8b1a82cf4ee42fb83bb02ce0b646d18b8314a601ac589416782ce26ca59ac7591e3e3d5416c91c695eb0f1c4d6d31d135a2ccc9ac8c3c935b4d149948af882cf270c6728a4081ef059c3978b3501ee1e4cb9a89ac948f2bd452349ad81ee059c392879305420be41798ba1175e4ee44ff89ac975f1cbc94980f70f262a3a585c6090b022b6207bc1670e5e2c2c07b8b3585562a6207bd293017e0b441dd82f905fe2cd451f8b9101ee2afa59ac3bb171e28f45988abd00d22cd2585c2d10e5e059c17c82ab15320bfc6c980bf25260eec5858b9316662b0403488fc96171d8c1dd8409104a20a443b8baf15a62c2c5294baf87b25ba254cc5e5236215cc304416785f2059a549c5e527ca182247ec59b027e23f20b3c72f0e561c9438c816715262a6259ac13f07b2101441492f316692e0e0218c1915492cd6bc696f496172e0c85991b69527179494986ef277226ac304857323de2c2c54982f31b5e2cd46da8db31b1e1a8400592fd053a367a585c2f31b5e36d46d98d8f09962ebc6648b1f00160f6414f8daa952736bc6da8db11b1e132c3408c8d15264d3c5854d9380ca270a4d5c9ab09c92a663c98b570e5e1e4c395816705fe4ee46d78db1153236424eec9dd1b2d36465048c490a06314a54cc681189527766c982071b2126b60058db29357138c2b782898b8618220b3c72f0e561c9438c879305e6059c144920f09460bfc4d68e55135526b690784a31fce4a4c4ee838313592776949806d1d9e07f42f286090ade15cc27291ef13ba385c7358e270a8639a2036ce3900d201b454c4e39943201bc4d84e178d02286c0348a49018e2a4a4eec4731ca238e471285431c8126b6889911d1cba446c112910c82cf0bcc397872b0e4a1c6472382ff02ce26ae9dc8e6d13aa03c471e49a39356268a0b3c5e525264ee4304856f09ca059c70b8e4b01e226b426589dd231a402c14e907c9c8f1cbc38c8e4705fe4ee472ace551cd9509eac28a62a2ff4d5c5b34e6d8bca4a4c304856f0ae613948f789d5149238ec0638b789cab11cc5b24e479c8e1e4c109872f1caa3f82723c79305fe084c3978473277239447238e55a5260e0a728c0f11435385e8bf90051c2e09b414e90769c97392c736820504da394414e8e54a0fb09b483e542393924d6c4e6542188c21a628dcd1b91d99507e28389c8a1a3003401d90d09c0b380c7024c458c2e3112a08c655052e1b429e3c8e3146913b62768c50988b188436844ed988a13fc2768c40887b00ac21e534789e2141c62d5333850e381a899c11d0641381689d8e0508e244ca91bc037247129ae0c28a6a9f87004ca714e99801a0c82703c0a52665311662284eb18b5032e2ca80ca97633a6476e45bd9c0e16f480e49298a0e2d2a405c9290dbd201e173880b100e1f9c3fd8bb09cb74f1c7e18deb042642925cecb9d1cb637aa919c929268d238608287368c2309b430847e991c2012c3f44e5b9cb6428a8a1d2371e4144d623085328c2318443f188e0a1f301449194fddadae4cea703c5bd28223f0a5afd06121f209b47ee4a5d8a1e2d7a4e5c9cb16b601ac52e4e039c0e44d42398e029c0f11b42378e06a0d341a48a14fefa2763fbc1098e049bbf370c704826d1bbd394e81482071fb9346e7298d1aa0d33fc413690689ca7507c103820d1b853926724826d1ca5507e7f88e07040a40daa0cc20525f9505623883a0a82732d464f8cd9099e331aa08c2051bd5396e0788e5aa80f17d4a735403a7d247ba9e6cedd1c6a3d7c1d08ef69b2b4fa40dc4b9d973a38140798d94a46f4f3471a4057815203ac02b9236a7ef031c26749ad939a26b40378a10a7c335bc469809880af015c07553d781ea3d729e7c06b16c909463fd8250a45b48b445353cd81de36a29e4c273228508c60298033021a08c29e3d3c71b8608547f853c78422083c70345bd8b7a083c1018dd2a78313249dac4610a59466676e82731ec1111e2308446973311c45cc4e5faab659025cec0f501de397a41ac665173a58d210ec1c723d25aba0f2c4730439000600081e48877198c342888f11221fb441a81e5000210ea02ac26300a90bae38182ea977b084431e8663177a223c44887ed0fca079400091989763590c0019198973300ac31d8bb12ae65902118d619012e121c24c8230941f283c511c5071731238e4718a22a763198c34293ad90ea5c82930c6f12c7d285e93081ba941f283c2828a16a74b098c3674a0f9446142c507539d8ca6514a1adc35b2d4d4e6628d80eaa72f118429553958b1e4ec2974c08f29621a44ac452a784c602f28eac0332e710c461318310a3035b448a4506b8a022882672c13f23a931de9ee92a6983304fc02191d5196d2a264d48a8900da2962524cc19149201b45214c1980d246025c2d06b1709302e658804319c92cbe292929c960b4ba45784af59516010c54649ab9362010c4d54a9187c206a2543ccaf0086338a53cc3d31371295e53c8a9114ae0f4c56a89c500d22a1a52bcaeb14ae26e2548c9ff148d29e653c8b4718320f640378a8694f327fc54883df14f124be57a8c0b125e31da57acb05165e0f4c57a4c0b87b20f7c6054cd587be0f646064ab580862d8a550ccdf19aa32ba527caa1149e) (q (ReplayFast.packedGroup 6 0x41c3708c38907717a40288a30820f014441d92931bf6041a42fd2930b4a179405597192bf2493c247933090af2bac576885f15e1041e41d929309d2041c02885f707761e5c4918af49077014441d8085020e1e5c29386d30ec6294c592969b163520ee2db8107077626b22dbc0510f2e0f1c9dc940f0155041e02880ab114a2e3494993c328e20f3405f81070f2e4a4c3b193b90a365b2c41d85b71162413c6148c95197a32ac4578857119e5a522dbc84f257a5a54a058c170b6e308a5c6c0510f2e2abe1cd8a9980a202ac2f48a31a7721e5a452d27f00a21e5c9dc80ab274e17a62f480192f1517a6bc58fc30012005c0279402881b166c3b18a310ea643821cbc4fd25190d76b3082ca80a317dc2078793078a01446748ceb186a0d7455c92f9155e25ea1aecce90bee4f0c4bd4051879210641dd805119da035492e8a4127fe03346508cdd05bb594465b40518832103c055805127fe03343ac82dd06ba0e5c0e783c50bd20f141dd875319123cda1cbc0ab00a20434949435d87920354055840f00a20b7406693ff078a1e4c61c8c9f19b22cc41ef9771280232d494d915885bb06d40838a9880a30f241e287930832106c20780ab0776035416e840d2ee222943ac835d259e46c454c80512266126c84e83970ea653e4a2f435d95c232241ae4ae198522acc7d48b24881b30e455e92f918064b3c57042dd8832103c2fb93c305ba1034b708cab1613010c592440d85ba4a4c20793c3078a1e4c20c841b015617dc29f87592ee21d4c206849b213910363a9858d1612010c2068c1c96132c6cb5a8b12881b010c808867b19090b7620793c3079203541e28c39147a2cc416e83df081922962f285f10b3a1b4c5d188a5091e066c87d4051a3620144bc548a5a49e14dc04c8095114a01447864aa794aa010c5534ae99f523012570cce9187228f45988e9319d929be09f970300d254bc2ae95408d0731f43418a8e913f2bf444f8c5294775cc47a1833d1db128366d18f2904263b5a500cac52c9a2d02476c10f1a7d1ec65008a088d07303497c8bde81ef03dc5848be0848f091c63e461382ce28321aed0932136441437f94a92205059e34189ba815702ac0b3424799aa2c1a07bc61315c102ae2f280f70be2103c1e2841b08320d743d881852362237c0a9824701564ff23d8c0f7081e106c20c835d07920f1447680cd17461ec45378bbb1476425c5c64a6fa2462cb2476c0f7081e106c20c835d048f1d641238f5486bb0f241e285e5175e2e7c1ae92cf2362054c53780ab836a0614460973b2b1e5bc405588ec94df2e8c767812321310d761e48baf0f622e8c0668ba707762ba41ae8a6f24ae299a574c3c9175e03345d187b107762ba41aec0d524ae0d744ea4ae9974e2ba25e4cea101a92ba61e28c731e911ec65d186d315d21ec25d7cba7175e5a345d38baf27fe1d641e28bc9039e31dc66e85e9964a30a42f48c9498ef0f141dd87531e6e322463b8ac0991331cc63bc19b1d7931ce54283df14a52f265d383c516622af46768c3919b204a41ef819b1d712ebe1e483bb0eb22ebc7aa950506ba471a5d7ca3d06ba2af25d3c19b02e90d76a5f835d1b4d1ea6287867b00d61ea498b4ae984960904246866d240512a6abe84a886bb0b741ae4ae195d22b821aec06b06b929e61ec8a788f0f1884311878695a320ac3e188252bc603ec51743cb84c60f2a456c6bd24c622b4aab49ef8b362f224bdcb2d008632ca48dcaa50086294a441d0b3164a04a4a1943978eb25414abb90d882cf1e5c07bc1670f2631e40b3879318fa059c3c9876301ee248c44192472d96048c62a953118d103de0b380f70f260e5c293811301ae5cd21cbc79302ce2a3c2cd93b902ce1e4c5058c4b18aa01ac2818daf0a36317c3e9839718d11f4e2f087d2913f1d8c0219703180d220e58385f718e51a0e1ef89ee831b368c79284711e51059e0b38793077633b43419293124613a4293851b193e32d451e8cc7095a063459894712d9602fc66c88af11062142341c16719da03dc55e93b9193e246c4bd85270a361c5c3918729147a331c5d7806b1b4636d46d98db105be1b6c44f86370d0525ee9dc8a9312f6035c51e497b993e01ac6d785031969246e9dc8c9f157a33b4598886f0a4e146c65a8a3d1986331a437cabd166233b41dd86d319b20f6409492ff0b764bba0c6c3d918ed059e2f293b902ce063494993c328e2491cb65851b2f02048c099812d017e21bc6508cb719ba246c665486f90de25eca3f486f8ec654c44c3947e9077286c519885f144d0e5e0cd9046831b059c3c9818d072d0e6e293976527c50e5e56093b9194226844ce83971482149c45e8b2b15321d6466e92cb03363af4644886e872f2b040358da7262a0df20c6c167030a179407b8793031a149c2708b2b27c6044c54c805f0ae6028405c80b507960e5c1cd8ba710762ea20c6d3b90f260eec568851b0e46017c0c683c7263a4d149af8b35a62a2f4a1ccc76319ca4d146149701183906361e580d5255e0df459a8ba3031a3a841cc930695a31d8c9dc83bb0da62a641e68c8d078e33949a294a115a1339654d8ab310be2a92646c6d307960354957837d16692ebe16c930882cf17dc0b38ba1996e010c5994167a77217dc1dd8167252613a42938af58a361d8c57a8b131636217cb658b2495eb) (ReplayFast.packedGroup 6 0x29d41a085e7237e16d42b993d894eb29d45988ce306ee0dc4ac58abc94eb0dc41bb834114ea2c9c1a0837106ee29d45298ae5163602e4ad889c30246252253aca7303160f0cad8812314ea24ec1e6946094eb5a8453a4a73808632ba4c1c14113064bb499b4a61864a144a52ecf7d1df2082c7934a318b2a04fc91e957e82bf165409f815f2afd28aeab38bea92e30c3c214489f913e43fa12dc92b04b625c24fbc89b26461f3a4add47528ed12a6530895a87df0fbc25449ad806e267a4d1c6f1217d25c60e9863292d315c45e7495ba6e63c820b3ca7902cd079637b81e491fb08249164231844e08c2186c30d25d1235e1328bbc9173162c9a9477d84c61df20b2c3d702c918461028610915b03b452e48a5842a2e623c2c63724c1096e3c2825a913f103c9b448838b4e2fc243cc10123a915f62be89f690cb0144964411988260462219c43312d11f7e29e87de8e9b59d494e462f8c5e1d321d4c2050751178e2f18dd090c703a402f947e90bf1e14a5b48578b3e4d9a426c41d1e51211680d887e8c0f0f6430345b787b216da41dc6b50bb11eb606b80b50f591f4eb698cd7108a036c373808b241a492416447bd80ca30ea3d6c0af28051c1627d8c4e8c0f10142dbc8251456481c95e85af0b5a59f2263c0e9145d12ce53f91cd14f511de035938c88d30f3c20143ff8e9e549a1e3c00b1f250e6e5968ae524aa2c4a1ccc43919350b769aa91c28363162c3e941278ec24aaa055d6f9162d014602880ab07365744af2931927fe33b40d8812719b106c66b78abc824f32d40948cc7193e4bac67440ab83620144ae887592a2215cc1e488d31ade02ac2fb81cf26325794bb88399024e328416e8cea873332ac0218a73232e53fc8584127aba21d643b180d5024e5a6c3a99387232d049e5528cb3024e329a0e7c759238e3e620d8c0512ba206c42fb8ba1036201446b780ab0bee1d8c1ff93ff010a5cd40e790b1298222c495e969510ae0f1c1cc80d487ff268c5059329138506c60289511030a15cc0d880d707370144a8885a30b3a52240558759238e2ab48be4399a63257949ff85f7010a5cdc1cd8b3281570144ae880aa84bf3a3cbd18f988157097c05580511ade32d40288abd19b2179446983c90252163c3068c9f01aa151c274806b0872218c3e9884d198e130c28d929b19d1097e12f80511add097e1cc8cdd0732097c0288ac111a65a6c0948ca10ace01ac45c439981560e6402895110ae60f14ae28ae08733097c2fb804304be1d8c05580512a2215ccae2969b14a5097e65b825f01560f145528fa91839097e055875900a212cc8588f98815701446b780512ba2097c0558a8d00a2234c624806b01da36446298c670b1e10e4094854710c621948fb87ad08ee15948dd40ab84be2a3c02895d10156097c1cc80d300a211a41ff8c7c88d303b458095110b4617a4a858c4287ff1d8c055825f2d360e6602885f7196e301c3b1889f2a2206142b9859d036632ac1e6940d12b6232a12fc25f157a097c055805111a60ffc07685e91b7201ac64f425f8156097c1dd931c84bf02ac02883bb2ba217dc60c839911a6097a1ccc8d30731097e0768b33194217a4a8540ab815631e405580512ba23984a8f40ab81560f1c2f2846900a22af465a8cc701aa181cb7b82d9193e20ac035850312e102ae1e3805101aa131c37786cf01564e1c7c940ab898e0eec2fb83c701aa0b645c185e508d20144055825f1996181c650425f878e1bbc36783bb081220a4979887701aa014423285b706fa097c5f544c7877617dc5c1846900a220ec6758ccb08fb146c883446980a20eec1e387bd098e33b406a88d708d211f2263c6ef0d9e0b942fb80d508122e0c23484c7196d11a641588a909fa0b9426480ed0dae11a45688705017e2c6c9aa8bea8f7b0f1c02883bb10be179406a8ce9157a0b649908409193e20ac3e187bc90bf0f1c2f280510bee0eec06a82d9081220ac3e18b8310762b0467593210f7a328241dc5e500a21d8c41d8ab9264254442ce8ce490770eec1e380d505b2102441492f310ee014461285b780a24abcae88882899f0b6c46244b380a212ca206c183265902ae035859901550ffe59896f9187103de57380f6824f1b5c206410782820f3c1ff40ab8a1e4eec093867b250220a2028c0ab00a2041c2db8a8f1bf64a4a055c83b10be20ec949810700a202ac2fb975b1246146cb9f806328e202fc6348c4b18be133c62a483b8b6e041c02880ab0bee20ec523486f8a3a45ca2dbc0510b6e1e5a1cbcadb24120e5a2dbc159020e014405585f718f231f43b1973718aa16dc45e8eae8bd7246c55e454b878e0352083c8a5020e0144055854b2526248c42f8879196e1d646508cdd08724dc47bc45b7a77217a22a5c10707762b042a58c3d26b22abc599454b820e2b0467680510156018c1dd83c701aa152c599808514820b6447e454b820e33b45608a9909c24ee445e92af1996328466e8c052ab217ac09493710282152a083c10711490e6e5898b2116362cb416d88ac820f0e6c2db81070a4e4a4c437439b8b6e01441cd8796914b01443cb45b780a216dc3cb46e1829a0dd40bc45b7820e1b842db93b92526146c42f80ab00c62cc451e8c9f196a331c9fb8cd88dc316dc08380510f2e51c405f92930156018c9dc851b10be504a2dbca990b6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5a6c59283ff164e1e4cae843ff938601a42ef85070aa2355c23a83ff16250e5e3b1806d15f21e041b9839715ca164c58d83dd0bbe250a0d4c569035216341b985b50e0e25dc09f8a7f196d1c1e5609709154916362b481a9040216341bf45b58086246c4bb8cb68b1b0e5cb4c9709145506a603681a906e62a1460e813f14fe010a0d4c06d187a03945e9951300860e5c0d48a7c8ad329043b1806d13f60f7c3c081830f16233c945838f13d60dcc9c789b2872f03944998856842f04d4a7485b4835308042cd81a913722bcc56f8afb00d21794b7f8d050f2657449f081410eca17b467c8aef15d62bb458285688353166c02181a90bca5bfc6828c1113e6474c60d41a993ea2f3461894251001044697c8b3281cb039408892cf079201b40d482ef1872300c5c7831506820ddc2f3858d06423d12072c0e502220e5c96795f70fa103961fd80e50222085c17783c90ff21c1a426cbeb183a4be465b47f9a59e0ddcb488b8716e22e04aac8dd48fa304441cb92cf06fe163403a4707838216361e48111259e2f542f380bb030a06840598a130bea104c8d881190ae616042c193d917f22a04a034397a786104c6b74221a59e39ec1bf4217822206a69678e7b04020dfa088c06d02220dcc1b881a9042e17945988c3919d22af45c780b9147a01a41718397198e5a7464f80990d364dea10bc1a902220dc41b98b3119c633a455e8b8f027e085c05c8a3c842f1654034923d235506a605c8111035216341b8806d0fa206a411095d1083a04442c6859b06e20dcc036892d00d21fe410b8b2d166619f4171870716425dec9db421792ee085c67547f995f2085c61a4221822206a42c6837100da08843e8cad3168a04fc9e88b92844304440d4858d0bca01b4496893d04422c9459690b127da22cc8ec89ef163508861b8813f12ee08840638ceb0cfa0b8ca5c884d2d66526210bc13f2cda1f443fc80690cfa0b8ca5c8217067212a249ecc2915f230d43a9975e925b17dcb95458d86e617dc48d41a98b1a04441b8806d07f606a442bca73164d06a60d489c3165a2b4c8d58a0d10fe159c8f841a9827e06a442b80e581ca32ca42bc13f27a229048d5887f25e659b45c941a993f62d140d48c348b1b04441b9806d13662adc5428a531572157c56041a9acda4bd48d541118172215c60188570b1a04440369549125a24f40d483e196620e3c67641a993f230cc57b8c3b07c24c940d487cb18424c6cbbd8c14927b2a0c528838f157d24b642b8b3100da044442b8abd19c630e451e946b240e21ec8d48cb490af02e4088806d10ae24b449e8ae50bee010c5748bc6927b17dc522804314e124b642b8ae500da215c5ff89eb17f62f4c2af8c0490af16340368857127a05044968af929ee2cca496c59d0bce01b46b4892d187924f60888a53022201b4ad2485790ae2c9c42b806d152d215e49e858d0bce2aac4e18b2d235656ac43f885716252aae2f3806d2ace27ec61a91ab2b5621fc42b8c16927b04440368ab714a6164c4d98ab9127a2a122c6cbd502230f242c697192bf24ad409a88c10222195c05d94530b6b592c8ef458d86ee0f2403685b50bca35bc209841d064202e4555858d18060c545c78a3d19d254e4171908886434b74ab283208b1b2abc9c88ae517ea30142c69010955f2ab48588b2529ea2cca556c145188e53dc66e4aab98721d645e98b4513f630d457c8c29187a0b8c3a983e1216916d655580b90b692aae0368c2f19c62fec5938c4719a116d61bb8aab0b6a300c5988e97147a24f467445b5955a517c70e8b3d17ea17742da4aad8eca559c4e190b1165a2c942888c82955701b461c806d17a60ddc0368765168a27ec5068c34954f230480b4a999eba1c0c7af46779d3219da53cd07121cd28362c9867d270252324bbd455027e48723bdd0b521560e1c84645b588ea1d9453c8bfe87d328344bb8d9d042a3b921e1ce7504163a1a0a7c3e9029e3b0c9c4406d87860f9c12a83af2b460bbc922806d0b6a062c05c81a11cae046c05d85cf28a23acc1b9835306aa0d443bd90dd058a016c8f94a8d96ca2994498d1d316f117f65538abe87d3053c6e782031bb5053e6fa8ec31fa101b61e1806d07d211e40a792950176218a036c5fd031616d41e183e7248a172c12a82ef1cae24c42e780b915320dcc49f835306320d441aa8a4f058a02ecb9c877b00b62a3492591ff133e10943ca871300da26fc58c96b7161901b609f8c0b00da010c3b1939319012a361f3825512622a641e195a303160c641b990dc94bb2a1c593499f970a2b322fec3c307ce095472b89312b461e0c2fe92cf151917f61f383c304aa568c05c8e570b9e24c417785cb248a062c2da8a9906e624fc1a9831906a20d5416280bb10f217f43bd80e7084a43743ca87130e2e5ddc4cf8a5d1b5e4f3c4ea499fa7a6141c27f8a1a8ef7095416280a12b46172c0118aad133e1874918829a8bfb0f0c12a82ef07ce2a6405d893106a20b14050893f0daa0c641b98e570ef649145528ac111fe17f401180e715552ab612a8ccd058a1b9c0754a9987ce0f0c12a95a31cae1e0c4988a8da336558a53fc5df14fd2476b85891c94ff141ca5d4a798b26517c99a406d813201b49608db114eb082c6cf4977941a08441078db0909b21347c645b5868216d41e1897706e2062ca3095b08b6b) (ReplayFast.packedGroup 6 0x86124919f0481007eb6b92ca803301b406a801903021f7200cc3bf285100464cc80bd086200444be88eb2bf24f642f38b9f11fe167c4c7881d235225b44c8887f0ace21dc42192f308ee46da008cb290032007c0088999017a017c21895f927b2179c5cf857301b2262c04288ef121210bc486401f817a0c0402f4019817a2e7c30e8011133202f4312879d27b2167c03f86930a6625b4bb489948023004405e8b9f131d004605e93d90b3e25b40088fc712f9004605e93d90b3e25b421895f911fe26640088021003e006443d887f046e251c96796ad11a224841b889a12a5e361c4a94237817a4f642cf896d086257e447f857300be0044010801f003256ec47580d92d5a05fc4d040bd879e02f411b948e817b02f430e805f22ca25b41e7897d086226644c48a3913290f3e4d780bc846f187431586c9017a014402f8431002210d400f917118da14548e591651f5a0abc15d8559046e2aea05ec3cf12be263c1e78011003e26244a0879d132a17ec3658f3113720bb405e49b9931e25f44a089951d2e570443f887713322484b7793ec8d9702e436545fb933226e402f843505ca23aca0485fb134125064be8989131e017c21a894112da5bbc4bc49b98bba26221e7c98f137226244cc805f12fa0f3c28b895912d90f3e1e7805e9373262403687950d9626e22fdc96d2dde17ea365c9950c561874365805f08625a1c4be917b0a0a10e48c3851912d926e603696cc935f017c28d83ce93172ecc4c542f185e203524d1c46d1c21261613b8fd089a7134c9c547d18fa22eac82c826f219925de431947092b73ccc4a5cf47065e3d524a1c0e50c0120764c7850712f911a61fc80f71e450f3e3738fac872b002c7b08f0b26c63c8218ac3cf08d20c54412882d103a4b7c1ca85fe927b03bc07a8d66926748949d5492d8b6e520a48dd677235923b62c9953691bf046ca8a413787e204dc95847bb8b1217743dd85fe89c316242ee85ff10fe4bcc9ca40d789c2035c057805f1526500c29388ec91670f440a29282915b1e041de92a8909b039496643958b5e16b41ca484589f61654b499304907f01acae4850d1089200659595908ffb03942ff47f9904a20b442792df2c5d1ae616886b90e0d1f465d5826704ea420a3e2c483092616123d4cd0d0f52404c1378fbc8f5309ac13b90828f1304d4abd4749a08a081470d46fd8dfa42ec86186f321891bf63a486fd0dee43223a4c9a321791c1e4c286fb0e02463235cc6f90e064612276c95b09d916d67118e5b0e5e3fba2c6c26f1c8915a62c984f910aa4c12269c78904ce490a23ac3331db50ffe776971b04ca3c6a1e4c41d07920fbe1f7827104ee3caa1f7ced704ea3b9a1f0cf1f042a369a1e4d19909510e6e45a922a873345fc4eb43498ea62e3a067c0db019d06ae22781aa80db02e40364305873232ca180c5191f4d01fe03f8a0f142a41ac51a42ef89a65992110c5a10fe256dc9ba8e76838316b49be407f944601fa088c67f193d032e1a48cec80ff22b464b8503195901f605d90e480db01b41e4822080db0bbc0368c03019601b42fb8ae500862faa036c2ef00da01f46af83e080fb01f403680cb107e17942fb876500fe04444bd81c107362ccc58988b10f524af409195631d45070602195ab19090446036883f0bca17dcb4e897b0382357c0888af88383010c65b8a91194d01fe49680ca80fb0f2406580b300da20fc0e08997133233a455e80bb0b4a4a4c83984e92dc232d40318cd9060201fc0a5807d193e58445c7867f02464a7a180d2a506090706065806d107e07045968a5316365b845928301162642ccb5a41c180da032c2fb8043038217acb708aad18390c164328aa723bd0c0603683c90bca02cc41f969d00fe017c18092a50c3e070c0e387fc860301b405d883f079221940c389ae842f085c95a42ef879201b4177949c81970bbc1e4806d293a0f24180806d083e0f9c0654301838211d4182830119c62fec6688c2f2746339a180c06d07920c04182841f079a0fbc0728e9719da28f461c8c03196a1d9c4f443ef8b260c143ac806d07920c0420f83cd01760c1c0e1955907de0ffc6028bd317ea17744f48bea87ff0c1473d83fe8aa330a460e8959182d0ffe2c983ff2ace2ccc85987c51d450ffe57c951318790fbe47583ef07fd11d60e083c900da22721ffc9fb146628f44e18c4713d50f8661c83e118050e5e37e90a4860f144c96e830a80fb01f47fd422180da5d220e0c06d1abd06a628381198bbe11d2072c5df0bba32aa03ac1291aad01b60d4968d0792039418381a9030a17d4036822106820ddc03a85e70342237c08c83970382048c9678413109a46c4b04813d11d2252c4c6439793662b0455e8a85156e2a943b186b882330f240d482210682179c0c280e5060e17d403688df03424b3c19083cd084a582408c88c12a29088611081a9817206a21c7c38f15f106a60d480e500da0e5c1b8837700ea032e0658af914a6044457240cb81960e3c3a48ce280eb1e4c03a40cb8bee0e3c1ff8abd19da032c60143ff96225c4a1cbcb8f13aa2d145698b9307be0e5c5c385e52dfe24cc3c988d315190e5ea8981e1167a0dcc532438f987a2a14617817f17a506a605c806d035233b45988c39147a0e3c5378abc871f0dcc1c78c02835306a45998763138603941cb8a531636)) (q (ReplayFast.packedGroup 6 0x44cb2c822b188a1cd202fc201025e0d7418784250e46044c02f965886bb0c3c212806d07920352162c18f061e007c09783e7084a005c03680d5058a1c741e442c580220294100888d1ae605cc03b808d010659bc99d819502de0c7c166866f0dce1b943ef412f861e08040368d11025d063e1e2801e82df00440b68fdc803f005c036816f031e0d741628eab083201b41878201081e053c0b6801e881f0acc15a936b081e117c336862488bf1a649348732881f185c30c8261002607fa162c011002e01b40c7835d061e03540b78419033258043ac819b016a02bc0cf840b04021f4c162840f20ae42046a481770ada117c91786d1097245345d4445f9d220cf4905440facb204346228e9a858b0b14080814e86bb063c10081d4831f080403695df0402063c187842500da0354766835d056e4daa1aec06d01aa3b340528d7904c20ae43b9418f802205bc00b86cd061e080403680d50826063c1ae829b1f8a029457182610d660da459796d90e6a13a408685b5077e154461c435da4d21c340b78413061e080403682c7059631145fe416f861e08040368d11025e01b4100840f2492117c441830f1a2235f4187816f033605d4b6a80772cde10bc1ae445f80da0804688822b02ea066c22f440f80da0804688830f1ac223cc207856b08be05bc21784270e260b1a22fc30f040204beb06812f12e1103e03682011a22103c18788f3002e117cb6c806d094259bc93e830f05920b14385816f05351286008817d2779117e292936b011a1284050902e881f0c3c4798d6100da15bc2c0857f0aea19ac0be88950fa6117a0b7c011002e01b41f387d3033e066c05781752676007c0a3832302f218a43a5856d2ad504be207971702de0234097861f0c4e0714972416f881e05bc30e862b0e521a5e15888f28c570adc089416f8e3a1c8c47982bd022504be008808d00ee103c036810d0c56006c29e8147025e05bc30e87b90d6644420b7c71d11e635f40ff88b70c4647741f3816f0c630c8c4f0462b802201dc99d80a505361c7462281ff11e51896622873284ab095406a461d80da276c06a45fb88c21a5a2dcc3c116ad159e73e8f55067a3b6a294c5291cf9156632891fc8a670f1493444bb805208143f443ff879a01b406a83ff1dda09ac78d4431886201b406a800b068e01b425d8619244512ee1e2926c886b0cd47aa4431aee23e4c20c97711ea110be03683c508290d1e1e2842f068e105cbb8806d24b60352217c06d01aa0d1cbb89234868f0d1c670977100da035493686292c9e0034a70841505f659a220dd6e718390d1ebb8842f086210d420d8346886b01b45e4443180da035420b9234885f10c4217806d082e5dc406a966924da186403685b9082910be03680d52ee212ec21a82a305424834028842e897701b46a68d4b082910d60cd8ebb1d4d10c60368431086911de59686bd163510d60cd8d031a021052218c06d01aa5dc421884350832066c7df88f72bb110d60cd89e08863105c20d8d46885f0becb938965079e3d3220ad20d014a06640cf9084879f10541e7842f09e213ec656442fa78e1056514841509f213f451044159452287c208c51119450f3e65f88e30a0e3292093c00b1efd005e00b812712b90e4e2ca95fe824f18c409388fb07260f3c487843107b226721e7c393024e23ec31893c329a20f34217439383360e4a093c39303360f3c09389872566265a093c127121e04fc1e780171182265c90c808512d6264447441278bce049c4a7839307760f3c31881c5039226741d3894507e605544b4836e824f0f3c20888fb2df2049c487441182b210d44878411082a18c421844358c620f4420a8431a9a210be1c983bb079e4b1c4c34415879e048c09a89872532265a18ac59307b2279a093c3bd0b2a0c544a2815507ee267464e878107a6049a208c3cd07a64f0c48043ed829a0dba199ceed1e8a0ccc7cc43e587da52321e7c98d00a20e4e31881c30c3e07243ab951486cf005c4ae42ed85da0352180cba90c110a6e14d8eb701a9005e00b8301081e106c03681c7038a0d9c86d82c686cf005c1808419083601b406a81c703863a821a3c19b1fb50c06180806d0c6218b430f87570da2005c03680d5038e070c0e48faf1f760cd40cd8e90860312ec00bc06d01aa071c0e48301075e0d9c31681c30c3e0d1c00b83cf07263e547ea826d244e41721b3c3bf129d0c0603680d50c62071c0e181c906ce3adc180841324b2144a180c06d01aa0c041df9245129d0d9e1b3806d01aa18c40e1861f0392105420883010a260efc3ae898d129e5b6c4bf83e511f6243c4ce817f12890d9e31881c30c3e07241a384110a261d7420a95d0868f01b406a862d038e070c30f86d11d6d0c0603680d5038e070c7fc906d1d9a0994208889e802f0c040e381c9075e01b406a81c3001e071400b82fb05ea237448b81cd1fda3e7c1a3893706ce0dcc478809300d2370a180c1c703920ebc03680d50386416c7ea8301039a0bd448b4393879e01b406a83bf072643c420e9130879f01b406a83bf038e0724830841d1f290c060e181c9210d02ce05980d4846f395c06a41818bca0144abd40b98172035206cc82925e6209495e9207271e3f649b740bd8022071ca6f402180220bec03692ad01164a940f68020803f004403b808323be007a02fc06d1889) (q (ReplayFast.packedGroup 6 0x1c1a45ac63b08da1984a1844eb89d60602131c12d0266005c4bb41e784c6079a455c26324f910561318414913f098c8fc435d84c60d72207c26326190356131840e80fb01f406a439b84c60e6a44ad56901a9096e12d80d49127098c688406d80da0352441c263188921be131944890d3098c6b2486184c6381a0ecc26303b121461318aa0861b098c186476b84c61daa10ec2630439212e1318ba2908f307c06a419183220352420d04101a920f695f80d486070c0c06a483384c63aaa418c26325c5207613188aa8aff15fc06a480d84c63f9a400c26326551fa613192668fbf098c44947dd84c6516a262c4c501a91f4e13192228f93203406a47b984c61ee23d6c2632d5d1eae66680d48f2b098cb64478184c6553a3bbc26323691dce13192748ebb098ca70474784c65b8a372c2632cb51b46131921e8d9f543406a46cdac4203522e5c5cb01a91b2e13195d28d8f098caa846c584c6503a34cc263241d1a5e131920c8d03098c8d04297852e03520e8c1d101a9077613181dc85330a6406a4295852a0352140c28101a90a1614280d485170a2c06a428f851e0352149c29301a90a1e14380d4817702ec06a427f84fe035213ec27d01a9096612c80d484af095c06a41d784c6075a33ec6c501a90bce17980d48cf7098c368426184c609820e9c1d301a914d636380d4816302c406a40b7816e0352275c3f508bd035e05a80d682b713ac21c85e10a6a06c48eb8847109653f4430815b0a8d0446a8891070ae6044225cc4b902f110f64318624877f51ec06a438faeb61e721bbc01706510dce687837304ce09946a743739ada09ac6a14371a0663804894912b044644b204dc2350466086c1a0809b04c622d47af8da90a7e3d6c21e88330fda222c77b409b845a0ddc1a083710136104c0e1826317460efc1b9838e8137098c49982630136468493e87d084a31fb412843ef833a5e1209bc3ef1ec23b741398f208023004409b466f8022200210bc011042d01f6008807c81c30044070425b8022096a06fc01101bd18ce00887ac843b004410e462b8022501a312c011280518760088d948bdb004498045b5802241422bfc011125515d600890728adb00449f4455180224c7a26ac0110e8d12e6008913c89430044965446780224c4222fc0112c11113e00896f0883700448fd4195802206521d8c0112b210dce0089306868f00449f5432980224a92184c01125610c1600891de85f700448f442c5802227620b1c01123d503360088632804700440114021860a32dc2f682fb019a0c14655858b0a6a0b14b46801f0042329c2278b1b196a2a943b18869076100862f682fb019a0c14655858b0a6a0b14b4685e50bee007c58d85eb196a04fc33d876320221ddc41e88bb24e2008460e846702c6558a010c3050a3a579465a82c505f619ec0668cab00a24ffca4485e50f9201b406a83290836558c1848123068210740108b708613442c88687010d360c2484a432980da5292182c2fb058a5a3406693ff29121f242fb806d01aa1af4280830508720d1c42083290cf622e422780430d9e21bc5904329858a0bec03680d50d7a0c141a388410872140406693ff29121f2400f8373157e0ca4664851d0d9e45ca194c43906522e441a08f4a86e701b406a86bd068e214493184390a0201b406a86bd019a4ffca4487c90d9e21bc66343479092494a182c0cd19b25a3406685f716110bee9ff8c852d1a4ffc58985f700864ffc64f42c58f9233a42fb87c92d1a25ea088c10523dd008603686cf01aa1a6c08882c50042483c7f382d7060a3b22088c11119d21a0464d41118cfa0442010c06d01aa3aa47f382c4803f007c1bb8020803f0bec00f8b8e85f7007c17d802106e62cf217dc011002e0bec03680d508be0d1c02885a527fe544496980b500421a6c3d586cf083a48441624347803e0d1c5c3445f803e0d1c5c282fb00da035402885a527fe544405a80210d361b3c20e921110620b121a3c76526a2005c1b4801f17010c3e876912f2a4244fa17dc0110d9a007c4648017165e2e1c5b88b65170225645c7417dacd648ba010c011061e04b400b92cb068e0c3c09a973d00da05f42b5856d0eb2065c0ce80212a7e48bc368861b1f6500861a382fb083e05f42b7807702960c3c00b8133025a008430e80cf05620182010c01700da0084688434783360c3e00b836900da4ab468887590acd00860578020803f0bec00f41ad84ee37f4102903082df05bc804826b20f505be13b826f1f6d04be8908feb042637fa00fc12f003e10c2097c201003e04bc34d808d27fe01b490f81ad0f2a1094158814e825f0804036812f016a4842097c011035a04bc00b8373003e01b405283e900ee020c086929323be05bc75583a52ef10b161628ff127924292162c2c504e209dc86142c5a01209d47e441ad803e080403695df0d9e0a6a0c7c2671b7904be100806d1a2204bc20f801f040201b40c7829b014a1ee430c86210d2a1a5a0c7c06d003e1b3a097c01f040201b487e8346803f0804187801f035a0dcc989812f07d6109c0c796d90e26066c93681752cde0b2a0c7c06d003e0dcc100830f1a221dba00fc01f061e01b406a82c5031e04bc14d8ecd08261c7438682cb02020fa2207cc4509a90b16100805f80da577a00fc20100da577c0c7801f07ce0b14159805e86bb) (ReplayFast.packedGroup 6 0x2f43d080e90566036c02394dd0f262184122888d254617b64ea84f983d20b6425d850316e112ee5b38ac716c6231452d41e99692140c5a54047897602f406d86e700a221840f484f904e209cc10181f31c12452c07a804b114e00a43fa87b300e611842378047226d13e60f480bd097607cc37380db054202f443080a90a36132402887370f2617b427c8df304ee37aa2f6d0a904ee432227cc2050dde071c41a869f0d420984853818b0b720ce419586890d1a432c8458309117d07a637380db05421e8405e88610976146c94984c90dde13e46df8fcd009619947e887930e3a3f2c35086df106a228410087a51f82323c0f444f98dce036c15087a1017a218425d80e9056e132402886ef09f2370c7fa8209106a1a847f9871d1ff113e613a851b00a217dc0f987371f8a37243c983fd01ea1ec20f9c6ad03e512ee05e87a105420acc28d8051097613e42f68f9f1f3609d47d2871d220d17b602885ed203a09dc812871d204d17b6028827104e640e438e903a89f3408c7d18271206d12ee28d86e7054202f43d080e90566036c02885f70cf21cd44308245111a4a8c2f684f9097611b455a8ac68bdb19e40288245111a4a8c27c84bb08da2d6a27cc679111a09146dd8f9b08e62d0a25dc4bb273a407a25dc271273a40d21b6c27120010c1e1388dc4848709c47ff41f38c9219ea05ec0bd060e1e8415082b301b601b428d929306fa09041218691017650f205ec30704b20a84373851b038e07cc1b687690179116e2b7851b27c502f607382b70566071c28d86e70542096418381f306da02ec05481c7017a106c90941f388b607ca1b6c57f019a1a3439a41f38d1207ca183c25505420acc15b80e70dce071c18384f909761b9c28d85350bda01b41c189ed16160db227cc51b09f21cd23abcd9f1b46080c6ce44f980a2071c05d85e527720c14304849103423f3c27c44bb8a364a4a183c06d04aa03a407b87a105420acc15b80db01ce1b9c28d830724d21cd2183c06d06f6146c93487ad060e1184949939f20563f7c6fc91052126440407a84ba860f0144036837b09221d5c18347ad80a201b41bd864b060d1e8606d94688ed7028402c80228d6300ac45a45db832a0eda2bdccf519e6176227cc57129ad11de1198fd688eb135c35843e38cc64eb20aac15522650e8e2a6875884f709ec4da411fa78a1d1408f802703650cc651d90d71d1909ee13c89c6849b3d5423a8f32844b0d441a782c683cf4a2477641bd8dce214a0a8d00723160cf476541178a6a4c0c2bf40c9826210f2061c2272cb100be02880c304f200bc28884f91379030e0618c5b09fa2812061c51109f2280a017c02f09fa1daa017c051163a09e462d400b805e040c0a88417051e002c14f81b505fe09ea026cee91dc238a46ce82251dc500be147800b0af6054420b829d05420c44377829f054607541dd82d1033e11dc3d6838507460e742ed87bd0fba079c7698edf1ce63ba41268ed91dc2423c71481bd022e1a843328805085a00bc026882703d21fbc3f987f70f42208441186df0192030c1f188b31369079e2bd81d5051e002c14f8151082e1eb41ce85db033e06641d187bd0bb20a7415083110dde0a8c0e681e7066239d47458e250d422e9426480ac83cf0734005829d05420c443778e311e823bcc35092fd1e76079c75a47ad83aa1eb420a8ce10f7b341c67e83311a2d1eb66848d27039a58da0a8c28f001615ec0ea81508af70bd42bd476b80a226fc13c8a048af70a3c2bd800a8bb7342467f83311a31165e1ce883282a30a740a8457b8332067c02885970af611aa2cbc0a5051e01441ce8ce10f5a1a5c2ec82f90f3634f22bdc22d05f213d6028879b178511de150829f03690546147800b0ace14a43a2839d1066338414f81510af6105213dd38308ee09e613d82792df213d213cc2790776234413d827907a20eeca1a9705258e1d3cb8c8cdc89eb09ec13c83bb15ae177c552440180a228da13dc40104f301440328ce2849b09ec13c824d00151006200859709ea0eec2a585db05b20b4c3b58375125a1ef44eb476b80a20fec23546078336159a2edc3fb00a21e6427a859708020eec303854b07f601446768593081211ac416837525be2e4c8d985ff039a33742ed876b1dd91ef618b8cec880310040328c028b2f1ef41dd892d00a2165a464c3830ae215cc6bf44f589ea01444648ab7119201446048ce2919323241dd892d0b2a0fec46e808507f601441dd879908d629042a5838305b20f9479882f919d523761dd88d1925a33b2464c3bb00ca24b455f48b387763242451d22f0ca619ea2cbc065185913d60328c3888030eec200854b09ea29a445985972a8e2a0a2cbc8b3077613d4200854b028a0f5400b94ed258e4a1420185910b5e20b496f860109d2165c1ea8145250a16bc201882d25be18044fd85071839165e1b4874d182513d60a283d5250610042a58051185d100620083bb119229a41ea80172a8e24b49638abf06d2336a200c8c911a20f5420085b7148223241ea88d1080220949038ead017e20b496f83bb09ea16bc2db85972bc2228c6658ceb17ba1e4464348d185b20eec4648a69147923260288a8691831ab433d48bb87a24a4245cc59526f11c1e09080228dfb1d3cb8c90b2885318dc331820d0d09026e036809b08511ae637e86b90dfe)))) (q (q (ReplayFast.packedGroup 6 0x105620a828485d7082c17544a9807a4342250c4a9297d07be31381ee88fb01b436743098e960c221fdc1c50ed50f6e44f827e8767179c3c4436390020a621adc7e905310d363dc806c867f0d54a9141c987e211e417d83b310be0c6c0664083810601dc18281a1025a12820d5c1c90e8a03320adc20b276105161328806822b1954327873081b302f46b780d92632056c52981ab0bca4c845898b1b028a045459240d98356036405e85e526424c640ad8d6f0bee17ac9948c9f196a01ac2818cc3198e146c17c94dd1b5e08fc88c41ab817a4c640ad81a78bee289c4e180431479036606c80bd1ade4c640ad85f70bd5036605e931902b6069c56980bd2632056c6b785e52642069c0d580990bd2014406c831387820bca0d5d31902b6270a0d3c0bd1ade179499093190132069c4ea80bd263217949908a1b00de36e20d3c3d90356069c063952b240e20942df81ab034e02f42f293212632056c6b785f7018e0f6436f91c916c6330c5b741ab817a11f20d3c0bd0bca4c8498c815b1ade01440d381ab07b204fc18989cd16ba0b642604313827e0f6416984072686209441485bb257a4bcc3c5906f0aba46bc50841ab937a0f0406c41a785e602f46b785e526424c6404c8a2f0bd22de20a2c0bd2ba1036652492fa81934ebc251868b08cd02f605e81a70e7e062c2f2805106b502f639f87b3031603242fb80d900861d8c05e93b910ca5b2c0919531164902f606c87630e7e1ecc06485f7017a5a6c2f540bd81b21d8c2fb80c90086069c39f87b300a2270c2f58b250b36167405e83c1028a0f341f8831315ca233419681412481051617991db0f0630040d5814486270f341f8898315c906ae00b818b23b651443c181d2828b0fec1c190e315a502f600b83fb26be2b941f891db075e1e0c1898c01024602f441484092dee0b7c0e98ad2817b204c9799525067e0574a7286790396018c56982f90179036639f83fb0f66069c3de8145035601442fb8a3d0bd6336409f859d01b20df4601876707b637641b1834d11b25bd464f92f3065a077c16882df02ba2e3c03194da81b3005c1ec83f123b61e0c6008123097e03645c796f703a506ae1ec85f7147a17ac2c79395025212fc06c840711861f2c5c796f705a2300c3c781eb07e21b543d541458f7a069c39f818b00a2169494993b910ca5b2c38b851b0e5e04cc00b83fb1a6602cc1948d6b0aea24fc1bd81ed059202fc66c83d91806327c6638767028a162c0d541d385e607ac0f790670afe074c14d47bd8e7e1ecc59841a780a2179439f80b50a4e4f8c2b7818b03421b4c05c8c2b0276046c0d38047076e174c7da95eb0e1a134a0d3c5e50e7e062c02881a10a4e1b4c05a8c2b0276046c9f1856b017217c417f87c1034e1ef23e0c3fb139e23241be47bd80a20ebc47c904d2a7e496a3d9d3a709691cfe06b80c90e7e30e43d983bd11751ece0648b310e7f5c142fb804315f11b862e28d548193032439f92931856146c25a929309d232ac58d8a27196a329c1ec904f27ba22c21acc5d114d60534370817702f200cc04b835926711cfe39f80d781ae12d23b9c61f038618b433d8eb68e7f2c6c0648cab0bee0f6465a87cd0bd503269dc80c92d961cfa064c8bd01911cfe58d8cb50bee4ca42f545e985be01a46fa44bf87b20b7c06c8406896b12d4064818102464ee464f8c95190a49cc65044b58192060409184b51466289c51e9273148112d60c0803b096a03240c0803b02464ee42f487730eb21cfc05f84bf2a3a2b0455295050ec65d1a3b9cabd196a1ecc66c44bf99562acc28184be8e7f005c0c297412a9a18922a3c5510c4903260ad818100764ee436987230e5e005c0648051016602943b9829a896b51c4096801710c5056e0c081230bca5744305860d2c4615cc27491ef017e056c51984b5156612fe03587c0896b57440ad93b91929056e0ad84b5277232142f0818102465d5c9dc8ca0896b17940c0803b2772588c2f495d1088a12d440785e52c46542c55244b5944e1794305857323de02fc0c095170246151c42e884f115e28ba0adc18100761794305857323de21bc05f93b92c4617a430684e90b0e545cae88123096a1fbc3de8a25136228b447288e70872056c3e784bf11364fcc39f88888fdf4ee464f47bd8f7a542c55147bd8a8e217442788af15521ece0358dac896b28cc5588c93195612d465d47ad802e117a3d0cddd1b7d07be311861705f207ba183c3071bd91e4e3929106897712ec5a4476994ca24c4569473787821c564ff8a8889bb2d7c26e8fb104ee418a26ec26b04de3f92184c3ad0d6909062e191a2843b3fdc7938e3b01de36ba0d6c9c501a628fa06acf271e5612f479240478a361b9c02389aa817b4d741be824a815357d472980a9035a240a054c1ad1b81011e28d82b305421e849498047017a02a41008383205902f62f296fe81531b9c06d82a10f4202f42f2873710c21c54023851b1b5e4a4c07482b3056e02a402881c701aa1a243468241043a1da426e84df0d2e0c241be47698bca175466740d58a364a4c2fb89cb01aa26d402189d28e2b17c438a8c6d0b9a174c3ee40d58a364a4c02885f7149245fc06a8fc507b2010c5aa4737808e146c94982a1017a1e8407482b301b617dc47a8861048a4a8c6d789d50dbf29244e58043284d011e28d92930542) (q (ReplayFast.packedGroup 6 0x3ff4898827722d513ce17e82f906f613ca233c1c52cba119a279c72500160bcc17c81d7098e1362276c3c128d912ce00582fd05f20e04259872521fe0bcc17c82fd0702075c25984c70e4a41941358fea898f230417944b385f20bcc00581d70941072e83f82131bd105be13b816f053a1d2410982071bad05be13b826b039605bc1098de68847002c3d482f288130a7c15081b6841b0834769440585fe0bf417c83bb138d0fde34b883a83d307a44e343b987ae0f5456a41078d3200fc3ae84dc80eb13b403a40ff8a0e03fc3e188810f2101d604c87151b5d00662ee80748017006402882f305fa0be41dc800b039a2d445aa8b5927362d3a005c10700150fb68078fab041a373a1ddc92916a10ee617c82fd05e6006408383b900a21e641dd8fea87730bf417c83832e320be417e82f307060dec1f683cb2bf2195c09a85e703160fc46a8949b07710fb617c82fd070604d414e829f05f20bf417983830b420f2c600839d0e820dec1f68382877707345ab427b80a21e6200cc10705e600640e6800b8336002c77387251dd909e617e82f90705041e17c81d48033014400c82f9170d006600c82ab020e4f0c17f82f913aa0be400c810701d202fc17982d128565bdc9618279080a180a13cc4fb16d1041e00c80bf04f20bfc17e82f905a209eca158ac880330be417f810707ee00640da827907760b44204882d25be1e4456444058b2a164c53143f785f22e4a083c2f905fe0eec16882ad096613cc1fb91d1098e108c2028b3f020e13ec5b3935b16f513ce13c82f915a9131ea388a6689670ab417c82ff04f20eec1688019080a13a428684fb0a0e2b4ca3883f5098e16542fc8cb90965131e36f83f7167110161e683bb05a2131c2028825105a4af496f86010c0616b45da44c7879a0be413c83bb15aa51c454a8a66884700644eb44218fbe0b3a16ed0550426081c6e9415583720b740aa440d80da014443485e50e7d089e01e822688030a8c3d443df98d230342068b0687bb312c1de8c1687a71acc353829a8727272456380c716b90786027802281bb43e418240198032078495780dd1385078600c83c513d6282c20081e107760e9c4d941e18032037497389c281bb00641e28279141500661dd81e113f600640c1942913d500660f089eb138627ec06e801913f64be44d9401980320f2a06ec9fb25f226cc03689fb26fe233c96f83bb285216bc1ee81e10802005c0a4947101d2038c06e832916760e4c516960714310e4e05f8401098e13cc50d41e193f6078451983df08020e4c9cd8a08872707845198cf7080107861ef840107760784b6f8421141226c41e983930bbe2892210d705141507861ef816703c226ecb8289c083c3100413c8a090b2650340f088cb135221dc978971887bf100496789fb13860f7c51e965503c228cc9a689b288275ebc1454363845a20e4145435d883a1cf21adc0b300450d26185811b0a25089e0ee806c831f128c6b1890b08b20ec200fc7f32a7e01b400f819b2372007c1b1818f033a065c0cd953f00da104c21086ad0b76040408687cb0e1a19ec1668651044e0d741a8951483fb00ec0368fa1004200320c7c01f033601b40c784251ece35e43d9418f831e007c01d819b2a7e1ee4356801700da4e9433d87230ca2044c46f80ce831f007c0cd803b00da1d741ca417d8f4209c40c7401f82fa49a41e286ad2a7e01b4207867b0ca20d6c211836302fa49a41e286ad00da19ec32884850682194c32493a5081e220c6bc81c72a7e4d24212870d0e46007c43481fd059a0d440ff41fd80da071c1a083c52692007c25182b3111a204cacb8607101e366c1a481fc902701b40068324901f3674a0d81fc8c0f3bac79782711ec90dfe2838b86803f02d400f8113019e0c641bf442386c605f493483c50d5a01b433d8651090a0d049d288831af2218408095632be64d2438682cd07ff0d44b2c435b8342480474a417d80da0ffca9f8fb90332067c5cd817d06b50ffe1b183ff2a7e10640f343ff86c601b424283410d6e3ee20c7c18f1b7d0d8e03693a506c60ffc20e84231af2107a211c3ff084354fc3dc43ff87fe108493443ffaa7e0d8c1ff842286c70d8ca9f86068f731074407806d072b1ee41ca480f901e10641b18606901f107491a806c8f9f1f3c7af46f79a62341c13b8d228d631bdc358407f89d20f3c8f6807e883b1fcc20e47cd9e223d741358ee2883b1f3420e48079dc63dfc13b8f5c900b15bc2b9806089433b6c7a882771e8d107620e82d100da3b6c25082771ea11fde87a911504ee3f822c6ce4d1c9209dc2c6426f9b7a09bc6e4458d8b1a39323facf1904d63baa3f9c2fd2e191fbe328912e8f9f3c4c13586b71dc91f3617a805e8f974e94036445f88be06020b7c16f20d11f0620793848f7b1ab432a867a80371ab41a6400d8036003495347b989a61ece3d9827104ce54fc76a47b39e0a09aca9f8ed68ed71dac766478f807e57e23c5c033007605d2026c04d1dcd1e266d0826b1b391daea9f87d08e7f0c140d046df87ae101c412882d257a4b7caa592ba83df07bc17d46cf9ece3e4c13b8eec8d1702b4acd829a8c67005c31945e98542505a2ddc1a100761d72240c6ad0901163e2ef951a8b175df4203455d90d24e7a260c13f07b2101c9a18825105216ec95e92f32f1a1e2a25fc6f71169) (ReplayFast.packedGroup 6 0x32608a8075009a017439387110e4201c4054800b05fe0bcc17e82f90c3e18d4328865310d2579c877816f01920d4405081cb065216e40a88e0b22a2079481d416f894604bc88c85b92302028a08ac07500160bf417c811480bb01d400582fd05f2017408ac4b30c36194416e405d80ea017400587ef022a013400b819705f2053402e800b0022227208ac075009a053402e803300160bfc1798017061619440b48869001a0c14008921480bb0bcc3ef80750e2201c4026800b02da0174a7d80c9869e0d441674075884601c6026815900160bfc17982fd05f2071c151829f05420a740528075022a05bc395872d00ba053406485ad00e2193401f844b039a0c141948023032609ac090831d07ed09ae6779636839b5b3c030866b2e2105be08a8075053a0a8400582ff05e61bbc0b786030d6505be0548740822b013417982ff0eba1e3c0e380a5009a0bcc17f800b053a01d4390872510d20ca439380a905fa0be46b184a3098e19440a88115014616e47014115839a0fb203ac29d053e0a8c17f811505e5013600582f3009a1b3c005804d05fa02a417f8f6705e60be439087110e4e05bc150926904d61d740c5803f0b76128c2e184e3078201d2135c2ff266505be17c82f305fe002c054804d0e421c9c0b78f670f2a21a42ae878904d6128c61b890b007e15e4182844b114509ae17f82f305fa0be439b416f8f9a1f3c7b386530aba1e24251847317c6028a026c2fd009a0be4179800b0e4a0e0c26e404d809a00fc17f9722809b0bfc026972305e6002c083c72513b5013601d804c81472d84a0f8b5a809b0bcc0058725014606842e189db05420a7417c82f305fe002c38c872f0e4a1cac08380630dde138c026930b00b901362518807009a05bc1c98e3482df05bc13b91e28147028c08380630e561c94397871900160bfc17982fd05f21bbc0c5818513b60a7c150829d11561a7c1358a570e7e3d62135c4a3007e4a9a083c2f300161c9405481070e561cbc40389db080a0a7413c91ce820f1cac392800b05fe0bcc17c86ef13b60a8414e81070132118418993cc82df09dc71f8efd07423e1a083cd9d1b5209dc6d940a980160bfc17982fd05f221a425a8153273e05bc39787250e56041c137826b1b5e0a8414e875d008e00fc25184f90152277406c8cb70a062c52137c5f704de291c0348ac51696034c5aa426f8bee036465b85fd00d22b540698b90820f12d42fb810682df0be417f82f302a621a49cf85e5096a002c17e9321220e1c9c28d963302de1634135871501b207a458a426b9bbe09bc13b826b1bcd07a61cc935700de26ca0b7d1070e5a1c9c17982ff0bca4c84ae8948905f2054c434939f00160bf414e85f903d21c5406c839902de346a0f4ce0b04ee38820d6c5710ade4e820a9d2930e5e35ba083c9b30f6203640d68cb6815313a404c81e901525adc27b8c4e815330fc2788c4080bb017417f84b50151017605482ff05e60bf417c8401084212ec02e872b020e0a74204815306f216e49cf8904820f1c9400582f305fa0be41bc84dc80bb12cc02e86510842100430d800b05fa0be41c0810680bb017425d8421080202a400582f305fa0be41bc83c109ba51b414f85e880bb108420080a909e60be42bb85f50966185c2b9858300ba054c30f800b05fe0bcc17e86ef0f524e7c05282a10ada00fc01d86b30c960e0418544f38b0215cc210840109660bfc17e82f90e421c9c329915301320e040978dff0eda2d9225dc42100160bf417c83790f3243fa200c4b305f20bf4179800b080202a2210d3cb015110063cc86550c3e4f2c1c09125030a00f414f82a1014a1872054c0a906930be441c82f285bb0dec08340a985ba12cc30d861700160bfc17982f901521c44328886903fe12a43ae886f059d04564308420815313cc259861b001602a4083c34914c102a600582f301521cbc3d4872f0966195c325800b05fe0bcc37782a1053a218435940c99b0a356413b8d8c815312cc32580a900160bcc17e879908021cc2054c4b30c3e186430b800b05fe0bcc17e82f90be212ec32e8115252621a42ae81ff0bca1e4c26e87f7020e011c0569723113200ec0c5830b0192192c05485ec822b12ec16e81150e3212cc30f861705fe0bcc17c800d28d200f443790210e91045617984b30caa197425d800b022a0a8c892465d89760bf417c9293070112ee25d872f05fa0be46b783788977146c290872f0e5a1c9c259800b05fe0bcc17e82f905a2197432c87a1053a21846b780a909761da44ea465d8a361cb438d872705ba12cc17f82f305f2185c3a4860328d219723a4c8692c661f8216ec29f09e60b743a447a18cb213723a4c00b05e60be441c84dc89b3132c40542dd8966002c17987250caa13620e5d5e705ba0fb413581ca89e70bf417c837a896713cc259872f25261d221c9cd1b1c060e4a3a4c4f30e830bf43cc473f9dbe09dc8b4903d1cca384ca0c915c8e7b00fc3ae40718e7a01c48098e21232a39c4824917b230e03c423784cb040a508a038c2772006401c72780711b9d1cf68a791412272398c0388e0a89e713cc17982f903ae002c3d484b305fa0bfc30195f906f61d6487f94472cf11ace2fc860104ee38847389049231e50548bd4603807e5c8a300d14f229244e481d82231c1517e680790031f56373c11190128b5b))) (q (ReplayFast.packedGroup 6 0x7860cd82611d1e086c3ac812304c20784a9f81e68437048c2a582610bce086c2ab8eef03cd086e2a5800b04c220041e341e183c2152a0f8d46f1f8d0786130800b078d067e1608f02823f01b40058261078e54fc08f8f56804f09847ab877f004e01b408fc417023d009e013810b0efe02e408fc00b04c200b678d81e11dd9009e016821b023e09ac1c18355033e09843bf8eed00163c6c3a280270066066c11c8f3104ca152c0f8426b84c21dfc016821b023e3bb40058f1b06f25b0c11c854b03c30994798411f84c21dfc0cd8bc2805f00cc05081e0805b086c3bf819b04c200b408f8bc2805b00b41bd816b02e61dfc019819b04c23bb45e18d3b1a7a0d441aa90f91e06161404b8461091211542438f8d2c663e14721802f074100b610d877f0336002c1308201047208fc1ba8f1b1e623e347478eed178600b413293db2d860a643f18385110a3e4a10dc26103361dfc0f341e9a46649920f2c2e90eb50756119923683330aec15c81b680270e048c8918f0dea431a005c28503ca07540cd8013001606640f281e9073a13d20f4c413002507961e5819996da004e0cd8199002607541e54199af5e004c0cc83ca802714cc0094199873a0d22009c3c524da1864ba187d30026165c0f4401384c2066c1e2926d0c525d0c30c87d303ca109c0cc95db03d2004c1a882cd11c210c20f2c40b07d607920eac19b066609fc777839d03aa1854a9f826f05fa11dc10d826a866709841ce833287035b1c86686f10dfe433a020c04117e50dbe30f862d0d920172010c02100ad0d6698c800c86830f0462f8c5513ee312a0fec3c118d10146059844f010d008603680210fa6006c00f80510d9d008600d806d03fa212c010880d06820144bae402183fa005c010803d081907f600d95d10bca186c028962304f61d640fe8e94869b449c19d8ebe869309845e1432784c23d5a17cc2f91dbd0c8e8c391830dfe430218ec31d1c1e4554238915a863b0c74706847322ad0c7623789a28627071c3b943119dfa09d477842ff99e20fbc6838d1304e2348a13bc01b0f39089e4b1869683af18640eb417b82f61c041cb417ba2761bfc85140cf865e3cba00dc41d04c201b417f801b003e04dc01e80a5019e107c1a6861903b9033e01e806d044e19649d583410c7d006e20e806d04c2006c363831280370c4417f841d04c2006c13b953f2a29006e052801b083e065c01d81c700da04dc777880d0e8e0d0410d95b50262113c40282bb019e05ea00dc06d00360d34340813686231074036826106220c4e00f813686230bfc20e806d04c211dc03680a5083e0d3430c803303b90bfe036841d04c20e5213bd53f003e09da13dd2010342046c86e427784c201b41e4841d04c20a6c13b83a5083d09de20e8261053601b4455862912ce0c8a130c19b04f61064130953f0ace569c294426184f6106420e806d04c2159c29492352cd21d14b27853d085d0986bd7826f04c2496a11ed0af047a1bfc37a9162847b08f48b0426b84d63a1c73a8d9904463a0a135c27705fe0cd4780826b1b6d0bfe6d28ef304463ce217ecf3f1d120cd47c842f99d020cf47b741f18e8a1d640f88bcf0b3e0252179c59525ed0b76351815a84f34d1c62842779f160cd479e426f9e6610d473e401399c2029400985972bb610541a78351288a17cc46d426b84463de2130c39d07b5012e025847100561ebc039423d8df245a210bd64915850706ac685af0381037e06f862483d3066c198401380260054aee826083cb2e5431841cd869e58f20e5c04d0f39064e1e08c7482df3d6c7b18da91ebe3c844528e3482cf14bc1e78f8482a7106c1b740dd809a0c4202bcd6f25260144bad89230a4e054c391851b2d96017402b819301ba1d640b7946900a2144c6c0816681bb16942f280510be20684b6a948702ea1e2c06e419380a25d6c0a98d6f25261c8c02e80570b4a17942f8878b03260684b6a948701ba05d20c9c05112465b2c3ac816f1eca5d6c0a9816f12465b2c3ac8f2f25265d6c02881531ade1c8c02e80570e2e05bc49196cb0eb21e2c2d281cb0166064c2ba41cb84ea3e420c9cd6b065101760e181c70535015e49196cb00ae1d640b7805d032604b401a8db683274a4cbad8527124616942f280510be20d640d0405daeb6248cb659489252635bc394875902de064c02e8f7883275d6c4918c4b01b2328202bd75b252635bc38b81530a4e014402b818b10ca04cc096817bad4e24fc8b7405d88e23e2a02bc17b02de248cb6587591a6a4a4cbad8527096a091c2f892932eb6146c4918527096a03dc2d2823d06ea01740b796cb0eb235bc38b815300a2036416682c700ae0d540c983d10ef60b7c56a4193a6ca30ea0bdc9232d961d647b7816faeb6248cb6592930a4e12d42fb91452166036465b93710086336a0b3c5e500a217c414d8197015a0c242ec4151a5724b52004c5e7001204e4043411581c2469c0114107ae3257e410b977e810f021c0d0404d86920132064c71501b20e640f48a1d00d22a72054c0e12041028e0c285b480eb00f443740718b4e128c25385790fb90136179800b00e2041c026405d82ce27f4309404d8192045403a804d029a017439387210152002c17f82f305f200340a8817b1ac6128c0979119014610141e08e0282a319ec207974321de0c9c900834f2d11) (q (ReplayFast.packedGroup 6 0x6c02b8aa481c304cc09680b301c2469c194406d92f20cec9f8405f84ca093200fc00d0135006e00d805f00da007c0cd409b81360984139841284c30c9cbba409b87020c9c866405f8136017a113c6b704c1026e11383e700360bd404d422780360bd41a44005800a089a309c0051c090bfe00282fe8c0f001454c417b800a05ea189c00506250dbe002836e80a300140284009800a00220c7c005031d1806002860080bb001402e4603800a181a0bec00502f90f4e00283d2810f00140434151800a05422fcc005100d17b600286f6839300140e444a1800a12822f4c0050d15176e0028b9c8b7700142dd41d3800a074a2e5c0050dc116f600285da8137001404d4371800a0dc22d7c0052301064600281908b5b00144ad45a9800a4b42008c00500211696002866e876700141d94321800a0c822cbc005112916460028bb08b1b001442f44a9800a12a22c1c0051cb515de00291428ae300149eb4567800a4e2a2aec00525b5155e002883c8a9700143224533800a413228fc005225d144e00291e089f3001487644f5800a2272279c00510cd13760028adc89a7001443544c7800a284a262c005098912ee00287b6896b00142d44433800a10ca259c005139d11e600284788913001449f4485800a437223ec00521d110ee0028cf0886b001423e4431800a172a217c00520a5109e0028fc4884b0014ad14423800a53ea1d8c0050761108600292b6883f001495a4163800a058a20ec00521e510660029138882f00147ad4415800a3d8a209c0051ff110360028edc8537001414d440b800a39fa204c0051a4510160028d24876b00141da4401800a43da1fbc0051ec90fb60028ef687d7001481443db800a3c821e5c0051b510f260028f46876f00141db43af800a0eba1e2c0051e150e860028e34873b0014848439b800a37da1ccc00522810e5e00290fe872b00147054393800a398a1c0c00521590dce002913086930014212427384e609aa1a0c0050ed50cce569806914a5075e0eb88aa864f09d44c24325800a476a10bca01168e085a18dc0051eb90c3e00287cc86033f3c17ec0052a290776002839482df00147b34169800a0d5c1af8168829f00141bd830e8003198c3f387a500024f6a006c00503e605bc0068ecd003e0c0498c814f0e720bf415c86e723ea0014970962c829f0014180816f001a3b3400f82eb064e04140a785b903b90c060028ecd24d205bc006801f26661d740a7803f00760c0432884851d2a0e9412fc31104be2d3a188c00525c10c2e25a9398860300144608ecc83e700140f98ecc85fb0014180914082df00140068ecd24d21ab40e380a5003e05bc324866d019a0bf418d874506f60c44185416f800a3b3415982b50e720bac193832502dd0c9e9ce85250e790c960028ecd056a1ce417582b3064a427c002800d1aa6007c35d96dd1aee3f441188df5042616e2192c2712006373c8079015114a393a006c0051d9a0c9c38f800d048a0bae0868860801b001476686ad05d607ac33d861b064a009c0064327800a3b3405286ad05d60c44ad78327056a1ce411481ab06150c9e0028ecd1182347c0138860862300ec95380270cf50bae00282ea8603541c86042fd800a1b2c175d0ef04ca3a7a174c0f305d5069e25a81a6853300142de41a1800a0682083c005020d0a5619496d6851f006c3cb4285924a3f8a13fc22d01ba0a2a13dc63b087509be36882808357192c0d5426b800a3d82132c0050d8e09946a083730fd21aa435583ee84cb1ab43f441dd800a1c8c387871f021a05be89c90ad1cc645248a888a51c15020e0cb8300804f01340b781dd000a186405c88ab031602bc0138651003e020c28f959b1aa643bc18483a5103e4b8400291450c0d020e0028017004e186405c88ab015e062c32886490c361ce415d86e70226566c6a990ef0612207c132819d010609ea132c0270ca2079a0eec027024b047c05c4027800a02e430c88ab26321954327865b10720494013873b0e661e7c274810d020a0ad4132860103fa0f041a08c7118aa312c62f833b0b22216c9f9416f800a1dac05c4079800a1e647664073800a3d7a025c005007a18fc1008eef0c2a5ebca9f81c3072a02940398f5f1eb63d840b78f5d00f212f4011804b08ee1edc4a5811b1e69012e0028f5d01da044c6d482bb0566012c3588efe82df00147ad8f5f01da0414086816f1b520ad40258ef680e7001401e81dd072a02943a3953f2f5e09ac30d863f04023bbc30a81c301da09bc7928f291e5609fc082810d1c5e368c0c680490056088c0398ef10f6a0ad443a87851e5909fe03c8023065e0cec78e827f1cf109be002803d03ba0e5405287472a7e5ebc135861b0c7e08047778615038609d47bb8f8704de01e4011832f06763cfc744827f8632466a137c27501da04140868e3f1b66012c4528311056a3e3a135c0051eca3e4413a8f2e84cb00140e185e707620e6c0f6880484c30014269421b800a3ee20f0c0050fa1032e0658b32833700143674137800a013409b411f800a04da033c00513b5009e28f96c0801714242838cde800b047c0cd821b052a086c14782611dda009c0058261000a3c6a013c2611e610016193821b04ca0a640f0802704c236e45e180672d860d141a88f031f26190cb0f87e30ff60014b2b426584c2066c0f3421b8796) (ReplayFast.packedGroup 6 0x282a254c01b18b9117600d8c5888b7006c630443b80362d32211c01b15fd108600d8bd88817006c62d43f9803631aa1fbc01b17b50f7e00d8c62874b006c62f4383803631d21bec01b18d10d6600d8c7886a7006c62a434780362d4a19ec01b15890c7e00d8b4e85ff006c5aa42f980362d5a166c01b16b10a2600d8a8a84bf006c547425b80362962125c01b168108b600d8382843f006c4b0420d803631f20f9c01b1605076e00d8b00835b006c583416980360fe20b1c01b18f5032e00d8c6e8193006c6064057809a015c28d80952019015e327803d00ae1a4491c4057808e1b9c02681c300ae0b2410f834680af011c373851b038600f4054864f01d2036c43786d3030e076c344821f00ae070c0b1831f04b5015e3738047009a0b1c1e6801b00ae17dc06485f701b2032a04ac51b012a1c7438581ac812b02540b441ad8c1e18342b78ad882d30134a6e40c980360f7c52340958e1a1c9404a92a30a364e74064804702d2504435585e5199d032604a870d0e4a146c14b81f30142083422d84df0ba602ec369822d019206b42bf80e70eb218ba064c09501721c9414b801b00ae4a8c120824b0192369a120c01b06f908b628d870d08b60a2426f420d838a56e4446891e83e7146c38689aa812b006c28d8033041a1c3411681f300ae02520f9c20d0e1a07cc29a851b0da645920f9c51b045a00cc0f9886f26b508b608089aa841b083428d861f0a6a0d6401789e52bca07ca04ac095287a1174272420d8a360834080860f04821832106c51b243645940f9829329b907ce94986c4829f57c4109820c826f1c740f9409180361e62038c22d1dde097c77780ad004e0bf406181970122053c03840ad9a12101419c8d3680e3009c05687dd0a4a01c2048cfcf0c520242056ceef273a04da038ceef0186147c17e833f004e01c49008fcf23360d3c1a980ad04bf14dc6b185ec815b02b42e4814f875a228c03340ad864a02b4026843a815b0fbc3ee87c5015a01349fd40719dde0bf43a586290a76147c0388915012322ac02681dc80e3006c0138017029e0df434880910e9a01c2116c0271dde47940e6c1a10846061c0c5921480a3179c02841558bce0674a9f84230ab2030e06183f7081a0cf420540c381863bac19d8e7281870ce419b8e8c804f006c2f385e50b86009c06181550d764e9438887270e4a138c0b783c103fa31c462a951918bd055600d80270bca0554bd7804d039905560ce84bb004e0554026801b0bca07363ce819a82ab08b441c40c3804e030c08180748187030c01382a100cd030e00d80270bce4e94207953f05421c949c2816f033a358c0fe87f50672506a013c01b0bce17142e181dd0096103ca9f8027270a180c15b82ff24d2108417c914504ca42ca025c1dd023e012ca34402783ba179c2e385c50b864e94356840f2a7e19ec441938505fa147c17f9269074a05540e680270e1a1c8c166811306a2030a0e6c01b24d20bf41d280a50a3e1ab433d86490ca6103c9d292a7266612a41f4935d039a1c3412f452b80361a0a289c04d2749032600d80c889a30234042416982d21246251808487cb3e347c2846d1ef50f760488084817b006c05e43498b5e1c8c3094347adb21244336864f01990c5e05980bb22f206ce05f8340835f4c9c9f3416182c2534a042c085194106461e888b88223164c1de83e4810b0c5c0c8831702220d2400d83170bca015c8758a9b193e02148a388c5035e2c4a042c01b12d602141a38b12835f04444b584ea8223006c18b84d107ba17c42f290eb0f2e182c2b585730a26061408891ef036614b47f481af229a1e1c34992310a560b4464f96eb182d14ae00d87970026326a289c3dd0bee327c589804319090f7600d83dd0036144c268c317032303640c88c9e898301a4260442f878209aa18bc01b189506f609181a0832306f40c883172f0e2c4a0c8c643037a064400d94710dde1e6c07486ef1932322c2988fd2837b190c2179705193206140c884d114f627c417291ab08ca21ec5e293b31d3a02fc0de44d189a24d5405f960f0ad2322a268c6ef0b262f9c8a386de885f006c0428b1300361e640c28f571a160df20c8c1912e0a305a0c8c19119350d2664c8c9b193e1344589842f228e0d22268c763002e32642688be707ae206c50d85a5190a375464a44d1993249dc760935514362a6c05f91ab10f63a740dec8551915064600d87990c7618c4650819117ce4d54760960f153602fc3b18c991436322c42284fb0daa5a8c026887f10ee5b9433c84d08323006c64c8631143632844b587990c760f5c66984070b7e0b4416c8b6507ea09540c881bd0a560c0a321c065162518ee5898065193d18c664f93a700360214589461d81760d6a279c01b0a2502f605e8796885f006c04244198e3a1c7c20c417d8e464e920b4c4f3085e11cc0be861281a3062c068405f82d20d7c1ab805e800718f491f888f11221fec3f2964300064f6a30ac35124a207fa20cc419072a11bc1cc41cd8036073462642dd9f223c647978f0105ba3e2a2dbc2872cde0b221a0c1850c3907be1828706801b0d043de800c83230fd412a81ef0321104e0c5816284f3006c13c85070e090f9e5598b2525b230a21bcc01b18e10d261ec85b7080d0c9e05980e90176189217ac01b06f109ceaba878484cb0f640328cec84c3))))) (q (q (q (ReplayFast.packedGroup 6 0xb2402f82ca80f321a4050830b00f10d86100829b0d560f4c3169753274a33ec05980bb063a0d2416383710b6e35ac9cf8539005e121c2d3830506c20a521b8c2010c4249bc44643498c5a1aa435581f707f60c1429e834782aa176218ec07d01760b24165896503ee0d7c01081ef02bf024c0af429f9efe3e0437a8f26833315b40cc428584ee026a136c18b076d086670d846f22ed084e18e8490827717749fa40f1a16e11c485d407587b60f2c10a80728037006c1364067804204ea00dc28500ea019c4b784df021e006c06e8219042603c4135426d80ea019c142896f09be043c00d839a84470c140d040a7814e11d2078c401083a088c1f5406780ce01d414e826c80cf019c13683cb01e24e9403a816f039603c403a828509be043c14f837104d605bc0e3860508be0d1c2dd818b0c1d0d1e14286bd068d03c6142834900621802033c07500ce037411d839b00ea019c13680dd04760a840788273094103c607881a680cf019c03a426d84261034135826d07890d2614280750e4e1c8426f4347882e01cc4db83ec861b013427940f1863603c41d04285807e0a143ae82130acd0a1603a804d007e0a14222816f27fe09da142c075021e1b4c279406785ee019a109c51300eb012c1098d630a6e4e7401f93a506260a1403a890b0e3a1a44368801e80eb012c109939d0a4a01d2142c653089615e422c83051145089e25280848427012c1139753044e012c1a480850a4a4ebc10994b109be597c00f4227850a089a14cc57107b50a160258075274a012a139c71f274901d63918074844f069c18d83cb01ea0f6a109c4df29621b420adc021157101d60d38381072a007c0778075072500c6018872f0e46056c08f840d07da0f2c142807282b700c40488521010a48841e5807308e2105a090c26902b500c6026812109be00c41229221061a02e20adc63702b5048602684df034e176c01f80a1042654fc0e1865b0e6a4884662859f094e1a3c2c08459030e04c409084d50e8a1b8a109c04d034e176c122808d0e6a0aec14d418f844e0f2a0afc01702be00ec011811b034e063c23185770426089c07782519c620cbc72042279b4a0cbc6db4213819e3c720c7c1a70aee264c0c780ef1b4a0cac6ce418f9c620cac714415f814a05f405941538bda3e62092c2b702a5042e0488f30820705b411640998cc6081c4d3408d8062138435b81a707b61034046857702060f2c2b880290e4618c414383c5013201cc31e93db0fc61fac3f6887310ea222c1f682c1082a1be4b2093c12389026601884e107b6069c04683cb0ae21c8c3188287078a02ec08186b7081a4f5420b81bb0fc65574b31841504a20fb2046c03109c20f6c0d3808d0e3a02641d080f303ea0c6a04cc71d00660e3cb9c408d821600c404680850132190c0108bac821700c404684170d6e1034039863d09c20f6c25f8461021626040dd87eb10ea590420a86a70e1a0494bb0855c824b1c342028409032e06746bd82772d3a1aba085c4e1266605f2046c07300661adc20684e107b6069c9ce8bbf2666118424783c50636181c46b80f307da0e840e281072e7100c603380b9024a05f40e3818f023e106403380b9024a05f408581c7031e047c20683db097e0434303831b0c66040403184170c8602149ff808d00f6057c1d88031068d063e05c80b50c7d05f6113821a824b019c05c812504361adc2b3412580ce042c05c80b502fa18fc092417d838e02e40be84df031e4e72085c0b90da2086c08f871d0c921202081c6b70532598c2c14067821e0c6c08183a102160f2c05c804d00ce25bc206975304d6159c151829d082a0fb435086f32831019e05c810b0796040c1d08049021e0c6c07684df00e61a64ba9847300ce103413582a3042600a413984148cbb1b4c76244e181ba0a4a25fc40d042201ca0afc08d00f61adc0b7810b0202043403180b90c664ffc16d82d30636103410d81c70762358c20b8031159e1df455c84e116fd00c6018864707421184386871d17ba10540399641099612fc4488a5f15962ddc5ba85e11336057a321c31b082e11b40394419a73a2efc03d83b0869310641a441898312009e01381a08313062401e818b0e8d184e13b915e89bf128c3098084862b048c3214081810202120d3c1a71479073e2f381a0834f19740e78159034e090452084df039e151498589c2839f290426f89b3004228dc51e80910cd6270c18a874f2e32073a335c021076602440e741a7834e0a3c7ab41a7834e11aa22ac4550109197651b81a7051e57440e740878bce04d42d09491010d196611683c8884f03dc0b484268ca302441cb46458b460212321c3c126ed02560a0891880af02440b74047808e015c04a804d053509fe026900c8037006c13f4079803601e20e5c01b0395064e00d819283fb006c0fe44ed803613b231dc01b166d0eee00d83ba871f006c1c74631803620722dcc01b0b7111a600d846888d7006c23540f7803603da123c01b048d085e00d82168c5f006c523460f803624ba306c01b21d5182e00d87788c07006cbcd45ed80364512069c01b01a5172600d8c0e86f7006c1bd45c78036255a2dfc01b16a1037600d80dc8b5f006c5ef45a58036315a2c9c01b169515be00d8c4e8ad3006c57e45598036314a29dc01b17ad14c600d8c508a37006c4aa44df8036) (q (ReplayFast.packedGroup 6 0x4bcc9434027950a009c0108c2e804f2a14013822080cb04b4194861d014a03740ee4027802e041c03287590192009c24081cd018612ec61c836306ea1d4c79782df1689019603185f70192021c5e8802700ca2f1c56f850728e20ecc05f88d5179508862fb8a850192021c5e982210903005c0838c28844330740e6814d044225e403c817684431d4c61c41cd8246120209ac1350bce08840e6448d88aa0f4c272448b8dce038a243c4550b61120694c8c38874f13b400d4027802e02e405780b509da006c03b8329060a009a043c087185e30a4a398c38810f021c61783a7150a050461c87652b0e177c60e441d80f211840bb43a7883a12041d98a85185e0e9c61e448195f21204617954714d22a0a043c345010d12061a2841d010f005c09a85a10bce021c20f800906f6175c25c441d985230bc96383d718790fce02680e28707104c22a841c83270b7c260416588aa13920adc5870b320c2c30440ed86fa2be2071c15b032605945ff80ed070630d49aa83f3002e038c2cb83190c39056e0ad84f287070e0c675970519d105961c1848102b6337c0768ceb115a30d404a92e7157102561eb87670b2a0e9c0b280952a95117e07493b286ef512c1bb415b88be056a242c4eb07ea11e222fc48701da06042f2818508be0564242811b0b5a03b498a8240890f1d6422fc01701da16740c084810706117c1e68123090e02cc09880090879121e16c83c10036018c2c544838c8a5442240c37d01db281c1c1409781da025a23fc0ed276911d6076939688e703b489a409381da024a238c0ed254d118e076852e81d703b407541a781da2ee206ec0ed01b9044e08981a687a70f4c0d3408f811e069a03dc07b034d118626881a685e30bc40d344598a3a069a087c10f034d0f9e29381a6821b04340d340db81b6069a17bc2f7034d040608081a6816b02d40d340b18162069a05bc0b7034d02be05781a680ef01dc0d3437d8c66069a14ac3e706f9092e12580728393072418d4199838e0662090c6ff0241053e031814e833b061c14a4083833a020a0f2c26903c9115e114837a8277162409d40bd817a0242000c20700011126139829283af075c1404009801e002204bc461012d110e2308442888b1184224444188c2111221fc4610d3502162538084883b127c042441988820212209c51701091006246808487d7123c04243d38a3202121e7c48701090ede2418084876311fc04243a98d220212047c08f01090e6e3438084872b10fc0424393893a02121c7c49701090e0624d808486e3122c042436d893202121b4c493010901ee03d808486c3167c042435f88b202121aac457010907d611f81f48693005c2ba434786d2069a18ec93d017302e40d3416982d23862185c0850a46069a183c5210109022e04581a685df0ef456b417b82f609aa067cf1d019e0f6a164c3552409096e6f1846d08e63782121d07720ea11bc6f240f189460214121825b01e237ba12dc46d08e637b2121c4a304b60212112c4a3010a006c1218225059211bc6f882711b8d0b261b690b88487128c042801b05920bbc239824301e10bbe183801a859311b42388dae84b742ec6f8846f217109661388ee084973b941388f28844b401413890ba83933b8c1388f2682d3460c238917482cf1454042415f84b200b20aac047199104160328aa8814717dc31780d90bf901fe76b8d9d01de38a203eceed06723e6203cc5a70109019e11982f480bf29dc6dc405b9e623e143818f8c80073c9c7c08f7d1e22000c771402d8c5a0f4c02f807905361aa410d8d6b0c3a14f4355802d00b61884314857f01720d1c2fa85f119f61724b12807f02d2184a02fc21b017218b43108629053615fc30c805f032e067403380a30a7a01f42fa92308147028c02f819d0c5a1884314829b043602e40cb80bb016615fc35486ab07a604541e7852f2d55028e14d86ab0d52017c2f88021098e0fba033c62900b600b402f95ed0c5a188414d821b0172065c05d857f0d521aac1e982cb086a0fbc40f853d00ce069c4b2821c80bf017c0aa829a80fb005429e96330be648c202fc21b016618b43108629053615fc01686ab07a606840c380d100fa09dc02f407d805a0084120852880f300cc6b5830480b7086c14d815500b5017e05d80b9022a059a02dc6210c5a18a430c8413005a466c3e4402d8c421864016818b039100b614d805f2ea60f4c31693a5016602ec03e802d05920b2c0fb81eb06be187418281ef052a057a016c62d00be0a6c9d280bb07a600b46b585392c4a0c140aa922e805b017c14d93a501765d4c016862d0d521aac1e9930b00f21874054805b014634ac694831b1dc60fbc19b8e84814731fc1e785a30cb901e600a853d030e58cc2f9834680bf0a6c10d867c805b0a6c02f867d0e4600b202fc29b07a65d4c02f80790592028c073852f0a5a0a3c46940a3aea633ec31693a50d521aac05d8305068d01e6316829b274a02ec059975319f61aac1e981eb06920c7202fc62d05364e9405d80b32ea6069c02f83450d521aac1e9853d0a6e187405181151ac607dc6b5852f0042041403c8225171501e60fb82c7079a35ac1728079044b52f411293a9051e2f0a082c5d10b8235746a18d751ae215ec32383a880f3092c12d843b067a0bbc166405f86c20a6c1e9867d00be041403c405f8536) (ReplayFast.packedGroup 6 0x47d202ac07f000a080402a826f013b1d5c04bc097040a082476b409780fe2e5c778405580fe0014100809700aa02741c980b701623bd205bc005013a0e4c04b8055040202dc058c173034e02e204ec09700fe1644100809d016e02c476b8337045a05b473c40b1840200140588097013a1a7402a82031dc60354071871d0e263b9c77486a127c657f47708641097a1b0444b8873269613242658e2902020b7c13c40d58df61c04774955d1dcd02de9b68eda8163025c03f91f4813b025c03f8ef51da61644100822d02da0cdc73a4097800a0804137407f800a00b410090de806f277c002402d805a00dc78f40758066053420d8093016100de01683db000a19b4100857d006e0acc02a82b11e4606dc04b8351056a211c2344037800a19b4100829b0c9200dc1ff835117fa019438f8694806f00141b1835708ad00b6002803700ea0274032822b005a0d441ab8362805b00143368037040200b403f80b6813b001401b82010cda0af45fe8363005a0d4403fc1ab0a3d01d6002803705360804336871f24dd019610e811280ab001408f86ad026e20c201bc005056600dc03f811f00aa01d4032822a80ff095401bc037040213d201bc2b3056206d401b80750172095403f82df041e091c6d54075800a047c16a82730225019612a818b0866192408f403784020294002866d038a014c1ff80330046067411640058402019401b807507d212fc04e8dcb038a014c002829b023e00cc15880a50442008c29e80d506a209542e4817081ab0a6c08f8096800b00dc03a809d1b960fa40328201000a05f406a82111a12341c0b8c03300a6071405c861d060a024c0b696d702e605ac1a888b681ab01d4100817d07d200dc04e8dcb00a6071425f80651a5e34b478982311efa03541b1822107121874013811b084a1f2206ac357057e59647c482bd0cbe1a9437d8e3d09b2499204ec20b04063b92002c005050d025e12a8027070e075a002c07507d200dc25f806504020b4c16a82d704e20acc15a810d01c63b8c7148ee90562132c002888307fd001600293f9074901d606a8097013a00dc0328201050201d206ac201013f20340c4817c812f019401b809d013e249c06a809702e20cbc79e417184160cbc779409d806e019410080cf013e249c04e80d59e02082c7c540cf86a2033cb3f409d8402019401b803d2472185c04e80cf013f027c10a8a74819f186c30b8614813f3bec1048db0813b00dc032820102060ffc1e1833b012f0fb41058072806f019410083db1e523454689809725823bc41038ed7124e00dc7978639013e3f5c3f881d52476186c79580cf1e0a02743518385049e200c3d386c30d7e035433f833b079e0db473c82c92335033e79783db04aa3ac419d8e78813f0194794809725823bc41038ed7124e033a04ec3db004e19dc1c4834f1e45025e0328201012e0d441bd4097812e39e41ed832d1e39025e0328201012e0fa40b682f50402019404b8ed707b60d4440b409787b6203404b835106ae3c7479185970365025e40c86170fe24924b2c82f5031a05c411340659e3e08043b786b71ea23d3c10586ff07c23bd4032809705820afc15a8e33096607947844097821a07a2032c76f04023d3c1f0803704163bd40298d1d1a423d4437f8637079209d4049809700f2019430b86230ce249e47a9814d028e1a84a4586cd013a3c24b2188030f4e1afa032c2011e9e1dbc1f0820b1dea014c01b8093012e01e40ff814d02f201740324075816e0d8c04f802707e249240e2807500a6596433980330b7a0bd40b58173126907a635c838c80eb01d41f4803d26ea063c10a8f3d065e3e2a05bc363013e009c1f8845709f1027e1b18385013e0d5c27c409f86c60af418b8027013e0e841c58e2c813f0c5c1b182bf02fa10d401385a903d2134c0778215041e02dc089809f1e263b541858f08813f0e2c04f83c900e6105420696430cda4d04327881912261ffca1088370a9507a6013822b03d24cbc03941e9804e08440f48f0907160f220f4c22b057e05f4013841d0716102420a823103d20c6a20eced51a1e3c5c35b82310df20e3639a80e2862f0d8c0be80270b523c1c15e83171c610d8e26e831d875e009a18bcd191a2e0c5c6d280530456598479e8f4103d23cec1188f32862f03bc10a820f1e663cf476c830b8cda193c40c857d05ea508420e41d78566071418580530066075c93480a50046047c0ce809301710c2e7188f1d1b4a03bc0eb9269023e02e2110cf6d1dbe084479141b3870e009a064c08d02dd00762ca82df27ce06bc43f8887079a4bcc3e391af071a04f4536400f803a003c238408786fa02ec05981b32ecd009e0648087185e30f406c80e304420b940138c39118a119459a8af884430364071802706fa30e457c84cf0171021e0438c3c81db165409f826523ce5364203831d24f5021e01380871872151407640879872009c2a28af90442021c172881b079a009c00b8316810f038c02681850ec6009c2fb80870b2a2f4c4a8894d01223a749d98c23017e13ec42286d90db64f9c36a887f110e21dc3e394c12dca0e3433c86390e7211d4342875110e108862fb8087004e2f4c61c8c3d0a8a2be407681851d3a4ecc61180bf09f61fe4b7b406f80de24e4285867f10fe210c979847b20dd00e601c844083bb0c2c36941cd90ee))) (q (ReplayFast.packedGroup 6 0x13f420841458c8a1674222412784aa0a6a090c04701c5047e22d937f0841044e12a802682071824011850f0c8903e62268226805f00bc1ed40f78caa076207ac0d701b22c8c021815481e715bc06c8ca881ab052c0a3861c819f0d640d6804306a503261aa8084817b143c0b440b187820e92054c0e3044e143c2398168813b0e141d3407580261ccc07140158046016c281850d09ee328c28780e30176005437380a880e71d640614065810a124412283611989016e02a80258122000e01180751e62019400180b101ea03cc6dc8e43006602747c6805b00e6038c143829706061ce478d8eed004a235c0cf409d9e6203d404e8db8816f140c2868530816301d403280b8813b08fc7ab407580ea0236026970c80eb01d402680e3013a02e203ac3f300ea0b4488380230a2214244ba8531011a1d5436a80b301760abc3128b192f1e32c2046c29300eb441c011807501c61444046409d8eaa0a8c1e3408da74a21447c94075809a01960178f30804b111c1f240239f0a0a3c0128ee300ca3dcc3238023061e3c44377804d000a3c9c14d81bb0fc621cc03a8f7d1f0a1c347c086a50cc2051405e86dc80eb0094011804d05361c747c24065804a3b8c18d8339066e3e0c8f28e84804b008c0128065024e1e8c146406585160096793802f052e3c9c0018f7f004a008c78886a300ea3c9c017800303a20c6c0328daf05860b047b58ef90712093c3ff87a51e9a222c5f98f7c80eb3c9c017800303a20a5c0f48bf31e9900961198f4c80470274793802f000a0a1c7bf82811dc602c4012839f0fca202401182bb00ea0232058c09d1e4e00bc14380050046095415d82b3056e15447c080751df23dac33280b703c60d1407b4023813a02940e38d29063634ac7938065005e00cc1408ee306720cac19b8f831e763a147a6811b067e008c01a854d21f102761518f8104fa144c7bf85f912de3df437883f2811b00bc0028255016e0b9a039c05b00bb1cec07140378752038a017c04b000600bca9f821b023e029435693a50cf60ea43298225006611c4047402f800600dc017821b023e1ab49d2867b0d1a0172017c04b006e0a0c32a803d088e01cc133802e80e73c3c236846f1e261b946d040378636072413a82671efe0a0c788402f8c861b9400d4003805e000c10d811f0d5a19ec01780030392047c01b864900bb194c125864308da0962001c005017200dc02e807305ca038c0018b6b01b22dca001c005017200dc02e807305ca038c0178503063602dc1fe82551f0a3dac14d83f50e3a1c340018043017a2b52039c5bf0b261b4c99f831e80bb17dc05c80370a1a02447c24037805e001402a803700e602cc05d808d00ba0a6c04e80e30162095401380b701ea151c064899f09f6141c5b489111592121c1e882b71dbd032602a8547133e13ec2838b69159209fc24383d107360adc6d584951ed102de01383bd063502c600280550b7e00bc01b80730b261e4444387c707760274071808d0536017405d80b3016238ec07c82bb1f020acc47e8ef8816302fc312833d018e121c21d409d805e023414d800500e602ec059803700aa0b9403a825507760ae40cc82171ed502360028073005e00dc02a86bb050e023407182e50b7e164c1dd858f0bbe3b8c788887d1092131426184af0962285a046c005019201cc05d80b3005e00dc29a808d1ac6112c04e8027015b0ef417c409d86c214dc0c587c9083e005c227854f015a0bf41af851f05920bd2046c055011a025e1bf8b70811b3b8c7c28f730e3a1c340dd86471efa397c7c04073805e00dc002805503920b641dd4037800a02e408f93a5003e16e4046402f8d6e00bc7a8802f000a00dc03980b90da21a6413a864280e701cc7a6407f834e4c3a039c7010a06143427b80e316d6011c5b44037805e00dc86f8f4e80ab17943228608806f001435b86790dfe07a401b8055017205f434c82b504ea105c18d83ed097a09ea02ac6b70cf207a4017805502fa0ad413a82bb05b20c6c1f682e9074101561408f08806f1adc33c81e9005e09a403d8ef5016602e401e82c100ca014c4d680930faa04b425d402f8d6e00f49ba802f019e437c3f8863f247202e4140861b0c6a00dc03f805500e60fb432183c500f71a8c0904055800a480402a81a10bca01ea03fcf8b1ef23e0c37f846d05b901ee19d8b71170e141c7424055800a466c081834f04260ff417c403784d63e448f1833b0922040c744402f807a4dd435b802f04d63e441978f3e805f00f49ba8037005e3e0c1978f3a805f09d405980b9038603d4079818f005e094201bd0df000a1adc01e81c3080a1024039817b06361fc431f864309be105c05c80b302e212f4079802f04f638aa017c02f10f2013c0ce4005800a080402a817d0aae00dc04b82010d6d01d614f90a11e5a1c047c74037800a015401b829b13be027201bc037000a080421f803700ea027400280e305c6118408682012aba08b405840758402027401980050c9200dc02a817d1a2a344c78f81f51e4e01fc1c986950cd2550c03a90f902d6024a03ac46100f60e4c313954300ea0bd203fc0050c92027401b80e30402015403f850f0bf6040433340b1918e3d4a04ecda3006e038c171820100aa05f405c4037840201fc002803721be027201bc037000a0154100817d0e3a155a01bc07f006e) (q (ReplayFast.packedGroup 6 0xc4013802d054e002402680e305e2016c2878165053a0a940e2803f05da0b440fd81f900a6024c024864504ee0bd4014405380a60524162405381c6144427e802108162c74b798154806300b41538009009a038c178805b0a1e059428884fd053a0a940e2803f05da004c018866d0cea07ec3398065032a024c1b483b501aa24d2018c02d054a0a741d782a70012013407182f100b6143c0b2851109fa071401f82ed0026014c03080650c9a00c2032c08500f2191413b822d025e2dda030c50f038a0d7c924831906b5014e1d781c500a6024c1b483b72cb206540a68365126a0ed202dc0090045012633680c8805b0024016925f00b500c617d8236805b194c32681e8801300540168009060e0a3a016c00906e2544400a4029828e0e5a00ac029050e0184009800907d61004014802d0566091415d8255004e005403a803104ed00b601f80290026018400483eb0802012412282b5005a356c032404980c202e400483eb0132118c024802900c2026405c8463005a002400a8255007e356c013840107d601d403d82b1006101ee00483eb0052018400a80b904aa00fc12b81c70682085c03d40998012104c03080b907d602b203dcf231b5603bc71b406184fa00a2016c02904fa00241f584010026039c12280b90132118c071801500520954016828700c20adc074821704790186004840100260dc41f580b9002a00a412b8255083200b40e3809908c6039c03d85e7048a0ec403040e7801202e404c83eb00520acc056c2772e9d02660048029002a02e420083eb00260954016804d050e01960488074806302b4018402d85460ad415d8245005a012638b974e805b009c05684f2805300b400980b9013201240048029072a039c15680648133013404c40e78a6e118c00b85f309ae1ba437580cd04ee0dcc0a5874b0e8a0fbcbcf4029802602e401680e70092002420083eb0212013415482ad022a09dc81f802922d6399c70a86111ff904266b1829a81cf067408480998e1e0a6a016c049002a02e4274843701320b44176804d022e02fc01680e701f61efc3e188491102250c5b58acd16fa27442f0942c81cf02e404c804d08c6045c073800906e2005c0284117802e00241d8801301720264026846309ce17542e1890705da0fac1b8811702365c74030c06123ca0682030c5552e32113c030815705ea147a08dc009076202e404c804d08c6139c255801505da13a421b8395170e2dc448d8942822f002404c804d01c6012420082a5022e194c13b916722da1bc48b5411780120ec405c8099009a118c27385d30baa0a941da85c306e25c741b1805103ee0c8204cc09900260a6c329815f017200241f58bc12e9d026600b800900260dc414d8d630172014407384630e46004c05c800906e20a6c3298d630802012404c82bd00a2039c23186ef1e363c0c7c68eed11ae3cc204cc0a10536057c1638f9d00b2113c5e08ec706e5012600980490132057c14d8653178205ba04cc30d0093004c08b804900cb045414d4049822e0194009800908020fac02682af055209dc014cfbd1bd241fc72c90190052012404c411780ca0f3408b804d01c6002420082931e263c543788f16822f004c0af829b05960b1c7ce80b30ca6358c02c844f17823ef419b8ea480cb01941e68389004e11e421284310b2e004c004837103160c942e7878302360a6c16582c72ec600fc1fd811d022d046e1e683250ba611e42cb8015017200241d882ed009a118c27380e901ce187418c8b3d077218ea032c389004e0f3400981150536013413b800907d60abc19285d30316163421284310b2e004c3e480b30176046c0328f031b723bb47218611108104563298c2680cb0aa42338653053500b60748462802b019400a8013009a00b2032c00908020fac0098277008b3e345f18db8802b0024200801307d657c40a79192801302e4009801500ca0114004925f0a6a049a004c00908ea005400980470166497c30d861f007e1b9c03d85e70602068203dc5d5030e0452032c04d002b11cc004c0150ca6111c221859d0011011e32b925e802b0054022c03f0881005600a818d0e5e574200ac5e50be2004c14d803f088e110430c86570a6e167490b8197002a011c3eb830905f90056009803f088216742238657242e065c9a085f101c6186c14d82550d6a207c053877080271fc410080450cb6111c14b82810516004c37783a9002a1cecb0d807501725d3c16080651e363e4c7c6807b1e05019686690c720b237d481384290d460f8a00ac7f10cb60114223801305160a046628361038601940c480150e2e5db4028401586c2070c05c801500a10626183805480cb1fc432d8045088e004c1d480b3051602e404880d7060e011c03280ea8027063c13b818f0312038c14580b9052e004c0cf819d0331067e0be8322833b136c2314199831e062407180b9052e06740cf819902fa586c8c3419f8dfe1c048c18e6f2c3603bc70f419d831e038c14580b902fa4304b0d95bf1be9066673880ef1c41063e662818d851e57420c4c65b008a111c200805a82fb14242888cae80cb0d7c04081ed00c905ee20980e282f3172c013416b82d612420b8c30701c505ae12d82428127014c049414b82960c720aac4fd0a222fb205ec0bd0921052e53c8389070e417a0a3d10907124192005c0e30016) (ReplayFast.packedGroup 6 0xf400a8037086e007c091813b1956141c0114037998a01ca017c017020d004601e8a5c801b00f406581ad006e0034afc80472e31003600f802f0f2221f48ec887b001a00441f9800500b216bc992820c80b3044c02d8017009a018407382ff02a20c7a01bc01f005e141c01b817b004500de00f802f0f2221ec283800d00220fcc01b81c100b21084002843b0b8e018202cc11307e6007c0d295e10daa0f3416382cb00b202cc075403780f2007c3c8887b109e141c22d80050046031c58782cd001211341ee8037044d00be00680110b4a146c1f98559000a544c2c9802f0a750046008851b020e039496685a48023007c3c8887b109e060c90393df0bbe4b34283845b02c6087c083802307f225640bd400d841a003c00f83f3259a0d4c28381c10b5e00340e4400f8bbe0d4a006c1eb06ea053400f800f07e600f402d80110122019400681e100ba0bac1244025804a097a030c04d02260594064818a804b00f40128a4e800300f42458000804b00f403084e900490186011806102f6294c00f82650ab60412030c01f007a008c1f9804b000a018423a9605110e20bc245807714ca099402581eb2382019a03bca4b14aa294452185df24d607ac033c04d025d018601e824108d5012e01e801f05b2042a01ec021007a2af401080d70bee00f4529804304c100f6030803d0096007c8e9805480c3035c58d803d0096007c27880228097035c09085f70096108c07a8b168097048466381210bee010c079403d807a035c0908b21007a17dc02580430242331a01ec03d00c2036406b8b3280c305c401e80d90bee007c025804323a6008455f404b807a036465b403d82e2008406b8121003e00f42b4856f23a60a2201ec121007a17dc06b8060807b035c00f8171007a4cf40d6403d82e2008406b85f710b21f1c01e862f003e01aca5a403d81ae06b201cd37f02bd00be089804d029a0dd40ab818a803f00bc0e6801e805f0fcc00f810d01720f04017402d84660dea014c1f1115d007e05c83f3003e00a4016804a80530fcc045837d0bee033a00fc01f07e60df401e80290be206d409085e50da61824057856b00ee01ec033803907e600f400f802900ee06d41be85f10242179436980af0c1215ac03d80b50f0100e61f9803d003e00a403b81b506fa17c409085e50da602bc304856b00f61b9402a80390bda443c88f846d222d01ee14d85e9035609043ac8199049901de0da85e50c1215ac1f980af0da604842f881d31106103c3e0959b2a7e01ec06680770bb20424120824d015a14ca03bc19700ed01ee2f285f10d5248bc041807781a20cc2014c10d07e60724047837903a20d4a00fc3f303a60d1c05c80af016a027c00f806308c201dc086810100520ca4111802f00f6170c27180b103fa06c41a9401f87e6074c1a38d632a7e007c09b8093044900a61f9801f021a00a204fc0b900970fcc025403d8172028c01083f3007a022e048801e807b0fcc01e809f07e607ac1ba808b0239028e1f980b903ae028c04841d98122075e00f81d582de3cc413382751e360a0c7c940a386fa028c1be81ad06a6034c1ac40cb819607ca0e9c3130171074627f802280c3108c02184a8805b0a0c0068eef0126018401641cd8172072e1e0801a819714c402180ca8393001417c40e387820f6a014c02901c5071e3778472838b1bbc23f40f581ea038a0e1c6ef08c506ee37793ee81531bbc05441b78706038a079c0f301c506d61f380e2804f09b401340a38146038a0d9c6ef050906ae1c28426833b121401341998756009a0cac3850529007e00f80e280e301c4071418f870a14aa006c00d01c504de09b80e2831b1bbc1b740d981b2038a06bc0d701c5062e0e980e283134b9c01341878dde4e920b5c7c9004d05961df802682bf150401340118022009a0abc36b004d05561c28246829f1bbc9b0414b8dde18320a3c6ef08a105167608026825f1eac0134127804e0d0c071411d8eee038a08dcbf7004d045e3778ed0822b1bbc86a4109870a453207bc489004d03be11b802681cf109401340c98f06009a056c3ad004d02ae39580e281331ca407140938e46038a03dc70d01c501d637786ec80cb1a3407140618e3a038a02dc18b004d014e377828e809b0fc4013404987ea009a018c3bd06b100a604586e5005100b600d80f104ce05aa014c73b01ee007a005c3852ea206b2000c02d009a038c178817d005a072c016802905420aac005804d05da00240098d891b16401c1cc90432312457c0a59079233a1ffc000918322320a4419c918a8053016c014802d009a038c17880090a1e142427e851102ca328a014c05b001600b402680e305da0bc416880090a1e142427e8165004200a416783cd152600c401383f10ade2fa458b88d9195100c607184fd074a13f45bc8031149a0b845544031880e20944149207039a4b6458f402984fa00b2005c029005a0a9c004804d01c60bc402d850f02ca00840054029805200c4013802d054e002402680e305e2016c2878165054a00fc176804900a6002c07186950a1e13f428481f7038a024c3228009010a160416283a501562a7a029c031004e00b41538009009a038c178805b0a1e059427e85090ca6193425a83bd0add012604980e30a1e0024924800b0092191432680848093002400580e30a1e051434a80848053)))) (q (q (ReplayFast.packedGroup 6 0xce282800080631424000402d80ea0002014d24d0001007e2858000803b014c000401b8e12000200cccb5000200641728005003606040c281230f5a0f34215882910564bcc3e195ad2b7a03ea00dc00105ca2c6c4628cb68033003c5f58001038632d465780191d3a2c6a00cc00104ca206a007c005004500360be8000800b000428485110a1e13a402a8cae8003000400283528003003c2ef800d000a00040d6813f06b200f40078091041a05bc3b1958680170d8487d4001800a003c00f802d001a003c2ca80010e9e00149f3887f10ee002c2ac94c10b49002e006800f0016179c0c280010e9e177c00c81bd237900660028358802b04c406f400f807a00141bc400b8eb20006002803d06f2002c006801f000201ac0028595001e17fc43f92f3280a00646ab883f07ee048c21b8c648017002c0f5820107e60d1401e801f000a000405b802308ea122c04880051e623c0c7cb866503ae078a005c01f000200f400280b7001611d474e801a8003007c002803d003a0d84ada8071000209e400a401d807a00140488152803700141b3820d07e600342ca800f0bfe21ec903803d039206b4a2a81d900c100561b095b5004601c4004400b801a056403f801e800b002c00280150bce0ef41e0816a8017002c00681590cb10016005801f000a0b6406e80e2800b005400b8131027202cc21e812300160fcc002800d007a007c5698097170e04fc179400b803600a400e800b006d007601e801b00522c9c00e8017001a007c0308b33012a2b92014c01500620ef402487ad005100c60c28017001a056401e8029027204c42da82410ca100a60c281ce803b0fcc025401b801a5be401e81a314ba003401e80150bce016c0d0812307e624ec1e6809106210056006801f02b200a42ca80e50bfe21ec903801b002a007466e8195164a1584bc88193017e1b540938b80803b003400a80290b2a03942ff887f25e64e548599296802b007400a8cb4803b005466c8029001a007c283801d002a2e3c00a8ced132e006c00680290b2a007c07285ff110e20bc67b96f700c1006e00d8015180500a600a803d19c5006e0068015003e00f46718cd9196a04a44a44015801a00c400a92b319550056006859b003e00c407285ff10fe21dc43e884910f6213c903801b0a0e00a4019801523ae00d45fa8ae50a8650ec2b191b6806b003400f801b006621fc43b887b240e4efc2a18b891649005600f8507002a008c0bd801b164215245f74015801a166c00f80e50bfe21fc43b801b002a02244c840298062007c283800d003a166c07285ff10fe4bcc43b887b102a006c0ac802917ea2e040a0876512924efc19a83f30696077c120825c803700d400b801b001a007c0e58031256601046558507003a01845c04031801a00f40184041801a5c149598cdc806b00342cd801f007a215c07285ff10fa221c8ec882f04a65bdc0768b248067003401e885701ca1f6c48e8ae48037003401e801b00633734657401b80360614031800d0b36007c0728d570bfe21ec43f884f10ee4bcc93d8453027a1594044802919562fd4283833b152a0f340dc80bf08be204465e4029a566003200dc063001a166c01e8a5d01ca17fc518887d16362c948ec89ee802b003400f806b25e6406c4d2945702b9003600a801f0052006c03c850d001a51c401e802301d211d200dcabd00361d8c01e8091002a003400f825f154a141cb82935102322acc3a780490f5a4eac0f3402980360034018802900661d3c90b87ad006a097cb828048806b00c455e403380622af4018801b002a007c3b181a9154900a6018801b005221fc43b8ab3209e2af2018c01b002a003400f83b3278603941e68037031200c41de88ed005b141c1a94029807a1dd43fe8014804b0524a55837680372b0400683b319ba00f4048875926e23e6200ac03d156e003400a826300f2006c0ba83b3004a5b7c1bd402586ea00f4671803d19a232bcb588bfa803700f40b9846a802b00349e18263251e51c405083b3002e434c0198149009e07bc1a7875906f608cc0614011809a3dc2006c0250022003400f86fd16362cc42838be502310036006802f01ca0bbc00f800d005e1d6400d80e5007a016c00a858700f217fc286887d10fe476443b8037004611d4014802d02a201b44f185c502ca2faa016c759007a0fcc089848b012211ac66e80f71f320704a2f402999b201b465a4015801a0054496801f04ca4b1465b4015801a00bc00a801f0eb2006c01e8029005a02441a6402d802e05ac06a828102f2039c0bb834f005900a601e809103cd005600a801f0eb2048c01a80470082016428380290046026403e404782da147a020c01f008205bc1e580ab01320a62020c4df09d2250c443882f04ca100a01ac12d0246005401e8047006a010402b802981ca007c74b80590bfe21ec427805d018e2c3c01480f880bb016401e805d197a06dc048805e808f048c00a801f0eb2006c0728017006e3a5c2ff88870f8e011c03189df00b2141c011806700ba019465e80a7096e0fcc0898d6a80cf007c06380fd0ab5019600f812300b21d6400d801700ba32f424580e080bb01b494c81b7198d016665592991969011e00f81330eb2006c0598348806f00f402b401b85b20f0400d803702da0f6c28f822f112500de00d80c308ee04ac1ce401580e2) (q (ReplayFast.packedGroup 5 0x841bc85df006623b41ac401f803e008402d841f012201040a9401f8006097a00cc0850012089a001c0190006067400c930b02b2063a001c005012200641be803106f21654ae1801f10f6000c2d792bd0072023a00fd30b003300141ac8763003a006406581ad0bbe04fcac3816e8033001406981ac8023001401b8095004500161a9800506fa2c6c008801904c232ba00cc13f000a5be402d80190bca02e40d0815b00960c5200cccaf002300440028b1b196e0f640bf8d452a762fac467878d0daa012465380db091a01bc00f8b7103220bdc08d4011800a009c29f80111636213465b401180322c6c2fb8cb701222fac1ec8010804f32ac5528017068d00662fb8b1b196e02440e084e90005004e05c810f00ea07540cd400dab6a5a0c04a836080030004325800d04761d7c014400d80ee0004325805f0eb21d7c4b98bb70bce00a4041823506c20a6caca80a5001a17c40108241083601c4369400d81221d64000864b0ebe020c1b085e7005208d4aca800d00be0a6c0528229047e48a44b9807700825d3c0928240801b0004325805f0eb21d7c0148083046a077403e80b88003000404b82f70eb20034369800d00be00040488035124e5ebc0098018801b00040068027012200d4bd780b8804f0004ba1875f08b200b2006c05f00b1000604b800d23ca0e8c00b805f0eb2009c048803b0002180c044403b811e025422a807f124e08e4040809b00a1009e0068759026200ec00e8fa0801b00fc02f87590bce0034bd7807d00e6016c0d0400d8eb2017c01f8091012e002c00082390112195c914949b001a009a005c0950012002a013c00104fa11f4013403f8be217943ac85e30a6e16742a98743234a00fc3044097845a04d43ac4041802e041c3ac4035817201d404d401981e20064248803500820862039c0dd0472027201fc009007e11c200cc1690921001665b80970032013400281c107ae2c6c0d78aa5076601ca04bccaf196e025c00c88ad033a2c6a04bc01907aa01340108aa502c232d203dc08f0045006600c8beb154a00846578cb500f60084048814516360994008407380e632aa000c19f000102560e3800081270714000408f83860002037c06f0001022e0818000811302f400040838376000203fc0a9000101f60d9800080f704440004077831a000203ac187000101ce3dd800080e3053c000406d8abe0002033c14b000101960a3800080c3045c000405f822a000202ec4cd000101663b8800080ab412c0004053a9de0002027d2d700010136172800080970b6c00040498dae0002023c6bd000101063808000807b13bc00040378a02000201ac7030001) (ReplayFast.packedGroup 4 0x140078167012202340058015808e3e4a005c023000e115400c80630006001405980bb001e059c1e9804d01fe263401580150015001e0078007005a006c224896f0336003c1c0838f004a182c22a8e9d017602cc176806500c2573c6c1862a805b001c007838107a6059c074802c804b0094869402b800a00a66688ab72e02338a00dc00f02ce0242003c003001e0e040e5802905da003c0b38a5d000a000c2f98455001e0f4c1c78679009a059ca1580ff0bbe014c44088a9009e1734017887d109212ac8d6802b085a174c274801b005209f4145835d00ae3bb469c8f1b0c22001c78182a501dd00be0018005009a03fc2ef890f15a60ccc06a85850ec2015459840298052003c1e9838102ce00b6048974e8053000c002800f07a601340b380bf28562972013c2ed034d003e0018005001e02e403a8047085d001e0028003037e011c2f781830722009c43680c501821f64b2b92a10ffe050c0034027800617bc0c1946507223dd2011c025251d007e00280330bbe021a001c0030419004e03d80910026008a001c00304be00bc013802d003e00841bc401f800a009c018801f00da00a4a66887b257a06b400f818528e25114074811e805b008400f83df00da00a40ed941d08b900a600285df095a0172013c00506fa007c001825f02aa))) (q (ReplayFast.packedGroup 3 0x12003c3c10005000600783d302ce00040488003009a3cc2000c00f02ce02340008091002900060028003001e0f4c0008007009a059c22a800b00f20064031800c80170014001800f02ce0f4c000828b05da0134005800d81fe2972005c003001e0f4c0b3800700c60ccc0488a5d008a29940768b8e800302340078167012200549e58003000a003c1e9800b00020024006804d02ce005c07f8028802f001c22a8063003215cc00783d302ce5bb40028003009a0f34203882d25be1e4455b806905da2e1a005c003000a003c0b38091011a0f4c026800b00f20d8400b801500561e4400f85ab110d005600a80048017) (q (ReplayFast.packedGroup 2 0x2c9400c8cd8800702e400a800b00421794000931503021eb41e6806701260c9c47d80031289002e00580070171002e0088001803a120c000800b0025001e0078075000e09aa005c00b001a3302001c5b3000500166d680048033010c00240178872001200ac04d0005003e0238004801b00f4002400b8066) (ReplayFast.packedGroup 1 0x3800b004217dc00185eb000202e4035800b000a003400e95d0800b002c2f280b90116002400a80210002005c00280271e490036001800b0bee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37203 : (runProg 6 (evenMask 217) (s37203,get4 s37203 0) p37203).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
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
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6255 := (m.poolC false [15, 27] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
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
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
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
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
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
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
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
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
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
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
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
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  intro h16 h26 h28 h62 h64 h70 h78 h80 h87 h90 h102 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37203 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3524,Z7469,(R u1 Z3 1)⟩,⟨Z989,(R Z4860 u102 102),Z989,Z989⟩,⟨(R (R Z1647 u28 28) u64 64),(R Z5704 u127 127),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6848,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z177,Z3761,Z7628,Z177⟩,⟨(R u70 Z1127 70),Z5008,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1866,(R Z5791 u102 102),Z1866,Z1866⟩,⟨Z2648,(R (R Z7180 u16 16) u80 80),Z2648,Z2648⟩⟩,⟨⟨(R u70 Z380 70),(R Z4118 u127 127),(R Z7742 u28 28),(R u70 Z380 70)⟩,⟨Z1238,Z5271,Z1238,Z1238⟩,⟨Z2061,Z6174,Z2061,Z2061⟩,⟨Z2856,(R (R Z7318 u16 16) u80 80),Z2856,Z2856⟩⟩,⟨⟨Z618,Z4658,Z7834,Z618⟩,⟨(R Z1464 u124 124),(R (R Z5406 u62 62) u126 126),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u107 Z2239 107),(R Z6562 u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u45 Z3121 45),(R (R Z7385 u16 16) u80 80),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3610,Z7506,(R u65 Z32 65)⟩,⟨Z1020,(R Z4878 u102 102),Z1020,Z1020⟩,⟨Z1673,(R Z5735 u124 124),Z1673,Z1673⟩,⟨(R u113 Z2511 113),(R Z6880 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3821,Z7652,(R u70 (R u65 Z221 65) 70)⟩,⟨(R u87 Z1177 87),(R Z5031 u102 102),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1885,(R (R (R Z5816 u62 62) u126 126) u127 127),Z1885,Z1885⟩,⟨(R u49 Z2682 49),Z7215,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z455,(R (R Z4308 u62 62) u126 126),(R (R Z7762 u28 28) u64 64),Z455⟩,⟨(R Z1301 u90 90),(R (R Z5296 u62 62) u126 126),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2092,(R (R (R Z6256 u16 16) u28 28) u80 80),Z2092,Z2092⟩,⟨Z2879,(R (R Z7334 u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (R (R Z4732 u62 62) u126 126) u127 127),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1499,(R (R Z5471 u62 62) u126 126),Z1499,Z1499⟩,⟨(R u107 Z2272 107),(R (R Z6766 u16 16) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3319,Z7405,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3653,Z7552,(R u65 Z69 65)⟩,⟨Z1036,(R (R (R Z4903 u62 62) u126 126) u127 127),Z1036,Z1036⟩,⟨Z1772,Z5754,Z1772,Z1772⟩,⟨(R u49 Z2528 49),(R (R Z7066 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z302,Z3868,(R Z7677 u64 64),Z302⟩,⟨(R u87 Z1193 87),(R (R (R Z5056 u62 62) u126 126) u127 127),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R Z1965 u6 6),(R (R Z5845 u62 62) u126 126),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2757,Z7263,Z2757,Z2757⟩⟩,⟨⟨(R u43 Z522 43),Z4498,(R Z7786 u64 64),(R u43 Z522 43)⟩,⟨(R (R u26 Z1330 26) u28 28),Z5363,(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨Z2174,Z6300,Z2174,Z2174⟩,⟨(R u113 Z2921 113),(R (R Z7350 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4781 u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u26 Z1530 26),(R (R (R Z5508 u62 62) u126 126) u127 127),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 Z2314 109),(R Z6783 u28 28),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3394,(R Z7424 u28 28),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z139,Z3710,(R Z7588 u28 28),Z139⟩,⟨Z1093,Z4946,Z1093,Z1093⟩,⟨Z1837,(R Z5773 u127 127),Z1837,Z1837⟩,⟨(R u49 Z2576 49),Z7141,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u87 Z342 87),Z4032,(R Z7704 u64 64),(R u87 Z342 87)⟩,⟨Z1219,Z5248,Z1219,Z1219⟩,⟨Z2044,(R Z5865 u127 127),Z2044,Z2044⟩,⟨Z2816,(R (R Z7300 u16 16) u80 80),Z2816,Z2816⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4586 u127 127),Z7808,(R (R Z588 u16 16) u28 28)⟩,⟨Z1398,Z5385,Z1398,Z1398⟩,⟨(R u43 Z2221 43),(R Z6364 u28 28),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2999,(R (R Z7366 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z957 u23 23),(R (R Z4811 u62 62) u126 126),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1591,(R Z5671 u127 127),Z1591,Z1591⟩,⟨(R u45 Z2334 45),Z6811,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3467,(R Z7447 u28 28),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3546,Z7479,(R u65 Z19 65)⟩,⟨Z995,(R Z4865 u124 124),Z995,Z995⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z5712,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R Z2483 u80 80),Z6852,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z182,Z3765,Z7635,Z182⟩,⟨Z1132,Z5012,Z1132,Z1132⟩,⟨Z1873,Z5798,Z1873,Z1873⟩,⟨Z2661,(R (R Z7184 u16 16) u80 80),Z2661,Z2661⟩⟩,⟨⟨Z389,Z4220,(R (R Z7747 u28 28) u64 64),Z389⟩,⟨Z1244,(R Z5276 u127 127),Z1244,Z1244⟩,⟨Z2065,(R (R Z6236 u16 16) u80 80),Z2065,Z2065⟩,⟨(R Z2866 u64 64),(R (R (R Z7322 u16 16) u28 28) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4688 u62 62) u126 126),(R Z7841 u64 64),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1468,(R Z5411 u127 127),Z1468,Z1468⟩,⟨(R u43 Z2243 43),(R Z6670 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3232 u64 64),(R (R Z7389 u16 16) u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,(R Z7522 u28 28),(R u1 Z38 1)⟩,⟨Z1024,Z4884,Z1024,Z1024⟩,⟨(R Z1677 u80 80),(R (R Z5741 u62 62) u126 126),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u113 Z2515 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3829,Z7657,(R u65 Z232 65)⟩,⟨(R u87 Z1181 87),(R Z5039 u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1889,(R (R Z5822 u102 102) u127 127),Z1889,Z1889⟩,⟨(R u113 Z2712 113),Z7233,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u26 Z475 26),Z4344,Z7769,(R u26 Z475 26)⟩,⟨Z1306,(R Z5306 u127 127),Z1306,Z1306⟩,⟨(R Z2096 u102 102),(R (R Z6270 u16 16) u80 80),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2883,(R (R Z7338 u16 16) u80 80),Z2883,Z2883⟩⟩,⟨⟨(R Z748 u16 16),Z4741,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1507,(R (R Z5485 u102 102) u124 124),Z1507,Z1507⟩,⟨(R u45 Z2297 45),(R (R Z6770 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3335,Z7409,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3672,(R Z7563 u64 64),(R u1 Z89 1)⟩,⟨Z1040,Z4928,Z1040,Z1040⟩,⟨Z1781,(R Z5758 u124 124),Z1781,Z1781⟩,⟨(R u113 Z2549 113),Z7073,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z315,Z3882,Z7682,Z315⟩,⟨(R u87 Z1197 87),(R Z5200 u102 102),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1996,(R (R Z5851 u124 124) u127 127),Z1996,Z1996⟩,⟨(R (R Z2781 u102 102) u126 126),Z7273,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4512 u127 127),(R Z7790 u64 64),(R u107 Z545 107)⟩,⟨(R Z1383 u28 28),Z5373,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2178,Z6308,Z2178,Z2178⟩,⟨(R u113 Z2934 113),(R (R (R Z7354 u16 16) u28 28) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4790,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u78 Z1559 78),Z5656,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2320 109),Z6789,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3413,Z7429,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z158,Z3718,Z7600,Z158⟩,⟨Z1099,Z4957,Z1099,Z1099⟩,⟨Z1843,(R (R Z5777 u62 62) u126 126),Z1843,Z1843⟩,⟨(R u113 Z2603 113),Z7152,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u87 Z346 87),(R (R Z4042 u62 62) u126 126),(R Z7722 u64 64),(R u87 Z346 87)⟩,⟨(R Z1225 u23 23),Z5258,(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨Z2049,(R (R (R Z5869 u62 62) u124 124) u126 126),Z2049,Z2049⟩,⟨(R u87 Z2829 87),(R (R Z7304 u16 16) u80 80),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z593,(R Z4612 u124 124),Z7812,Z593⟩,⟨Z1408,(R Z5390 u102 102),Z1408,Z1408⟩,⟨(R u43 Z2225 43),Z6416,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3041 107),(R (R Z7370 u16 16) u80 80),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z962 u23 23),Z4845,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1601,(R Z5680 u102 102),Z1601,Z1601⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6817 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3495,(R Z7451 u28 28),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3564,Z7484,(R u65 Z23 65)⟩,⟨Z1002,Z4869,Z1002,Z1002⟩,⟨Z1656,(R Z5717 u102 102),Z1656,Z1656⟩,⟨(R u49 Z2495 49),Z6858,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z187,Z3794,(R Z7643 u28 28),Z187⟩,⟨Z1136,(R Z5020 u127 127),Z1136,Z1136⟩,⟨Z1877,Z5803,Z1877,Z1877⟩,⟨Z2673,Z7189,Z2673,Z2673⟩⟩,⟨⟨Z398,(R (R Z4248 u62 62) u126 126),(R (R Z7753 u28 28) u64 64),Z398⟩,⟨Z1253,(R Z5282 u124 124),Z1253,Z1253⟩,⟨Z2069,(R (R Z6244 u16 16) u80 80),Z2069,Z2069⟩,⟨Z2870,(R (R Z7326 u16 16) u80 80),Z2870,Z2870⟩⟩,⟨⟨(R u109 Z660 109),(R Z4708 u127 127),(R Z7847 u64 64),(R u109 Z660 109)⟩,⟨Z1475,(R (R Z5416 u124 124) u127 127),Z1475,Z1475⟩,⟨(R u43 Z2247 43),Z6733,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3237,(R (R Z7393 u16 16) u80 80),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,(R Z7527 u28 28),(R u1 Z45 1)⟩,⟨Z1028,Z4890,Z1028,Z1028⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5746 u127 127),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2519 113),(R (R Z7057 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u70 Z276 70),Z3858,Z7663,(R u70 Z276 70)⟩,⟨(R u87 Z1185 87),(R Z5044 u124 124),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u45 Z1899 45),(R (R Z5831 u102 102) u127 127),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2719 113),Z7239,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4364 u62 62) u126 126),(R Z7775 u64 64),(R u78 Z492 78)⟩,⟨(R u26 Z1315 26),(R (R (R Z5310 u62 62) u124 124) u126 126),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2100,(R (R Z6278 u16 16) u80 80),Z2100,Z2100⟩,⟨Z2887,(R (R (R Z7342 u16 16) u64 64) u80 80),Z2887,Z2887⟩⟩,⟨⟨(R Z772 u80 80),(R Z4748 u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1514,(R (R Z5492 u62 62) u126 126),Z1514,Z1514⟩,⟨(R u45 Z2306 45),(R (R Z6774 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3352,(R Z7413 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3682,Z7572,(R u65 Z116 65)⟩,⟨(R Z1065 u23 23),(R Z4934 u124 124),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u43 Z1802 43),(R Z5763 u102 102),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2553 113),Z7090,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z330,Z3886,(R Z7687 u64 64),Z330⟩,⟨Z1201,(R Z5205 u124 124),Z1201,Z1201⟩,⟨Z2020,(R (R Z5855 u62 62) u126 126),Z2020,Z2020⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z7292 u64 64),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4547 u62 62) u126 126),(R Z7795 u64 64),(R u107 Z554 107)⟩,⟨Z1388,Z5377,Z1388,Z1388⟩,⟨Z2202,Z6316,Z2202,Z2202⟩,⟨(R u26 Z2950 26),(R (R (R Z7358 u16 16) u28 28) u80 80),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨Z921,Z4795,Z921,Z921⟩,⟨Z1575,(R Z5660 u124 124),Z1575,Z1575⟩,⟨(R u109 Z2324 109),Z6794,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3436,(R Z7433 u64 64),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z163,Z3724,(R Z7611 u64 64),Z163⟩,⟨Z1106,(R Z4994 u102 102),Z1106,Z1106⟩,⟨Z1853,(R (R Z5781 u62 62) u126 126),Z1853,Z1853⟩,⟨(R u113 Z2614 113),(R Z7169 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z360,Z4078,(R Z7733 u28 28),Z360⟩,⟨(R u87 Z1230 87),Z5262,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2053,Z5976,Z2053,Z2053⟩,⟨Z2841,(R (R Z7308 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z607,(R Z4626 u102 102),Z7818,Z607⟩,⟨Z1444,(R (R (R Z5395 u62 62) u102 102) u126 126),Z1444,Z1444⟩,⟨(R u107 Z2229 107),Z6466,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R (R Z7376 u16 16) u64 64) u80 80),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z970,Z4850,Z970,Z970⟩,⟨(R u87 Z1609 87),Z5693,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6824,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3501,Z7456,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3575,(R Z7500 u64 64),(R u65 Z27 65)⟩,⟨Z1016,(R Z4873 u124 124),Z1016,Z1016⟩,⟨Z1664,(R Z5724 u127 127),Z1664,Z1664⟩,⟨(R u113 Z2507 113),(R Z6873 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z192,Z3811,(R Z7647 u28 28),Z192⟩,⟨(R u70 Z1141 70),(R Z5026 u124 124),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z1881,(R (R Z5809 u62 62) u126 126),Z1881,Z1881⟩,⟨(R Z2678 u124 124),Z7193,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4278,(R (R Z7758 u28 28) u64 64),(R u65 Z434 65)⟩,⟨Z1292,(R Z5287 u102 102),Z1292,Z1292⟩,⟨Z2082,(R (R Z6252 u16 16) u80 80),Z2082,Z2082⟩,⟨Z2875,(R (R Z7330 u16 16) u80 80),Z2875,Z2875⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R (R (R Z4724 u62 62) u124 124) u126 126),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1494,(R (R Z5452 u62 62) u126 126),Z1494,Z1494⟩,⟨(R u43 Z2251 43),(R (R Z6748 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z7397 u16 16) u64 64) u80 80),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3639,Z7535,(R u65 Z65 65)⟩,⟨Z1032,(R (R Z4899 u62 62) u126 126),Z1032,Z1032⟩,⟨Z1742,(R (R (R Z5750 u62 62) u124 124) u126 126),Z1742,Z1742⟩,⟨(R u49 Z2524 49),(R (R Z7061 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z3862,Z7668,(R u78 (R u70 Z287 70) 78)⟩,⟨(R u87 Z1189 87),(R (R Z5052 u62 62) u126 126),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R Z1939 u102 102),Z5839,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2731,(R Z7249 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R u78 Z503 78),Z4480,(R Z7781 u64 64),(R u78 Z503 78)⟩,⟨(R u26 Z1325 26),(R Z5355 u102 102),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z6289 u16 16) u64 64) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2891,(R (R Z7346 u16 16) u80 80),Z2891,Z2891⟩⟩,⟨⟨Z776,Z4773,Z776,Z776⟩,⟨Z1518,(R (R Z5504 u62 62) u126 126),Z1518,Z1518⟩,⟨(R u45 Z2310 45),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3388,Z7419,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3688,(R Z7577 u64 64),(R u65 Z126 65)⟩,⟨(R u87 Z1072 87),Z4942,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u107 Z1819 107),Z5768,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2557 113),(R Z7106 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z335,Z3992,(R Z7695 u28 28),Z335⟩,⟨Z1215,Z5218,Z1215,Z1215⟩,⟨Z2026,(R (R (R Z5860 u62 62) u124 124) u126 126),Z2026,Z2026⟩,⟨Z2801,(R (R Z7296 u16 16) u80 80),Z2801,Z2801⟩⟩,⟨⟨Z565,Z4574,Z7799,Z565⟩,⟨Z1393,(R Z5381 u127 127),Z1393,Z1393⟩,⟨(R u43 Z2211 43),(R Z6346 u64 64),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R Z7362 u16 16) u80 80),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z932,Z4804,Z932,Z932⟩,⟨Z1582,Z5665,Z1582,Z1582⟩,⟨(R u109 Z2328 109),Z6803,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3462,Z7442,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z173,Z3756,(R Z7622 u64 64),Z173⟩,⟨(R Z1116 u6 6),Z5002,(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨Z1861,(R (R (R Z5786 u62 62) u124 124) u126 126),Z1861,Z1861⟩,⟨Z2628,(R (R Z7176 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),(R (R Z4113 u62 62) u126 126),(R Z7737 u28 28),(R (R Z375 u6 6) u16 16)⟩,⟨(R u87 Z1234 87),(R (R Z5266 u62 62) u126 126),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2057,(R Z6025 u64 64),Z2057,Z2057⟩,⟨Z2847,(R (R Z7314 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨(R Z614 u80 80),(R Z4636 u102 102),Z7824,(R Z614 u80 80)⟩,⟨(R Z1460 u90 90),(R (R Z5401 u62 62) u126 126),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2235 107),(R Z6492 u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R Z7381 u16 16) u80 80),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u87 Z980 87),(R Z4856 u124 124),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R Z1621 u127 127),Z5698,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨Z2446,(R Z6840 u28 28),Z2446,Z2446⟩,⟨Z3512,(R Z7460 u64 64),Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3525,(R Z7473 u64 64),(R u1 Z4 1)⟩,⟨Z990,Z4861,Z990,Z990⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z5705 u62 62) u124 124) u126 126),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6849,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z178,Z3762,(R Z7629 u64 64),Z178⟩,⟨Z1128,(R Z5009 u124 124),Z1128,Z1128⟩,⟨Z1867,(R Z5792 u102 102),Z1867,Z1867⟩,⟨Z2650,(R (R Z7181 u16 16) u80 80),Z2650,Z2650⟩⟩,⟨⟨(R u70 Z382 70),(R Z4120 u127 127),(R Z7743 u28 28),(R u70 Z382 70)⟩,⟨Z1240,Z5272,Z1240,Z1240⟩,⟨Z2062,Z6176,Z2062,Z2062⟩,⟨Z2859,(R (R (R Z7319 u16 16) u64 64) u80 80),Z2859,Z2859⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4668 u62 62) u126 126),(R Z7836 u64 64),(R u45 Z634 45)⟩,⟨(R (R Z1465 u90 90) u124 124),Z5408,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u107 Z2240 107),(R (R Z6566 u28 28) u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3150 109),(R (R Z7386 u16 16) u80 80),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,Z7507,(R u65 Z34 65)⟩,⟨Z1021,(R Z4879 u102 102),Z1021,Z1021⟩,⟨(R Z1674 u80 80),(R (R Z5736 u62 62) u126 126),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2512 113),(R Z6883 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3823,Z7654,(R u70 (R u65 Z225 65) 70)⟩,⟨(R u87 Z1178 87),(R (R Z5033 u102 102) u124 124),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1886,(R Z5818 u102 102),Z1886,Z1886⟩,⟨(R u49 Z2688 49),Z7223,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z459,(R Z4338 u102 102),(R Z7764 u28 28),Z459⟩,⟨(R Z1302 u90 90),(R Z5297 u127 127),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2093,(R (R Z6258 u16 16) u80 80),Z2093,Z2093⟩,⟨Z2880,(R (R Z7335 u16 16) u80 80),Z2880,Z2880⟩⟩,⟨⟨Z724,Z4734,Z724,Z724⟩,⟨Z1501,(R (R Z5479 u62 62) u126 126),Z1501,Z1501⟩,⟨(R u107 Z2273 107),(R (R Z6767 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3321,Z7406,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3654,(R Z7556 u64 64),(R u65 Z70 65)⟩,⟨Z1037,Z4921,Z1037,Z1037⟩,⟨(R Z1778 u102 102),Z5755,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u49 Z2529 49),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z304,Z3875,Z7678,Z304⟩,⟨(R u87 Z1194 87),Z5197,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R Z1966 u6 6),(R Z5846 u127 127),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R Z2759 u62 62),(R Z7264 u64 64),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u43 Z525 43),Z4500,Z7787,(R u43 Z525 43)⟩,⟨(R (R u26 Z1331 26) u28 28),Z5368,(R (R u26 Z1331 26) u28 28),(R (R u26 Z1331 26) u28 28)⟩,⟨Z2175,Z6302,Z2175,Z2175⟩,⟨(R u113 Z2924 113),(R (R Z7351 u16 16) u80 80),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4782 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1547,Z5653,Z1547,Z1547⟩,⟨(R u109 Z2315 109),Z6784,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3395,Z7425,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z141,Z3712,(R Z7593 u28 28),Z141⟩,⟨Z1095,(R Z4949 u124 124),Z1095,Z1095⟩,⟨Z1838,Z5774,Z1838,Z1838⟩,⟨(R u49 Z2579 49),(R Z7144 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u87 Z343 87),Z4036,Z7707,(R u87 Z343 87)⟩,⟨Z1220,Z5253,Z1220,Z1220⟩,⟨Z2046,(R (R (R Z5866 u62 62) u124 124) u126 126),Z2046,Z2046⟩,⟨(R u87 Z2817 87),(R (R Z7301 u16 16) u80 80),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z589 u28 28),(R Z4592 u102 102),Z7809,(R Z589 u28 28)⟩,⟨Z1399,(R Z5387 u124 124),Z1399,Z1399⟩,⟨(R u43 Z2222 43),Z6384,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3005 43),(R (R Z7367 u16 16) u80 80),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z958 u23 23),Z4838,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R Z1593 u23 23),Z5675,(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u109 Z2356 109),Z6812,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3488,(R Z7448 u28 28),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3547,Z7480,(R u65 Z20 65)⟩,⟨Z996,(R (R Z4866 u62 62) u126 126),Z996,Z996⟩,⟨Z1652,Z5713,Z1652,Z1652⟩,⟨(R Z2484 u80 80),(R Z6855 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z184,Z3767,Z7639,Z184⟩,⟨(R u70 Z1133 70),(R Z5013 u102 102),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1874,(R (R Z5800 u62 62) u126 126),Z1874,Z1874⟩,⟨Z2666,(R (R Z7185 u16 16) u80 80),Z2666,Z2666⟩⟩,⟨⟨(R u70 Z391 70),Z4236,(R Z7748 u28 28),(R u70 Z391 70)⟩,⟨Z1245,Z5278,Z1245,Z1245⟩,⟨Z2066,(R (R Z6238 u16 16) u80 80),Z2066,Z2066⟩,⟨Z2867,(R (R Z7323 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4700 u124 124),(R Z7842 u64 64),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1471,(R (R Z5413 u62 62) u126 126),Z1471,Z1471⟩,⟨(R u43 Z2244 43),(R Z6672 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3234 u64 64),(R (R Z7390 u16 16) u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3617,(R Z7523 u28 28),(R u1 Z39 1)⟩,⟨Z1025,Z4885,Z1025,Z1025⟩,⟨Z1678,Z5743,Z1678,Z1678⟩,⟨(R u113 Z2516 113),(R (R Z7054 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3830,Z7658,(R u65 Z233 65)⟩,⟨(R u87 Z1182 87),(R (R Z5040 u62 62) u126 126),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1890,(R (R (R Z5826 u62 62) u102 102) u126 126),Z1890,Z1890⟩,⟨(R u113 Z2713 113),Z7234,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z481 u14 14),Z4354,Z7771,(R Z481 u14 14)⟩,⟨(R u26 Z1312 26),(R Z5307 u124 124),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R Z2097 u102 102),(R (R Z6272 u16 16) u80 80),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z2884,(R (R Z7339 u16 16) u80 80),Z2884,Z2884⟩⟩,⟨⟨(R Z749 u16 16),(R Z4743 u102 102),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1509,(R (R (R Z5486 u62 62) u102 102) u126 126),Z1509,Z1509⟩,⟨(R u45 Z2299 45),(R (R Z6771 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3337,(R Z7410 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3674,Z7567,(R u1 Z91 1)⟩,⟨Z1041,(R Z4929 u102 102),Z1041,Z1041⟩,⟨(R Z1782 u102 102),(R (R Z5759 u62 62) u126 126),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2550 113),Z7077,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3883,Z7683,(R Z323 u23 23)⟩,⟨(R u87 Z1198 87),Z5201,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2006,(R (R (R Z5852 u62 62) u126 126) u127 127),Z2006,Z2006⟩,⟨(R Z2782 u126 126),(R Z7282 u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u107 Z547 107),Z4536,Z7791,(R u107 Z547 107)⟩,⟨(R Z1384 u28 28),(R Z5374 u102 102),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2179,(R Z6310 u28 28),Z2179,Z2179⟩,⟨(R u113 Z2937 113),(R (R (R Z7355 u16 16) u28 28) u80 80),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z883,(R Z4791 u102 102),Z883,Z883⟩,⟨(R (R Z1567 u90 90) u126 126),Z5657,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u109 Z2321 109),Z6790,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3432,Z7430,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z159,Z3719,Z7601,Z159⟩,⟨Z1100,(R Z4958 u102 102),Z1100,Z1100⟩,⟨Z1847,(R Z5778 u127 127),Z1847,Z1847⟩,⟨(R u113 Z2604 113),Z7161,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z348,(R (R Z4044 u62 62) u126 126),Z7725,Z348⟩,⟨(R Z1226 u23 23),Z5259,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2050,(R (R (R Z5871 u62 62) u126 126) u127 127),Z2050,Z2050⟩,⟨(R u87 Z2832 87),(R (R Z7305 u16 16) u80 80),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z599,(R (R Z4614 u62 62) u126 126),(R Z7814 u64 64),Z599⟩,⟨Z1409,(R Z5392 u102 102),Z1409,Z1409⟩,⟨(R u107 Z2226 107),(R Z6456 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3045 107),(R (R Z7371 u16 16) u80 80),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u87 Z967 87),(R (R Z4847 u62 62) u126 126),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u87 Z1603 87),(R (R (R Z5685 u62 62) u102 102) u126 126),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6820,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3496,(R (R Z7452 u28 28) u64 64),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3566,(R Z7485 u64 64),(R u65 Z24 65)⟩,⟨Z1005,Z4870,Z1005,Z1005⟩,⟨Z1658,Z5719,Z1658,Z1658⟩,⟨(R u49 Z2498 49),Z6859,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z188,Z3799,(R Z7644 u28 28),Z188⟩,⟨(R u70 Z1137 70),Z5022,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1878,(R Z5804 u124 124),Z1878,Z1878⟩,⟨(R Z2675 u124 124),Z7190,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4252 u127 127),(R Z7754 u28 28),(R Z404 u80 80)⟩,⟨Z1254,(R (R Z5283 u62 62) u126 126),Z1254,Z1254⟩,⟨Z2072,(R (R Z6246 u16 16) u80 80),Z2072,Z2072⟩,⟨Z2871,(R (R Z7327 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4714 u62 62) u126 126),(R Z7848 u64 64),(R u109 Z663 109)⟩,⟨Z1477,(R (R (R Z5417 u62 62) u126 126) u127 127),Z1477,Z1477⟩,⟨(R u43 Z2248 43),Z6734,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3310,(R (R (R Z7394 u16 16) u64 64) u80 80),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3632,Z7531,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1029,(R (R Z4892 u62 62) u126 126),Z1029,Z1029⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5747 u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2521 113),(R (R (R Z7058 u16 16) u28 28) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3859,Z7664,(R u78 (R u70 Z281 70) 78)⟩,⟨(R u87 Z1186 87),(R (R Z5045 u62 62) u126 126),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u45 Z1905 45),(R (R (R Z5833 u62 62) u102 102) u126 126),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2720 113),Z7246,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4366 u127 127),Z7776,(R u78 Z496 78)⟩,⟨(R u26 Z1316 26),(R (R (R Z5312 u62 62) u126 126) u127 127),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R Z2101 u102 102),(R (R Z6280 u16 16) u80 80),(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2888,(R (R (R Z7343 u16 16) u28 28) u80 80),Z2888,Z2888⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4749 u62 62) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1515,(R (R Z5497 u62 62) u126 126),Z1515,Z1515⟩,⟨(R u45 Z2307 45),(R (R Z6775 u16 16) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3357,Z7414,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3683,Z7573,(R u65 Z117 65)⟩,⟨(R Z1068 u23 23),(R (R Z4935 u62 62) u126 126),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1807,(R (R Z5765 u102 102) u124 124),Z1807,Z1807⟩,⟨(R u113 Z2554 113),Z7098,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z331,Z3976,(R Z7688 u28 28),Z331⟩,⟨Z1212,(R (R Z5206 u62 62) u126 126),Z1212,Z1212⟩,⟨Z2021,(R Z5856 u127 127),Z2021,Z2021⟩,⟨(R (R Z2786 u102 102) u126 126),(R (R Z7293 u16 16) u80 80),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4548 u62 62) u126 126),(R Z7796 u64 64),(R u107 Z556 107)⟩,⟨Z1389,Z5378,Z1389,Z1389⟩,⟨Z2203,Z6332,Z2203,Z2203⟩,⟨(R u26 Z2962 26),(R (R (R Z7359 u16 16) u28 28) u80 80),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z922,(R Z4796 u124 124),Z922,Z922⟩,⟨Z1576,(R (R Z5661 u62 62) u126 126),Z1576,Z1576⟩,⟨(R u109 Z2325 109),Z6797,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3437,(R Z7434 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z164,Z3733,Z7612,Z164⟩,⟨Z1108,Z4998,Z1108,Z1108⟩,⟨Z1856,(R Z5782 u127 127),Z1856,Z1856⟩,⟨(R u113 Z2616 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z363,Z4088,(R Z7734 u28 28),Z363⟩,⟨(R u87 Z1231 87),Z5263,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2054,Z5982,Z2054,Z2054⟩,⟨Z2843,(R (R Z7309 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z611,(R Z4628 u102 102),Z7819,Z611⟩,⟨Z1445,(R (R Z5396 u102 102) u127 127),Z1445,Z1445⟩,⟨(R u107 Z2230 107),Z6476,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z7377 u16 16) u80 80),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z971,(R Z4851 u102 102),Z971,Z971⟩,⟨Z1610,Z5694,Z1610,Z1610⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6825,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3503,Z7457,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3578,(R Z7502 u28 28),(R u65 Z28 65)⟩,⟨Z1017,(R (R Z4874 u62 62) u126 126),Z1017,Z1017⟩,⟨Z1666,(R Z5725 u102 102),Z1666,Z1666⟩,⟨(R u113 Z2508 113),Z6874,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z193,Z3813,(R Z7648 u28 28),Z193⟩,⟨Z1143,(R (R Z5027 u62 62) u126 126),Z1143,Z1143⟩,⟨Z1882,(R (R Z5812 u62 62) u126 126),Z1882,Z1882⟩,⟨(R Z2679 u124 124),Z7198,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4290,(R Z7759 u28 28),(R u65 Z440 65)⟩,⟨Z1293,(R (R (R Z5290 u62 62) u102 102) u126 126),Z1293,Z1293⟩,⟨Z2083,(R (R (R Z6253 u16 16) u28 28) u80 80),Z2083,Z2083⟩,⟨Z2876,(R (R (R Z7331 u16 16) u64 64) u80 80),Z2876,Z2876⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R (R (R Z4729 u62 62) u126 126) u127 127),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1496,(R Z5456 u102 102),Z1496,Z1496⟩,⟨(R u43 Z2252 43),Z6755,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R (R Z3315 u124 124) u127 127),Z7399,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3641,(R Z7538 u64 64),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1033,(R Z4900 u127 127),Z1033,Z1033⟩,⟨Z1754,(R (R Z5751 u124 124) u127 127),Z1754,Z1754⟩,⟨(R u49 Z2525 49),(R (R Z7062 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3863,Z7673,(R u78 (R u70 Z290 70) 78)⟩,⟨(R u87 Z1190 87),(R Z5053 u127 127),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1944,(R Z5840 u124 124),Z1944,Z1944⟩,⟨Z2734,(R Z7253 u28 28),Z2734,Z2734⟩⟩,⟨⟨(R Z509 u90 90),(R Z4484 u102 102),Z7782,(R Z509 u90 90)⟩,⟨(R u26 Z1326 26),Z5358,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z6290 u16 16) u64 64) u80 80),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2892,(R (R Z7347 u16 16) u80 80),Z2892,Z2892⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4774,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1519,(R Z5505 u127 127),Z1519,Z1519⟩,⟨(R u45 Z2311 45),Z6779,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3390,Z7421,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3691,Z7579,(R u65 Z127 65)⟩,⟨Z1077,Z4943,Z1077,Z1077⟩,⟨(R u107 Z1827 107),Z5769,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2558 113),Z7109,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u87 Z336 87),Z4004,(R (R Z7696 u28 28) u64 64),(R u87 Z336 87)⟩,⟨Z1216,(R (R Z5220 u62 62) u126 126),Z1216,Z1216⟩,⟨Z2032,(R (R Z5861 u124 124) u127 127),Z2032,Z2032⟩,⟨Z2804,(R (R (R Z7297 u16 16) u28 28) u80 80),Z2804,Z2804⟩⟩,⟨⟨Z567,Z4576,Z7803,Z567⟩,⟨Z1394,(R Z5382 u102 102),Z1394,Z1394⟩,⟨(R u43 Z2212 43),(R Z6348 u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z2996 u90 90) u124 124),(R (R Z7363 u16 16) u80 80),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R Z933 u90 90),(R Z4805 u102 102),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1584,Z5666,Z1584,Z1584⟩,⟨Z2329,(R Z6805 u64 64),Z2329,Z2329⟩,⟨Z3463,(R Z7443 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z174,Z3758,Z7623,Z174⟩,⟨(R Z1121 u6 6),Z5003,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1862,(R (R Z5787 u124 124) u127 127),Z1862,Z1862⟩,⟨Z2645,(R (R Z7177 u16 16) u80 80),Z2645,Z2645⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),(R (R Z4114 u62 62) u126 126),(R Z7738 u28 28),(R (R Z377 u6 6) u16 16)⟩,⟨(R u87 Z1235 87),(R Z5267 u127 127),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2058,(R Z6028 u64 64),Z2058,Z2058⟩,⟨Z2850,(R (R Z7315 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨Z615,(R (R (R Z4642 u62 62) u102 102) u126 126),(R Z7829 u64 64),Z615⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5402 u127 127),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 Z2236 107),(R Z6550 u28 28),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3105,(R (R (R Z7382 u16 16) u64 64) u80 80),Z3105,Z3105⟩⟩,⟨⟨(R u87 Z981 87),(R (R Z4857 u62 62) u126 126),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1625,(R (R Z5700 u62 62) u126 126),Z1625,Z1625⟩,⟨(R Z2456 u64 64),(R Z6843 u28 28),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3517,Z7464,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3528,Z7474,(R u1 Z8 1)⟩,⟨Z992,Z4863,Z992,Z992⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R (R Z5707 u62 62) u126 126) u127 127),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨Z2475,Z6850,Z2475,Z2475⟩⟩,⟨⟨Z179,Z3763,(R Z7633 u28 28),Z179⟩,⟨(R u70 Z1129 70),(R (R Z5010 u62 62) u126 126),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1869,(R (R (R Z5794 u62 62) u102 102) u126 126),Z1869,Z1869⟩,⟨Z2651,(R (R Z7182 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨(R u70 Z383 70),Z4206,(R Z7744 u28 28),(R u70 Z383 70)⟩,⟨Z1241,Z5273,Z1241,Z1241⟩,⟨Z2063,Z6227,Z2063,Z2063⟩,⟨(R Z2864 u64 64),(R (R Z7320 u16 16) u80 80),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4680,Z7837,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1466,(R Z5409 u124 124),Z1466,Z1466⟩,⟨(R u107 Z2241 107),(R Z6598 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u109 Z3151 109),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨Z35,Z3614,Z7508,Z35⟩,⟨Z1022,(R (R Z4880 u102 102) u124 124),Z1022,Z1022⟩,⟨(R Z1675 u80 80),Z5738,(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u113 Z2513 113),(R (R Z7037 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3824,Z7655,(R u70 (R u65 Z226 65) 70)⟩,⟨(R u87 Z1179 87),(R (R (R Z5034 u62 62) u102 102) u126 126),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1887,(R Z5819 u102 102),Z1887,Z1887⟩,⟨(R u49 Z2694 49),(R Z7226 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u26 Z462 26),(R Z4340 u102 102),(R (R Z7765 u28 28) u64 64),(R u26 Z462 26)⟩,⟨(R Z1304 u90 90),(R (R Z5301 u62 62) u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2094,(R (R Z6260 u16 16) u80 80),Z2094,Z2094⟩,⟨Z2881,(R (R Z7336 u16 16) u80 80),Z2881,Z2881⟩⟩,⟨⟨(R Z746 u16 16),Z4736,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1503,(R Z5481 u102 102),Z1503,Z1503⟩,⟨(R u107 Z2275 107),(R (R Z6768 u16 16) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3322,Z7407,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3656,Z7557,(R u65 Z71 65)⟩,⟨Z1038,Z4925,Z1038,Z1038⟩,⟨(R Z1779 u102 102),Z5756,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u49 Z2530 49),Z7069,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z305,Z3880,Z7679,Z305⟩,⟨(R u87 Z1195 87),Z5198,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R Z1967 u6 6),(R (R Z5848 u62 62) u126 126),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2764,Z7267,Z2764,Z2764⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4506 u62 62) u126 126),Z7788,(R u43 Z531 43)⟩,⟨Z1360,(R (R Z5371 u62 62) u126 126),Z1360,Z1360⟩,⟨Z2176,Z6304,Z2176,Z2176⟩,⟨(R u113 Z2928 113),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4783 u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u78 Z1548 78),Z5654,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 Z2316 109),Z6786,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3397,Z7426,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z150,Z3715,(R (R Z7596 u28 28) u64 64),Z150⟩,⟨Z1096,(R (R Z4950 u62 62) u126 126),Z1096,Z1096⟩,⟨Z1840,Z5775,Z1840,Z1840⟩,⟨(R u49 Z2588 49),Z7148,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z344,(R Z4037 u124 124),Z7708,Z344⟩,⟨Z1221,(R (R Z5256 u62 62) u126 126),Z1221,Z1221⟩,⟨Z2047,(R (R Z5867 u124 124) u127 127),Z2047,Z2047⟩,⟨(R u87 Z2820 87),(R (R Z7302 u16 16) u80 80),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4596,Z7810,(R (R Z590 u16 16) u28 28)⟩,⟨Z1401,(R (R Z5388 u62 62) u126 126),Z1401,Z1401⟩,⟨(R u43 Z2223 43),(R Z6400 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3009 43),(R (R Z7368 u16 16) u80 80),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z959 u23 23),Z4843,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1599,Z5676,Z1599,Z1599⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6813,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3489,(R Z7449 u28 28),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3553,Z7481,(R u65 Z21 65)⟩,⟨Z999,(R Z4867 u127 127),Z999,Z999⟩,⟨Z1653,(R (R Z5715 u62 62) u126 126),Z1653,Z1653⟩,⟨(R Z2485 u80 80),Z6856,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z185,Z3773,Z7641,Z185⟩,⟨Z1134,(R Z5018 u124 124),Z1134,Z1134⟩,⟨Z1875,(R Z5801 u127 127),Z1875,Z1875⟩,⟨Z2667,(R (R Z7186 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨(R u70 Z392 70),Z4240,(R Z7749 u28 28),(R u70 Z392 70)⟩,⟨Z1246,Z5280,Z1246,Z1246⟩,⟨Z2067,(R (R Z6240 u16 16) u80 80),Z2067,Z2067⟩,⟨Z2868,(R (R Z7324 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4702 u62 62) u126 126),Z7843,(R u109 Z657 109)⟩,⟨Z1472,(R Z5414 u127 127),Z1472,Z1472⟩,⟨(R u43 Z2245 43),(R Z6698 u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3235 u64 64),(R (R (R Z7391 u16 16) u64 64) u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3618,(R Z7525 u28 28),(R u1 Z43 1)⟩,⟨Z1026,(R Z4886 u124 124),Z1026,Z1026⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5744 u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2517 113),(R (R Z7055 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3831,(R Z7659 u64 64),(R u65 Z239 65)⟩,⟨(R u87 Z1183 87),Z5042,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u45 Z1892 45),(R Z5828 u102 102),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2714 113),Z7236,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z486 78),Z4356,Z7772,(R u78 Z486 78)⟩,⟨(R u26 Z1313 26),(R (R Z5308 u62 62) u126 126),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R Z2098 u102 102),(R (R Z6274 u16 16) u80 80),(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2885,(R (R Z7340 u16 16) u80 80),Z2885,Z2885⟩⟩,⟨⟨Z750,Z4744,Z750,Z750⟩,⟨Z1510,(R (R Z5487 u102 102) u127 127),Z1510,Z1510⟩,⟨(R u45 Z2300 45),(R (R Z6772 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3339,Z7411,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3675,(R Z7568 u28 28),(R u1 Z100 1)⟩,⟨Z1042,Z4930,Z1042,Z1042⟩,⟨Z1784,(R Z5760 u127 127),Z1784,Z1784⟩,⟨(R u113 Z2551 113),Z7078,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z328,Z3884,(R Z7684 u64 64),Z328⟩,⟨(R u87 Z1199 87),Z5203,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2017,Z5853,Z2017,Z2017⟩,⟨(R Z2783 u102 102),Z7285,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4545 u62 62) u126 126),Z7792,(R u107 Z548 107)⟩,⟨(R Z1385 u28 28),Z5375,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2197,(R Z6312 u28 28),Z2197,Z2197⟩,⟨Z2942,(R (R (R Z7356 u16 16) u28 28) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u26 Z894 26),Z4792,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1572,Z5658,Z1572,Z1572⟩,⟨(R u109 Z2322 109),Z6791,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3433,Z7431,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z160,Z3721,(R Z7604 u64 64),Z160⟩,⟨Z1102,(R (R Z4964 u62 62) u126 126),Z1102,Z1102⟩,⟨Z1849,Z5779,Z1849,Z1849⟩,⟨(R u113 Z2605 113),Z7163,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z353,(R Z4048 u127 127),(R Z7729 u64 64),Z353⟩,⟨(R u87 Z1228 87),(R Z5260 u102 102),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2051,(R (R (R (R Z5872 u62 62) u124 124) u126 126) u127 127),Z2051,Z2051⟩,⟨(R Z2834 u127 127),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z605,(R (R Z4616 u62 62) u126 126),(R Z7816 u64 64),Z605⟩,⟨Z1411,(R Z5393 u102 102),Z1411,Z1411⟩,⟨(R u107 Z2227 107),Z6458,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7372 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u87 Z968 87),(R Z4848 u127 127),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1604,Z5688,Z1604,Z1604⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6822,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3498,Z7453,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,(R Z7487 u64 64),(R u65 Z25 65)⟩,⟨Z1008,Z4871,Z1008,Z1008⟩,⟨Z1660,(R Z5722 u124 124),Z1660,Z1660⟩,⟨(R u49 Z2505 49),(R Z6862 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z189,Z3800,(R Z7645 u28 28),Z189⟩,⟨(R u70 Z1138 70),Z5023,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1879,(R (R Z5805 u62 62) u126 126),Z1879,Z1879⟩,⟨(R Z2676 u124 124),Z7191,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z406,Z4268,(R Z7755 u28 28),Z406⟩,⟨(R u26 Z1255 26),(R Z5284 u127 127),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2080,(R (R Z6248 u16 16) u80 80),Z2080,Z2080⟩,⟨Z2873,(R (R Z7328 u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4716 u62 62) u126 126),(R Z7850 u64 64),(R u109 Z664 109)⟩,⟨Z1489,(R Z5446 u102 102),Z1489,Z1489⟩,⟨(R u43 Z2249 43),Z6739,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R Z7395 u16 16) u80 80),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,Z7532,(R u65 Z63 65)⟩,⟨Z1030,Z4894,Z1030,Z1030⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5748 u62 62) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2522,(R (R Z7059 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z3860,Z7665,(R u78 (R u70 Z284 70) 78)⟩,⟨(R u87 Z1187 87),(R Z5048 u124 124),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u109 Z1930 109),(R (R (R (R Z5835 u62 62) u102 102) u124 124) u126 126),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2725 113),(R Z7247 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u78 Z498 78),(R Z4368 u127 127),Z7777,(R u78 Z498 78)⟩,⟨(R u26 Z1317 26),(R (R Z5325 u62 62) u126 126),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6286 u16 16) u80 80),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2889,(R (R Z7344 u16 16) u80 80),Z2889,Z2889⟩⟩,⟨⟨(R Z774 u80 80),Z4768,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1516,(R (R Z5501 u62 62) u126 126),Z1516,Z1516⟩,⟨(R u45 Z2308 45),(R (R Z6776 u16 16) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3359,Z7417,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3684,Z7574,(R u65 Z118 65)⟩,⟨(R u87 Z1070 87),(R Z4936 u127 127),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u107 Z1815 107),(R (R (R Z5766 u62 62) u102 102) u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2555 113),Z7102,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3984,(R Z7693 u28 28),(R u87 Z332 87)⟩,⟨Z1213,(R Z5207 u127 127),Z1213,Z1213⟩,⟨Z2022,(R (R Z5858 u62 62) u126 126),Z2022,Z2022⟩,⟨Z2787,(R (R Z7294 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u107 Z557 107),(R Z4558 u102 102),Z7797,(R u107 Z557 107)⟩,⟨Z1390,(R Z5379 u124 124),Z1390,Z1390⟩,⟨Z2204,Z6342,Z2204,Z2204⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R (R Z7360 u16 16) u28 28) u80 80),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z4797 u62 62) u126 126),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1578,(R Z5662 u127 127),Z1578,Z1578⟩,⟨(R u109 Z2326 109),Z6801,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3439,Z7435,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z165,Z3735,Z7613,Z165⟩,⟨Z1110,(R (R Z5000 u62 62) u126 126),Z1110,Z1110⟩,⟨Z1858,(R (R Z5784 u62 62) u126 126),Z1858,Z1858⟩,⟨(R u113 Z2617 113),(R (R Z7174 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z372,(R Z4092 u102 102),(R Z7735 u28 28),Z372⟩,⟨(R u87 Z1232 87),Z5264,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2055,Z5984,Z2055,Z2055⟩,⟨Z2844,(R (R (R Z7310 u16 16) u28 28) u80 80),Z2844,Z2844⟩⟩,⟨⟨(R Z612 u80 80),(R Z4630 u102 102),(R Z7822 u64 64),(R Z612 u80 80)⟩,⟨Z1447,Z5397,Z1447,Z1447⟩,⟨(R u107 Z2232 107),Z6482,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3076 u28 28),(R (R Z7378 u16 16) u80 80),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z972,Z4854,Z972,Z972⟩,⟨(R u87 Z1612 87),(R (R Z5696 u62 62) u126 126),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6828 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3505,Z7458,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3589,Z7503,(R u65 Z29 65)⟩,⟨Z1018,(R Z4875 u127 127),Z1018,Z1018⟩,⟨Z1669,(R (R (R Z5730 u62 62) u102 102) u126 126),Z1669,Z1669⟩,⟨(R u113 Z2509 113),Z6875,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z194,Z3817,(R Z7650 u28 28),Z194⟩,⟨(R u87 Z1175 87),(R Z5028 u127 127),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1883,(R Z5813 u127 127),Z1883,Z1883⟩,⟨(R Z2680 u124 124),Z7200,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4296,(R Z7760 u28 28),(R u65 Z446 65)⟩,⟨Z1296,Z5293,Z1296,Z1296⟩,⟨Z2084,(R (R (R Z6254 u16 16) u28 28) u80 80),Z2084,Z2084⟩,⟨Z2877,(R (R Z7332 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R (R Z4730 u62 62) u126 126) u127 127),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1497,(R Z5461 u124 124),Z1497,Z1497⟩,⟨(R u107 Z2269 107),(R (R Z6764 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7401 u28 28),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3649,Z7542,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1034,(R (R (R Z4901 u62 62) u124 124) u126 126),Z1034,Z1034⟩,⟨Z1755,(R (R (R Z5752 u62 62) u126 126) u127 127),Z1755,Z1755⟩,⟨(R u49 Z2526 49),(R (R Z7063 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R u70 Z296 70) u102 102),Z3864,Z7674,(R (R u70 Z296 70) u102 102)⟩,⟨(R u87 Z1191 87),(R (R (R Z5054 u62 62) u124 124) u126 126),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1955,(R (R Z5841 u62 62) u126 126),Z1955,Z1955⟩,⟨Z2750,(R Z7255 u28 28),Z2750,Z2750⟩⟩,⟨⟨Z512,Z4492,Z7783,Z512⟩,⟨(R u26 Z1327 26),(R (R Z5361 u62 62) u126 126),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2893,(R (R Z7348 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4777,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u26 Z1520 26),(R (R (R Z5506 u62 62) u124 124) u126 126),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u45 Z2312 45),Z6780,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3392,(R Z7422 u64 64),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3707,Z7584,(R u65 Z128 65)⟩,⟨(R u87 Z1082 87),(R Z4944 u102 102),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u107 Z1828 107),(R Z5771 u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2574,(R Z7132 u28 28),Z2574,Z2574⟩⟩,⟨⟨(R u87 Z340 87),Z4006,Z7701,(R u87 Z340 87)⟩,⟨Z1217,(R Z5221 u127 127),Z1217,Z1217⟩,⟨Z2035,(R (R (R Z5862 u62 62) u126 126) u127 127),Z2035,Z2035⟩,⟨(R Z2809 u23 23),(R (R Z7298 u16 16) u80 80),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z4582 u62 62) u126 126),Z7804,(R (R Z586 u16 16) u28 28)⟩,⟨Z1395,Z5383,Z1395,Z1395⟩,⟨(R u43 Z2213 43),Z6354,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R Z7364 u16 16) u80 80),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R Z934 u90 90),Z4809,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1585,Z5668,Z1585,Z1585⟩,⟨(R u45 Z2330 45),Z6806,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3464,(R Z7444 u28 28),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z175,Z3759,Z7624,Z175⟩,⟨(R u70 Z1124 70),(R Z5004 u102 102),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1863,(R (R (R Z5788 u62 62) u126 126) u127 127),Z1863,Z1863⟩,⟨Z2646,(R (R (R Z7178 u16 16) u28 28) u80 80),Z2646,Z2646⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4115 u62 62) u126 126),(R Z7739 u28 28),(R Z378 u16 16)⟩,⟨(R u87 Z1236 87),(R Z5269 u102 102),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2059,(R (R Z6170 u16 16) u80 80),Z2059,Z2059⟩,⟨Z2852,(R (R Z7316 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R Z616 u80 80),(R (R (R Z4644 u62 62) u102 102) u126 126),(R Z7832 u64 64),(R Z616 u80 80)⟩,⟨(R (R Z1462 u90 90) u124 124),Z5403,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u107 Z2237 107),(R Z6552 u28 28),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u45 Z3117 45),(R (R Z7383 u16 16) u80 80),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z982,(R Z4858 u127 127),Z982,Z982⟩,⟨Z1627,(R Z5701 u127 127),Z1627,Z1627⟩,⟨(R Z2457 u16 16),(R Z6844 u28 28),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3519,(R Z7467 u64 64),Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3545,(R Z7478 u64 64),(R u1 Z18 1)⟩,⟨Z993,Z4864,Z993,Z993⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z5709 u102 102),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨Z2482,Z6851,Z2482,Z2482⟩⟩,⟨⟨Z181,Z3764,Z7634,Z181⟩,⟨(R u70 Z1131 70),(R Z5011 u127 127),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1870,(R (R Z5795 u102 102) u127 127),Z1870,Z1870⟩,⟨Z2660,(R (R Z7183 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨Z386,Z4208,(R Z7746 u28 28),Z386⟩,⟨Z1242,(R (R Z5275 u62 62) u126 126),Z1242,Z1242⟩,⟨Z2064,(R (R Z6234 u16 16) u80 80),Z2064,Z2064⟩,⟨(R Z2865 u64 64),(R (R Z7321 u16 16) u80 80),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4686 u62 62) u126 126),(R Z7839 u64 64),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1467,(R (R Z5410 u62 62) u126 126),Z1467,Z1467⟩,⟨Z2242,(R Z6600 u64 64),Z2242,Z2242⟩,⟨(R (R Z3153 u126 126) u127 127),(R (R Z7388 u16 16) u80 80),(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3615,(R Z7511 u64 64),(R u1 Z37 1)⟩,⟨Z1023,(R (R (R Z4881 u62 62) u102 102) u126 126),Z1023,Z1023⟩,⟨(R Z1676 u80 80),Z5739,(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u113 Z2514 113),Z7047,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3825,Z7656,(R u70 (R u65 Z227 65) 70)⟩,⟨(R u87 Z1180 87),(R (R Z5035 u102 102) u127 127),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1888,(R (R (R Z5821 u62 62) u102 102) u126 126),Z1888,Z1888⟩,⟨(R u113 Z2708 113),(R Z7228 u28 28),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z463,Z4342,(R (R Z7768 u28 28) u64 64),Z463⟩,⟨(R Z1305 u90 90),(R (R Z5305 u62 62) u126 126),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2095,(R (R Z6264 u16 16) u80 80),Z2095,Z2095⟩,⟨Z2882,(R (R Z7337 u16 16) u80 80),Z2882,Z2882⟩⟩,⟨⟨(R Z747 u16 16),Z4739,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1506,(R Z5484 u102 102),Z1506,Z1506⟩,⟨(R u107 Z2277 107),(R (R (R Z6769 u16 16) u28 28) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3328,Z7408,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z88,Z3671,Z7558,Z88⟩,⟨Z1039,Z4927,Z1039,Z1039⟩,⟨(R Z1780 u102 102),Z5757,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u49 Z2532 49),(R Z7072 u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z309,Z3881,(R Z7681 u64 64),Z309⟩,⟨(R u87 Z1196 87),Z5199,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R Z1969 u6 6),(R (R (R Z5850 u62 62) u124 124) u126 126),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2773,(R Z7271 u64 64),Z2773,Z2773⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4508 u62 62) u126 126),Z7789,(R u107 Z542 107)⟩,⟨Z1371,(R Z5372 u127 127),Z1371,Z1371⟩,⟨Z2177,Z6306,Z2177,Z2177⟩,⟨(R u113 Z2930 113),(R (R (R Z7353 u16 16) u28 28) u80 80),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4789,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u78 Z1553 78),(R Z5655 u102 102),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2317 109),Z6788,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3399,Z7428,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z156,Z3716,Z7599,Z156⟩,⟨Z1097,(R Z4951 u127 127),Z1097,Z1097⟩,⟨Z1841,(R Z5776 u124 124),Z1841,Z1841⟩,⟨(R u113 Z2602 113),(R Z7151 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u87 Z345 87),(R Z4039 u124 124),(R Z7711 u64 64),(R u87 Z345 87)⟩,⟨(R Z1223 u23 23),(R Z5257 u127 127),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2048,(R (R (R Z5868 u62 62) u126 126) u127 127),Z2048,Z2048⟩,⟨(R u87 Z2823 87),(R (R Z7303 u16 16) u80 80),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4608,(R Z7811 u64 64),(R (R Z591 u16 16) u28 28)⟩,⟨Z1407,(R Z5389 u127 127),Z1407,Z1407⟩,⟨(R u43 Z2224 43),Z6404,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3018 43),(R (R (R Z7369 u16 16) u64 64) u80 80),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z960,Z4844,Z960,Z960⟩,⟨(R u87 Z1600 87),(R (R Z5678 u62 62) u126 126),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6814,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3491,(R Z7450 u28 28),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3563,(R Z7482 u64 64),(R u65 Z22 65)⟩,⟨Z1001,(R Z4868 u102 102),Z1001,Z1001⟩,⟨Z1655,(R Z5716 u127 127),Z1655,Z1655⟩,⟨(R Z2486 u80 80),Z6857,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z186,Z3793,(R Z7642 u64 64),Z186⟩,⟨(R u70 Z1135 70),(R (R Z5019 u62 62) u126 126),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1876,Z5802,Z1876,Z1876⟩,⟨Z2670,(R (R (R Z7187 u16 16) u64 64) u80 80),Z2670,Z2670⟩⟩,⟨⟨(R u70 Z395 70),(R (R Z4246 u62 62) u126 126),(R Z7752 u28 28),(R u70 Z395 70)⟩,⟨Z1247,Z5281,Z1247,Z1247⟩,⟨Z2068,(R (R Z6242 u16 16) u80 80),Z2068,Z2068⟩,⟨Z2869,(R (R Z7325 u16 16) u80 80),Z2869,Z2869⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4704 u62 62) u126 126),(R Z7845 u64 64),(R u109 Z659 109)⟩,⟨Z1473,(R (R (R Z5415 u62 62) u124 124) u126 126),Z1473,Z1473⟩,⟨(R u43 Z2246 43),(R (R Z6732 u16 16) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3236 u64 64),(R (R Z7392 u16 16) u80 80),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3619,(R Z7526 u28 28),(R u1 Z44 1)⟩,⟨Z1027,(R (R Z4887 u62 62) u126 126),Z1027,Z1027⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5745 u62 62) u126 126),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2518 113),(R (R Z7056 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3854,Z7662,(R u78 (R u70 Z275 70) 78)⟩,⟨(R u87 Z1184 87),Z5043,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u45 Z1898 45),(R (R (R Z5830 u62 62) u102 102) u126 126),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2718 113),(R Z7238 u28 28),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z489,(R (R Z4362 u62 62) u126 126),Z7774,Z489⟩,⟨(R u26 Z1314 26),(R Z5309 u127 127),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R Z2099 u102 102),(R (R Z6276 u16 16) u80 80),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2886,(R (R Z7341 u16 16) u80 80),Z2886,Z2886⟩⟩,⟨⟨Z764,Z4745,Z764,Z764⟩,⟨Z1513,(R Z5491 u124 124),Z1513,Z1513⟩,⟨(R u45 Z2301 45),(R (R Z6773 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3351,Z7412,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3680,Z7569,(R u65 Z115 65)⟩,⟨(R Z1064 u23 23),Z4932,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u43 Z1789 43),(R Z5761 u102 102),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2552 113),(R Z7081 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3885,(R Z7686 u64 64),(R u87 Z329 87)⟩,⟨(R u87 Z1200 87),Z5204,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2018,(R Z5854 u124 124),Z2018,Z2018⟩,⟨(R (R Z2784 u102 102) u126 126),Z7288,(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4546 u62 62) u126 126),(R Z7793 u64 64),(R u107 Z551 107)⟩,⟨Z1387,Z5376,Z1387,Z1387⟩,⟨Z2201,Z6314,Z2201,Z2201⟩,⟨Z2946,(R (R (R Z7357 u16 16) u28 28) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z906,Z4793,Z906,Z906⟩,⟨Z1573,Z5659,Z1573,Z1573⟩,⟨(R u109 Z2323 109),(R Z6792 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3434,Z7432,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z161,Z3722,Z7608,Z161⟩,⟨Z1104,(R Z4965 u127 127),Z1104,Z1104⟩,⟨Z1850,(R Z5780 u124 124),Z1850,Z1850⟩,⟨(R u113 Z2612 113),(R Z7166 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z359,Z4056,(R Z7732 u64 64),Z359⟩,⟨(R u87 Z1229 87),Z5261,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2052,Z5972,Z2052,Z2052⟩,⟨Z2840,(R (R Z7307 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z606,(R Z4624 u102 102),(R Z7817 u64 64),Z606⟩,⟨Z1412,(R (R Z5394 u102 102) u124 124),Z1412,Z1412⟩,⟨(R u107 Z2228 107),Z6460,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3073 u64 64),(R (R Z7375 u16 16) u80 80),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u87 Z969 87),Z4849,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u87 Z1606 87),(R (R Z5691 u62 62) u126 126),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6823,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3500,Z7455,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3574,(R Z7488 u64 64),(R u65 Z26 65)⟩,⟨(R Z1015 u28 28),Z4872,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1662,(R (R Z5723 u62 62) u126 126),Z1662,Z1662⟩,⟨(R u113 Z2506 113),Z6869,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z190,Z3810,(R Z7646 u28 28),Z190⟩,⟨(R u70 Z1140 70),Z5025,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1880,Z5807,Z1880,Z1880⟩,⟨Z2677,(R Z7192 u28 28),Z2677,Z2677⟩⟩,⟨⟨(R u1 Z414 1),Z4270,(R Z7757 u28 28),(R u1 Z414 1)⟩,⟨Z1280,(R Z5285 u102 102),Z1280,Z1280⟩,⟨Z2081,(R (R Z6250 u16 16) u80 80),Z2081,Z2081⟩,⟨Z2874,(R (R Z7329 u16 16) u80 80),Z2874,Z2874⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R (R Z4722 u62 62) u124 124) u126 126),(R Z7851 u64 64),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1493,Z5448,Z1493,Z1493⟩,⟨(R u43 Z2250 43),Z6743,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z7396 u16 16) u64 64) u80 80),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,Z7534,(R u65 Z64 65)⟩,⟨Z1031,(R (R Z4896 u62 62) u126 126),Z1031,Z1031⟩,⟨Z1731,(R Z5749 u127 127),Z1731,Z1731⟩,⟨(R u49 Z2523 49),(R (R Z7060 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u70 Z285 70),Z3861,Z7667,(R u70 Z285 70)⟩,⟨(R u87 Z1188 87),(R (R Z5049 u62 62) u126 126),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u109 Z1931 109),(R (R (R (R Z5837 u62 62) u102 102) u126 126) u127 127),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2726 113),(R Z7248 u28 28),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z500,Z4470,Z7778,Z500⟩,⟨(R u26 Z1324 26),Z5353,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6288 u16 16) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2890,(R (R Z7345 u16 16) u80 80),Z2890,Z2890⟩⟩,⟨⟨(R Z775 u80 80),Z4769,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1517,(R Z5503 u124 124),Z1517,Z1517⟩,⟨(R u45 Z2309 45),(R (R Z6777 u16 16) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3384,Z7418,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3686,Z7576,(R u65 Z125 65)⟩,⟨(R u87 Z1071 87),Z4941,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u107 Z1818 107),(R (R Z5767 u102 102) u127 127),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2556 113),Z7103,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3990,(R Z7694 u28 28),(R u87 Z334 87)⟩,⟨Z1214,Z5215,Z1214,Z1214⟩,⟨Z2025,(R Z5859 u127 127),Z2025,Z2025⟩,⟨Z2795,(R (R Z7295 u16 16) u80 80),Z2795,Z2795⟩⟩,⟨⟨(R u107 Z558 107),Z4562,Z7798,(R u107 Z558 107)⟩,⟨Z1391,(R (R Z5380 u62 62) u126 126),Z1391,Z1391⟩,⟨Z2206,Z6344,Z2206,Z2206⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z931 u90 90),(R Z4798 u127 127),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1579,(R Z5664 u102 102),Z1579,Z1579⟩,⟨(R u109 Z2327 109),Z6802,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3460,Z7440,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z172,Z3739,Z7618,Z172⟩,⟨Z1113,(R Z5001 u127 127),Z1113,Z1113⟩,⟨Z1859,(R Z5785 u127 127),Z1859,Z1859⟩,⟨Z2626,(R (R Z7175 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R (R Z374 u6 6) u16 16),Z4100,(R Z7736 u28 28),(R (R Z374 u6 6) u16 16)⟩,⟨(R u87 Z1233 87),(R Z5265 u124 124),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2056,Z6012,Z2056,Z2056⟩,⟨Z2846,(R (R Z7311 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R Z613 u80 80),(R Z4632 u102 102),Z7823,(R Z613 u80 80)⟩,⟨Z1456,Z5398,Z1456,Z1456⟩,⟨(R u107 Z2234 107),(R Z6490 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z7379 u16 16) u80 80),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u87 Z979 87),Z4855,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u87 Z1615 87),(R Z5697 u127 127),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨Z2435,(R Z6839 u28 28),Z2435,Z2435⟩,⟨Z3506,Z7459,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3591,Z7505,(R u65 Z30 65)⟩,⟨Z1019,(R Z4876 u102 102),Z1019,Z1019⟩,⟨(R Z1672 u80 80),Z5733,(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u113 Z2510 113),(R Z6877 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3818,(R (R Z7651 u28 28) u64 64),(R u1 Z206 1)⟩,⟨(R u87 Z1176 87),(R Z5029 u102 102),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1884,(R (R (R Z5814 u62 62) u124 124) u126 126),Z1884,Z1884⟩,⟨Z2681,(R Z7201 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4306 u62 62) u126 126),(R Z7761 u28 28),(R u65 Z449 65)⟩,⟨Z1299,(R Z5295 u124 124),Z1299,Z1299⟩,⟨Z2085,(R (R (R Z6255 u16 16) u28 28) u80 80),Z2085,Z2085⟩,⟨Z2878,(R (R (R Z7333 u16 16) u28 28) u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(R (R (R Z4731 u62 62) u126 126) u127 127),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1498,(R (R Z5462 u62 62) u126 126),Z1498,Z1498⟩,⟨(R u107 Z2270 107),(R (R Z6765 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3317,Z7402,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3652,(R Z7545 u64 64),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1035,(R (R Z4902 u124 124) u127 127),Z1035,Z1035⟩,⟨Z1771,(R Z5753 u102 102),Z1771,Z1771⟩,⟨(R u49 Z2527 49),(R (R Z7064 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z300,Z3866,Z7675,Z300⟩,⟨(R u87 Z1192 87),(R (R Z5055 u124 124) u127 127),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1964,Z5843,Z1964,Z1964⟩,⟨(R Z2756 u62 62),(R (R Z7256 u28 28) u64 64),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u43 Z519 43),Z4496,Z7784,(R u43 Z519 43)⟩,⟨(R (R u26 Z1328 26) u28 28),(R Z5362 u127 127),(R (R u26 Z1328 26) u28 28),(R (R u26 Z1328 26) u28 28)⟩,⟨Z2155,Z6296,Z2155,Z2155⟩,⟨(R u49 Z2895 49),(R (R Z7349 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4779,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u26 Z1524 26),(R (R Z5507 u124 124) u127 127),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u109 Z2313 109),Z6781,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3393,Z7423,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3708,(R Z7587 u64 64),(R u65 Z130 65)⟩,⟨(R u87 Z1083 87),Z4945,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1833,(R (R Z5772 u62 62) u126 126),Z1833,Z1833⟩,⟨Z2575,Z7139,Z2575,Z2575⟩⟩,⟨⟨Z341,Z4016,Z7703,Z341⟩,⟨Z1218,Z5247,Z1218,Z1218⟩,⟨Z2043,(R (R Z5864 u62 62) u126 126),Z2043,Z2043⟩,⟨(R Z2810 u23 23),(R (R Z7299 u16 16) u80 80),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4584 u62 62) u126 126),(R Z7807 u64 64),(R Z587 u16 16)⟩,⟨Z1397,Z5384,Z1397,Z1397⟩,⟨(R u43 Z2214 43),Z6356,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R Z7365 u16 16) u80 80),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z936,(R Z4810 u124 124),Z936,Z936⟩,⟨Z1588,(R (R Z5670 u62 62) u126 126),Z1588,Z1588⟩,⟨(R u45 Z2331 45),Z6809,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3465,(R Z7445 u28 28),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z176,Z3760,(R Z7626 u64 64),Z176⟩,⟨Z1126,Z5005,Z1126,Z1126⟩,⟨Z1864,(R Z5789 u102 102),Z1864,Z1864⟩,⟨Z2647,(R (R Z7179 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),(R (R Z4116 u62 62) u126 126),(R (R Z7740 u28 28) u64 64),(R (R Z379 u6 6) u16 16)⟩,⟨(R u87 Z1237 87),Z5270,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2060,(R (R Z6172 u16 16) u80 80),Z2060,Z2060⟩,⟨Z2853,(R (R Z7317 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4648 u102 102) u127 127),Z7833,(R Z617 u80 80)⟩,⟨(R (R Z1463 u90 90) u124 124),Z5404,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u107 Z2238 107),(R Z6554 u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u45 Z3119 45),(R (R Z7384 u16 16) u80 80),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z986,Z4859,Z986,Z986⟩,⟨(R (R Z1646 u16 16) u28 28),(R (R Z5703 u62 62) u126 126),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6847 u28 28) u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3521,Z7468,Z3521,Z3521⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37203 ok37203)
