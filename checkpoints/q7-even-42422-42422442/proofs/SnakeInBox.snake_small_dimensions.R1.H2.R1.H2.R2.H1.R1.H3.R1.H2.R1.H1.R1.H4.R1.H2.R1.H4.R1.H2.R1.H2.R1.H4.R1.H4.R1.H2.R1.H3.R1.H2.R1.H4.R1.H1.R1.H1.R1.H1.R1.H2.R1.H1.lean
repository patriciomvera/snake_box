import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s13283 : Store4 := (node (node (node (node (node (node (lf 1597575) (lf 8560081958509419560968) (lf 1597575) (lf 1597575)) (lf 1071971074416623758) (lf 3457357) (lf 105557411610654)) (node (node (lf 1466531) (lf 1071934784022216718) (lf 1466531) (lf 1466531)) (lf 6510321749) (lf 13087211550) (lf 109959216431144)) (node (node (lf 61026184060943) (lf 8707655929791062081578) (lf 61026184060943) (lf 61026184060943)) (lf 139104396091597) (lf 864770297587630096) (lf 1135020364117164078)) (node (lf 4228341815) (lf 1007675) (lf 3087335448) (lf 1135012667536113728))) (node (node (node (lf 13422895238) (lf 11006148620) (lf 13422895238) (lf 13422895238)) (lf 62127843385361) (lf 3440987) (lf 105561169854494)) (node (node (lf 57727649128487) (lf 129754184122416) (lf 57727649128487) (lf 57727649128487)) (lf 1876131) (lf 900827140743299136) (lf 927836086473179180)) (node (node (lf 62125695672337) (lf 1044931877553012784) (lf 62125695672337) (lf 62125695672337)) (lf 132507192090831) (lf 774698308798349328) (lf 8855446061760190873654)) (node (lf 12953518256) (lf 991345) (lf 1135001672419213336) (lf 927853681478058060))) (node (node (node (lf 44531361898509) (lf 828755793682972684) (lf 44531361898509) (lf 44531361898509)) (lf 123709085524113) (lf 3506559) (lf 1135039055815114782)) (node (node (lf 26941055131685) (lf 747687702123823140) (lf 26941055131685) (lf 26941055131685)) (lf 15906676901) (lf 112163273244748) (lf 864785694508711980)) (node (node (lf 1499191) (lf 1099005860212703292) (lf 1499191) (lf 1499191)) (lf 7584161841) (lf 7527172381168909221904) (lf 112158239719482)) (node (lf 57729259970569) (lf 3547567) (lf 109956800512024) (lf 1135039055815114836))) (node (node (node (lf 3691192343) (lf 130849266171916) (lf 3691192343) (lf 3691192343)) (lf 135254427353238) (lf 107215269134360) (lf 1080963973643681832)) (node (node (lf 33538124849165) (lf 1044925280483246116) (lf 33538124849165) (lf 33538124849165)) (lf 1080992019110461640) (lf 900799095143333904) (lf 1080958476622889004)) (node (lf 66524816023593) (lf 68727597867093) (lf 79172890951696) (lf 8265060184905422045248)) (node (lf 59928820162573) (lf 3490079) (lf 138546787581976) (lf 104462731952136)))) (node (node (node (node (lf 2617319431) (lf 936823494652952584) (lf 2617319431) (lf 2617319431)) (lf 53331750412365) (lf 3457359) (lf 100059450884126)) (node (node (lf 88859811084653856798556166) (lf 96768029491236) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8389369941) (lf 138551552344104) (lf 1080977167783411752)) (node (node (lf 61027123585067) (lf 936842186350624810) (lf 61027123585067) (lf 61027123585067)) (lf 139104127393965) (lf 79170474672144) (lf 131949449314350)) (node (lf 34638307647519) (lf 2072820) (lf 5637472280) (lf 9298077857433082495048))) (node (node (node (lf 1171471) (lf 13153894412) (lf 1171471) (lf 1171471)) (lf 114912858316945) (lf 3440993) (lf 112155823800350)) (node (node (lf 57727649128485) (lf 15838576700) (lf 57727649128485) (lf 57727649128485)) (lf 1990891) (lf 1008911880586788928) (lf 94566053429292)) (node (node (lf 132503030833297) (lf 882806686598266936) (lf 132503030833297) (lf 132503030833297)) (lf 1080995317913796814) (lf 1134986279256440848) (lf 9298239977124063477814)) (node (lf 46734412161093) (lf 925761) (lf 1080963973643681816) (lf 1135019264605585484))) (node (node (node (lf 44531361882121) (lf 1044928579017981964) (lf 44531361882121) (lf 44531361882121)) (lf 696403) (lf 107212047712272) (lf 1008900880973791272)) (node (node (lf 33538124898341) (lf 765702100633337892) (lf 33538124898341) (lf 33538124898341)) (lf 7449927719) (lf 123158389325908) (lf 900814491527741484)) (node (lf 9076653869361651925158) (lf 132507192107185) (lf 900799098364952592) (lf 123153356161082)) (node (lf 99135754527527676485861384) (lf 3440913) (lf 112155823800344) (lf 1135030259722158176))) (node (node (node (lf 1261056277933662230) (lf 96766553096206) (lf 1261056277933662230) (lf 1261056277933662230)) (lf 8120901717) (lf 123158389325848) (lf 131948912001064)) (node (node (lf 97318390292645) (lf 9003074047650059616292) (lf 97318390292645) (lf 97318390292645)) (lf 7449976939) (lf 1080943082922508304) (lf 105557411708974)) (node (lf 12886417590) (lf 991351) (lf 9298167898639304491024) (lf 8265069192104676802624)) (node (lf 129756332400836) (lf 3424567) (lf 131948911853598) (lf 130851011411976)))) (node (node (node (node (lf 7305658333200028598407) (lf 1098953083654209544) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 44535523123217) (lf 3473749) (lf 109955995090974)) (node (node (lf 126456052375714) (lf 11140562982) (lf 126456052375714) (lf 126456052375714)) (lf 15101264080) (lf 123158389325870) (lf 1080987063388209192)) (node (node (lf 61027123585039) (lf 7231979454286396899370) (lf 61027123585039) (lf 61027123585039)) (lf 9298240007368015970476) (lf 1134986279256391696) (lf 100063611666486)) (node (lf 1573055) (lf 1007679) (lf 94561087356952) (lf 9298086864632337252424))) (node (node (node (lf 43433863667727) (lf 828752495148040204) (lf 43433863667727) (lf 43433863667727)) (lf 123709085573265) (lf 3482023) (lf 113257751363614)) (node (node (lf 31339370061833) (lf 129755526299716) (lf 31339370061833) (lf 31339370061833)) (lf 1597603) (lf 107215269593152) (lf 819749698234925100)) (node (node (lf 131953275011216) (lf 1098979471933276216) (lf 131953275011216) (lf 131953275011216)) (lf 1974385) (lf 1080943082922786832) (lf 105558753935418)) (node (lf 125357748953282) (lf 8389599297) (lf 109955995090968) (lf 9298239989218691383372))) (node (node (node (lf 97316511015049) (lf 855780690384781324) (lf 97316511015049) (lf 97316511015049)) (lf 729159) (lf 878307490117713936) (lf 109955994992680)) (node (node (lf 59927477723179) (lf 792723698397610020) (lf 59927477723179) (lf 59927477723179)) (lf 9076870068535266164902) (lf 123158389522528) (lf 927836086876094508)) (node (lf 1515577) (lf 132507057660081) (lf 918813496874467344) (lf 7527172407557188288576)) (node (lf 128107668971721) (lf 3408153) (lf 113257751363608) (lf 74770817318920))) (node (node (node (lf 157234323775510) (lf 738668408241160206) (lf 157234323775510) (lf 157234323775510)) (lf 6510288921) (lf 13086556190) (lf 1008911876090232872)) (node (node (lf 96768634470564) (lf 828753594928267302) (lf 96768634470564) (lf 96768634470564)) (lf 1941613) (lf 774698303697960976) (lf 1008911876090232878)) (node (lf 1564735) (lf 16577781943) (lf 2684600344) (lf 1008911876090396736)) (node (lf 61028197523471) (lf 3195205) (lf 900814488306286622) (lf 738665109706276872)))) (node (node (node (node (lf 40134926082057) (lf 8560226073697495678984) (lf 40134926082057) (lf 40134926082057)) (lf 44535388905489) (lf 3473751) (lf 927847081589604382)) (node (node (lf 22542605918217) (lf 11408998442) (lf 22542605918217) (lf 22542605918217)) (lf 15101264080) (lf 113262784528442) (lf 1135039055815114792)) (node (node (lf 26941189333009) (lf 8707691961886615994416) (lf 26941189333009) (lf 26941189333009)) (lf 7584211023) (lf 7527046280379342618640) (lf 9298059833138968330294)) (node (lf 4362543153) (lf 1024121) (lf 94563637493784) (lf 9298239987019668127816))) (node (node (node (lf 13825605775) (lf 1044925280483049484) (lf 13825605775) (lf 13825605775)) (lf 132506252353741) (lf 3359103) (lf 1080987063388209182)) (node (node (lf 11544125602) (lf 129757942218856) (lf 11544125602) (lf 11544125602)) (lf 16443580645) (lf 109964249989192) (lf 7527136367765052981292)) (node (node (lf 1515685) (lf 1098986069003108412) (lf 1515685) (lf 1515685)) (lf 7584211025) (lf 8265006115321614434320) (lf 927851479636181050)) (node (lf 15503843527) (lf 8121098305) (lf 918839882200645656) (lf 9298239990318203011150))) (node (node (node (lf 936845489248256136) (lf 104457765879820) (lf 936845489248256136) (lf 936845489248256136)) (lf 1777863) (lf 107212048367632) (lf 131948911902760)) (node (node (lf 59926672416805) (lf 8707691955289546227748) (lf 59926672416805) (lf 59926672416805)) (lf 66527500509225) (lf 138551552344184) (lf 94566053740588)) (node (lf 31339772715033) (lf 1085498367919390896) (lf 927820696129224720) (lf 900825486644019264)) (node (lf 7969930299079227113608) (lf 3359007) (lf 1080987063388209176) (lf 90169080578056))) (node (node (node (lf 319523) (lf 9002803819577788989454) (lf 319523) (lf 319523)) (lf 15101272265) (lf 113262784528414) (lf 918844280247222312)) (node (node (lf 26941189349391) (lf 1044926379994873894) (lf 26941189349391) (lf 26941189349391)) (lf 110016382146554406048989228) (lf 79172890509328) (lf 1080973869248479278)) (node (lf 4362592303) (lf 8121131065) (lf 131948911771672) (lf 1008911877701107776)) (node (lf 12322920481182758518798) (lf 3424585) (lf 1008900880973791262) (lf 8560036922513145774088))))) (node (node (node (node (node (lf 13020446854) (lf 828737102253850632) (lf 13020446854) (lf 13020446854)) (lf 130855776862350) (lf 3359055) (lf 131948911902750)) (node (node (lf 1351717) (lf 1098956382189092878) (lf 1351717) (lf 1351717)) (lf 6510321741) (lf 107215269134376) (lf 1135017065582231592)) (node (node (lf 34637770743847) (lf 828755793951522858) (lf 34637770743847) (lf 34637770743847)) (lf 139104396091565) (lf 900799095143464976) (lf 1080987063388209198)) (node (lf 34638576082975) (lf 8389566573) (lf 100059182333976) (lf 918844280784126024))) (node (node (node (lf 13422952585) (lf 11408850956) (lf 13422952585) (lf 13422952585)) (lf 62128917192721) (lf 3539291) (lf 1080973869248479262)) (node (node (lf 31338833174537) (lf 127555697705016) (lf 31338833174537) (lf 31338833174537)) (lf 1925351) (lf 918841539252813888) (lf 94563637510188)) (node (node (lf 62125695639569) (lf 1062946276330930224) (lf 62125695639569) (lf 62125695639569)) (lf 132507192058063) (lf 79170474721296) (lf 1008906380142968886)) (node (lf 565315) (lf 991329) (lf 109955994992664) (lf 1008918473160163404))) (node (node (node (lf 26939175854089) (lf 93462515236876) (lf 26939175854089) (lf 26939175854089)) (lf 132505178546321) (lf 3539327) (lf 138546787581982)) (node (node (lf 33538393350187) (lf 8560036937906308562980) (lf 33538393350187) (lf 33538393350187)) (lf 16443547845) (lf 1008919579315667022) (lf 7600959372857044434988)) (node (node (lf 93696104730989123407757334) (lf 1071986461069115452) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7583965233) (lf 7600959357463881646096) (lf 131948912214074)) (node (lf 99135754527527676485877828) (lf 3244301) (lf 1080973869248479256) (lf 138546787582036))) (node (node (node (lf 3691241495) (lf 134148203708428) (lf 3691241495) (lf 3691241495)) (lf 1777753) (lf 112163272884248) (lf 100063611633704)) (node (node (lf 59927477723173) (lf 1062939679261163556) (lf 59927477723173) (lf 59927477723173)) (lf 128108541542600) (lf 918813493921251344) (lf 1135001672419835948)) (node (lf 66524816023577) (lf 16980549875) (lf 1134986279256752144) (lf 8855355995265201438784)) (node (lf 59928551661581) (lf 3522847) (lf 94560953106462) (lf 107761266884616)))) (node (node (node (node (lf 9597689991) (lf 1044909887320457224) (lf 9597689991) (lf 9597689991)) (lf 62127843434573) (lf 3539279) (lf 864791188308672542)) (node (node (lf 88859811120682653817520134) (lf 11006345252) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 8389369933) (lf 918841537910636588) (lf 113257751363624)) (node (node (lf 61026049810447) (lf 1044928579018129450) (lf 61026049810447) (lf 61026049810447)) (lf 9298240007368016167116) (lf 1008885487810969616) (lf 1135039055815114798)) (node (lf 4228309039) (lf 2072812) (lf 131948911853592) (lf 8265069196502723313736))) (node (node (node (lf 25840603766799) (lf 15838576652) (lf 25840603766799) (lf 25840603766799)) (lf 123709085573321) (lf 3473761) (lf 1080976068271767582)) (node (node (lf 31338833158153) (lf 15972810812) (lf 31338833158153) (lf 31338833158153)) (lf 1925315) (lf 1008913531800387648) (lf 7379517379178834346028)) (node (node (lf 132504104607889) (lf 1044936275599523896) (lf 132504104607889) (lf 132504104607889)) (lf 131957436268750) (lf 8855256889685120040976) (lf 1135007169977974838)) (node (lf 97926681079912863791333380) (lf 794689) (lf 100063611633688) (lf 8855446073854818779212))) (node (node (node (lf 10035389090457605750796) (lf 1062942977795899404) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 102762974726248130400632900) (lf 107212047761424) (lf 1080958476085461032)) (node (node (lf 24741897609229) (lf 7010528450110397169700) (lf 24741897609229) (lf 24741897609229)) (lf 16040927463) (lf 131954482479188) (lf 7600977387255553949740)) (node (lf 9076626847213796245654) (lf 132507191877809) (lf 9298059812248247402512) (lf 131949449314362)) (node (lf 128107132035271) (lf 3457297) (lf 1080976068271767576) (lf 1135039055815180400))) (node (node (node (lf 10330573028832560988168) (lf 9529950222) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 5973385241) (lf 131954482479128) (lf 8053538856)) (node (node (lf 130304007577771) (lf 765703200144965670) (lf 130304007577771) (lf 130304007577771)) (lf 16040960235) (lf 79172890460176) (lf 123151745237038)) (node (lf 11585104751533025091626) (lf 8121147447) (lf 1080943083460100112) (lf 8855365002464456196160)) (node (lf 13960323268) (lf 3391803) (lf 8053391390) (lf 134149546344456)))) (node (node (node (node (lf 22541666230281) (lf 8560145008904202862600) (lf 22541666230281) (lf 22541666230281)) (lf 53331750412305) (lf 3539285) (lf 131948912001054)) (node (node (lf 126455045701766) (lf 127554489745446) (lf 126455045701766) (lf 126455045701766)) (lf 15101264080) (lf 131954482479150) (lf 123153356161064)) (node (node (lf 1450033) (lf 8707908131370195288106) (lf 1450033) (lf 1450033)) (lf 9298226494919463764140) (lf 774698303832293392) (lf 8855301946572114755638)) (node (lf 1564854) (lf 974959) (lf 819749693805658136) (lf 1080973869248577608))) (node (node (node (lf 113809185431687) (lf 90163980304396) (lf 113809185431687) (lf 113809185431687)) (lf 132505178595473) (lf 3449251) (lf 1135020364117164062)) (node (node (lf 57727649128457) (lf 130855037943876) (lf 57727649128457) (lf 57727649128457)) (lf 8929278100447367282850) (lf 1135014321366990912) (lf 900814488306401324)) (node (node (lf 1080969475564863632) (lf 8560145035292481929272) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 7584211053) (lf 7379562399781945344016) (lf 1008911876090232890)) (node (lf 125358017388738) (lf 8389533793) (lf 131948912001048) (lf 1135019264605880396))) (node (node (node (lf 114910844559503) (lf 1062946276330831884) (lf 114910844559503) (lf 114910844559503)) (lf 974919) (lf 927848735286345744) (lf 112155286683688)) (node (node (lf 59926403964941) (lf 8560081973902582349860) (lf 59926403964941) (lf 59926403964941)) (lf 66528037642313) (lf 1135030264486920288) (lf 8855364991469339918380)) (node (lf 35737953558569) (lf 132506789224625) (lf 9298077826646756917264) (lf 7600959383852160712768)) (node (lf 128107132035209) (lf 3424537) (lf 123151745450008) (lf 78074452492296))) (node (node (node (lf 157234323775502) (lf 747675607495917582) (lf 157234323775502) (lf 157234323775502)) (lf 8120901705) (lf 13086703646) (lf 1080969471201902632)) (node (node (lf 129754184655018) (lf 855775192826740774) (lf 129754184655018) (lf 129754184655018)) (lf 68727060930637) (lf 864770297587548176) (lf 1080969471201902638)) (node (lf 35738356244511) (lf 8121147509) (lf 94560953024536) (lf 1080969471202066496)) (node (lf 12322920481182758551622) (lf 3342661) (lf 918828887084204062) (lf 8560027915313891016712)))) (node (node (node (node (lf 9664798854) (lf 9003056017858387312648) (lf 9664798854) (lf 9664798854)) (lf 53331750395921) (lf 3539287) (lf 105558753935390)) (node (node (lf 57727112241189) (lf 129753781469226) (lf 57727112241189) (lf 57727112241189)) (lf 1892581) (lf 123158389325882) (lf 138546787581992)) (node (node (lf 62125695688721) (lf 855780690384879664) (lf 62125695688721) (lf 62125695688721)) (lf 7584210991) (lf 7600833256674315042832) (lf 8855355989767643299894)) (node (lf 106115691389105) (lf 1024113) (lf 1008900880973791256) (lf 1135017065582624840))) (node (node (node (lf 1187857) (lf 1062939679260966924) (lf 1187857) (lf 1187857)) (lf 123709085556881) (lf 3383707) (lf 123153356161054)) (node (node (lf 128654404575394) (lf 130857453863016) (lf 128654404575394) (lf 128654404575394)) (lf 15638241477) (lf 1135017070347386952) (lf 7600923344060025405484)) (node (node (lf 16443187365) (lf 1071971067906097212) (lf 16443187365) (lf 16443187365)) (lf 7584210993) (lf 8855301925681393827856) (lf 1080973869248479290)) (node (lf 13893165191) (lf 8120967233) (lf 927847081589604376) (lf 1135020364117508174))) (node (node (node (lf 114361021636750) (lf 114354578489356) (lf 114361021636750) (lf 114361021636750)) (lf 2023641) (lf 13086474264) (lf 8053440552)) (node (node (lf 33538393350157) (lf 855774093315112996) (lf 33538393350157) (lf 33538393350157)) (lf 132506789404873) (lf 79167521751056) (lf 8855446056262632734764)) (node (lf 66524279136297) (lf 1085498367650955440) (lf 9298086833846011674640) (lf 9298059838636526469184)) (node (lf 5302231115) (lf 3408159) (lf 123153356161048) (lf 96766150443016))) (node (node (node (lf 1351843) (lf 828740400788733966) (lf 1351843) (lf 1351843)) (lf 761931) (lf 13086916638) (lf 927851479636181032)) (node (node (lf 61026184060971) (lf 1071947978161750054) (lf 61026184060971) (lf 61026184060971)) (lf 139104396091627) (lf 1134986279256309776) (lf 109959216431150)) (node (lf 4362592287) (lf 66528306077753) (lf 8053309464) (lf 9298167925027583557696)) (node (lf 131405666967695) (lf 3457353) (lf 1080958476085461022) (lf 765686707470549000))))) (node (node (node (node (node (lf 872488965) (lf 855758700152324104) (lf 872488965) (lf 872488965)) (lf 1712209) (lf 3408207) (lf 8053440542)) (node (node (lf 125355869642914) (lf 9003074035555431710734) (lf 125355869642914) (lf 125355869642914)) (lf 8389402717) (lf 109964249595944) (lf 1080976068271767592)) (node (node (lf 25841409253391) (lf 8707691958588081111082) (lf 25841409253391) (lf 25841409253391)) (lf 132507057627309) (lf 918813493921382416) (lf 123153356161070)) (node (lf 4228341807) (lf 8389566525) (lf 105557411561496) (lf 8855355999663247949896))) (node (node (node (lf 42334217707533) (lf 11811553292) (lf 42334217707533) (lf 42334217707533)) (lf 114912858317001) (lf 3375457) (lf 109959216431134)) (node (node (lf 57727112241161) (lf 134152767569976) (lf 57727112241161) (lf 57727112241161)) (lf 1892547) (lf 927848738507571264) (lf 1008900880973807660)) (node (node (lf 106114751766673) (lf 1071953475719888944) (lf 106114751766673) (lf 106114751766673)) (lf 1080995317913796814) (lf 1008885487811018768) (lf 9298167919530025418806)) (node (lf 1614019) (lf 991297) (lf 131948911902744) (lf 1080976068271833164))) (node (node (node (lf 44531361898505) (lf 855777391849848844) (lf 44531361898505) (lf 44531361898505)) (lf 132506252353681) (lf 107212047581200) (lf 94561087356968)) (node (node (lf 26941055131661) (lf 6494019616045590200356) (lf 26941055131661) (lf 26941055131661)) (lf 15369543845) (lf 113262784872526) (lf 900814489111822380)) (node (node (lf 105015777091751) (lf 1099008059235991612) (lf 105015777091751) (lf 105015777091751)) (lf 132507192107241) (lf 900799095949033488) (lf 8053751866)) (node (lf 99135164195684672269221896) (lf 3326221) (lf 109959216431128) (lf 1080987063925211232))) (node (node (node (lf 12282159239) (lf 1062977062656868364) (lf 12282159239) (lf 12282159239)) (lf 6510288981) (lf 113262784528408) (lf 1135007169977434152)) (node (node (lf 59926403915789) (lf 1071946878650122276) (lf 59926403915789) (lf 59926403915789)) (lf 131957033582792) (lf 927820693310210064) (lf 864791188308672558)) (node (lf 66524279021593) (lf 16980549861) (lf 8855446040869469945872) (lf 918839885153534016)) (node (lf 100344827939109294114947140) (lf 3211559) (lf 105557411561502) (lf 127552476479496)))) (node (node (node (node (lf 11208302727) (lf 1062924286098374664) (lf 11208302727) (lf 11208302727)) (lf 44535523155985) (lf 3375445) (lf 100063611633694)) (node (node (lf 127005875298439) (lf 127554355527716) (lf 127005875298439) (lf 127005875298439)) (lf 1843297) (lf 1080971124496269356) (lf 1135020364117164072)) (node (node (lf 61027123585063) (lf 1062942977796046890) (lf 61027123585063) (lf 61027123585063)) (lf 9298240007368016167084) (lf 1080943082922639376) (lf 864791188308705334)) (node (lf 4228309023) (lf 16980541676) (lf 8053391384) (lf 8855365006862502707272))) (node (node (node (lf 43432789811215) (lf 765702099425329164) (lf 43432789811215) (lf 43432789811215)) (lf 132505178595529) (lf 3514795) (lf 112158239719454)) (node (node (lf 57728185999397) (lf 130854635290686) (lf 57728185999397) (lf 57728185999397)) (lf 1925283) (lf 1080971125838446656) (lf 7527091331768779194412)) (node (node (lf 105564995944592) (lf 1062950674377441336) (lf 105564995944592) (lf 105564995944592)) (lf 131957436235982) (lf 819734305072136208) (lf 900825483422728250)) (node (lf 112163609419970) (lf 8389599345) (lf 1135007169977434136) (lf 1008918474770874444))) (node (node (node (lf 10035389090457605750792) (lf 828759092217905164) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 12544200349672429731908) (lf 107212047859728) (lf 94566053412904)) (node (node (lf 59926403964965) (lf 7674611236765148987428) (lf 59926403964965) (lf 59926403964965)) (lf 15638257831) (lf 13087211604) (lf 8855355984270085161004)) (node (lf 9076653869361651826838) (lf 132507057856721) (lf 918813494458548240) (lf 1135039055815114810)) (node (lf 128107132035269) (lf 3522833) (lf 112158239719448) (lf 9127485448))) (node (node (node (lf 10330573028832560988168) (lf 127552879132686) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 6510288969) (lf 13087211544) (lf 918839882200645672)) (node (node (lf 130303739125925) (lf 792724797909237798) (lf 130303739125925) (lf 130303739125925)) (lf 15906726059) (lf 1134986279256260624) (lf 138546787074094)) (node (lf 35738222026797) (lf 974903) (lf 9298239956233342550032) (lf 927847084408291392)) (node (lf 15839371460) (lf 3350935) (lf 138546786926622) (lf 6125057697579801018376)))) (node (node (node (node (lf 40133852274697) (lf 8560172030501967134728) (lf 40133852274697) (lf 40133852274697)) (lf 62127843434513) (lf 3359063) (lf 138546787074078)) (node (node (lf 1035927981061849222) (lf 96768432144426) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1843416) (lf 927848737836482614) (lf 1135030259721961512)) (node (node (lf 26941189365777) (lf 9003074050948594499626) (lf 26941189365777) (lf 26941189365777)) (lf 9298240007367613317292) (lf 7084324422609508073488) (lf 864791192066850870)) (node (lf 1581121) (lf 909375) (lf 900814488306286616) (lf 1008916275747618888))) (node (node (node (lf 9664848006) (lf 855774093314916364) (lf 9664848006) (lf 9664848006)) (lf 123709085556937) (lf 3219847) (lf 131948912214046)) (node (node (lf 57728185999369) (lf 129756331606096) (lf 57728185999369) (lf 57728185999369)) (lf 7315693637) (lf 927851487487967304) (lf 94566053527596)) (node (node (lf 16308953267) (lf 1044939574134423612) (lf 16308953267) (lf 16308953267)) (lf 62129856946225) (lf 7527136352371890192400) (lf 105561169854522)) (node (lf 5302198343) (lf 8389533761) (lf 8053538840) (lf 1080977167783460942))) (node (node (node (lf 114910844559497) (lf 101159096745996) (lf 114910844559497) (lf 114910844559497)) (lf 581655) (lf 1080971122617221136) (lf 113254932529192)) (node (node (lf 33538393350181) (lf 8707655926492527198244) (lf 33538393350181) (lf 33538393350181)) (lf 66528037642281) (lf 131954482544752) (lf 927836089292013612)) (node (lf 35737953558553) (lf 1085498367919587504) (lf 927820693713305616) (lf 8265042170506912530496)) (node (lf 128107668906121) (lf 3473689) (lf 131948912214040) (lf 639585917903945736))) (node (node (node (lf 1288063580368977934) (lf 765690006005432334) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 5973286937) (lf 109964249595934) (lf 105561169854504)) (node (node (lf 129753983303844) (lf 882796790993616934) (lf 129753983303844) (lf 129753983303844)) (lf 68727060930605) (lf 79170474590224) (lf 105561169854510)) (node (lf 4362592315) (lf 8121147497) (lf 105557411479576) (lf 105561170018368)) (node (lf 12322785372643846045710) (lf 3375433) (lf 927836086473162782) (lf 6494001586253917896712)))) (node (node (node (node (lf 109960827576454) (lf 9529573388) (lf 109960827576454) (lf 109960827576454)) (lf 62127843418129) (lf 3359067) (lf 1008911876090232862)) (node (node (lf 31339370061863) (lf 11811651632) (lf 31339370061863) (lf 31339370061863)) (lf 1925349) (lf 131954482479162) (lf 900814488306303020)) (node (node (lf 26941055115281) (lf 882802288551755824) (lf 26941055115281) (lf 26941055115281)) (lf 62129856700463) (lf 8264916043329066860560) (lf 1080963973643927606)) (node (lf 12953567416) (lf 1024097) (lf 1080958476085461016) (lf 927853679062138956))) (node (node (node (lf 9346855575561) (lf 91263491948556) (lf 9346855575561) (lf 9346855575561)) (lf 132505178579089) (lf 3408255) (lf 1135030259721961502)) (node (node (lf 15704875170) (lf 134155988795496) (lf 15704875170) (lf 15704875170)) (lf 15638241445) (lf 1008918479804039244) (lf 8265006130714777223212)) (node (node (lf 2007225) (lf 1062977062656868412) (lf 2007225) (lf 2007225)) (lf 7584194665) (lf 864770301345923088) (lf 109959216431162)) (node (lf 1646665) (lf 3252619) (lf 1080969471201902616) (lf 123153356161108))) (node (node (node (lf 114361021636744) (lf 127550328635404) (lf 114361021636744) (lf 114361021636744)) (lf 1777815) (lf 13086556184) (lf 138546786975784)) (node (node (lf 59927477755949) (lf 882795691481989156) (lf 59927477755949) (lf 59927477755949)) (lf 1080992019110461640) (lf 774698303697911824) (lf 1008900882584829996)) (node (lf 66524279136281) (lf 135256306770098) (lf 1008885487811330064) (lf 7600977398250670227520)) (node (lf 1679437) (lf 3440927) (lf 131949449314328) (lf 101164197019656))) (node (node (node (lf 1368227) (lf 936826793187835918) (lf 1368227) (lf 1368227)) (lf 1007699) (lf 123158389325854) (lf 109956800512040)) (node (node (lf 61026184060967) (lf 792726996932493354) (lf 61026184060967) (lf 61026184060967)) (lf 139104127639725) (lf 774698303698042896) (lf 1135017065582231598)) (node (lf 34638576148527) (lf 8121032761) (lf 138546786844696) (lf 1080969471739166784)) (node (lf 130855844044998) (lf 3375437) (lf 94566053412894) (lf 792708305234821128))))) (node (node (node (node (node (lf 4630618117) (lf 882780298319200264) (lf 4630618117) (lf 4630618117)) (lf 44535523156041) (lf 3440975) (lf 138546786975774)) (node (node (lf 30239724216359) (lf 93469494558756) (lf 30239724216359) (lf 30239724216359)) (lf 6241820749) (lf 131954482479144) (lf 112158239719464)) (node (node (lf 61026049810471) (lf 855777391849996330) (lf 61026049810471) (lf 61026049810471)) (lf 139104127590573) (lf 927820693310341136) (lf 1135030259721961518)) (node (lf 4228341791) (lf 8389500989) (lf 112155286634520) (lf 918844283200045128))) (node (node (node (lf 9887797121270329483268) (lf 491532) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 123709085573325) (lf 3408225) (lf 1135017065582231582)) (node (node (lf 26940786647049) (lf 15570108476) (lf 26940786647049) (lf 26940786647049)) (lf 1892515) (lf 107215269298240) (lf 1080958476085477420)) (node (node (lf 132504104607917) (lf 1098975073886765104) (lf 132504104607917) (lf 132504104607917)) (lf 131957436268774) (lf 79172890640400) (lf 1080963974181027894)) (node (lf 1630403) (lf 925793) (lf 864791188308672536) (lf 112158239785036))) (node (node (node (lf 26939175837705) (lf 936842186350477324) (lf 26939175837705) (lf 26939175837705)) (lf 8855378520966094717072) (lf 107212047630352) (lf 900814488306286632)) (node (node (lf 59926672416811) (lf 6789167521225479897124) (lf 59926672416811) (lf 59926672416811)) (lf 1892455) (lf 1135020368882270286) (lf 8855337969871575646252)) (node (node (lf 7010591510958326464662) (lf 8707908145663846449220) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 132507192107217) (lf 8855337954478412857360) (lf 1080987063388209210)) (node (lf 99135754527527676485877768) (lf 3375377) (lf 1135017065582231576) (lf 9298240000213807661152))) (node (node (node (lf 1261056275853262856) (lf 1099008059235991564) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 5973385289) (lf 13086916632) (lf 109955995090984)) (node (node (lf 59927477723149) (lf 8707908128071660404772) (lf 59927477723149) (lf 59927477723149)) (lf 131957033566408) (lf 79170474541072) (lf 100063611633710)) (node (lf 12953526455) (lf 138554908754148) (lf 1008885489422041104) (lf 927847081992372288)) (node (lf 100344827939109294114897932) (lf 3227943) (lf 109955994943518) (lf 129751499767816)))) (node (node (node (node (lf 11208351879) (lf 1071931485487333384) (lf 11208351879) (lf 11208351879)) (lf 62127843434569) (lf 3391829) (lf 105557411708958)) (node (node (lf 100066766635142) (lf 129753378816036) (lf 100066766635142) (lf 100066766635142)) (lf 1585320401323098192) (lf 113262784528430) (lf 131948912214056)) (node (node (lf 61026049777679) (lf 1071950177185005610) (lf 61026049777679) (lf 61026049777679)) (lf 8855504637150434525356) (lf 79172890591248) (lf 1008906378532044854)) (node (lf 4228243487) (lf 16980541676) (lf 138546786926616) (lf 927851482454802504))) (node (node (node (lf 43433863553039) (lf 792723697592205324) (lf 43433863553039) (lf 43433863553039)) (lf 132506252353743) (lf 3342701) (lf 1080977167783411742)) (node (node (lf 57727112224777) (lf 127556503011396) (lf 57727112224777) (lf 57727112224777)) (lf 1990851) (lf 105564055994432) (lf 819749695819005996)) (node (node (lf 131954281685164) (lf 1071957873766400056) (lf 131954281685164) (lf 131954281685164)) (lf 131407344877774) (lf 79170474819600) (lf 927847081589604410)) (node (lf 1026932878649893058) (lf 8389599329) (lf 105557411708952) (lf 1080976068808933452))) (node (node (node (lf 10035389090457605734408) (lf 96761050169356) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 12544308438262711230546) (lf 864780748316999696) (lf 105557411610664)) (node (node (lf 33538124898317) (lf 8707628904894762926116) (lf 33538124898317) (lf 33538124898317)) (lf 16040911015) (lf 1080987068958376032) (lf 918828890037256236)) (node (lf 9076653868811560468630) (lf 132507057856689) (lf 8855355968876922372112) (lf 138546787582010)) (node (lf 128106595131529) (lf 3375385) (lf 1080977167783411736) (lf 9126903816))) (node (node (node (lf 157232243326990) (lf 130851414065166) (lf 157232243326990) (lf 157232243326990)) (lf 8120967257) (lf 138551552344088) (lf 105558753935400)) (node (node (lf 130304007577765) (lf 8560081975002093977638) (lf 130304007577765) (lf 130304007577765)) (lf 16040943787) (lf 79167521800208) (lf 105558753935406)) (node (lf 68723570860077) (lf 16577880247) (lf 1134986279257047056) (lf 9298086860234290741312)) (node (lf 1695823) (lf 3547567) (lf 864785690750451742) (lf 6493992579054663139336)))) (node (node (node (node (lf 40134926016521) (lf 8707745983091911983112) (lf 40134926016521) (lf 40134926016521)) (lf 53331750395977) (lf 3424599) (lf 900825483422728222)) (node (node (lf 26940786663461) (lf 101166478721066) (lf 26940786663461) (lf 26940786663461)) (lf 1843408) (lf 109964249595962) (lf 131949449314344)) (node (node (lf 35737416622121) (lf 828759092486406192) (lf 35737416622121) (lf 35737416622121)) (lf 1957999) (lf 7379472327789397770256) (lf 8855337975369133785142)) (node (lf 4362575929) (lf 1720442135784570942) (lf 927836086473162776) (lf 1080973869785677896))) (node (node (node (lf 113259362508934) (lf 936838887815544844) (lf 113259362508934) (lf 113259362508934)) (lf 132505178579145) (lf 3416479) (lf 8053751838)) (node (node (lf 32438747504683) (lf 130855843250256) (lf 32438747504683) (lf 32438747504683)) (lf 15906709733) (lf 1080973874818842696) (lf 7379562415175108132908)) (node (node (lf 1515699) (lf 1071961172301299772) (lf 1515699) (lf 1515699)) (lf 7584211049) (lf 7600923328666862616592) (lf 918844280247222330)) (node (lf 13893181639) (lf 8121098337) (lf 900825483422728216) (lf 1080977168320561230))) (node (node (node (lf 96766755192968) (lf 1062950674377408524) (lf 96766755192968) (lf 96766755192968)) (lf 12618104419557378146326) (lf 89619862323216) (lf 123151745138728)) (node (node (lf 26941055082509) (lf 828752495416639524) (lf 26941055082509) (lf 26941055082509)) (lf 62129453998121) (lf 1135039060579942512) (lf 1080958476085788716)) (node (lf 66524816023607) (lf 8892402629997261095088) (lf 8855364976076177129488) (lf 8855337980866691924032)) (node (lf 8560262142083443769540) (lf 3522841) (lf 8053751832) (lf 8559928836122088685576))) (node (node (node (lf 1288063580368977934) (lf 792711603769704462) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 8120901657) (lf 112163272884254) (lf 1135012667535654952)) (node (node (lf 129754184655012) (lf 936839987327369254) (lf 129754184655012) (lf 129754184655012)) (lf 68726792233005) (lf 1080943082922557456) (lf 1135012667535654958)) (node (lf 4362592311) (lf 8121131113) (lf 109955994861592) (lf 8855446067257749012544)) (node (lf 12322920481182758551566) (lf 3408201) (lf 94563637493790) (lf 747672308961034248)))) (node (node (node (node (lf 109960827576454) (lf 78069352218636) (lf 109960827576454) (lf 109960827576454)) (lf 53331750363153) (lf 3391835) (lf 1080969471201902622)) (node (node (lf 26940786663433) (lf 127555160834096) (lf 26940786663433) (lf 26940786663433)) (lf 1876163) (lf 13087211578) (lf 918828887084220460)) (node (node (lf 35737416605713) (lf 936845484885508144) (lf 35737416605713) (lf 35737416605713)) (lf 7449731119) (lf 8855211853688846254096) (lf 100063611879478)) (node (lf 12953567408) (lf 1024065) (lf 94566053412888) (lf 8855365009061525962828))) (node (node (node (lf 26939175854093) (lf 792726996127137804) (lf 26939175854093) (lf 26939175854093)) (lf 132506252353737) (lf 3473791) (lf 131949449314334)) (node (node (lf 1417261) (lf 6494001601647080685604) (lf 1417261) (lf 1417261)) (lf 15906676933) (lf 1080976073842098252) (lf 8855301941074556616748)) (node (node (lf 2007205) (lf 1071984262045827132) (lf 2007205) (lf 2007205)) (lf 7584194609) (lf 9298023783451228373008) (lf 1080976068271767610)) (node (lf 57729796874309) (lf 3350935) (lf 105561169854488) (lf 131949449314388))) (node (node (node (lf 2080579607) (lf 129749620326412) (lf 2080579607) (lf 2080579607)) (lf 2023575) (lf 13086703640) (lf 864791188308672552)) (node (node (lf 59926672416781) (lf 936838887815741476) (lf 59926672416781) (lf 59926672416781)) (lf 131957033582820) (lf 864770297587499024) (lf 9298167914032467279916)) (node (lf 35737953443865) (lf 2007157) (lf 1080943082922999824) (lf 918839882737614912)) (node (lf 44535388872717) (lf 3473695) (lf 1135039055815114776) (lf 9127297032))) (node (node (node (lf 1400995) (lf 1044913185855340558) (lf 1400995) (lf 1400995)) (lf 1558312547454173258) (lf 131954482479134) (lf 1080973869248479272)) (node (node (lf 34637904994319) (lf 7010555475006696325162) (lf 34637904994319) (lf 34637904994319)) (lf 139104396091621) (lf 79167924535312) (lf 113257751363630)) (node (lf 34638576148511) (lf 8389615675) (lf 94560953106456) (lf 9298239982621621616704)) (node (lf 114363102445710) (lf 3391821) (lf 3892690974) (lf 7674638242969750470664))))))
set_option maxRecDepth 524288 in
private def p13283 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb2403c469587461a52484c3a30f8d22fe132898e8feb0bb407580ba8fdf0c8c0dc81fc8863099c21842c3909e2344072892285770aec0e781ae857f0afc16147ed8fde02a405080b30fd91fbe3f780af01361fd23f7c8bf0fdd224e3f2889301322232466c1490c8e254c3704837906e237c065885a906f033c0648836908f242442380e1119903364dd89b31086033441949b381a626ca4ddc85f11c6032c48648cf9376033c07088ce9377212c064883a92bf026c05088d089270d144af41ab899e11fc265846b093a06ac24949b986fa21524dbc22705310ae615c82de936b208c06488209367039446448bf814a22fa4d8c27b051d26be4a5838a83e702ec17782ed06b106ee18f81b503b607cc1cb4033837600cc0ff49ad86120e2a4d5c3a70bb907de0ed81f693530e842ec49a7874215924d2c3030715268e13482730b8121be18f886e93430e643cc499f87320e842b6499d87f20ddc0e14257836a095a4a4c23b052d2316220896888630a1c0d4843080d305fc03180691291030646280c1133a23f4070883e8183030406b80d51085267606480cb109d23164ce88d1105e033c462499d933a20b406d88c8933b0314061883284df0e84311426184de09824bcc05f12f1254600a89508ba7018c030857a83e301dc0f8839684c309a413b85d2839707440e58260849f0a0412749998bae09c43de42b985722662126c1a90499266e117829690d308e414b481d903a1f4c0238868886b099c21a4999856e0e3a4cbc11b009926562f781f893270e8c2cf464582ca19124c8c3a30d9d1b8e1d186a88dbf1b8c36f83990db91b8e1ce83a30dc526360c7898c931f0a0414741ab850206aa4c6c02b00e926160c1807292ff00b4037443b805a10ea218c24b0862079a4b7c96f00dd06de0db81fc884300b403943d9836a1082162c3d9051d06ce16281b292df09540fa496982fe25224b1c1a9050e25a4126495b830e1ae24a8c05f005a019c28ac3d30a291b060da802d0d821452211c423049d1b061fc81c68d7f09e414a46bd801600722f7c40907bd0d761af824e85870b0c1c7413586de04d41ae425784ae0fec0e34321864207f20e4c1c9081f103c125451587ba01ba21dc1b503e901960328002886f096414c41f3887e07ca21ac1a9049a10ce0f28431880210421ffc1c307fe0792211c3d100cd10860ed81f2883f082c179841b83ca07cc2f183fc835709c44b7416180fa256a0adc16102b5022604f895080f301e404441a3834606aa125c24904950fc621a83f0880310c420043cb88620f2a1ebc43307ad106621b841887e710ec20d43ed87da0fca13fc42304fd1076210827e8837107413f4419883e09fa12bc41904ad105e20d825687af105c12b408b80f2022a18ac07d06290cb603f832c812b01f404a40b980fe02e2049c07d0125024603e8090811f01f404741ad834a06b20d7c1a5035d02f603f80bc817701fc05d40e980fa0f5a042c0e9010908d613c823487d3052435e86c10d7e25f428a829707d217ba35fc6c107421afa324c649038910a6138806d0852258a35ec6bd07461b024b3c2ff06ca0e3a1ffc96707fd0fd613f83f50876107235dc22703d11ae602f80708d6f0f4c03643f988660fe2326c2ff05f60aca325c3a507561b72324c5e307e90936124824c8c8f0b5416c86c68807178c1e343e9840a260c117823907d21adc35d86b907ea00b40da81db0876100a1f4c983045e1adc12f86ba82870f741f481428c8b004c036424f8492093a1f7c18912910f361f783cc8807100c0fa45e38876100a2bfc013002e165227ec07f12b5097e16c8273002e06d410881c6829319142f186490c9a25fc1d084fd0c9600ac4c182970c8e008c2bf822f002a00e43e94147828e097c0a44649930a19220fdc1fb0071262e09581a087d710dc1f54989849206a41254987836a105621d841504ad26161d1864c930708fc148c279052110fe21f8409886210224b2c36112c9260600a806c92ff19341d0864b12fb091414b497b802a019a1f1c3ef07c50fa621983e8885310a41e9c43307a525c6030817f12f525be14784250876017c0c1896e87b325c41ec497b84e225e6034807092ef042c4924975845207aa034c42d00d125ae02f896a92e700540e24971887610924b7c3d900e12596135824912c910e621d843892db0c041c5496b82e601c24b4c1c9081f103c4b3c43707ed2596127806907a3103c21b83d092c709c4147496185de0c9a4afc2b705bd257615b830e885f0b3c19343e7869e0adc16682de87af0b3418a43c187820f5a0d9c1a503650efe1df842e877b0ef41f3414d8566000c04682b300060dc4032814c810b01ec042829d0175256e17680ba92b301ec0424957834a0b140d741b1834a0b140d8495580f60b140424315801e024a188c311053a0c522d3c3c70b0710ec1ec416384ae0f74219841682af05840ab81630b05056e0ad81650b4d0cf61bb833c92a7193416b86c8867b0cf41c187ca80b704a402d42e785ce179c31282d50c450fee21883fa852709e4120829285cf0b9c2f582d30bd10b9e16b82d90c7d0b96173829b05c9254605080970fe5253e213894d886e103a11ac23505210cb617780bc86570cb4151832a888301b4216c3d908760f3a1f0c3e1085a11024a5c2fd060e0aca4a4c06300e1) (q (ReplayFast.packedGroup 6 0x22a2338c0e701a622621bcc379114a0df445e437986f20ddc45146618cc219c406d80c5113119c641380c31045198644a8825019e22722d4c1b5042207e22c8c02b031e01ca162c67104360b120e5c1cb0e260e94393456183520bdc458452b80be057c22041cb8e4e072c1d187208397072c29582930e4e1c5c2b0872912921c6c0d7871d0352198417282d9115d072e0c981ca8ac7044c41741cb8e4e16a401d83a30e420a5c14a86bf033e096c12e8717002a19840e5802305b21f922b0c3990e4d157e0c2831f07020e5a0a3c08100fa051a2aec17b00be0d9210bc217117d15561ce85668a9b030407883e88a8b0ec426a452f904a00f43ed452385ae152227ac6e90c0205fc37240d98d4a164406c86a88883004c13584410d71139e1be8379128107260d481c8837726042ae829509ea26042ae82970376139c2a641bb837623d42b144e79302157413c85610a5e139c2aa822f0742157a273c4e700be151413b8369030e058c29141bb873215820b5c37f02de05aa0b1c1b50062058c0dd48f592da23d42af49818746158247ac3a10ac120be0a881a08b8327cc3bb839b0ef516262c485098a12006400985448b1316242e041cb86a6072c17247258e4a0e84417465d8cb6195c1d7865c91c7092412b48cf913a025c448482d87460e642b440cd819a233c07380d11059237648e88dd012e23d20e8c1d105c9235613a89808fc707740d481ad0fc5211e01689b113cd20ee3ed83410fc91c9639283a907561f12417c3a507461dda392c9f50ef11a9e31d83a10c711a8635083b7075e1a62351c63f0766190a350c69707661a6a34fc725075e0eb4390469d876e19022f1c2c307ef1a5c1d3869285870e8c1d0869081af035c2f140d987421a9c43483f681af036416180d501ae217a161c0d910a6038416140d981c6039406c884e8bc7178c34e882f01ce0b0a34ec0dd13f1178e46a883b01b6238a289c5e30b0625ba13ec221108d058e13e816300ed0fde13b869f12fa144c4c1869d13361a8c0d480150d42050c1fb894d049926c62f185831361093e132824e849b099c12641bb840e06ea0e4c2670391108e135842293f70ecc3a541f584da07d2129c253072d07d610f802d03e91bfe016802b0dfd2586167896083eb06d40fa4305860a07b24fcc0df1065142628480150cf927de28780150d0127d61d3877c93e70e9c1ce877e93e315ac1d9856e93df0e741d387ca850b0a1414087c293db004c0ac806c8e1b00040d3803503fd10862c1842080eb017c03a423783061c3208fc11f009507a6180823703d127ae018855a936300b44bf825503f126160158846844b08940db41f587be160c2048425136207d24b7c02d12dd19c6015898487c30f8403b43ef874619c2004c09f0011050e0da82070389021e031818907de021c0a1406f80be110403749e18ac6152c0d485528e03169c02645298e0200b429443c383520f0c1ecc20707b10f0e4f0824b84d20a1c1254365805a076c4f542b386ca0d8c15943bd877a0f0a4f5c0750bde08340fa443b8432076c21d49e9878e01324f3c3c7009500ce118803293cb076c20749e3825203ca18ec20b006201dc2f7831c93c3102420849df853e0a9416e47ed854a069c15587ec93a3064c0ce45898b12005c273441d835222ba15fc3d7083906be15f81ae86e3074c172436f86e20dbc4a5470f80f601fc078418d830e0634387414b84b609740a549a3824e06824ccc31f005e07da375c187031e1baa4cbc3dd07a61912218c2f10861244e0c186b886f70dec48949638056045402549398a1a005433f416b816e05aa482c2d305aa140a18ec31d03ed23a60ed802d00de17bc0fa48d3922a251406488e886f724141bd89149187020403e814a881f092414384188387103c0e1422b84f208ac14c424d850e093203cc07d00f1191613b864490c7099c4b1449384c22662165c2cb0925107e13b89a282c303ac0b0441b83b6106a200c1db0516107a0f3c21b03ce100445f4847802a265a187c92d10aa078c49441ab908e262c0d282ab055e0ac4152829f13a20e2c18781eb040a06aa423c98b05560a7c4e889490ff30c3c1c541ab93b606aa35dc12501ed08f60d2823d03d5123649c894503c6218a245c48b05e60bdc246448b897e0bd42454241834a1aea0ebc1a5034e0a9414f827904820b7c0eb47ed864e080a044c7ed11a6022446180a70ff120de41b884693a304940d04429802610a2041c083019a038c467442b830e1082200c401085523be1d589d091a71fb440088d3013223ba4edc3a713b527760c1849093b70acc1d084d093b3128c0d484a693af08c414b49d593aa1a84015851a93ab00c4016851293a712ac4e8c3a3096119de3b883a30ee919be33a866f06c219da399c73307461cd24e7c9cf0e0a0e8438149cf87460e9c38442ef85de02ea319c02f0c6527363e2839d0f95272e15180ba939301fc05d82ab0005271e1d283ab0d25271615e895893870a8c18749c18746134a4dfc39d0ef11f1e37883a30de90eee3e383bb0f9526f61678090811f003c04749bb827606824d9c1670d29263e1ce853892a70e743784093801a024a34ac00d011d1826304839d07321a4a304c6950d350b2632b83a30cb505de0bd817702ea182203cc09300020aca004c00900f1022e004808a80f3) (ReplayFast.packedGroup 6 0x1ae41ed83eb006e12f40ed840f099100de18080d902d61242018c1d900420e8c066803108d221a44be83810412118a018c01f00420aac152829f00620fa414b80bd065e00dc09383510801020e4ac8082806f0a9414f866101b20b8c1818354806307641d180cd06d2256c1f184430abe1242010c453055e0a7c35f89df004200c41b38037117900c635f8031006f00dc16982d9090d00de25b82d5090900c600f81d90d7e277c01080cd000222f409e81ab006e21b401680310895008635f800106be0ddc01087e50712111c1d6846f09760064244444789960d8426b41d988ca07644be844683b30764223c3a308f90766223845b03b221a414b847508f611dc00a847105b22092233c399138111961d0847e88a70aac15782b1054a0a7c4ed841d8746133a200c95904a5007e200801e87d30a4c0ecc1a5034e000413c823f03b10c161dc84d6803f0c1435f83e9003e10741d284d4883b0ea400f43e9803e0fa420e897d10d2114c1d2846c88a703341d28215836a130422c8481040e0852222c30301b1107625c8401874a007a1f4c01f074a0c1647784d0803f03340d282a5053e0004258848307d2114420084a1003e0b8c10882d9002e206440a830513a608e44ec41d980360762200c30511de260c25543e991de12ac24184b1034a0a9414f80010526252423084a105c600844ec82d9003220521b6c0190fc90c1625683a109610c060d28304842b017c47441f9805a0e0410a81f884a7020c06c420983b6119c222840f07b610aa0fcc3e308860f7c2048319030e094c0fc418184121c72066c0cd094a0e9426240cd819a125424c8181098a119413b815d12f211e2066c0cd09860e8c26240cd82ce033426383990989033623c8465000206ac35f8453006e12d400e848f002a00ac3e9408381060332140c05f050109f60da81a9080109ce1cd870884bf089c14b406b84ce01ac126424f807e1f3a116c22d0b020054328422d8026005c2d141f58fce0e0c3f541ef8fe2027c460413586c604d20b1c1a912e503661b6822d051a09f40b183a507420fa4180824f03de097c4be81a1069607d406c803913aa21ba12fc22d02c609f435f882e82c7058c116829704be06f413e83a1083a09cc4cd851b002a17d401c89d500461f4a139c27d074210740b1822d052e097c0de851f0dae1b4c00a822709ba008c3f1425f84fa08b42cb83a1045e16720b1c27d06da097c0b18399074a0e842d083e9060216740d083510715097e394822c82c708b413e8273051a0db412f852107d20da41d0841d0a3e14640ce84f102e2036402f8162883b08b414b81bd04fa25f44a486d7119a1072290c3a504f9097e13e825f0a3b0054139805f0d820df41bc425f84fa147420383f904be052228ec27d045a0a341d085fb10d217cc06c831f07b11466116897d10d2146226ec86304f90f460da8319005a26544bf424f845a093c4c1822f0d8509f62fe827d0db10c7613a897a84fb08b426e86e10b3e0c0402f826b0d7e0814364827d0d9e08ec11385210daa0054360831906820f4213ec4dd0dc208b41d483e90d7e1b242cf828d06da06740b8831d0a4209f406c431d845a167c02f828d13ae1b5418e80d88a2b06d42ae44dd89ba148411682950b3e260c4cd829704c621a436486d5040a1b3c00a81b5087606a432444dd92fa08b21bcc02d00be145446a427d80be00ac13e807686030a5c116428184ea0054360424f845a1b1c11586d283eb17ec4c185f08387099c0d48207036a070a039c02d03ea01ca116c6df0e4208b4127828084fb169c13e42818dba1b6c1b681a1025614740a4424f849e0e8c36c424f8db60db4140826509ba06844c586e306020d7c393891307b62534127430186da0e3c180834f13220de435a82c50a41145e4ce8406880700540da802f0422013420181f880c301844f6436d86da142609e838886db0db436f422d8bf217f20dbc22d036d13764c9859a883b05242ce86cd003220921b6c64b052a0a5c35f814902a21374358859f0db21ad4030836d12fa148444385fc86db1b6412486c90292167c00c806104c60744466836d035a1074367436d840a089c36a836d04ad137635f864b09ba1abc28483a1039514260a486ab0b2600644be886900461f8c35644dd852e081414a82630d7e05240a8836b0c8e25f4434899b0a2e0b6426e85730bee17d4030801911c51376011814900c613742cc85090da21f3412b44dd8b2a13742cb857f0d811656124801904ae1f8c36545178b2a1acc36285170be22256030888783021102323c297040a0a5413186bf029207443238887044e1b5c124882f06d60e842ce86d300c2006412b48878d7e052432381ad0dae20bc20e886387421b32417c3a10d8d1b5e1d086d6904b0814431482383522052325c1670c9514762cd851d01b2017c4cb898c8bf30e8c2fc464b8c960e941f4464b8b3e059c1f4814902a21b6413585fd00be1ad40b9896b08820f7429083d300da006436482930c950f4601689b113d101ae1e8806a8e53081414b472787461ad236dc6db0dba0e9c37046db87420e8c36d47218c960fa238ec283051d1c6e37983ab0e051c5e17886718ce2209c41180d110551c4e1a7895c8d531aa4372c6e5110e038444c46e5819e032c44546a9817e19c4352c2c112b119c6338889b019e))) (q (ReplayFast.packedGroup 6 0xb3404e848f092602c40cc8500892723c4187809f0a09124628384e50032150a247c047104d12262418214813b1f4440687f71006201c04e819903c619b2079c54f0a76066418740438fa2203440188070332078c3b1403f80861f4401f87d4818f03cc063448784b2080a242c82d0aaa15ba021c043008e207a241c13f071d120635f802287631a6433983b10d2d11fe23f87f7013a04e4401447f813e02c409c88f088fb04ec1c7447b8aca0e8c2b54479939a0e6448444778ada15941d7856a87db263c29f40fb92a61bda07cc3ed01f603e4440447588ea1fc405988e088eb02a4053880a83df07bc05380970fed0cfe19f833b128503f60e6895681bf0b040778958800f001c06f81e301fa068a239c94d047511c63b0877103521d52200c4010aee005c2b8446f805608b2200c0130801109e31684270c6d106617680bc87b7076c20c83db080a25ba236c717115110ae454842b1115039646b80e5125911a63ab81a90ec5119647288610196243a0fbc31903ed118e16b87e488bf22ac083889880b3024c02c445d85c60d5a22dc7fd007a21da1e1c3c30a2e0f62229c2e5124110c61af8430858b0a0c1624153832a054a1ddc3bb0b81068e0f181a2889b06f43f1417382e614aa11bc2d5046d093e40e852f0086093a225c3a90bb900be37f8605005e18c2224c39f0bc1110e4978903021621ea220c0130fb910ee009815f00d910d6178838a8857039441343bb87520e7c1dd4427835218920c0c4270301101e43b897711f902960528890809b0054108804c87f319dc1d283ab0f7907de10581f6879b025c46f4341887617bc21542818796013a0e3c22104ea005401681c7050101ce2af831f005e01ca0e3c337044206d42d4840708160fe41e681c706820132138c43504e21e8a21ac4350f520e643d34435886a1e9a21fc2110a3910d62e48629086a1d7c21f87a5011e06ec4c1878313360a5c3ce82050a3910fe1d087a6886b0e943d34237846e1a6a1f7c3ef086a23840738838886b038c072885c87df219447380e112790526060814887d70eac1d2870487c30fbc33a408f87c20fac18189e280af023c34a805687d70f8409583eb06510fb6487810110e90fae4b38958818f031c06c40dd87d60fb442680dd10ad0fb607380db12310fae48b885501be24b21f0c2c3071507f617781fc8587269417d80ba84e30e8c3d3423b850e09c2069c4fd0715031e06980c70586031411d42c3818e243406d884a818f037406f80c71085079e08e87da819b076c06641bf917222c40df88b4814b224c04d80a50fb106261618189024a049c0f3857107d617aa0f3c3ed03ce07e61d0866a83cf0fb409383e103ce0e842c883df03f20f2c21a83a10d161a1c115821d0b1a26143404435852e089c34543ed824e04940c484350d220e8c1f644358b160fac34b4401802a179a1fbc50d074e142a161c12705860fb609383f687d70e8435f802305ca24e43ee837d0fc90f860928127063714341d0850e846f1a64169868283cf19641d0865a831724e42c54189824a049c0c486970586049c0cd8125031219642c581670396062c14a8279004624e43f0418983360e840b386630b1a143c32d831b03160e9c4568693065608ac0118681002a1f820bbc1fd03fe0c5c01483e1072d055e0bb81e702ae05f40c4860e82af08dc305415382aa055c0af81530b550ace159838883470ad400381a282ab05542c281570b1905560aa865f02ba19d20aac15502ae198a1f4c29b13850986249826104ca09ac2ed43d1815e222a1bfc69d0c850cd609480d8820b041408588fa865f03c4194c0c101b10c963bf83990ef90c061d2824085f303b406c42e9866a0ba40f182f8847b051404740fd87da0f14013400981fa002210ac21504790bce07880d884fb0d241758328829303c40a4423b8186217a069c23b01a620fc068884e81a7039c06988fc8477214c48080cf124500d60008034842b08541d1823a84e3099c4c44241873e0ea43e5423d842a26fc3c0423b87321dea10ac3ab074a0e7c3e4420f873e15ba104c529005627aa0f4c0151029079e0bb84f483870a1c0e141d984ea25420e0c7ed003d06ae120801e829b272c18a4147828e05320b5c28303cd03361438434812b1c3400f4073887e16a2018c0d701ee0362010c2c30d2d007e010801f00620e8c24d403180e625f403989830062008400f80cd092e1134108851d08bd01ce00f849d0742008201bc3ad095900c600f84728043127c00fc2ab055e0ac4152829f003e008426a89db019a007c01084d506320aac1528325052a09e44ef84b9099a069400088b3117606a40e084c10fd2252400e4021803e0334018803708da00842688271034a061c4ad8583084a0604260823d03d2116403984b8806f007c2404031803e00c4268839d09b100c600f846d019a007c01084d5006208d425c820f05560a9419283190902017c45b83d104761162018c01f099a136406682ab053e130418584d505e6069435f89df097209f40d48337128d008600f80cd12fa260c43482150971007e00f80cd03b20084018829f07d2107c4be82a5000205ac0d0813905c6059c04a803682d70a5c155829f024e0d4405d84008113017c220403780020074044848508ba2544224403180620e8c269837f08d200840ec80cd13ba) (q (ReplayFast.packedGroup 6 0x242049c725008a01640108005024a03641f385e3139e0584023c1b1088602d4056810d01261194438810b1191011639281a100b2008400285e3139e03e407681b3041e011434a81450282011c43b80a910fd01660108005059e026c1a4834700b101e616789bd026a01e204dc021000a0bac217409787461d62023c047124a0e5448d4047820203fc49b402783de0362010c00500420b2c02385e3012e009c05040978bc61c9416582eb012e0494195832703720fa411481ff00a225d44aa80a4812f178c165813101de026a023c005012e0c0c010834506921824023889c81d70c0c10a4097800a00841a482ef0d4a0cba010c005004203b404b80fb014203ac2f140fd83c20e941d587ac81d7001401080eb01db03b435240eb81d6025c07d80a10c1103ee00287f5004103ae002830301f9025e0028021012e0adc00280ed12b102660ea83a5020d025e07e80050206025c18481b2812f026408180eb05760dc407d85e30116025c0de81df11b903ae0818099000a008417680eb0e26045c02a81eb039e0b9208bc0210206001407581308207001407e8303069e040c30440fd800a13f40104097909e20f404b8832813303f404c85e281fb00141a780fd00420b0c30441078756159a010c021022e041c013c0270e49046e0d18476822f041c08b80270041045e0108005042a0c0c35241099352176a083c00501be0082082c1e3022d03ee07d83390686249207dc91f067624ea010c1050212008408280fb011e08e2010c213020a087c0e9810703a60fdc08d8020843f04141098005043e03641818608843f0b2404f8115020d084e08280fb042604ac084c10903a5084e08280fb0426062409840cb91b6241c0658858842703ec09380d9000a0d4408281090cae13fc41b821b043e084c3298651044a195211cc1090cb907be3728826820b041408489ce83db0e8c4d541e3874e11ea08bc9a70acd041611c8103919e222a07dc725013a040c08280fb020e045c2a6410791da23f40838924820b00140818104837b247c1e688f681430284476895f124103f607e81ef11d9041618183288207040c08481ec820704140de819102050416002834f020a0294028812d0606078a082c105048607b638d83a903d9090e0de8239800a0d3c04d420f859a0ae207cc0f9080d011623a88d10ffa02bc490403d807a1f7a020c0450081024e4ac829b012503ce3ef83d1114d012629383a30a4900fe01f80f2807b209c01e886a808b011442d803d10f901160248045103d03f60f780fd11a107b61d386f083c7042407d41e18ec20e8c3b241d58a7a0e8c29c41d38cb20e9c32b41b3836611e2002c00503a60e2c0d941d3800a0e2c23c41cd8bba177c1d785d883670e844f7839b0f9102ae088819b0155026644887df0132222a0d1c1a3076e0eb42b441a393e2159a020c8090fa201043ea4111834624fc43f81111269026e44588910136229a002c38b000902ae05588e10fe202d446b40ab836602ac056880a837b193c1d58656836724ac0578802836324fc485810b10fd02764e383e0800b001410a812701720274002409181220a6c4ac41a3828202bc40787d5022220120a0c8e510e2044446d410f8412181a086c7fb101e042c3ea40fb81f60e7c1d587068213117c4484103821a042447d8103121d04364838937020e23ca084c10d021223aa07ac0f504a5027610a81270139041608288fb11d6042c4394105821e04140838880821f243c08788748087010c1d2820e827700ac20040fd81321ff2079c45b109d03761d286968143037404b80a111c1037646080a911f102c61f587c6814702fc05d409d88da0362023c8a701422242002c005065a031a021c53f073214f2002c09d006200140218047071608d449189250666028c229409d8086001404e8030808f010c0028923124a0ccc01880471242028c23e891703420df4058869681470cf449389bb0762028c058c37d0efa057c2ee409d92461c9404e847d0341028e09d8916813b24941998478808f010c02386bf05c9011e0218005124624941998031109e011c045c7af07461eaa023c1e303c2247407e891e808700c409c81a106b200c402182390911010e018800502720d5415e83591246245c244897d047e255c48e82e300460b1c16687fd11da028c0aa814101160f941f8884f03c6068c2c380150a09002647784ab074a1342002c031000a00240218235036207b2021c33f090611e2004c03102720d640028239006206842444005800a0d54018802709060cfc003c301064900160188005000e009c1b882e50e4a075414c4007806200140138359138a074c0118245134a0852002c031004e0024003803b00620cfc09c81b30086011c002400980620024013c1390341001642a80dd100624bc496830f1252001401382b5078a0efc1744009806204e40038359048600c415e82e3059a255c01d8009013a04fc0cc80b1071e19b4337848c8013200c42a80dd125e0c3c478800500120ef40134007806204e40d08006813f143c1d1850a808f06640588672800f00c415e833f000e0b7c16681b3008e04ec1c7847f0761011e021848f01e5001e01883590272124c0de81cd047e001c01f80e9013a011c41e8855013e06641f04007800e06641c583ec800f215449680071251124e15e895705c6) (ReplayFast.packedGroup 6 0x19c07180e11055019e41080e7111d018e06788fe80b31b944da81ee801b00340928062805711bc200400d801a268c037802b001a0e241b186bf05ca008c14a825d04b6096414b80b3020e230c00189af011a00440fd82d0805700344d18059020a0034034819d02e2273c015810904c2017c03a801307ba0f4c03340b3801a2742043c2970d7e091a037c00d010e268c037806b0d7e01a4240807305ca110400981650fca1f2c16b879a80df003404389a300a201bc0358297034201a40ce802b00e60814089801302e202a63808074811700b40fb40878152018a037c39904e501ae4cf806a80d30624031c1a1001b03a4034800c80c30a1c211405982061a9a006c05901e600340308295052e09e40e88481035e0b9c0868401102a109c1d0826f0c5606a431a4061801a1a9c081800d81e602cc0318295052e098c13c81d109020184006818900de0e8407f858c80df1a3c07c8684801b01640d78151010e003403787af0f7e11343cb406f811601bc3f2802b023d022e2e685d70b8a0b5c41140878742029c2e585d50b86005c16c882280c301840fc866880c3021c1d08060810f16cc3a1873f0e76004c22640638bc602cc043808b02a2018c2ed818701121ef2031c0b30116018c084408b81e605442f1808b074e177408587ae81170edc0f6810b011502ce02c8105052a0a5c07981bb04f207441028481035e0c6c059831b074213a42a780f10a8e0ddc00c8822816715ac00680b281e726b402c408781e604ac3a3408580be10841b283cf04a201b2031c167031a018a02cc05900d3049c0cf81670325018e02f8645085a01c2030c745001a021a02cc16701d201640a8806300c21a6c321874f0ade1f0c44a85e080c7054429685ab0e3e1c44331860d0112060c373406180b201840a885d300c602140a880f7052e0a540e8826309021afc0a8806901f6062407fc9f7107503ee00688c501f502ce05981ba81f7118c39e40698b6a05fc03440f78ad61a5c2ee874b112a1efa059c5510a9203fc41140878e7a11343a040698b1a13ac0918023001a0b9408b85c480c7159c2ed87bd0d261d2444a863a80b303a4030806300b2072c14a82970d7e12041d681d1046e1c64332836d0b59018e030806300d218f430a84fb0bda19042be8295052e1204009812305aa0744400819b0166204a034c3ad09ee18d431c85e90af2004c1b08295052e1afc24081d105ce04f440d406380e6018c09c80690312052420c80f680d3054413b836b12f2021c0bf86ec80c70eb4039827702a2018c034874280c7018c08840f98316113433f40f18a9e151c16c801901f50186098806101d3049409c86bb083203c2030c285051a098435080e901f2046c03089690d45018614683dd0b060f4c2128061051e088c0e64131851a05441d780e901f20edc0e6897106fd04ae1d0874881d72794075412989c213940e184e2823f0b5c37d411785ae204c0cd8800816705f430340a792b6017c4cb403d807a029c3ec80b3111904260f6810882230a244b2410d89ee0e8427c405980b21c8a085c05f0506086c21440a9824e06ca053c03d0152029c3f2405981f21a7a028c05107420162083c0350381040e1d183a70c7d040610b894f047503a608083af01d104064fd874e81f3072c1d980f881ff241429140f3874e03ca07dc287039102d610380b481bf082c06f40ad841a02b2050c207014101160af804481f30edc39540f387461d2a076c31f080503ae21e855e808305d402040e9876e1d3206fc121004a00b40ed804b0a260f1a05ac1a904ce06d41e140a183520a1c05040af83b606d4103841507fa0792056c02d08420f1c012811e81570e6c3cb40a5889616fa050c1b50835027e1cc83a10f61027612a88d480e70274039839b0bc1027603985dc80a3014431f409b874a1122049c3a10eb1011e198839b008d01360168091078e0132048c9b1072a1082042c39b0c7d01e61d085b280e70e641d085de80d715bc1cd856a80b318fc1cd864280af0e641d087b880a30e64320404986d201ca023c78107421dfa00dc289003501160ad81590e2901060c381850c0100fe00c806a807b1f6c44f80af1111009e1b082708043088400a81330ffd006e1458270801f056c0aa400d801a004c00b85c4801b152400c84ea800b0084006803d000a0144007801a800b011410a803f000a00f43fa80410606009a022c03f000a00f43fa8041024e009a020c03f001a008407480f30bc500fe01e80df000900f6010800d000a00fc0208045077600f41974045800a0084006803f00820114181814d065d0116010800d007e1c92020c3150536256410a83030e4900fe0d0823d033d00f607584fc801b008401e8045001a006a01ec045000a00f401f848503660d44020403f808a00f401f8484807b001401e802100ae0d440228303025a0d241a780d90082027c02480ab010a02440234057800a00f418182fb05fe0114010803f00f2012405d80f8807b011401e8104808b024c002802102c201640228057012604a40138005004204e404280d9069e02c4023809c8127016400280570126026c27e832e8137001407680f90161024e02b804501d6001202bc045025600840498057028a067a049c98b008b1c94049804500b20084002812503360f9c2f189cf012226cc088409182ce)))) (q (q (ReplayFast.packedGroup 6 0x2d43d0802d0422002205ac869074a00bc04d82750046017c0bd80d700ea0f741e9843b0d0d00be04d801504ea008c0bd83a50432002401480d3005d02b6011809b02f60e941cf898312fa21a42b7879b0f6609d400a82190a2a002406b87ba8137026c011817b074a25f443484eb0b9a02a4056899b0ba101b60dd84e303521382011c3a50af6008c1d2863680470e941cf864301b20e944be802309f201b410c80b480db21a43164023874a25f427c8445071e0d7c4c18869035e036413a83a512fa00543168219035208ec208841307f60f040e2825500da065c011880681b30e944c18624812b02541c540d78052034e117829904b207fa022c3990eb1003e007815302aa01142df40cd8076043c1048632817f163c2f6843f0d19013e02782f908b9013e16080be809310dc10040218076017c3be8121019a1d640e3876d00921d944db822704b2008435e81fe8093088400a8121004a013c02483c8819b08ac11a876d01be1d9202ec33500b903161ec80a1080a0e0c23940c184ca27940c040bf857a0d5a05cc91b10b20314483401b803616f41d285dc803707b400d400d801a0362010c0bf004102ce05f80d2815726b406c40a9934a0362053c0bf09f9023e04780d8810702fc0f9405b80b6036203cc08301b101de17e80d880e703bc06c4071817e256202bc0bf0259014605f812e809b02fc05c403f860e036200fc01b0152007c29d83a50ad5007e4a4829313ae001c14b820507160bc400f83a50f5e1e5c3df80cd0f6d007e3b187570ed603343b9401b8152006c00f806b003e02a400680d90d7e0a5c039820500a200fc1138311035a01343cc87c10f6206a40128828809b0e643d780ab0ac21efa01fc0570f9602ac3db83790ac6013200fc0a9001a0a5c10286bf01b202cc00f803f0b861cec4ad83df07961be405c86a912c500fe054801f016600fc2ea87bf0e86029c347403f8152007c059803f0bba017c3a5895b07ba01261e9831c807f007c059801b007e160c038801f00920a5c102800d016a0362038c297040a1afc00680d900be00540388171033a067c0a881390226235401187d907aa1f7c0708280807f007c05983cf007e0a1c03b8049803e0a5c2e582270b9e01e402485a4807f103414a8263007d02ee1af838880ef017c18e401f81660a5c14a82630d7e006c274856b0376151c1b4805f0176153c2988381030e007c206824c803f160c21c8077072e00a418b801e8177092402f8369044e155c29881b507ae0f744ad40b3803613dc14b82050d7e003406c80b30c5618d431180b5804a0e2c2188388816718fc14b82270d7e188c31786130092180a02bc057087e2682054c1b30a1202a400680d90e8e1c0c05b80d3016617641c480050152003406c813f0f8a057446380e1108102ce2ec80a903961d1c0b3800d01b21c0c06980b7112e1f140b2869081531ddc0ca8724813b003406c809d0182035c04fc2ed001a02ea04ec13f001a1a941c7407980f216d2000c00105650256000864c811f00041b7406580020192043c001028d000e0008002810700044a5403f86ba0e2200dc293129225f401f801b0c461e4c2e187970f0a017c124826b06d20a1c0ed873b030e0e0413f840f057e0f8c21e81f0803700fc4a4897d003617743d787bf04ea0a1c0ed81a904921a5c00c874b02860e041fa401b81061ca400d408392fa25240338083007e1ec405a831f0e15006e00680d912fa25240338083007e006c1b0809f03b608ec0d482f70865020e1cc87c080cf003406c8389071604fc27e8058807f25f44eb862f12fa252403389d70f3e1ed43db85cf00be1a240b2803e80cf0a4c4eb878c806f038c0738830806b0b3c13e402780ce10aa00fc295090e021a00ec07f00f61c3c194400980be01d405483dd03321ada000c009011e00041da85448003023c0048001060a1362004c001003a12cc00680d90012007c15581a7053e009c117886903fa0c4c0414027803a0004259800d05560a7c18680b2803b00d401b808f003a0eb400680d9003a0bd4155829f00020c34004801f034a0a94013823103ae0b740df84b8804f00240d58027001a036422c8025070a217a047c0091336007a01ac0350012025400082ab053e00dc047800d061a06aa04ac869011f0e64260403580120abc14f800106ce007c15581a703ba00d41178037001a036418981fd05ee25644694037873212c201ac035006e12c201ac29f00020774155830b055e0d9c00680d90916251405d8915019e219a013c02709810076000844709a900260008009073a119c26c40098002119c2684001803a007c4cd8009003a0004006808f1392007c0d38034803b007404a84d5097e107412f801e812b0a9415882af053e0aac4ed801f012a097c26083b90945025600f82ab053e003414b82270ff1007600f82ab055e0ac4152829f03ba02544ed822b05ba275c1d4801d001a1fe200ec001003a069425884a70942118422882d3035207a204ac095003e133c265822b096e06a414f82a505ba1354134801f034a00044eb8455003a11ac10c8015102a0ddc1be824b0822104c1fd83c1013a058a04ac2ab055e0ac4152829f051a276c1d184d4806b025401a8203068e0d2c06340b392b20aac05d80f480df01bc2ff817b0dd101be0c781790c1d01a62c1807480cf) (q (ReplayFast.packedGroup 6 0x34020406f801a01ba03ac00d01f901ce00680b080db0034238406b801a11a2034c00d0e65019e00684ae80cb00342544063801a1d7202ec00d0ec5016e006876c80b300343b34057801a1daa02ac00d0b75014e006872e80a3003430c404f801a1da2026c00d0edd012e00685e4809300342dc4047801a1cd2022c00d0b5d010e0068190807f0034379403d801a187201dc00d0c3d00e6006860e806b00343004033801a15d2018c00d0ef900b60068778805700343b94029801a0852013c00d00ad008e009800d071e0d7c13681010dde186c1628730803300641d4802300320e943cb40238032002401140218012006a00cc00d0052003430b802b0ea200cc01080270a66012401680350eb602441e380310eae0e2c1c480a9004a012c0898018806b00340224027801a25f40134033801a185c3968381030e009c00685b70c2e017c117875905320da412c817680630034049400b801a002a015c00d10d2009e005875680470eac00680430ea90086006875300421e2c00483a90f19008600683ab0ea5000e0068002803b0034392401780a20036011801d001a008400b867080430134006401d804e0032003c00b000d006609f80a7065d00460538038801f02e4015803c80170cc41d080a506621c941d0800b0752011c3b289490026188401080aa80170ea41d0800f0026002c310400f86621c941d080470526275c049876d0eea0c6421a80a080170cc439283a1008e002c3b6822b0126003c13d87750176005402f8422801f011c1c583a106621c9410e800b0eda08ac04982f10eea09240d4828703ca0ff42c183f307221ae2005c05f0116102c1f1898d0de9000e007801d0006004401880c7058204fc4a4800b006601dc00c403387120c2a005c24500ba002c02d4031801e004414980bd065a0a8c0188245009d00c6007801105f20e2c00c401185e61064018400f92920cd400882a100f601fc15680f5061614241508293054e0b8403e808100760a344eb82950656052c0c8800f003d0046008813700060644019803502d2019409a808f029e023403c4035866a0062019c335027a0e3400c4011866a00ec146801100e604fc1c6805880230cd4008829d017a03d401f8019851a018a008c293000600cc19a803b051a0a5414b825904ba0b9402a8053002200d40c8801f00c60e2c03b8019001f055c00788ad066e24ca031c03b00b3007c02383a1048100d64b0803501e900e601c80ca80931d44106875280870e943ca4029812e1d52009c01301320a340098043003e002401484de8087004c1d483a10a7900a600980430012113c29e84f306d209dc02f81bb005e000412489830a6621a429a824d081a261c29b822f0fdd004e0068067090a01ac35f829510d2266c00982630aa213e42ac84eb0a9215bc0dd828b05ee06a402f80c5049200a201cc0491196038401c4023813e003400b80228093032c0678038805700ac031403d817200ac4284039819621140648834806f02dc422402b81b6030c422402380b2003200cc135010d005e16080708027004c0d0800d052e0d4c1a88019009a04fc00b4019806e01d200bc04900d2039c067837a802704f44c1897d13360a5c24080190026008c1a98351007a00e41c780bf019a005c16c87d6804700e41274013803225f42408297133604f40a8898310d20034011803d033e05c401581f5069a01b40b7801280db202c1bb8810805700342c48361007208b4015811510f100f61a8803903ea08b409d858906c2220c1c388848047006414b8205133604f44c18869001a008c0898351071e1e443c486270dfa009418f8846804700644be848113060034011867d0b12079a011c98302a200640cf8171027a008c178838f00da1a0a011c19f02e200644cd8151130621a401180138c2216c439b86670e72004c042402380320a5c4cd898310d20034011811d007a0d344504023849219e42f3867b050e0e04011406d8b8e0224313403d92fa120409c803c80330a5c1028983083e25f4240899b027a21a400681bb012a026c1788351069a00641cc809d0a95006620f82d9015a06ec00c849109c601b40ed81b5050e0ffa056c80b1002035409c87f2813700344348983027a25f44cd841f052e08140dd8095090206b41c7809b015a02bc27689e10032205a057c2d906c207d400c8128815b260c09e897d071e0e642a5409b871e026c2a582f70a81026e1c7809b09c6154c00c81f481370b6412482f709da156c27d80190386017c1b98256812b092426d85030a0e141427781a9050e017c04a82f105ee0e3c2884095836a076c1ff8375015d00de1f7837d006e215c07088d880eb0fbc4dc837d01c901a6034884101a2215a034c06901a20df4432406986fa2122024c4e712560ddc498402f85460aa404a4023841a0f6a004c02302f6026c00486b880530e4c0574009874a008c0bd809b015a0024014897d1306152443485510ab206d413a805f07be0f8c20483d90726105c12481ba805325f422b88690aa2260c2a4822f053206ec12c832100020e24191835f009208ec014806908190026011809b00be05ec1d28983001202d411780d7053201d413183dd07a600ba05ac3a51306002443487870046026c02f817b0f1e10842ae83cf04a200be21d86808013008c04d817b074a21a413a8015005e) (ReplayFast.packedGroup 4 0x240014013800e0a5a006c01900190046000801100420112008c3a90089001e1228012800b0e3c00284448007001c00880050026000c0004011803a007c00d80230002103402f803f131a0f7c2048025002200aa012c0050155004600f803100ba004402b838904560d7c035824a8047006c02f8583131a00fa00fc025003a000400d828d003e008c0b980dc804b0e943a54023874a1efa00cc23f003100461068998800b0e2c0088004803b18fc1d2803a802f21a40004011804e004400b401580120002007c01500be07640308058800b029c330400180de00a400e800500d2003c032802f0002008c008896d007a1bac012832304660d6c059807300860b6c05b81ad00da2442012c029000a01a400e807712da01d4007802d009e01ca011c02900de0014034801d001e0194017896d00ea00f43758013004a028c0398043006d003e1d1800500d2003c02d8381003a00a403b896d018201d2007c029003a01bc0028067005e000403b896d00ea008c008823300860104041800e80470c8c0098025036e006401181a905e205aa002c06f000a05b403c404f809e0da41c080ea80df00a4054801c802300444be802880230e2c020833500860bfc0388010808301040374079874a0eac3a4400d85220062003c00d000d01de00683f88083))) (q (ReplayFast.packedGroup 2 0xd7c00a800d00aa003c03140138002005c00a804d0732016a008c001002e005402840078002001c009400d80160042001c00d0005001e0038002802b00540014005800a000a00bc99b0005004e14b80008023005c00140098002002402380110016000a008c0111336003401c8053087e004a004c0010016) (q (ReplayFast.packedGroup 1 0x40198005000600d400380ed0232012a004c0010006001400381d9001a005400280010006001c0248341001100160008003002e001c0088013000a) (ReplayFast.packedGroup 0 0x580150012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13283 : (runProg 6 (evenMask 217) (s13283,get4 s13283 0) p13283).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  intro h16 h63 h64 h70 h78 h80 h84 h87 h90 h94 h110 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u77 := (R (R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94) u110 110)
  have u74 := (R (R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94) u110 110)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u77 Z2321 77) 109)
  have u105 := (R u109 (R u77 Z2324 77) 109)
  have u101 := (R u109 (R u77 Z2326 77) 109)
  have u125 := (R u109 (R u77 Z2327 77) 109)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u73 := (R u77 (R u74 (R u65 Z437 65) 74) 77)
  have u10 := (R u74 Z459 74)
  have u76 := (R u90 (R u78 (R u74 Z497 74) 78) 90)
  have u66 := (R u90 (R u78 (R u74 Z502 74) 78) 90)
  have u106 := (R u90 (R u78 (R u74 Z504 74) 78) 90)
  have u13 := (R u77 Z618 77)
  have u79 := (R u109 (R u78 (R u77 Z648 77) 78) 109)
  have u69 := (R u109 (R u78 (R u77 Z653 77) 78) 109)
  have u93 := (R u109 (R u78 (R u77 Z654 77) 78) 109)
  have good : Claims4 f s13283 := ⟨⟨⟨⟨⟨⟨(R u65 Z27 65),Z6824,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z2047 u111 111),Z3675,(R (R Z5225 u79 79) u87 87)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z7142 u94 94),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u45 Z2330 45),(R (R Z4244 u79 79) u124 124),(R (R Z5387 u84 84) u124 124)⟩,⟨⟨Z1158,Z7574,Z1158,Z1158⟩,Z2774,(R Z4789 u84 84),(R Z5570 u87 87)⟩,⟨(R u63 Z1585 63),(R u63 (R u45 Z3121 45) 63),(R (R (R Z4938 u76 76) u84 84) u87 87),(R Z5786 u124 124)⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u84 84),(R (R (R Z6917 u16 16) u70 70) u80 80),(R (R (R Z191 u66 66) u76 76) u84 84),(R (R (R Z191 u66 66) u76 76) u84 84)⟩,Z2068,Z3737,(R (R Z5274 u79 79) u124 124)⟩,⟨⟨Z996,(R (R Z7339 u16 16) u80 80),Z996,Z996⟩,(R u113 Z2510 113),Z4556,(R Z5424 u87 87)⟩,⟨⟨Z1217,(R Z7655 u94 94),Z1217,Z1217⟩,Z2816,(R Z4810 u124 124),Z5698⟩,⟨(R (R (R Z1677 u80 80) u94 94) u128 128),(R u64 (R u63 Z3269 63) 64),(R Z4964 u76 76),(R Z5820 u124 124)⟩⟩,⟨⟨⟨Z357,(R Z6961 u70 70),Z357,Z357⟩,Z2093,Z3885,(R Z5308 u79 79)⟩,⟨⟨Z1096,(R Z7402 u94 94),Z1096,Z1096⟩,(R u113 Z2555 113),(R Z4640 u124 124),(R Z5470 u124 124)⟩,⟨⟨Z1360,(R Z7789 u94 94),Z1360,Z1360⟩,(R u64 Z2858 64),Z4868,(R (R Z5729 u93 93) u124 124)⟩,⟨Z1853,Z3339,(R (R Z5023 u76 76) u106 106),(R Z5858 u106 106)⟩⟩,⟨⟨⟨(R u43 Z522 43),(R (R Z7006 u70 70) u94 94),(R u43 Z522 43),(R u43 Z522 43)⟩,(R (R u107 (R Z2241 u105 105) 107) u111 111),(R Z4084 u76 76),(R Z5359 u84 84)⟩,⟨⟨Z1112,(R Z7456 u94 94),Z1112,Z1112⟩,(R Z2677 u84 84),(R Z4742 u76 76),(R Z5503 u124 124)⟩,⟨Z1431,Z2958,(R (R Z4891 u106 106) u124 124),Z5763⟩,⟨Z1959,Z3465,(R (R Z5054 u76 76) u124 124),(R (R Z6771 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z6850 u94 94),(R u1 Z91 1),(R u1 Z91 1)⟩,Z2051,Z3684,(R (R Z5247 u79 79) u93 93)⟩,⟨⟨Z959,(R (R Z7295 u16 16) u80 80),Z959,Z959⟩,(R u45 Z2335 45),(R Z4308 u84 84),(R Z5399 u84 84)⟩,⟨⟨Z1163,(R Z7599 u94 94),Z1163,Z1163⟩,Z2780,(R (R Z4793 u84 84) u106 106),(R (R Z5581 u87 87) u124 124)⟩,⟨Z1589,(R (R (R (R Z3207 u94 94) u110 110) u125 125) u128 128),(R (R (R Z4946 u76 76) u84 84) u106 106),Z5794⟩⟩,⟨⟨⟨Z300,(R (R (R Z6925 u16 16) u70 70) u80 80),Z300,Z300⟩,Z2079,Z3760,(R (R Z5286 u79 79) u106 106)⟩,⟨⟨Z1002,(R (R (R Z7366 u16 16) u80 80) u94 94),Z1002,Z1002⟩,(R u113 Z2515 113),Z4570,(R (R Z5428 u87 87) u124 124)⟩,⟨⟨Z1243,(R Z7734 u94 94),Z1243,Z1243⟩,(R Z2836 u87 87),(R Z4824 u87 87),Z5703⟩,⟨Z1742,(R u64 (R u63 Z3273 63) 64),(R Z4998 u76 76),(R Z5826 u106 106)⟩⟩,⟨⟨⟨Z366,(R Z6966 u70 70),Z366,Z366⟩,(R u45 (R u43 Z2103 43) 45),(R Z3988 u84 84),(R Z5322 u84 84)⟩,⟨⟨Z1100,(R Z7414 u94 94),Z1100,Z1100⟩,(R u49 Z2588 49),(R Z4676 u106 106),(R Z5478 u124 124)⟩,⟨Z1408,Z2870,(R Z4873 u124 124),(R (R Z5744 u93 93) u124 124)⟩,⟨Z1863,Z3394,(R (R Z5030 u76 76) u106 106),(R Z5866 u124 124)⟩⟩,⟨⟨⟨(R (R Z588 u10 10) u16 16),(R (R Z7056 u16 16) u80 80),(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,(R u43 Z2245 43),(R Z4104 u76 76),(R (R Z5369 u84 84) u93 93)⟩,⟨⟨Z1122,Z7484,Z1122,Z1122⟩,(R u49 Z2682 49),(R Z4747 u76 76),(R (R Z5532 u87 87) u93 93)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R u63 (R u43 Z3005 43) 63),Z4896,Z5769⟩,⟨(R (R Z1990 u101 101) u110 110),Z3575,(R (R Z5204 u79 79) u84 84),(R (R Z6776 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨Z139,(R Z6854 u94 94),Z139,Z139⟩,Z2056,Z3712,(R (R Z5259 u79 79) u93 93)⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R (R (R Z7311 u16 16) u80 80) u94 94),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,(R (R (R Z2482 u110 110) u111 111) u128 128),(R Z4404 u87 87),(R Z5408 u84 84)⟩,⟨⟨Z1168,Z7605,Z1168,Z1168⟩,Z2784,(R Z4797 u84 84),(R (R Z5660 u93 93) u124 124)⟩,⟨(R (R (R (R Z1622 u79 79) u87 87) u93 93) u127 127),(R u64 (R u63 Z3215 63) 64),(R (R Z4952 u76 76) u87 87),Z5800⟩⟩,⟨⟨⟨Z320,(R Z6936 u70 70),Z320,Z320⟩,Z2084,Z3830,(R (R Z5295 u79 79) u124 124)⟩,⟨⟨Z1006,(R (R Z7379 u16 16) u80 80),Z1006,Z1006⟩,(R u113 Z2520 113),(R Z4580 u124 124),(R Z5451 u124 124)⟩,⟨⟨(R (R Z1250 u84 84) u87 87),(R Z7739 u94 94),(R (R Z1250 u84 84) u87 87),(R (R Z1250 u84 84) u87 87)⟩,Z2840,(R Z4855 u93 93),(R (R Z5711 u93 93) u106 106)⟩,⟨(R (R Z1781 u66 66) u106 106),(R u64 Z3277 64),(R (R Z5003 u76 76) u93 93),Z5833⟩⟩,⟨⟨⟨Z385,(R Z6974 u70 70),Z385,Z385⟩,(R u43 Z2212 43),Z4012,(R (R Z5331 u84 84) u87 87)⟩,⟨⟨Z1104,(R Z7425 u94 94),Z1104,Z1104⟩,Z2626,(R Z4700 u124 124),(R Z5488 u106 106)⟩,⟨Z1413,Z2882,(R Z4880 u124 124),Z5753⟩,⟨Z1880,Z3433,(R (R Z5039 u76 76) u124 124),(R (R Z6722 u70 70) u94 94)⟩⟩,⟨⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R Z7073 u94 94),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,(R u43 Z2249 43),(R (R Z4192 u79 79) u84 84),(R Z5377 u84 84)⟩,⟨⟨(R (R Z1142 u70 70) u94 94),(R Z7522 u94 94),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,Z2734,(R Z4769 u79 79),(R Z5546 u87 87)⟩,⟨Z1572,(R u107 Z3045 107),(R (R (R Z4921 u76 76) u79 79) u84 84),(R Z5774 u106 106)⟩,⟨Z2015,Z3633,(R Z5213 u79 79),(R Z6784 u94 94)⟩⟩⟩,⟨⟨⟨⟨Z161,Z6869,Z161,Z161⟩,Z2062,Z3721,(R Z5270 u79 79)⟩,⟨⟨Z992,(R (R (R Z7323 u16 16) u80 80) u94 94),Z992,Z992⟩,(R (R (R Z2486 u80 80) u111 111) u128 128),(R Z4528 u93 93),(R Z5413 u84 84)⟩,⟨⟨Z1207,Z7648,Z1207,Z1207⟩,(R u63 Z2795 63),Z4805,Z5678⟩,⟨(R u64 Z1643 64),(R u64 (R u63 Z3265 63) 64),(R (R Z4960 u76 76) u106 106),Z5812⟩⟩,⟨⟨⟨(R (R (R Z350 u69 69) u79 79) u87 87),(R Z6941 u70 70),(R (R (R Z350 u69 69) u79 79) u87 87),(R (R (R Z350 u69 69) u79 79) u87 87)⟩,Z2089,Z3880,(R Z5303 u79 79)⟩,⟨⟨(R (R (R Z1089 u69 69) u87 87) u93 93),(R (R Z7388 u16 16) u80 80),(R (R (R Z1089 u69 69) u87 87) u93 93),(R (R (R Z1089 u69 69) u87 87) u93 93)⟩,(R u113 Z2550 113),(R Z4612 u124 124),Z5465⟩,⟨⟨(R u90 (R u74 Z1347 74) 90),(R Z7780 u94 94),(R u90 (R u74 Z1347 74) 90),(R u90 (R u74 Z1347 74) 90)⟩,(R u64 Z2848 64),Z4863,(R Z5718 u93 93)⟩,⟨(R u107 Z1827 107),(R u64 Z3282 64),(R Z5013 u76 76),Z5848⟩⟩,⟨⟨⟨(R Z402 u70 70),(R (R Z7001 u70 70) u94 94),(R Z402 u70 70),(R Z402 u70 70)⟩,(R u107 Z2228 107),(R Z4040 u124 124),(R (R Z5336 u84 84) u87 87)⟩,⟨⟨Z1108,Z7449,Z1108,Z1108⟩,Z2648,(R Z4724 u124 124),(R (R Z5496 u106 106) u124 124)⟩,⟨Z1421,(R Z2890 u128 128),(R Z4886 u124 124),(R Z5758 u124 124)⟩,⟨Z1885,Z3460,(R Z5047 u76 76),(R (R Z6764 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u49 (R u1 Z846 1) 49),Z7116,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u107 Z2273 107),(R Z4228 u79 79),(R Z5382 u84 84)⟩,⟨⟨Z1151,(R Z7534 u94 94),Z1151,Z1151⟩,Z2757,(R (R Z4781 u79 79) u124 124),(R Z5555 u87 87)⟩,⟨(R u63 Z1581 63),(R u64 Z3065 64),(R (R Z4933 u76 76) u79 79),(R Z5780 u124 124)⟩,⟨(R Z2021 u47 47),Z3654,(R Z5217 u79 79),Z6801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R Z6839 u94 94),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73)⟩,(R (R Z2048 u101 101) u111 111),Z3680,(R (R Z5231 u79 79) u87 87)⟩,⟨⟨Z883,(R Z7143 u94 94),Z883,Z883⟩,(R u45 Z2331 45),(R Z4276 u84 84),(R Z5388 u84 84)⟩,⟨⟨Z1159,(R Z7588 u94 94),Z1159,Z1159⟩,Z2775,(R Z4790 u84 84),(R Z5577 u87 87)⟩,⟨Z1586,(R u64 Z3169 64),(R (R Z4940 u76 76) u84 84),(R Z5790 u106 106)⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u76 76) u84 84),(R (R (R Z6919 u16 16) u70 70) u80 80),(R (R (R Z193 u66 66) u76 76) u84 84),(R (R (R Z193 u66 66) u76 76) u84 84)⟩,Z2069,Z3741,(R Z5281 u79 79)⟩,⟨⟨Z997,(R (R Z7357 u16 16) u80 80),Z997,Z997⟩,(R u113 Z2511 113),Z4560,(R (R Z5425 u87 87) u106 106)⟩,⟨⟨Z1220,(R Z7656 u94 94),Z1220,Z1220⟩,Z2819,(R (R Z4820 u87 87) u106 106),(R Z5699 u124 124)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R u64 (R u63 Z3270 63) 64),(R (R Z4970 u76 76) u87 87),(R Z5823 u106 106)⟩⟩,⟨⟨⟨Z359,(R (R Z6962 u70 70) u94 94),Z359,Z359⟩,Z2094,Z3886,(R (R Z5310 u79 79) u124 124)⟩,⟨⟨Z1097,Z7406,Z1097,Z1097⟩,(R u113 Z2556 113),Z4656,Z5474⟩,⟨⟨Z1385,(R Z7791 u94 94),Z1385,Z1385⟩,(R u64 Z2860 64),Z4869,(R (R Z5739 u93 93) u106 106)⟩,⟨Z1858,Z3375,(R Z5025 u76 76),(R (R Z5860 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u43 Z531 43),(R (R Z7007 u70 70) u94 94),(R u43 Z531 43),(R u43 Z531 43)⟩,Z2242,(R Z4092 u76 76),(R (R Z5360 u84 84) u124 124)⟩,⟨⟨Z1113,(R Z7457 u94 94),Z1113,Z1113⟩,(R (R Z2678 u84 84) u124 124),(R Z4743 u76 76),(R Z5506 u124 124)⟩,⟨Z1432,(R u90 Z2979 90),(R Z4892 u106 106),Z5764⟩,⟨Z1962,Z3467,(R (R Z5193 u79 79) u84 84),(R (R Z6772 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z6851 u94 94),(R u65 Z115 65),(R u65 Z115 65)⟩,Z2052,Z3688,(R Z5248 u79 79)⟩,⟨⟨Z960,(R (R (R Z7298 u16 16) u80 80) u94 94),Z960,Z960⟩,(R u45 Z2337 45),Z4340,(R (R Z5400 u84 84) u124 124)⟩,⟨⟨Z1164,(R Z7600 u94 94),Z1164,Z1164⟩,Z2781,(R Z4794 u84 84),(R Z5582 u87 87)⟩,⟨(R u63 Z1590 63),(R (R (R (R Z3208 u94 94) u110 110) u125 125) u128 128),(R (R Z4948 u76 76) u84 84),Z5797⟩⟩,⟨⟨⟨Z308,(R (R (R Z6928 u16 16) u70 70) u80 80),Z308,Z308⟩,Z2080,Z3761,(R Z5288 u79 79)⟩,⟨⟨Z1003,(R (R (R Z7367 u16 16) u80 80) u94 94),Z1003,Z1003⟩,(R u113 Z2516 113),Z4572,Z5445⟩,⟨⟨Z1247,(R Z7736 u94 94),Z1247,Z1247⟩,(R (R Z2837 u87 87) u127 127),Z4845,(R Z5705 u124 124)⟩,⟨Z1754,(R u64 (R u63 Z3274 63) 64),(R (R Z4999 u76 76) u124 124),Z5828⟩⟩,⟨⟨⟨(R Z377 u16 16),(R Z6967 u70 70),(R Z377 u16 16),(R Z377 u16 16)⟩,Z2176,(R Z3996 u87 87),(R Z5323 u84 84)⟩,⟨⟨Z1101,Z7415,Z1101,Z1101⟩,(R u113 Z2602 113),(R Z4680 u106 106),Z5481⟩,⟨Z1410,Z2876,Z4874,(R (R Z5747 u93 93) u124 124)⟩,⟨Z1869,Z3395,(R Z5032 u76 76),(R Z5869 u124 124)⟩⟩,⟨⟨⟨(R Z589 u10 10),(R (R (R Z7059 u16 16) u80 80) u94 94),(R Z589 u10 10),(R Z589 u10 10)⟩,(R u43 Z2246 43),(R Z4108 u76 76),(R (R (R Z5370 u84 84) u93 93) u124 124)⟩,⟨⟨Z1125,(R Z7492 u94 94),Z1125,Z1125⟩,(R u113 Z2708 113),(R (R Z4748 u76 76) u124 124),(R (R Z5537 u87 87) u93 93)⟩,⟨(R Z1490 u13 13),(R u43 Z3009 43),(R Z4898 u124 124),Z5770⟩,⟨(R (R (R Z1991 u70 70) u101 101) u110 110),Z3591,(R (R (R Z5205 u79 79) u84 84) u124 124),(R (R Z6777 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨Z158,Z6858,Z158,Z158⟩,Z2058,Z3715,(R (R Z5264 u79 79) u93 93)⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (R Z7315 u16 16) u80 80),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,(R (R (R Z2483 u80 80) u110 110) u111 111),(R Z4408 u87 87),(R (R Z5409 u84 84) u124 124)⟩,⟨⟨Z1201,Z7623,Z1201,Z1201⟩,Z2785,(R Z4799 u87 87),Z5668⟩,⟨(R (R (R (R Z1624 u79 79) u87 87) u93 93) u127 127),(R u64 (R u63 Z3216 63) 64),(R Z4954 u76 76),(R Z5803 u106 106)⟩⟩,⟨⟨⟨Z333,(R (R Z6937 u70 70) u94 94),Z333,Z333⟩,Z2085,Z3861,(R Z5296 u79 79)⟩,⟨⟨Z1008,(R (R Z7380 u16 16) u80 80),Z1008,Z1008⟩,(R u113 Z2521 113),Z4584,(R Z5455 u93 93)⟩,⟨⟨(R Z1251 u87 87),Z7743,(R Z1251 u87 87),(R Z1251 u87 87)⟩,(R u64 Z2842 64),Z4859,(R Z5712 u93 93)⟩,⟨(R (R Z1782 u66 66) u106 106),(R u64 Z3278 64),(R (R Z5008 u76 76) u93 93),(R Z5835 u124 124)⟩⟩,⟨⟨⟨Z389,(R Z6978 u70 70),Z389,Z389⟩,(R u43 Z2222 43),Z4024,(R (R Z5332 u84 84) u87 87)⟩,⟨⟨Z1105,Z7429,Z1105,Z1105⟩,Z2645,Z4704,Z5490⟩,⟨Z1418,Z2885,Z4881,Z5754⟩,⟨Z1882,Z3434,(R (R Z5042 u76 76) u106 106),(R (R Z6732 u16 16) u80 80)⟩⟩,⟨⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R Z7086 u94 94),(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,(R u43 Z2250 43),(R (R Z4212 u79 79) u93 93),(R Z5378 u84 84)⟩,⟨⟨(R (R Z1145 u70 70) u94 94),(R Z7531 u94 94),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,Z2748,(R Z4774 u79 79),(R Z5547 u87 87)⟩,⟨Z1575,(R u64 Z3053 64),(R (R Z4922 u76 76) u79 79),(R Z5775 u106 106)⟩,⟨(R Z2017 u47 47),Z3641,(R Z5214 u79 79),Z6788⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),Z6876,(R (R (R Z188 u66 66) u76 76) u84 84),(R (R (R Z188 u66 66) u76 76) u84 84)⟩,Z2064,Z3724,(R (R Z5271 u79 79) u106 106)⟩,⟨⟨Z993,(R (R Z7328 u16 16) u80 80),Z993,Z993⟩,(R u113 Z2506 113),(R Z4536 u93 93),(R (R Z5415 u84 84) u124 124)⟩,⟨⟨Z1211,(R Z7652 u94 94),Z1211,Z1211⟩,(R u63 Z2796 63),Z4806,Z5683⟩,⟨Z1656,(R u64 (R u63 Z3266 63) 64),(R Z4961 u76 76),(R Z5814 u124 124)⟩⟩,⟨⟨⟨Z353,(R Z6942 u70 70),Z353,Z353⟩,Z2090,Z3881,(R (R Z5304 u79 79) u124 124)⟩,⟨⟨(R (R Z1091 u69 69) u87 87),(R (R Z7389 u16 16) u80 80),(R (R Z1091 u69 69) u87 87),(R (R Z1091 u69 69) u87 87)⟩,(R u113 Z2551 113),Z4616,Z5466⟩,⟨⟨(R u90 Z1348 90),(R Z7784 u94 94),(R u90 Z1348 90),(R u90 Z1348 90)⟩,(R u64 Z2849 64),Z4864,(R Z5721 u93 93)⟩,⟨(R u107 Z1828 107),(R u64 Z3283 64),(R Z5014 u76 76),(R Z5850 u124 124)⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u80 80),(R (R Z7003 u70 70) u94 94),(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,(R u107 Z2229 107),(R (R Z4056 u76 76) u79 79),(R (R (R Z5337 u84 84) u87 87) u124 124)⟩,⟨⟨Z1109,(R Z7453 u94 94),Z1109,Z1109⟩,Z2660,(R (R Z4735 u76 76) u84 84),Z5499⟩,⟨Z1422,(R Z2891 u128 128),Z4887,Z5759⟩,⟨(R u45 Z1892 45),Z3462,(R (R Z5048 u76 76) u124 124),(R (R Z6767 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u113 (R u65 Z866 65) 113),(R Z7128 u94 94),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u45 Z2299 45),(R (R Z4232 u79 79) u106 106),(R Z5383 u84 84)⟩,⟨⟨Z1152,(R Z7536 u94 94),Z1152,Z1152⟩,Z2762,(R Z4782 u79 79),(R (R Z5556 u87 87) u124 124)⟩,⟨(R u63 Z1582 63),Z3067,(R (R (R Z4934 u76 76) u79 79) u124 124),Z5781⟩,⟨Z2032,Z3656,(R Z5218 u79 79),(R Z6809 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),(R Z6848 u94 94),(R u1 Z36 1),(R u1 Z36 1)⟩,Z2049,Z3682,(R (R (R Z5232 u79 79) u87 87) u124 124)⟩,⟨⟨(R (R Z932 u66 66) u84 84),Z7168,(R (R Z932 u66 66) u84 84),(R (R Z932 u66 66) u84 84)⟩,(R u45 Z2332 45),(R Z4280 u84 84),(R Z5393 u84 84)⟩,⟨⟨Z1160,Z7593,Z1160,Z1160⟩,Z2776,(R Z4791 u84 84),(R (R Z5578 u87 87) u124 124)⟩,⟨(R u63 Z1587 63),(R u64 Z3171 64),(R (R Z4942 u76 76) u84 84),Z5792⟩⟩,⟨⟨⟨Z263,(R (R (R Z6920 u16 16) u70 70) u80 80),Z263,Z263⟩,Z2076,Z3758,(R (R Z5282 u79 79) u124 124)⟩,⟨⟨Z999,(R (R Z7360 u16 16) u80 80),Z999,Z999⟩,(R u113 Z2513 113),Z4564,(R Z5426 u87 87)⟩,⟨⟨Z1241,(R Z7657 u94 94),Z1241,Z1241⟩,(R Z2834 u127 127),(R Z4821 u87 87),Z5700⟩,⟨(R u113 (R u65 Z1714 65) 113),(R u64 (R u63 Z3271 63) 64),(R (R Z4975 u76 76) u87 87),(R Z5824 u106 106)⟩⟩,⟨⟨⟨Z360,(R Z6963 u70 70),Z360,Z360⟩,Z2095,(R Z3976 u76 76),(R (R Z5313 u84 84) u87 87)⟩,⟨⟨Z1098,Z7411,Z1098,Z1098⟩,(R u113 Z2558 113),(R Z4664 u124 124),(R Z5475 u106 106)⟩,⟨⟨Z1391,(R Z7792 u94 94),Z1391,Z1391⟩,Z2867,(R Z4870 u106 106),(R (R (R Z5740 u93 93) u106 106) u124 124)⟩,⟨Z1859,Z3380,(R (R Z5026 u76 76) u124 124),(R Z5863 u124 124)⟩⟩,⟨⟨⟨(R u107 Z558 107),(R Z7027 u70 70),(R u107 Z558 107),(R u107 Z558 107)⟩,(R u43 Z2243 43),(R Z4096 u76 76),(R Z5361 u84 84)⟩,⟨⟨Z1114,(R Z7458 u94 94),Z1114,Z1114⟩,(R (R Z2679 u84 84) u124 124),(R Z4744 u76 76),(R Z5522 u87 87)⟩,⟨Z1433,(R u90 Z2990 90),Z4894,(R Z5765 u124 124)⟩,⟨Z1964,Z3500,(R (R Z5198 u79 79) u84 84),(R (R Z6774 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R Z6852 u94 94),(R u65 Z117 65),(R u65 Z117 65)⟩,Z2053,Z3707,(R (R Z5255 u79 79) u124 124)⟩,⟨⟨Z982,(R (R Z7302 u16 16) u80 80),Z982,Z982⟩,Z2435,Z4356,(R Z5401 u84 84)⟩,⟨⟨Z1166,(R Z7601 u94 94),Z1166,Z1166⟩,Z2782,(R Z4795 u84 84),(R Z5653 u93 93)⟩,⟨(R u63 Z1591 63),(R (R (R Z3209 u94 94) u110 110) u125 125),(R (R (R Z4949 u76 76) u84 84) u124 124),Z5798⟩⟩,⟨⟨⟨Z309,(R Z6933 u70 70),Z309,Z309⟩,Z2081,Z3763,(R (R Z5289 u79 79) u124 124)⟩,⟨⟨Z1004,(R (R Z7374 u16 16) u80 80),Z1004,Z1004⟩,(R u113 Z2517 113),Z4576,Z5446⟩,⟨⟨(R (R Z1248 u84 84) u87 87),(R Z7737 u94 94),(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,(R (R Z2838 u87 87) u127 127),(R Z4846 u124 124),(R Z5708 u93 93)⟩,⟨(R (R Z1779 u66 66) u106 106),(R u64 Z3275 64),(R Z5000 u76 76),(R Z5829 u124 124)⟩⟩,⟨⟨⟨(R Z378 u16 16),(R Z6972 u70 70),(R Z378 u16 16),(R Z378 u16 16)⟩,(R Z2177 u10 10),(R Z4008 u93 93),(R (R Z5324 u84 84) u124 124)⟩,⟨⟨Z1102,Z7417,Z1102,Z1102⟩,(R u113 Z2605 113),(R (R Z4684 u106 106) u124 124),Z5484⟩,⟨Z1411,Z2878,(R Z4877 u106 106),(R Z5748 u93 93)⟩,⟨Z1875,Z3399,(R (R Z5033 u76 76) u124 124),(R (R Z5965 u16 16) u80 80)⟩⟩,⟨⟨⟨(R Z590 u16 16),(R (R Z7063 u16 16) u80 80),(R Z590 u16 16),(R Z590 u16 16)⟩,(R u43 Z2247 43),(R (R Z4112 u76 76) u124 124),(R Z5374 u84 84)⟩,⟨⟨Z1128,(R Z7503 u94 94),Z1128,Z1128⟩,(R u113 Z2714 113),(R Z4749 u76 76),(R (R Z5540 u87 87) u93 93)⟩,⟨Z1521,(R u63 (R u43 Z3018 43) 63),Z4899,(R Z5771 u124 124)⟩,⟨(R (R (R Z1994 u70 70) u101 101) u110 110),Z3613,(R (R Z5206 u79 79) u84 84),Z6779⟩⟩⟩,⟨⟨⟨⟨Z159,Z6864,Z159,Z159⟩,Z2059,Z3716,(R (R Z5266 u79 79) u93 93)⟩,⟨⟨(R Z988 u87 87),(R (R Z7320 u16 16) u80 80),(R Z988 u87 87),(R Z988 u87 87)⟩,(R (R (R (R Z2484 u80 80) u110 110) u111 111) u128 128),Z4488,(R Z5410 u84 84)⟩,⟨⟨Z1204,Z7628,Z1204,Z1204⟩,Z2786,Z4803,(R Z5669 u124 124)⟩,⟨Z1625,(R u64 (R u63 Z3220 63) 64),(R Z4957 u76 76),(R Z5808 u124 124)⟩⟩,⟨⟨⟨(R (R (R Z347 u69 69) u79 79) u87 87),(R Z6938 u70 70),(R (R (R Z347 u69 69) u79 79) u87 87),(R (R (R Z347 u69 69) u79 79) u87 87)⟩,Z2086,Z3868,(R (R Z5299 u79 79) u106 106)⟩,⟨⟨Z1009,(R (R Z7384 u16 16) u80 80),Z1009,Z1009⟩,(R u49 Z2528 49),Z4596,(R (R Z5461 u93 93) u124 124)⟩,⟨⟨(R u90 Z1284 90),(R Z7771 u94 94),(R u90 Z1284 90),(R u90 Z1284 90)⟩,Z2844,Z4860,(R (R Z5714 u93 93) u124 124)⟩,⟨(R u43 Z1789 43),(R u64 Z3279 64),(R (R (R Z5009 u76 76) u93 93) u124 124),(R Z5839 u106 106)⟩⟩,⟨⟨⟨Z398,(R (R Z6992 u70 70) u94 94),Z398,Z398⟩,(R u43 Z2223 43),Z4036,(R (R Z5333 u84 84) u87 87)⟩,⟨⟨Z1106,Z7430,Z1106,Z1106⟩,Z2646,(R Z4712 u124 124),(R Z5491 u124 124)⟩,⟨Z1419,(R Z2888 u128 128),(R Z4883 u106 106),Z5756⟩,⟨Z1883,Z3436,(R (R Z5043 u76 76) u106 106),(R Z6739 u94 94)⟩⟩,⟨⟨⟨(R (R Z749 u16 16) u47 47),(R Z7098 u94 94),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,(R u43 Z2251 43),(R Z4220 u79 79),(R (R Z5379 u84 84) u124 124)⟩,⟨⟨(R (R Z1146 u70 70) u94 94),(R Z7532 u94 94),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,Z2749,(R (R Z4778 u79 79) u106 106),(R (R Z5548 u87 87) u124 124)⟩,⟨(R u63 Z1576 63),(R u64 Z3057 64),(R (R Z4927 u76 76) u79 79),(R (R Z5776 u106 106) u124 124)⟩,⟨(R Z2018 u47 47),Z3652,(R Z5215 u79 79),Z6794⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u76 76),(R (R (R Z6885 u16 16) u70 70) u80 80),(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,Z2065,Z3733,(R Z5272 u79 79)⟩,⟨⟨Z994,(R (R (R Z7334 u16 16) u80 80) u94 94),Z994,Z994⟩,(R u113 Z2507 113),(R Z4540 u93 93),(R Z5422 u87 87)⟩,⟨⟨Z1213,(R Z7653 u94 94),Z1213,Z1213⟩,Z2797,Z4808,(R Z5694 u106 106)⟩,⟨(R (R (R Z1674 u80 80) u94 94) u128 128),(R u64 (R u63 Z3267 63) 64),(R Z4962 u76 76),(R Z5817 u106 106)⟩⟩,⟨⟨⟨Z354,(R (R Z6950 u70 70) u94 94),Z354,Z354⟩,Z2091,Z3882,(R Z5305 u79 79)⟩,⟨⟨(R (R (R Z1094 u69 69) u87 87) u93 93),(R (R Z7390 u16 16) u80 80),(R (R (R Z1094 u69 69) u87 87) u93 93),(R (R (R Z1094 u69 69) u87 87) u93 93)⟩,(R u113 Z2552 113),Z4632,Z5468⟩,⟨⟨(R u90 (R u74 Z1349 74) 90),(R Z7787 u94 94),(R u90 (R u74 Z1349 74) 90),(R u90 (R u74 Z1349 74) 90)⟩,(R u64 Z2851 64),(R Z4865 u124 124),(R (R Z5722 u93 93) u124 124)⟩,⟨Z1837,Z3322,(R Z5017 u76 76),(R (R Z5854 u106 106) u124 124)⟩⟩,⟨⟨⟨(R (R Z405 u70 70) u80 80),(R (R Z7004 u70 70) u94 94),(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,(R u107 Z2230 107),(R (R Z4060 u76 76) u84 84),(R (R Z5338 u84 84) u87 87)⟩,⟨⟨Z1110,(R Z7454 u94 94),Z1110,Z1110⟩,(R Z2675 u124 124),(R Z4736 u76 76),(R Z5500 u124 124)⟩,⟨Z1423,(R (R Z2942 u105 105) u125 125),(R Z4889 u106 106),Z5761⟩,⟨Z1943,Z3463,(R (R Z5051 u76 76) u124 124),(R (R Z6769 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u113 (R u65 Z872 65) 113),(R Z7139 u94 94),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u45 Z2307 45),(R Z4236 u79 79),(R (R Z5384 u84 84) u106 106)⟩,⟨⟨Z1155,(R Z7569 u94 94),Z1155,Z1155⟩,Z2769,(R Z4784 u84 84),(R Z5557 u87 87)⟩,⟨Z1583,(R u64 Z3070 64),(R (R Z4935 u76 76) u79 79),(R Z5783 u124 124)⟩,⟨(R (R Z2043 u101 101) u111 111),Z3671,(R (R Z5219 u79 79) u124 124),(R Z6820 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z42 1),(R Z6849 u94 94),(R u1 Z42 1),(R u1 Z42 1)⟩,Z2050,Z3683,(R (R Z5233 u79 79) u87 87)⟩,⟨⟨Z941,(R (R Z7294 u16 16) u80 80),Z941,Z941⟩,(R u45 Z2334 45),(R Z4300 u84 84),(R (R Z5394 u84 84) u124 124)⟩,⟨⟨Z1161,(R Z7597 u94 94),Z1161,Z1161⟩,Z2778,(R Z4792 u84 84),(R Z5579 u87 87)⟩,⟨(R u63 Z1588 63),(R u64 Z3173 64),(R (R Z4944 u76 76) u84 84),(R Z5793 u124 124)⟩⟩,⟨⟨⟨(R Z273 u14 14),(R (R (R (R Z6923 u16 16) u70 70) u80 80) u94 94),(R Z273 u14 14),(R Z273 u14 14)⟩,Z2077,Z3759,(R Z5283 u79 79)⟩,⟨⟨Z1001,(R (R (R Z7365 u16 16) u80 80) u94 94),Z1001,Z1001⟩,(R u113 Z2514 113),(R Z4568 u106 106),(R Z5427 u87 87)⟩,⟨⟨Z1242,(R Z7658 u94 94),Z1242,Z1242⟩,(R (R Z2835 u87 87) u127 127),(R (R Z4823 u87 87) u124 124),(R Z5702 u124 124)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R u64 (R u63 Z3272 63) 64),(R Z4992 u76 76),(R (R Z5825 u106 106) u124 124)⟩⟩,⟨⟨⟨Z365,(R Z6965 u70 70),Z365,Z365⟩,Z2098,(R Z3984 u79 79),(R Z5318 u84 84)⟩,⟨⟨Z1099,Z7413,Z1099,Z1099⟩,Z2575,Z4668,Z5477⟩,⟨⟨Z1407,Z7823,Z1407,Z1407⟩,Z2869,Z4872,(R Z5743 u93 93)⟩,⟨Z1862,Z3392,(R Z5027 u76 76),Z5864⟩⟩,⟨⟨⟨(R (R Z587 u10 10) u16 16),(R Z7032 u70 70),(R (R Z587 u10 10) u16 16),(R (R Z587 u10 10) u16 16)⟩,(R u43 Z2244 43),(R (R Z4100 u76 76) u106 106),(R (R Z5364 u84 84) u93 93)⟩,⟨⟨Z1115,Z7479,Z1115,Z1115⟩,(R (R Z2680 u84 84) u124 124),(R (R Z4745 u76 76) u106 106),(R (R Z5529 u87 87) u124 124)⟩,⟨(R u90 Z1440 90),(R (R Z2993 u106 106) u124 124),(R Z4895 u124 124),(R Z5768 u106 106)⟩,⟨Z1969,Z3501,(R (R Z5199 u79 79) u84 84),(R (R Z6775 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),(R Z6853 u94 94),(R u65 Z126 65),(R u65 Z126 65)⟩,Z2055,Z3708,(R (R Z5258 u79 79) u93 93)⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R (R Z7303 u16 16) u80 80),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,(R (R Z2457 u16 16) u47 47),(R Z4396 u87 87),(R (R Z5404 u84 84) u106 106)⟩,⟨⟨Z1167,(R Z7602 u94 94),Z1167,Z1167⟩,Z2783,(R (R Z4796 u84 84) u124 124),(R Z5658 u93 93)⟩,⟨(R u63 Z1592 63),(R (R (R Z3210 u94 94) u110 110) u128 128),(R (R Z4950 u76 76) u84 84),(R Z5799 u124 124)⟩⟩,⟨⟨⟨Z310,(R Z6934 u70 70),Z310,Z310⟩,Z2083,Z3817,(R Z5294 u79 79)⟩,⟨⟨Z1005,(R (R Z7378 u16 16) u80 80),Z1005,Z1005⟩,(R u113 Z2518 113),(R Z4578 u124 124),(R Z5448 u106 106)⟩,⟨⟨(R (R Z1249 u84 84) u87 87),(R Z7738 u94 94),(R (R Z1249 u84 84) u87 87),(R (R Z1249 u84 84) u87 87)⟩,(R (R Z2839 u87 87) u127 127),(R (R Z4853 u93 93) u106 106),(R Z5710 u93 93)⟩,⟨(R Z1780 u66 66),(R u64 Z3276 64),(R (R Z5002 u76 76) u93 93),(R Z5832 u124 124)⟩⟩,⟨⟨⟨(R Z379 u16 16),(R (R Z6973 u70 70) u94 94),(R Z379 u16 16),(R Z379 u16 16)⟩,(R Z2178 u10 10),Z4010,(R (R Z5330 u84 84) u87 87)⟩,⟨⟨Z1103,Z7419,Z1103,Z1103⟩,(R u113 Z2614 113),Z4696,(R Z5485 u124 124)⟩,⟨Z1412,Z2879,Z4879,(R (R Z5750 u93 93) u124 124)⟩,⟨Z1879,Z3432,(R Z5038 u76 76),(R (R (R Z6715 u16 16) u70 70) u80 80)⟩⟩,⟨⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),(R (R Z7065 u16 16) u80 80),(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,(R u43 Z2248 43),(R Z4116 u76 76),(R (R Z5376 u84 84) u106 106)⟩,⟨⟨Z1134,Z7507,Z1134,Z1134⟩,(R u113 Z2720 113),(R (R Z4768 u79 79) u84 84),(R (R Z5545 u87 87) u106 106)⟩,⟨Z1528,(R u107 Z3041 107),(R Z4901 u124 124),Z5772⟩,⟨Z1996,Z3620,(R Z5212 u79 79),Z6781⟩⟩⟩,⟨⟨⟨⟨Z160,Z6865,Z160,Z160⟩,Z2060,Z3719,(R Z5268 u79 79)⟩,⟨⟨Z990,(R (R Z7322 u16 16) u80 80),Z990,Z990⟩,(R (R (R (R Z2485 u80 80) u110 110) u111 111) u128 128),(R Z4520 u93 93),(R (R Z5412 u84 84) u124 124)⟩,⟨⟨Z1206,(R Z7643 u94 94),Z1206,Z1206⟩,Z2787,Z4804,Z5676⟩,⟨(R u64 Z1638 64),(R u63 (R Z3237 u47 47) 63),(R Z4959 u76 76),(R Z5811 u124 124)⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u79 79),(R Z6940 u70 70),(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,Z2087,Z3875,(R (R (R Z5300 u79 79) u106 106) u124 124)⟩,⟨⟨Z1044,(R (R Z7385 u16 16) u80 80),Z1044,Z1044⟩,(R u113 Z2549 113),Z4608,Z5464⟩,⟨⟨(R u90 (R u74 Z1336 74) 90),(R Z7773 u94 94),(R u90 (R u74 Z1336 74) 90),(R u90 (R u74 Z1336 74) 90)⟩,(R u64 Z2845 64),Z4861,(R Z5717 u93 93)⟩,⟨(R u107 Z1815 107),(R u64 Z3281 64),(R Z5012 u76 76),(R Z5847 u124 124)⟩⟩,⟨⟨⟨(R (R Z400 u70 70) u80 80),(R Z6997 u70 70),(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,(R (R u43 Z2225 43) u47 47),(R Z4038 u124 124),(R (R Z5335 u84 84) u87 87)⟩,⟨⟨Z1107,(R Z7444 u94 94),Z1107,Z1107⟩,Z2647,Z4716,(R Z5495 u106 106)⟩,⟨Z1420,Z2889,Z4885,Z5757⟩,⟨Z1884,Z3439,(R (R (R Z5044 u76 76) u106 106) u124 124),Z6743⟩⟩,⟨⟨⟨(R (R Z750 u13 13) u47 47),(R Z7109 u94 94),(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,(R u43 Z2252 43),(R Z4224 u79 79),(R Z5380 u84 84)⟩,⟨⟨(R (R Z1147 u70 70) u94 94),(R Z7533 u94 94),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,Z2754,(R Z4780 u79 79),(R Z5549 u87 87)⟩,⟨(R u63 Z1579 63),(R u64 Z3063 64),(R (R Z4928 u76 76) u79 79),Z5779⟩,⟨(R Z2020 u47 47),Z3653,(R (R Z5216 u79 79) u106 106),(R Z6797 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z6892 u70 70) u94 94),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,Z2067,Z3735,(R Z5273 u79 79)⟩,⟨⟨Z995,(R (R Z7338 u16 16) u80 80),Z995,Z995⟩,(R u113 Z2509 113),(R (R Z4544 u93 93) u124 124),(R Z5423 u87 87)⟩,⟨⟨Z1215,(R Z7654 u94 94),Z1215,Z1215⟩,(R u63 Z2807 63),Z4809,(R (R Z5695 u106 106) u124 124)⟩,⟨(R (R (R Z1675 u80 80) u94 94) u128 128),(R u64 (R u63 Z3268 63) 64),(R (R Z4963 u76 76) u124 124),Z5819⟩⟩,⟨⟨⟨Z356,(R Z6959 u70 70),Z356,Z356⟩,Z2092,Z3884,(R (R Z5307 u79 79) u124 124)⟩,⟨⟨Z1095,Z7399,Z1095,Z1095⟩,(R u113 Z2554 113),Z4636,Z5469⟩,⟨⟨(R u90 (R u74 Z1353 74) 90),(R Z7788 u94 94),(R u90 (R u74 Z1353 74) 90),(R u90 (R u74 Z1353 74) 90)⟩,(R u64 Z2855 64),Z4866,(R Z5728 u93 93)⟩,⟨Z1849,Z3328,(R (R Z5018 u76 76) u124 124),(R (R Z5857 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u43 Z519 43),(R (R Z7005 u70 70) u94 94),(R u43 Z519 43),(R u43 Z519 43)⟩,(R u107 Z2240 107),(R (R Z4080 u76 76) u93 93),(R Z5353 u84 84)⟩,⟨⟨Z1111,(R Z7455 u94 94),Z1111,Z1111⟩,(R (R Z2676 u84 84) u124 124),(R Z4741 u76 76),Z5501⟩,⟨Z1430,Z2946,(R Z4890 u106 106),(R Z5762 u106 106)⟩,⟨Z1956,Z3464,(R Z5052 u76 76),(R (R (R Z6770 u16 16) u80 80) u94 94)⟩⟩,⟨⟨⟨(R u113 (R u65 Z875 65) 113),(R Z7140 u94 94),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R Z4240 u79 79),(R Z5386 u84 84)⟩,⟨⟨Z1156,Z7570,Z1156,Z1156⟩,Z2771,(R (R Z4785 u84 84) u87 87),(R (R Z5569 u87 87) u124 124)⟩,⟨Z1584,(R u45 Z3115 45),(R (R Z4937 u76 76) u84 84),Z5784⟩,⟨(R (R Z2044 u101 101) u111 111),Z3672,(R (R (R Z5224 u79 79) u87 87) u93 93),Z6823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13283 ok13283)
