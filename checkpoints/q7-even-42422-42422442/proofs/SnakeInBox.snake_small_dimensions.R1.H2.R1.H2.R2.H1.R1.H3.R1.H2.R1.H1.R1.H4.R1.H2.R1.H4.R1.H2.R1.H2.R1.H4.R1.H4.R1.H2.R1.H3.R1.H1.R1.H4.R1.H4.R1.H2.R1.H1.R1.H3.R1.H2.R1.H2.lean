import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s25615 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1117015865977405536) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16040583311) (lf 9150666047623862812768) (lf 16040583311) (lf 16040583311)) (node (lf 1990867) (lf 90169483231246) (lf 1990867) (lf 1990867)) (lf 16712130743)) (node (node (lf 11476770955) (lf 918834384642424872) (lf 11476770955) (lf 11476770955)) (node (lf 9076653868811560468630) (lf 14966620196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056403) (lf 1062953976402378814) (lf 2056403) (lf 2056403)) (lf 3424537)) (node (node (lf 2080595987) (lf 7527172402059630149686) (lf 2080595987) (lf 2080595987)) (node (lf 17114325179) (lf 765699906710355976) (lf 17114325179) (lf 17114325179)) (node (lf 16443547813) (lf 1044926379994873894) (lf 16443547813) (lf 16443547813)) (lf 3309929)) (node (node (lf 31338833174565) (lf 9150485886046581620800) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595147913) (lf 738678309214519308) (lf 128106595147913) (lf 128106595147913)) (node (lf 13503521126143666995278) (lf 1044936275599523896) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 1008913531129298998))) (node (node (node (lf 1409359877) (lf 6863008537417445982238) (lf 1409359877) (lf 1409359877)) (node (lf 16107700401) (lf 1004392886252634124) (lf 16107700401) (lf 16107700401)) (node (lf 778263) (lf 8707655917696434176020) (lf 778263) (lf 778263)) (lf 1121531563521933496)) (node (node (lf 13892706443) (lf 918839882200645672) (lf 13892706443) (lf 13892706443)) (node (lf 1531963) (lf 1044951123838697520) (lf 1531963) (lf 1531963)) (node (lf 1810637) (lf 91270471270436) (lf 1810637) (lf 1810637)) (lf 3457325)) (node (node (lf 14832378005) (lf 8265096208204882935862) (lf 14832378005) (lf 14832378005)) (node (lf 106115691389105) (lf 6494001586253917896712) (lf 106115691389105) (lf 106115691389105)) (node (lf 66528037642313) (lf 8560118005998136262698) (lf 66528037642313) (lf 66528037642313)) (lf 3539321)) (node (node (lf 57728186064937) (lf 9150593972437638709312) (lf 57728186064937) (lf 57728186064937)) (node (lf 8634004080183119200394) (lf 8707601870102859120652) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1974385) (lf 15570108476) (lf 1974385) (lf 1974385)) (lf 1080966172666970147))) (node (node (node (lf 13221798021) (lf 7379562407478526738462) (lf 13221798021) (lf 13221798021)) (node (lf 12013838485) (lf 1004403881503293454) (lf 12013838485) (lf 12013838485)) (node (lf 1630359) (lf 792724804620124198) (lf 1630359) (lf 1630359)) (lf 1144052310303654074)) (node (node (lf 1225005487863463944) (lf 1117004865827602472) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 1126004372998013082) (lf 134154579509308) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 876645) (lf 8707691955289546227748) (lf 876645) (lf 876645)) (lf 3547567)) (node (node (lf 105014166282383) (lf 9371810782835944980538) (lf 105014166282383) (lf 105014166282383)) (node (lf 97926681079912863791333380) (lf 8707655911099364409352) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1117020816129425608) (lf 134151828045866) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 819744752982736926)) (node (node (lf 4093992973) (lf 8855392028460266979400) (lf 4093992973) (lf 4093992973)) (node (lf 1062970472097415308) (lf 792710504258076684) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 1085498367919587504) (lf 1080969474624847936))) (node (node (node (lf 1122313) (lf 9150503881753393463326) (lf 1122313) (lf 1122313)) (node (lf 34638441930791) (lf 14161281084) (lf 34638441930791) (lf 34638441930791)) (node (lf 16711950553) (lf 1062946279820984368) (lf 16711950553) (lf 16711950553)) (lf 1148555359906676926)) (node (node (lf 450583) (lf 7084387493895012302902) (lf 450583) (lf 450583)) (node (lf 69823216705567) (lf 15839420524) (lf 69823216705567) (lf 69823216705567)) (node (lf 1876069) (lf 6494019617145101828134) (lf 1876069) (lf 1876069)) (lf 3539287)) (node (node (lf 1368227) (lf 9371873833230728282170) (lf 1368227) (lf 1368227)) (node (lf 13893181639) (lf 9127297032) (lf 13893181639) (lf 13893181639)) (node (lf 893035) (lf 8707746005082144538672) (lf 893035) (lf 893035)) (lf 105564055535656)) (node (node (lf 11879669903) (lf 9371900864724097204300) (lf 11879669903) (lf 11879669903)) (node (lf 794703) (lf 1071933684510588940) (lf 794703) (lf 794703)) (lf 13724918087124272316500) (lf 1008918479804039244)))) (node (node (node (node (lf 1335429) (lf 1144050657881211000) (lf 1335429) (lf 1335429)) (node (lf 1071961176328683662) (lf 1004392885984198664) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 102762974726248130400632900) (lf 8707691943194918322190) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17114783927)) (node (node (lf 11476885643) (lf 1080963973643681832) (lf 11476885643) (lf 11476885643)) (node (lf 3825655849) (lf 1062965521677123622) (lf 3825655849) (lf 3825655849)) (node (lf 2056347) (lf 15570567272) (lf 2056347) (lf 2056347)) (lf 3408159)) (node (node (lf 1269907) (lf 8855337975369133785142) (lf 1269907) (lf 1269907)) (node (lf 140200551833759) (lf 855771899257929736) (lf 140200551833759) (lf 140200551833759)) (node (lf 7047274567) (lf 129753513033766) (lf 7047274567) (lf 7047274567)) (lf 3244399)) (node (node (lf 26940786663433) (lf 8265060184905422045248) (lf 26940786663433) (lf 26940786663433)) (node (lf 972888033719779464) (lf 87970325954572) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 140203907735783) (lf 107764488110136) (lf 140203907735783) (lf 140203907735783)) (lf 1144014371850010678))) (node (node (node (lf 2483200005) (lf 8264961087021922041886) (lf 2483200005) (lf 2483200005)) (node (lf 11289920815357025861650) (lf 1004399483322499084) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1777875) (lf 127553281785876) (lf 1777875) (lf 1777875)) (lf 1121530463204868280)) (node (node (lf 13892837519) (lf 1080969471201902632) (lf 13892837519) (lf 13892837519)) (node (lf 34638576115755) (lf 14161412144) (lf 34638576115755) (lf 34638576115755)) (node (lf 778271) (lf 7010528450110397169700) (lf 778271) (lf 778271)) (lf 3326259)) (node (node (lf 990879889287708812) (lf 8855446061760190873654) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 869299194036617376) (lf 8707610875103090622472) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 108807751488355205487820840) (lf 1044928579018129450) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3391869)) (node (node (lf 7181131819) (lf 7600977402648716738632) (lf 7181131819) (lf 7181131819)) (node (lf 7315497029) (lf 6272640659568023879692) (lf 7315497029) (lf 7315497029)) (node (lf 62129856913457) (lf 15972810812) (lf 62129856913457) (lf 62129856913457)) (lf 1116999922454822970))) (node (node (node (lf 2617319431) (lf 8855301933377975222302) (lf 2617319431) (lf 2617319431)) (node (lf 16443187365) (lf 1062972117136277518) (lf 16443187365) (lf 16443187365)) (node (lf 6510288981) (lf 792727003643379754) (lf 6510288981) (lf 6510288981)) (lf 1711434936395595836)) (node (node (lf 7748434236364146507923) (lf 1117005965339246632) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362575931) (lf 1826876) (lf 4362575931) (lf 4362575931)) (node (lf 1990885) (lf 1062939679261163556) (lf 1990885) (lf 1990885)) (lf 3260741)) (node (node (lf 8191210140627843072142) (lf 8855337977568157040698) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 125907840344261) (lf 828737102253850632) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449976939) (lf 8560118009296671146032) (lf 7449976939) (lf 7449976939)) (lf 900806791724818462)) (node (node (lf 3288637453) (lf 9371954905720602493000) (lf 3288637453) (lf 3288637453)) (node (lf 1071978770998051014) (lf 9002803818478277361676) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 1990771) (lf 927851487487967304))) (node (node (node (lf 598025) (lf 9150512888952648220702) (lf 598025) (lf 598025)) (node (lf 93696104730989123407855638) (lf 1826976) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761883) (lf 11946688562) (lf 761883) (lf 761883)) (lf 3195139)) (node (node (lf 10671546503) (lf 7822257256844736544822) (lf 10671546503) (lf 10671546503)) (node (lf 106115691405471) (lf 5239505895649074839560) (lf 106115691405471) (lf 106115691405471)) (node (lf 7315693637) (lf 93469628776486) (lf 7315693637) (lf 7315693637)) (lf 3318163)) (node (node (lf 2751766533) (lf 9371900854828492554298) (lf 2751766533) (lf 2751766533)) (node (lf 13893165191) (lf 9003056017858387312648) (lf 13893165191) (lf 13893165191)) (node (lf 893029) (lf 9003056039848619868208) (lf 893029) (lf 893029)) (lf 123158389325864)) (node (node (lf 16040468647) (lf 9372026965513663807564) (lf 16040468647) (lf 16040468647)) (node (lf 630857) (lf 8707908114877520871436) (lf 630857) (lf 630857)) (lf 16712114389) (lf 954876383787122766)))) (node (node (node (node (lf 1335431) (lf 900806791724859422) (lf 1335431) (lf 1335431)) (node (lf 7583703081) (lf 122604673794056) (lf 7583703081) (lf 7583703081)) (node (lf 8117540287063797563540) (lf 104463134605326) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 13872496543863466164312)) (node (node (lf 630797) (lf 900822184887795752) (lf 630797) (lf 630797)) (node (lf 66524816023593) (lf 1062965521945559082) (lf 66524816023593) (lf 66524816023593)) (node (lf 6241820749) (lf 15973220462) (lf 6241820749) (lf 6241820749)) (lf 3178789)) (node (node (lf 10671579275) (lf 8265060179407863906358) (lf 10671579275) (lf 10671579275)) (node (lf 35738356260921) (lf 6272631650169745866760) (lf 35738356260921) (lf 35738356260921)) (node (lf 16577798375) (lf 7010555475006696325162) (lf 16577798375) (lf 16577798375)) (lf 3391859)) (node (node (lf 57727112241161) (lf 8265069192104676802624) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044953874296242312) (lf 10738565132) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 17114734831) (lf 882809985133166652) (lf 17114734831) (lf 17114734831)) (lf 900827140340645946))) (node (node (node (lf 10000343173) (lf 7084387480700872769566) (lf 10000343173) (lf 10000343173)) (node (lf 12550824083) (lf 122604942229516) (lf 12550824083) (lf 12550824083)) (node (lf 1777815) (lf 765702107344224292) (lf 1777815) (lf 1777815)) (lf 1007723)) (node (node (lf 122893) (lf 927851479636181032) (lf 122893) (lf 122893)) (node (lf 138001528610995) (lf 116010825252920) (lf 138001528610995) (lf 138001528610995)) (node (lf 1826975) (lf 792723698397610020) (lf 1826975) (lf 1826975)) (lf 3359035)) (node (node (lf 120957017686156) (lf 9372026953419035902006) (lf 120957017686156) (lf 120957017686156)) (node (lf 106115221553312) (lf 765686707470549000) (lf 106115221553312) (lf 106115221553312)) (node (lf 136904835915977) (lf 8707718980185845383210) (lf 136904835915977) (lf 136904835915977)) (lf 3539325)) (node (node (lf 1053944578863022218) (lf 9150503904843137646664) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130305886871693) (lf 91268860657676) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584194609) (lf 129755526299716) (lf 7584194609) (lf 7584194609)) (lf 900827140743299136))) (node (node (node (lf 11208302727) (lf 7600959365160463040542) (lf 11208302727) (lf 11208302727)) (node (lf 134152768077988) (lf 1062965520469164052) (lf 134152768077988) (lf 134152768077988)) (node (lf 8120967257) (lf 1098971778305130538) (lf 8120967257) (lf 8120967257)) (lf 2089087)) (node (node (lf 1220755) (lf 1117009263874179112) (lf 1220755) (lf 1220755)) (node (lf 35738356244535) (lf 1062965523690389572) (lf 35738356244535) (lf 35738356244535)) (node (lf 1990887) (lf 104464611000356) (lf 1990887) (lf 1990887)) (lf 3375445)) (node (node (lf 123708011454623) (lf 7822338323837052616762) (lf 123708011454623) (lf 123708011454623)) (node (lf 125908377247941) (lf 8707691939896383438856) (lf 125908377247941) (lf 125908377247941)) (node (lf 16846266603) (lf 882802288551755824) (lf 16846266603) (lf 16846266603)) (lf 927848736225869854)) (node (node (lf 7315267597) (lf 7822347340931912024140) (lf 7315267597) (lf 7315267597)) (node (lf 8781650092016033906830) (lf 7231952416195958210572) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16443662515) (lf 1008916278633300040))) (node (node (node (lf 109960357789828) (lf 8855446048566051340318) (lf 109960357789828) (lf 109960357789828)) (node (lf 101717107957927) (lf 950356289404665892) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827037) (lf 1062950677867495480) (lf 1827037) (lf 1827037)) (lf 3547567)) (node (node (lf 3825393685) (lf 9371783759039157452854) (lf 3825393685) (lf 3825393685)) (node (lf 140200686117047) (lf 630578718649188360) (lf 140200686117047) (lf 140200686117047)) (node (lf 15906709733) (lf 8707655927592038826022) (lf 15906709733) (lf 15906709733)) (lf 3490145)) (node (node (lf 1368103) (lf 9150666026733141884986) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 134149546344456) (lf 4899528773) (lf 4899528773)) (node (lf 1080994218402152652) (lf 129754184122416) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 837769597188259894)) (node (node (lf 12819194023) (lf 9371954909019137376334) (lf 12819194023) (lf 12819194023)) (node (lf 7584096329) (lf 134149814779916) (lf 7584096329) (lf 7584096329)) (lf 8121147507) (lf 1117005968225271886)))) (node (node (node (node (lf 1597579) (lf 1008893184392364062) (lf 1597579) (lf 1597579)) (node (lf 4362477609) (lf 14966390792) (lf 4362477609) (lf 4362477609)) (node (lf 729111) (lf 1062937482922655764) (lf 729111) (lf 729111)) (lf 136905775456441)) (node (node (lf 1171471) (lf 1080966172666970152) (lf 1171471) (lf 1171471)) (node (lf 16711622839) (lf 14966669354) (lf 16711622839) (lf 16711622839)) (node (lf 15101305037) (lf 6789149506826970382372) (lf 15101305037) (lf 15101305037)) (lf 3227943)) (node (node (lf 10805797013) (lf 8265069186607118663734) (lf 10805797013) (lf 10805797013)) (node (lf 1441187619047702584) (lf 8560027915313891016712) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15503777959) (lf 96768432144426) (lf 15503777959) (lf 15503777959)) (lf 3408249)) (node (node (lf 31338833158153) (lf 8265096213702441074752) (lf 31338833158153) (lf 31338833158153)) (node (lf 15772262603) (lf 6789140486433576091660) (lf 15772262603) (lf 15772262603)) (node (lf 17114718439) (lf 12751192124) (lf 17114718439) (lf 17114718439)) (lf 954865381221548067))) (node (node (node (lf 11074117765) (lf 8264979101420431556638) (lf 11074117765) (lf 11074117765)) (node (lf 8929061901273685835922) (lf 122606285078542) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1827015) (lf 855774099891798052) (lf 1827015) (lf 1827015)) (lf 17114816747)) (node (node (lf 3288440841) (lf 1144024264971190312) (lf 3288440841) (lf 3288440841)) (node (lf 138001260109995) (lf 127557509644348) (lf 138001260109995) (lf 138001260109995)) (node (lf 1013431976714764448) (lf 9002803831672416895012) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3440961)) (node (node (lf 10551960982613777399822) (lf 7822284280641524072506) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1630403) (lf 6789194527430081380360) (lf 1630403) (lf 1630403)) (node (lf 136905372803273) (lf 127554758180906) (lf 136905372803273) (lf 136905372803273)) (lf 3441023)) (node (node (lf 7315267627) (lf 8855365006862502707272) (lf 7315267627) (lf 7315267627)) (node (lf 990904631520952460) (lf 8560054939110678544396) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507192074417) (lf 134155988795496) (lf 132507192074417) (lf 132507192074417)) (lf 1008911876090232867))) (node (node (node (lf 13355835527) (lf 9150485867354883948574) (lf 13355835527) (lf 13355835527)) (node (lf 134152767963284) (lf 122606956314666) (lf 134152767963284) (lf 134152767963284)) (node (lf 15101272277) (lf 96767761154096) (lf 15101272277) (lf 15101272277)) (lf 14093884494345342271550)) (node (node (lf 1745045) (lf 1144037459110920232) (lf 1745045) (lf 1745045)) (node (lf 69823350956087) (lf 1099005866588143720) (lf 69823350956087) (lf 69823350956087)) (node (lf 1925283) (lf 8781713118765142343716) (lf 1925283) (lf 1925283)) (lf 3539285)) (node (node (lf 319523) (lf 7822347331036307374138) (lf 319523) (lf 319523)) (node (lf 8412670172895966150788) (lf 1044909887320457224) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16846250155) (lf 1098975073886765104) (lf 16846250155) (lf 16846250155)) (lf 1080971123556745246)) (node (node (lf 7315365901) (lf 9371873843126332932172) (lf 7315365901) (lf 7315365901)) (node (lf 6510207049) (lf 855760899175579660) (lf 6510207049) (lf 6510207049)) (lf 8121131123) (lf 1144024269602144328))) (node (node (node (lf 2885787659) (lf 9372026940224896368670) (lf 2885787659) (lf 2885787659)) (node (lf 9076653869361651925158) (lf 1044957720103157796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810587) (lf 129753110380604) (lf 1810587) (lf 1810587)) (lf 3195157)) (node (node (lf 1261056277933637652) (lf 8265006136212335362102) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 12819325111) (lf 7010402333927667777544) (lf 12819325111) (lf 12819325111)) (node (lf 16443613413) (lf 8560118003799113007142) (lf 16443613413) (lf 16443613413)) (lf 3195235)) (node (node (lf 15503646887) (lf 7600959383852160712768) (lf 15503646887) (lf 15503646887)) (node (lf 4899512329) (lf 639588116927201292) (lf 4899512329) (lf 4899512329)) (node (lf 131957302001868) (lf 11945869362) (lf 131957302001868) (lf 131957302001868)) (lf 918841538581725238)) (node (node (lf 16040583339) (lf 8855446078252865290324) (lf 16040583339) (lf 16040583339)) (node (lf 696403) (lf 1062937482520002574) (lf 696403) (lf 696403)) (lf 8523800631) (lf 1117009268907638868))))) (node (node (node (node (node (lf 1106053) (lf 1144037461594194016) (lf 1106053) (lf 1106053)) (node (lf 1071961176731369638) (lf 9372026976508780085344) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1728659) (lf 93468018163726) (lf 1728659) (lf 1728659)) (lf 17114783987)) (node (node (lf 13624254603) (lf 927841584031383592) (lf 13624254603) (lf 13624254603)) (node (lf 1515577) (lf 116009617293350) (lf 1515577) (lf 1515577)) (node (lf 1728667) (lf 12751994942) (lf 1728667) (lf 1728667)) (lf 3490073)) (node (node (lf 2080595979) (lf 7600959378354602573878) (lf 2080595979) (lf 2080595979)) (node (lf 140200551866527) (lf 792721504474628104) (lf 140200551866527) (lf 140200551866527)) (node (lf 15369543845) (lf 1098969576328626214) (lf 15369543845) (lf 15369543845)) (lf 3342697)) (node (node (lf 22542605918217) (lf 9371846814931498893376) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595131529) (lf 765699906978791436) (lf 128106595131529) (lf 128106595131529)) (node (lf 140203907735787) (lf 1062950674377441336) (lf 140203907735787) (lf 140203907735787)) (lf 1080963977066709046))) (node (node (node (lf 2483101701) (lf 7084369466302363254814) (lf 2483101701) (lf 2483101701)) (node (lf 1466419) (lf 950350790235832332) (lf 1466419) (lf 1466419)) (node (lf 974919) (lf 855765297222090772) (lf 974919) (lf 974919)) (lf 1121531563521802424)) (node (node (lf 10671480967) (lf 927847081589604392) (lf 10671480967) (lf 10671480967)) (node (lf 34638710399027) (lf 1044957720908464176) (lf 34638710399027) (lf 34638710399027)) (node (lf 794719) (lf 6494019616045590200356) (lf 794719) (lf 794719)) (lf 3195187)) (node (node (lf 14832377997) (lf 8855392018564662329398) (lf 14832377997) (lf 14832377997)) (node (lf 106115691389089) (lf 6789149491433807593480) (lf 106115691389089) (lf 106115691389089)) (node (lf 66528037642281) (lf 8707691958588081111082) (lf 66528037642281) (lf 66528037642281)) (lf 3187075)) (node (node (lf 57727649128457) (lf 9371954901322555981888) (lf 57727649128457) (lf 57727649128457)) (node (lf 1679437) (lf 8781388846397831544844) (lf 1679437) (lf 1679437)) (node (lf 62129856946281) (lf 1071986461069115452) (lf 62129856946281) (lf 62129856946281)) (lf 1080966176089964602))) (node (node (node (lf 7231862348606289805445) (lf 7527136360068471586846) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16443138213) (lf 116008006680590) (lf 16443138213) (lf 16443138213)) (node (lf 2023575) (lf 828753601639153702) (lf 2023575) (lf 2023575)) (lf 7852630077)) (node (node (lf 3422724115) (lf 1144026463994478632) (lf 3422724115) (lf 3422724115)) (node (lf 1126002723126591642) (lf 679996) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 106994141370981130044981282) (lf 101166076067876) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178821)) (node (node (lf 8191075032088930599054) (lf 7600959380553625829434) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 97926681115941660810297348) (lf 8781442887394336833544) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1117024664621465800) (lf 801737494722134064) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 878301993499017246)) (node (node (lf 7315365931) (lf 9371900862525073948744) (lf 7315365931) (lf 7315365931)) (node (lf 1695823) (lf 8560081960708442816524) (lf 1695823) (lf 1695823)) (lf 132507124990128) (lf 1116999922857476160))) (node (node (node (lf 73735) (lf 9371864810638310735902) (lf 73735) (lf 73735)) (node (lf 34638307680295) (lf 14966587452) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711885001) (lf 1098975076840013872) (lf 16711885001) (lf 16711885001)) (lf 1148553160883421374)) (node (node (lf 3691241495) (lf 7379535399074901999670) (lf 3691241495) (lf 3691241495)) (node (lf 69823216672799) (lf 15839518828) (lf 69823216672799) (lf 69823216672799)) (node (lf 7315726437) (lf 765703200144965670) (lf 7315726437) (lf 7315726437)) (lf 3359067)) (node (node (lf 1400995) (lf 8265096210403906191418) (lf 1400995) (lf 1400995)) (node (lf 15503794375) (lf 104462731952136) (lf 15503794375) (lf 15503794375)) (node (lf 7584194637) (lf 107763951239216) (lf 7584194637) (lf 7584194637)) (lf 112163272884264)) (node (node (lf 16040468651) (lf 8855446073854818779212) (lf 16040468651) (lf 16040468651)) (node (lf 925775) (lf 1098955282677465100) (lf 925775) (lf 925775)) (lf 16712114419) (lf 1080976073842098252)))) (node (node (node (node (lf 1597573) (lf 819741997224230942) (lf 1597573) (lf 1597573)) (node (lf 1450033) (lf 1004393985495842824) (lf 1450033) (lf 1450033)) (node (lf 102762089264516544363790356) (lf 101164599672846) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16577781943)) (node (node (lf 13624500363) (lf 1116992771199516712) (lf 13624500363) (lf 13624500363)) (node (lf 66524279136297) (lf 14966636582) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956932425629850) (lf 1071986464424575084) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3440927)) (node (node (lf 1269899) (lf 9150485880549023481910) (lf 1269899) (lf 1269899)) (node (lf 17114325151) (lf 1044923083607834632) (lf 17114325151) (lf 17114325151)) (node (lf 7047274535) (lf 134151559610406) (lf 7047274535) (lf 7047274535)) (lf 3285391)) (node (node (lf 57727649128487) (lf 8855355995265201438784) (lf 57727649128487) (lf 57727649128487)) (node (lf 1044945627757707400) (lf 855771899526365196) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507192058063) (lf 127555697705016) (lf 132507192058063) (lf 132507192058063)) (lf 1144021519950659638))) (node (node (node (lf 4630683653) (lf 8855256897381701435422) (lf 4630683653) (lf 4630683653)) (node (lf 12550856883) (lf 950357387305697292) (lf 12550856883) (lf 12550856883)) (node (lf 1827033) (lf 129752305074196) (lf 1827033) (lf 1827033)) (lf 2056315)) (node (node (lf 927828394254614662) (lf 1116998268757737512) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 94905178124558541550600218) (lf 14966718512) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843423) (lf 8560054952304818077732) (lf 1843423) (lf 1843423)) (lf 3359031)) (node (node (lf 120957017735316) (lf 9150593966940080570422) (lf 120957017735316) (lf 120957017735316)) (node (lf 106115624272048) (lf 91268592222216) (lf 106115624272048) (lf 106115624272048)) (node (lf 108807456308923179341512744) (lf 1062942977796046890) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3416479)) (node (node (lf 10994736881380117200906) (lf 7822338331533634011208) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5167947789) (lf 6789149493632830849036) (lf 5167947789) (lf 5167947789)) (node (lf 7584210993) (lf 16375513148) (lf 7584210993) (lf 7584210993)) (lf 1144016570873266234))) (node (node (node (lf 2617368583) (lf 9150449838557864919070) (lf 2617368583) (lf 2617368583)) (node (lf 16443187349) (lf 1071979316391034894) (lf 16443187349) (lf 16443187349)) (node (lf 5973385289) (lf 93469226270762) (lf 5973385289) (lf 5973385289)) (lf 1711434936395464764)) (node (node (lf 1220629) (lf 1144027563506122792) (lf 1220629) (lf 1220629)) (node (lf 499771) (lf 1062965523287736382) (lf 499771) (lf 499771)) (node (lf 1876163) (lf 1098968476816998436) (lf 1876163) (lf 1876163)) (lf 3293509)) (node (node (lf 8191210140077751713934) (lf 9150485882748046737466) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 112713432342661) (lf 7010591485112017682440) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315742763) (lf 8707691961886615994416) (lf 7315742763) (lf 7315742763)) (lf 900809546275553310)) (node (node (lf 7315267621) (lf 9150666034429723279432) (lf 7315267621) (lf 7315267621)) (node (lf 999912930287337614) (lf 96766418878476) (lf 999912930287337614) (lf 999912930287337614)) (lf 7852679219) (lf 954873083104755784))) (node (node (node (lf 4899282953) (lf 9371873817837565493278) (lf 4899282953) (lf 4899282953)) (node (lf 93696104703966975552176150) (lf 1004393987374891044) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 679963) (lf 101165807665208) (lf 679963) (lf 679963)) (lf 3252619)) (node (node (lf 12282224791) (lf 8264979114614571089974) (lf 12282224791) (lf 12282224791)) (node (lf 140200686117051) (lf 720652915320127496) (lf 140200686117051) (lf 140200686117051)) (node (lf 7315693605) (lf 6789194543922755797030) (lf 7315693605) (lf 7315693605)) (lf 3375457)) (node (node (lf 10773348921001831055364) (lf 8855446063959214129210) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15503777927) (lf 127552476479496) (lf 15503777927) (lf 15503777927)) (node (lf 893005) (lf 127555160834096) (lf 893005) (lf 893005)) (lf 136352529055784)) (node (node (lf 12819243151) (lf 9372062994310682837068) (lf 12819243151) (lf 12819243151)) (node (lf 7584096333) (lf 127552744914956) (lf 7584096333) (lf 7584096333)) (lf 16443547861) (lf 1008919579315667022)))) (node (node (node (node (lf 1597575) (lf 918821190502776862) (lf 1597575) (lf 1597575)) (node (lf 532529) (lf 1044957718224109576) (lf 532529) (lf 532529)) (node (lf 9003002018649834406036) (lf 129751902421006) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 13872496543863466033208)) (node (node (lf 13758472331) (lf 918836583665713192) (lf 13758472331) (lf 13758472331)) (node (lf 8120705081) (lf 1062972119015325738) (lf 8120705081) (lf 8120705081)) (node (lf 761941) (lf 16375873652) (lf 761941) (lf 761941)) (lf 3195173)) (node (node (lf 12550660251) (lf 8855355989767643299894) (lf 12550660251) (lf 12550660251)) (node (lf 35738356260913) (lf 6493992579054663139336) (lf 35738356260913) (lf 35738356260913)) (node (lf 15638257863) (lf 8560081977201117233194) (lf 15638257863) (lf 15638257863)) (lf 3277173)) (node (node (lf 31339370061861) (lf 8855365002464456196160) (lf 31339370061861) (lf 31339370061861)) (node (lf 1663051) (lf 6125057699778824273932) (lf 1663051) (lf 1663051)) (node (lf 16175194319) (lf 1044939574134423612) (lf 16175194319) (lf 16175194319)) (lf 918836589504331834))) (node (node (node (lf 11074084997) (lf 7379535385880762466334) (lf 11074084997) (lf 11074084997)) (node (lf 16308986035) (lf 1062965519932293132) (lf 16308986035) (lf 16308986035)) (node (lf 1728711) (lf 792723705108496420) (lf 1728711) (lf 1728711)) (lf 1007675)) (node (node (lf 3288457225) (lf 954873077803057192) (lf 3288457225) (lf 3288457225)) (node (lf 105015911211163) (lf 1062965522885083192) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843297) (lf 7010555471708161441828) (lf 1843297) (lf 1843297)) (lf 3350935)) (node (node (lf 1302559) (lf 7379562422871689527354) (lf 1302559) (lf 1302559)) (node (lf 565315) (lf 8560054936911655288840) (lf 565315) (lf 565315)) (node (lf 136905372803301) (lf 104465013653546) (lf 136905372803301) (lf 136905372803301)) (lf 3359103)) (node (node (lf 3288686629) (lf 9371864833728054919240) (lf 3288686629) (lf 3288686629)) (node (lf 130305886822541) (lf 6494019602851450667020) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584161841) (lf 8781713156148537688168) (lf 7584161841) (lf 7584161841)) (lf 918841539252813888))) (node (node (node (lf 13355786375) (lf 7822320294045380313118) (lf 13355786375) (lf 13355786375)) (node (lf 134152768077972) (lf 116009483894820) (lf 134152768077972) (lf 134152768077972)) (node (lf 794713) (lf 11409817642) (lf 794713) (lf 794713)) (lf 14093884496544902529118)) (node (node (lf 14295408787) (lf 1144030862041055272) (lf 14295408787) (lf 14295408787)) (node (lf 35738356244511) (lf 14161576004) (lf 35738356244511) (lf 35738356244511)) (node (lf 1892547) (lf 107763145932836) (lf 1892547) (lf 1892547)) (lf 3391829)) (node (node (lf 15101075617) (lf 8265060181606887161914) (lf 15101075617) (lf 15101075617)) (node (lf 117111747289221) (lf 101164197019656) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906726091) (lf 1044931877553012784) (lf 15906726091) (lf 15906726091)) (lf 954870333990141982)) (node (node (lf 4093943821) (lf 8265069198701746569292) (lf 4093943821) (lf 4093943821)) (node (lf 5302231113) (lf 8560117989505461846028) (lf 5302231113) (lf 5302231113)) (lf 16846315699) (lf 1008916274136809539))) (node (node (node (lf 13422895238) (lf 9150593953745941037086) (lf 13422895238) (lf 13422895238)) (node (lf 105015777091751) (lf 1004399484933111844) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810643) (lf 12349341752) (lf 1810643) (lf 1810643)) (lf 3457297)) (node (node (lf 3825377289) (lf 7379562420672666271798) (lf 3825377289) (lf 3825377289)) (node (lf 12953575583) (lf 8707493781512778776584) (lf 12953575583) (lf 12953575583)) (node (lf 16443580645) (lf 9002803832771928522790) (lf 16443580645) (lf 16443580645)) (lf 3514795)) (node (node (lf 10847144904496058220550) (lf 9372026955618059157562) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729259987013) (lf 720654015100207116) (lf 57729259987013) (lf 57729259987013)) (node (lf 131957302051044) (lf 130853695766576) (lf 131957302051044) (lf 131957302051044)) (lf 878304194132918326)) (node (node (lf 11476983951) (lf 9150666037728258162766) (lf 11476983951) (lf 11476983951)) (node (lf 794697) (lf 792721504877281294) (lf 794697) (lf 794697)) (lf 8523817079) (lf 1117005970372755534)))) (node (node (node (node (lf 1597587) (lf 1080950779504033822) (lf 1597587) (lf 1597587)) (node (lf 7583703081) (lf 1004380791624548364) (lf 7583703081) (lf 7583703081)) (node (lf 680007) (lf 90169885884436) (lf 680007) (lf 680007)) (lf 136905641238745)) (node (node (lf 5301854223) (lf 1116994970222805032) (lf 5301854223) (lf 5301854223)) (node (lf 136902151184567) (lf 116010288382000) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843421) (lf 747687702123823140) (lf 1843421) (lf 1843421)) (lf 3326247)) (node (node (lf 10805797005) (lf 8855364996966898057270) (lf 10805797005) (lf 10805797005)) (node (lf 1441187619047702576) (lf 8707601867903835865096) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 9076870068535266164902) (lf 8707664936990316838954) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424633)) (node (node (lf 57728185999397) (lf 8855392024062220468288) (lf 57728185999397) (lf 57728185999397)) (node (lf 13758980235) (lf 738667308729532428) (lf 13758980235) (lf 13758980235)) (node (lf 16040911055) (lf 1044942872669356092) (lf 16040911055) (lf 16040911055)) (lf 954870335869190202))) (node (node (node (lf 13221601413) (lf 8855274911780210950174) (lf 13221601413) (lf 13221601413)) (node (lf 12416606373) (lf 1004392886386851854) (lf 12416606373) (lf 12416606373)) (node (lf 2023647) (lf 1044925284241702948) (lf 2023647) (lf 2023647)) (lf 17114816699)) (node (node (lf 106505) (lf 954875276826345512) (lf 106505) (lf 106505)) (node (lf 855786745484361882) (lf 127558314950716) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1013431976714764448) (lf 96768029491236) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3473729)) (node (node (lf 10551960982613777367054) (lf 8265006138411358617658) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1663171) (lf 792708305234821128) (lf 1663171) (lf 1663171)) (node (lf 9150666052579048063176) (lf 9003074050948594499626) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3506559)) (node (node (lf 4093992997) (lf 9150512912042392404040) (lf 4093992997) (lf 4093992997)) (node (lf 1062962225558880396) (lf 8707628891700623392780) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507057856689) (lf 130857722298476) (lf 132507057856689) (lf 132507057856689)) (lf 1008911880586788928))) (node (node (node (lf 11208417415) (lf 7600977379558972555294) (lf 11208417415) (lf 11208417415)) (node (lf 1499191) (lf 116010289201200) (lf 1499191) (lf 1499191)) (node (lf 14564368585) (lf 855780696961564720) (lf 14564368585) (lf 14564368585)) (lf 115457101795695841518534718)) (node (node (lf 14295408773) (lf 1117024657037197352) (lf 14295408773) (lf 14295408773)) (node (lf 69823350956063) (lf 15571083368) (lf 69823350956063) (lf 69823350956063)) (node (lf 1990851) (lf 129753378816036) (lf 1990851) (lf 1990851)) (lf 3359063)) (node (node (lf 352291) (lf 8265069188806141919290) (lf 352291) (lf 352291)) (node (lf 1630279) (lf 1062924286098374664) (lf 1630279) (lf 1630279)) (node (lf 15772246187) (lf 11811651632) (lf 15772246187) (lf 15772246187)) (lf 1116999920575774750)) (node (node (lf 11068532865974057385996) (lf 8265096220299510841420) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 7583948873) (lf 882782497342455820) (lf 7583948873) (lf 7583948873)) (lf 7852679253) (lf 927853686511222860))) (node (node (node (lf 2885804043) (lf 837769590141796392) (lf 2885804043) (lf 2885804043)) (node (lf 9076653869361651925142) (lf 1062965521542905892) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056415) (lf 134151156957244) (lf 2056415) (lf 2056415)) (lf 3293461)) (node (node (lf 1261056277933637640) (lf 8855301946572114755638) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 105015911309471) (lf 78074452492296) (lf 105015911309471) (lf 105015911309471)) (node (lf 15906676933) (lf 8707691956389057855526) (lf 15906676933) (lf 15906676933)) (lf 3309923)) (node (node (lf 15503515783) (lf 7822320312737077985344) (lf 15503515783) (lf 15503515783)) (node (lf 57729259970569) (lf 8707502790911056789516) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 8707718984583891894322) (lf 1957999) (lf 1957999)) (lf 927848737836482614)) (node (node (lf 16040419471) (lf 9150593983432754987092) (lf 16040419471) (lf 16040419471)) (node (lf 679955) (lf 10738581518) (lf 679955) (lf 679955)) (lf 16712130803) (lf 1080987063388209187))))) (node (node (node (node (node (lf 1138821) (lf 1144037463741677664) (lf 1138821) (lf 1138821)) (node (lf 1071953479747289230) (lf 9372063005305799114848) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1744981) (lf 96766553096206) (lf 1744981) (lf 1744981)) (lf 16577880247)) (node (node (lf 11476787339) (lf 954863182198259752) (lf 11476787339) (lf 11476787339)) (node (lf 4362543159) (lf 122606687060006) (lf 4362543159) (lf 4362543159)) (node (lf 2056395) (lf 13154648132) (lf 2056395) (lf 2056395)) (lf 3522841)) (node (node (lf 3959676955) (lf 7822320307239519846454) (lf 3959676955) (lf 3959676955)) (node (lf 12819292319) (lf 828750301493657608) (lf 12819292319) (lf 12819292319)) (node (lf 9003074085041038983332) (lf 11140562982) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3162479)) (node (node (lf 57727112241189) (lf 7600977398250670227520) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906121) (lf 792721504743063564) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507192090831) (lf 1071957873766400056) (lf 132507192090831) (lf 132507192090831)) (lf 1080971125167358006))) (node (node (node (lf 4630585349) (lf 7527091324072197799966) (lf 4630585349) (lf 4630585349)) (node (lf 11289668611578869858322) (lf 1004396184787566604) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 974871) (lf 9932603412) (lf 974871) (lf 974871)) (lf 9187586568371679461560)) (node (node (lf 113810124955783) (lf 954868679756480552) (lf 113810124955783) (lf 113810124955783)) (node (lf 34638710399019) (lf 1062965522348212272) (lf 34638710399019) (lf 34638710399019)) (node (lf 778319) (lf 6789167521225479897124) (lf 778319) (lf 778319)) (lf 3227955)) (node (node (lf 14832279693) (lf 9150539923744552026166) (lf 14832279693) (lf 14832279693)) (node (lf 106115691323553) (lf 747672308961034248) (lf 106115691323553) (lf 106115691323553)) (node (lf 62129453998121) (lf 101166478721066) (lf 62129453998121) (lf 62129453998121)) (lf 3219847)) (node (node (lf 57728185999369) (lf 9150666030031676768320) (lf 57728185999369) (lf 57728185999369)) (node (lf 5167996997) (lf 9002749775282748817420) (lf 5167996997) (lf 5167996997)) (node (lf 7584211053) (lf 1099008059235991612) (lf 7584211053) (lf 7584211053)) (lf 1080971125435793466))) (node (node (node (lf 1105927) (lf 7600923336363444011038) (lf 1105927) (lf 1105927)) (node (lf 16443138197) (lf 122605076447246) (lf 16443138197) (lf 16443138197)) (node (lf 9076798002143725928598) (lf 1044926383753330726) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 7852499005)) (node (node (lf 10134659219) (lf 1008919572671741992) (lf 10134659219) (lf 10134659219)) (node (lf 9224227823600260169882) (lf 1728572) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892581) (lf 855774093315112996) (lf 1892581) (lf 1892581)) (lf 3195205)) (node (node (lf 8191210140627843104918) (lf 7822320309438543102010) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 97926681115943859833552900) (lf 96766150443016) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1117024664621449416) (lf 8707664940288851722288) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 878304192522305566)) (node (node (lf 7315218445) (lf 8855446071655795523656) (lf 7315218445) (lf 7315218445)) (node (lf 7449731087) (lf 8707655913298387664908) (lf 7449731087) (lf 7449731087)) (lf 132507124957360) (lf 918844288233209928))) (node (node (node (lf 73733) (lf 8265069173412979130398) (lf 73733) (lf 73733)) (node (lf 34638307581975) (lf 129756533358700) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117015867454554312) (lf 11812470832) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 9408965512754617893054)) (node (node (lf 10671546515) (lf 7527109351664846848054) (lf 10671546515) (lf 10671546515)) (node (lf 106115691405495) (lf 15973736558) (lf 106115691405495) (lf 106115691405495)) (node (lf 7047258181) (lf 8560054953404329705510) (lf 7047258181) (lf 7047258181)) (lf 3391835)) (node (node (lf 1466531) (lf 8855392020763685584954) (lf 1466531) (lf 1466531)) (node (lf 13490512007) (lf 9002893888271801679880) (lf 13490512007) (lf 13490512007)) (node (lf 925805) (lf 8707908134668730171440) (lf 925805) (lf 925805)) (lf 113262784528424)) (node (node (lf 12819243175) (lf 9371954907919625748556) (lf 12819243175) (lf 12819243175)) (node (lf 6510190665) (lf 9395732492) (lf 6510190665) (lf 6510190665)) (lf 16443662549) (lf 1117004870861127756)))) (node (node (node (node (lf 1138823) (lf 837756396002148382) (lf 1138823) (lf 1138823)) (node (lf 4362477609) (lf 950356287525617672) (lf 4362477609) (lf 4362477609)) (node (lf 102762974726248130400632852) (lf 1062927584633257998) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2039929)) (node (node (lf 7453250302387237781643) (lf 1144014369366392872) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8120639543) (lf 1004399485335765034) (lf 8120639543) (lf 8120639543)) (node (lf 6510321749) (lf 1099008062188847212) (lf 6510321749) (lf 6510321749)) (lf 3490079)) (node (node (lf 1532059) (lf 9371846809433940754486) (lf 1532059) (lf 1532059)) (node (lf 9371810785588751548574) (lf 10738532360) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 7449927719) (lf 6789194546121779052586) (lf 7449927719) (lf 7449927719)) (lf 3342703)) (node (node (lf 31338833174537) (lf 9150503900445091135552) (lf 31338833174537) (lf 31338833174537)) (node (lf 8560262138234951729288) (lf 1044923083876270092) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175194343) (lf 129754720993336) (lf 16175194343) (lf 16175194343)) (lf 864793393975787578))) (node (node (node (lf 4630814725) (lf 9150404802561591132190) (lf 4630814725) (lf 4630814725)) (node (lf 12282388627) (lf 950360685840629772) (lf 12282388627) (lf 12282388627)) (node (lf 1777863) (lf 130851816718356) (lf 1777863) (lf 1777863)) (lf 1040507)) (node (node (lf 1006739465) (lf 1144019866924613672) (lf 1006739465) (lf 1006739465)) (node (lf 105015911276715) (lf 116010422599730) (lf 105015911276715) (lf 105015911276715)) (node (lf 1827023) (lf 8707628904894762926116) (lf 1827023) (lf 1827023)) (lf 3424567)) (node (node (lf 120957017735308) (lf 9371954895824997842998) (lf 120957017735308) (lf 120957017735308)) (node (lf 106115624272032) (lf 6494019600652427411464) (lf 106115624272032) (lf 106115624272032)) (node (lf 136905372803303) (lf 1098971775351881770) (lf 136905372803303) (lf 136905372803303)) (lf 3441021)) (node (node (lf 12550758539) (lf 8265060189303468556360) (lf 12550758539) (lf 12550758539)) (node (lf 59928551661581) (lf 747674507984289804) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584194665) (lf 129755123646526) (lf 7584194665) (lf 7584194665)) (lf 1144021520219095098))) (node (node (node (lf 9597689991) (lf 9371810767442782191646) (lf 9597689991) (lf 9597689991)) (node (lf 16443023509) (lf 14966439950) (lf 16443023509) (lf 16443023509)) (node (lf 8120901717) (lf 1044928582776586282) (lf 8120901717) (lf 8120901717)) (lf 1711434935858593852)) (node (node (lf 5704425477) (lf 1008922871206674472) (lf 5704425477) (lf 5704425477)) (node (lf 532541) (lf 14161526846) (lf 532541) (lf 532541)) (node (lf 1876131) (lf 11006345252) (lf 1876131) (lf 1876131)) (lf 3342663)) (node (node (lf 12953329823) (lf 9371846811632964010042) (lf 12953329823) (lf 12953329823)) (node (lf 125908377215173) (lf 7231952413996934955016) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449960491) (lf 9002839867066505691184) (lf 7449960491) (lf 7449960491)) (lf 900827138461597726)) (node (node (lf 4094042125) (lf 9372026963314640552008) (lf 4094042125) (lf 4094042125)) (node (lf 1071978770998050958) (lf 801717703512834060) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 111830139851395719213236274) (lf 954873085252239432))) (node (node (node (lf 9195012228) (lf 8265096195010743402526) (lf 9195012228) (lf 9195012228)) (node (lf 93696104730989123407757334) (lf 950352990869733412) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1007643) (lf 855785095008075832) (lf 1007643) (lf 1007643)) (lf 3318163)) (node (node (lf 12282159239) (lf 8855274924974350483510) (lf 12282159239) (lf 12282159239)) (node (lf 12953575607) (lf 6493884492663606050824) (lf 12953575607) (lf 12953575607)) (node (lf 7852564549) (lf 792724797909237798) (lf 7852564549) (lf 7852564549)) (lf 3408225)) (node (node (lf 15369281669) (lf 9150593969139103825978) (lf 15369281669) (lf 15369281669)) (node (lf 8486430125394151096454) (lf 129751499767816) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507057873101) (lf 8781713125362212110384) (lf 132507057873101) (lf 132507057873101)) (lf 139651063988264)) (node (node (lf 16040583345) (lf 8265096221399022469198) (lf 16040583345) (lf 16040583345)) (node (lf 794701) (lf 8781713105571002810380) (lf 794701) (lf 794701)) (lf 1117027414004498644) (lf 1080977171206242382)))) (node (node (node (node (lf 1204363) (lf 927828389891735582) (lf 1204363) (lf 1204363)) (node (lf 7583834161) (lf 1062965519663857672) (lf 7583834161) (lf 7583834161)) (node (lf 9003002017000365523092) (lf 134149948997646) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 13872496543862660726840)) (node (node (lf 13758472325) (lf 954865381221548072) (lf 13758472325) (lf 13758472325)) (node (lf 8120639529) (lf 1071979318270083114) (lf 8120639529) (lf 8120639529)) (node (lf 761933) (lf 6272640672762163413028) (lf 761933) (lf 761933)) (lf 3162407)) (node (node (lf 12550627475) (lf 9150503894947532996662) (lf 12550627475) (lf 12550627475)) (node (lf 35738356228145) (lf 6789140484234552836104) (lf 35738356228145) (lf 35738356228145)) (node (lf 15638257831) (lf 8707655929791062081578) (lf 15638257831) (lf 15638257831)) (lf 3252619)) (node (node (lf 26940786647049) (lf 9150512907644345892928) (lf 26940786647049) (lf 26940786647049)) (node (lf 5302231115) (lf 6272631652368769122316) (lf 5302231115) (lf 5302231115)) (node (lf 17114718443) (lf 1062953972912341052) (lf 17114718443) (lf 17114718443)) (lf 918841538850160698))) (node (node (node (lf 13221568645) (lf 7527109338470707314718) (lf 13221568645) (lf 13221568645)) (node (lf 102816619585683) (lf 1098994316951322636) (lf 102816619585683) (lf 102816619585683)) (node (lf 2023635) (lf 828752502127525924) (lf 2023635) (lf 2023635)) (lf 8523833403)) (node (node (lf 122889) (lf 1008916274136809512) (lf 122889) (lf 122889)) (node (lf 138001528610987) (lf 14966784056) (lf 138001528610987) (lf 138001528610987)) (node (lf 1585320401457348696) (lf 8560081973902582349860) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3375425)) (node (node (lf 10551960965571011592206) (lf 7527136375461634375738) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 581699) (lf 8707628889501600137224) (lf 581699) (lf 581699)) (node (lf 132506789388489) (lf 107763548586026) (lf 132506789388489) (lf 132506789388489)) (lf 3383707)) (node (node (lf 4094042155) (lf 7822347338732888768584) (lf 4094042155) (lf 4094042155)) (node (lf 130306960629901) (lf 6789167508031340363788) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507192107241) (lf 129757942218856) (lf 132507192107241) (lf 132507192107241)) (lf 927848738507571264))) (node (node (node (lf 10134610055) (lf 8265042151815214858270) (lf 10134610055) (lf 10134610055)) (node (lf 1098979476094877844) (lf 122606553661476) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 729161) (lf 801737501433020464) (lf 729161) (lf 729161)) (lf 14093884496544902398014)) (node (node (lf 1220741) (lf 1080987063388209192) (lf 1220741) (lf 1220741)) (node (lf 69823350956091) (lf 1062977069569114216) (lf 69823350956091) (lf 69823350956091)) (node (lf 1990891) (lf 8707908128071660404772) (lf 1990891) (lf 1990891)) (lf 3424597)) (node (node (lf 123158188531870) (lf 9150503897146556252218) (lf 123158188531870) (lf 123158188531870)) (node (lf 8412634141899923931268) (lf 855758700152324104) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906726059) (lf 1062946276330930224) (lf 15906726059) (lf 15906726059)) (lf 1008895937332641822)) (node (node (lf 7315365925) (lf 8855365009061525962828) (lf 7315365925) (lf 7315365925)) (node (lf 6510207053) (lf 8707691942095406694412) (lf 6510207053) (lf 6510207053)) (lf 9224480056519836713138) (lf 1008916280780783688))) (node (node (node (lf 13422895236) (lf 9371954882630858309662) (lf 13422895236) (lf 13422895236)) (node (lf 105015777091735) (lf 116009483075620) (lf 105015777091735) (lf 105015777091735)) (node (lf 1810635) (lf 104464342564924) (lf 1810635) (lf 1810635)) (lf 3490065)) (node (node (lf 1261038683465875464) (lf 7527136373262611120182) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 17114341567) (lf 76974940848136) (lf 17114341567) (lf 17114341567)) (node (lf 15638241477) (lf 96768163708966) (lf 15638241477) (lf 15638241477)) (lf 3539297)) (node (node (lf 10847144912192639614982) (lf 9372062984415078187066) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 40136939708425) (lf 6051171644292049518604) (lf 40136939708425) (lf 40136939708425)) (node (lf 131957302051020) (lf 134152230699056) (lf 131957302051020) (lf 131957302051020)) (lf 900819991971561526)) (node (node (lf 16040419495) (lf 9372026966613175435342) (lf 16040419495) (lf 16040419495)) (node (lf 925769) (lf 828750301896310798) (lf 925769) (lf 925769)) (lf 8121147495) (lf 1144027568137027662)))) (node (node (node (node (lf 7158066364012550996100) (lf 1116979577059868702) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7583834161) (lf 122606285062156) (lf 7583834161) (lf 7583834161)) (node (lf 974931) (lf 792714902304587796) (lf 974931) (lf 974931)) (lf 136904835801273)) (node (node (lf 10671480971) (lf 1144016568389681192) (lf 10671480971) (lf 10671480971)) (node (lf 16711688377) (lf 122607358148656) (lf 16711688377) (lf 16711688377)) (node (lf 14832804045) (lf 8560036937906308562980) (lf 14832804045) (lf 14832804045)) (lf 3195179)) (node (node (lf 10403094669) (lf 9150512902146787754038) (lf 10403094669) (lf 10403094669)) (node (lf 1441187619047669808) (lf 90169080578056) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1908841) (lf 97867943788586) (lf 1908841) (lf 1908841)) (lf 3449251)) (node (node (lf 57727112224777) (lf 9371900858127027437632) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772278987) (lf 7010501415318493364236) (lf 15772278987) (lf 15772278987)) (node (lf 17114718415) (lf 13153894460) (lf 17114718415) (lf 17114718415)) (lf 1008908582051905594))) (node (node (node (lf 11074183301) (lf 9150422816960100646942) (lf 11074183301) (lf 11074183301)) (node (lf 12416606357) (lf 1004393985898496014) (lf 12416606357) (lf 12416606357)) (node (lf 1826967) (lf 1062939682751217700) (lf 1826967) (lf 1826967)) (lf 16846315707)) (node (node (lf 401421) (lf 1008918473160097832) (lf 401421) (lf 401421)) (node (lf 1126004372998078634) (lf 129756532932668) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123709958095008) (lf 828752495416639524) (lf 123709958095008) (lf 123709958095008)) (lf 3506497)) (node (node (lf 86441664369572064459407374) (lf 8855301948771138011194) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1613893) (lf 7231916385199915925512) (lf 1613893) (lf 1613893)) (node (lf 1117024664621465828) (lf 129753781469226) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3539327)) (node (node (lf 2885984269) (lf 9371873840927309676616) (lf 2885984269) (lf 2885984269)) (node (lf 1062970472097464460) (lf 93467883945996) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507124990184) (lf 134156257230956) (lf 132507124990184) (lf 132507124990184)) (lf 1008911876090257472))) (node (node (node (lf 13356032135) (lf 7822338308443889827870) (lf 13356032135) (lf 13356032135)) (node (lf 34638441930803) (lf 122607358967856) (lf 34638441930803) (lf 34638441930803)) (node (lf 16711885013) (lf 882802294725836848) (lf 16711885013) (lf 16711885013)) (lf 1148555360443678942)) (node (node (lf 1237015) (lf 1144046255204073512) (lf 1237015) (lf 1237015)) (node (lf 34638576148511) (lf 1071986467847127148) (lf 34638576148511) (lf 34638576148511)) (node (lf 1990819) (lf 130852890460196) (lf 1990819) (lf 1990819)) (lf 3408215)) (node (node (lf 417827) (lf 8855364999165921312826) (lf 417827) (lf 417827)) (node (lf 5302198343) (lf 1071931485487333384) (lf 5302198343) (lf 5302198343)) (node (lf 9224444023324234301610) (lf 8707718983484380266544) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 1144021518340046878)) (node (node (lf 11879669927) (lf 8855392030659290234956) (lf 11879669927) (lf 11879669927)) (node (lf 647241) (lf 1044912086343712780) (lf 647241) (lf 647241)) (lf 8121131109) (lf 954875282128011340))) (node (node (node (lf 9597722763) (lf 864791188308672552) (lf 9597722763) (lf 9597722763)) (node (lf 9076626847213796245654) (lf 1062972118612672548) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826971) (lf 1310780) (lf 1826971) (lf 1826971)) (lf 3375385)) (node (node (lf 1261056277933621256) (lf 9150449851752004452406) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 140200551866551) (lf 666607515668217864) (lf 140200551866551) (lf 140200551866551)) (node (lf 15906676901) (lf 101166210285606) (lf 15906676901) (lf 15906676901)) (lf 3342691)) (node (node (lf 1035927981061849222) (lf 8265042170506912530496) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7047028745) (lf 78074720927756) (lf 7047028745) (lf 7047028745)) (node (lf 69826572574799) (lf 104465550524466) (lf 69826572574799) (lf 69826572574799)) (lf 954870335600754742)) (node (node (lf 16040583335) (lf 9371954912317672259668) (lf 16040583335) (lf 16040583335)) (node (lf 1745107) (lf 738668408241160206) (lf 1745107) (lf 1745107)) (lf 17114800375) (lf 1080987066810892384))))) (node (node (node (node (node (lf 1204357) (lf 1117024659922944112) (lf 1204357) (lf 1204357)) (node (lf 1071961176731336846) (lf 9372063014101892137072) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 64327135043605) (lf 828740400788733966) (lf 64327135043605) (lf 64327135043605)) (lf 17114783975)) (node (node (lf 13624270987) (lf 1008906378532012072) (lf 13624270987) (lf 13624270987)) (node (lf 66524816023607) (lf 1044957720237375526) (lf 66524816023607) (lf 66524816023607)) (node (lf 1663131) (lf 1062977066146562152) (lf 1663131) (lf 1663131)) (lf 3359007)) (node (node (lf 1302683) (lf 8265042165009354391606) (lf 1302683) (lf 1302683)) (node (lf 17114325175) (lf 87970057519112) (lf 17114325175) (lf 17114325175)) (node (lf 7449944167) (lf 9003074048749571244070) (lf 7449944167) (lf 7449944167)) (lf 3211631)) (node (node (lf 31339370061863) (lf 7822338327135587500096) (lf 31339370061863) (lf 31339370061863)) (node (lf 1044953874296258756) (lf 828750301762093068) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16175194347) (lf 12348522552) (lf 16175194347) (lf 16175194347)) (lf 1116999922186387510))) (node (node (node (lf 2483134469) (lf 7600878300367170224158) (lf 2483134469) (lf 2483134469)) (node (lf 11289920815357227327522) (lf 950356287794053132) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 103367511432038938879508502) (lf 107762072190996) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1121531562716496056)) (node (node (lf 13892706439) (lf 1008911876090232872) (lf 13892706439) (lf 13892706439)) (node (lf 33539064487979) (lf 1062972119417978928) (lf 33539064487979) (lf 33539064487979)) (node (lf 1040479) (lf 765702100633337892) (lf 1040479) (lf 1040479)) (lf 3309875)) (node (node (lf 87971266199692) (lf 9371900852629469298742) (lf 87971266199692) (lf 87971266199692)) (node (lf 106115288670369) (lf 8560036922513145774088) (lf 106115288670369) (lf 106115288670369)) (node (lf 66527500509225) (lf 855777391849996330) (lf 66527500509225) (lf 66527500509225)) (lf 3375485)) (node (node (lf 1400875) (lf 9372026958916594040896) (lf 1400875) (lf 1400875)) (node (lf 59928551710789) (lf 90169349013516) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584211049) (lf 15838576700) (lf 7584211049) (lf 7584211049)) (lf 1116994973108994106))) (node (node (node (lf 1006706695) (lf 8265006123018195828766) (lf 1006706695) (lf 1006706695)) (node (lf 12416491669) (lf 1062965520066510862) (lf 12416491669) (lf 12416491669)) (node (lf 1777753) (lf 11141382182) (lf 1777753) (lf 1777753)) (lf 1711434936395595868)) (node (node (lf 12013707411) (lf 1080977167783411752) (lf 12013707411) (lf 12013707411)) (node (lf 4362575931) (lf 778300) (lf 4362575931) (lf 4362575931)) (node (lf 1925349) (lf 1044925280483246116) (lf 1925349) (lf 1925349)) (lf 3227973)) (node (node (lf 8191210140627843104910) (lf 8265042167208377647162) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 117111747322053) (lf 97865662087176) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925227) (lf 828759092486406192) (lf 1925227) (lf 1925227)) (lf 878307491057238046)) (node (node (lf 4094042149) (lf 9150593976835685220424) (lf 4094042149) (lf 4094042149)) (node (lf 61028197556295) (lf 8781442889593360089100) (lf 61028197556295) (lf 61028197556295)) (lf 132506990739632) (lf 927851479636181027))) (node (node (node (lf 335881) (lf 8855364983772758523934) (lf 335881) (lf 335881)) (node (lf 65425170161703) (lf 129757338665068) (lf 65425170161703) (lf 65425170161703)) (node (lf 1007709) (lf 1062947379332612146) (lf 1007709) (lf 1007709)) (lf 3162371)) (node (node (lf 12282159251) (lf 7600896327959819272246) (lf 12282159251) (lf 12282159251)) (node (lf 12953575611) (lf 16376389748) (lf 12953575611) (lf 12953575611)) (node (lf 7047258149) (lf 8707628905994274553894) (lf 7047258149) (lf 7047258149)) (lf 3490139)) (node (node (lf 1351717) (lf 9150539925943575281722) (lf 1351717) (lf 1351717)) (node (lf 15503843527) (lf 107761266884616) (lf 15503843527) (lf 15503843527)) (node (lf 7584194637) (lf 8781695110963702595632) (lf 7584194637) (lf 7584194637)) (lf 116561319460904)) (node (node (lf 11879637135) (lf 9150666036628746534988) (lf 11879637135) (lf 11879637135)) (node (lf 7583932489) (lf 8707718963693170966540) (lf 7583932489) (lf 7583932489)) (lf 16712114405) (lf 1144026468625399884)))) (node (node (node (node (lf 1204359) (lf 864777994169024542) (lf 1204359) (lf 1204359)) (node (lf 401449) (lf 116007604027400) (lf 401449) (lf 401449)) (node (lf 9003002018649834406084) (lf 9529950222) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 66528306077753)) (node (node (lf 1155085) (lf 864793387331960872) (lf 1155085) (lf 1155085)) (node (lf 4362543145) (lf 122606955495466) (lf 4362543145) (lf 4362543145)) (node (lf 794717) (lf 15839002732) (lf 794717) (lf 794717)) (lf 3522847)) (node (node (lf 10671579283) (lf 7822338321638029361206) (lf 10671579283) (lf 10671579283)) (node (lf 1581121) (lf 6125057697579801018376) (lf 1581121) (lf 1581121)) (node (lf 16040927463) (lf 792726996932493354) (lf 16040927463) (lf 16040927463)) (lf 3482023)) (node (node (lf 57728185999399) (lf 9371864829330008408128) (lf 57728185999399) (lf 57728185999399)) (node (lf 1044953874296258696) (lf 1062937482385784844) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 140203907735759) (lf 130854232637496) (lf 140203907735759) (lf 140203907735759)) (lf 878307492936286266))) (node (node (node (lf 9463472261) (lf 9371765731446508404766) (lf 9463472261) (lf 9463472261)) (node (lf 16308953267) (lf 116007872462860) (lf 16308953267) (lf 16308953267)) (node (lf 2023641) (lf 747687708834709540) (lf 2023641) (lf 2023641)) (lf 1007731)) (node (node (lf 3288457229) (lf 918844280247222312) (lf 3288457229) (lf 3288457229)) (node (lf 105015911276699) (lf 1062965522482430002) (lf 105015911276699) (lf 105015911276699)) (node (lf 2089183) (lf 93469494558756) (lf 2089183) (lf 2089183)) (lf 3506487)) (node (node (lf 120956615032972) (lf 9150666024534118629430) (lf 120956615032972) (lf 120956615032972)) (node (lf 106115624206496) (lf 6789167505832317108232) (lf 106115624206496) (lf 106115624206496)) (node (lf 132506789404873) (lf 11408998442) (lf 132506789404873) (lf 132506789404873)) (lf 3506557)) (node (node (lf 15772115115) (lf 8855355999663247949896) (lf 15772115115) (lf 15772115115)) (node (lf 112713566560397) (lf 8707610877302113878028) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722695729) (lf 134153170223166) (lf 62129722695729) (lf 62129722695729)) (lf 900825489529700416))) (node (node (node (lf 10134560903) (lf 7527172388865490616350) (lf 10134560903) (lf 10134560903)) (node (lf 101167016476820) (lf 116008409333780) (lf 101167016476820) (lf 101167016476820)) (node (lf 729173) (lf 1062942981286101034) (lf 729173) (lf 729173)) (lf 1711431637323710524)) (node (node (lf 1243039678052057092) (lf 1080980466318344232) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1564735) (lf 14966833214) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 8707718976887310499876) (lf 1925351) (lf 1925351)) (lf 3375433)) (node (node (lf 15100813471) (lf 7600977394952135344186) (lf 15100813471) (lf 15100813471)) (node (lf 117111478853765) (lf 8560117987306438590472) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040960235) (lf 855780690384879664) (lf 16040960235) (lf 16040960235)) (lf 918841536971112478)) (node (node (lf 7315365937) (lf 9372062992111659581512) (lf 7315365937) (lf 7315365937)) (node (lf 1071978770998018190) (lf 828739301277106188) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16846332147) (lf 1008916274136809507))) (node (node (node (lf 109960357789828) (lf 8855392005370522796062) (lf 109960357789828) (lf 109960357789828)) (node (lf 93696104730988573316399126) (lf 1004396186398179364) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825608356753915930) (lf 1044936279357980728) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3350935)) (node (node (lf 819742003734659206) (lf 9150422830154240180278) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691372703) (lf 6789032397843495747592) (lf 106115691372703) (lf 106115691372703)) (node (lf 6778560549) (lf 8560081975002093977638) (lf 6778560549) (lf 6778560549)) (lf 3440993)) (node (node (lf 125355399856260) (lf 9371954898024021098554) (lf 125355399856260) (lf 125355399856260)) (node (lf 1646665) (lf 130851011411976) (lf 1646665) (lf 1646665)) (node (lf 132507057823949) (lf 9003074054247129382960) (lf 132507057823949) (lf 132507057823949)) (lf 837769590141796387)) (node (node (lf 16040468623) (lf 8855446074954330406990) (lf 16040468623) (lf 16040468623)) (node (lf 925773) (lf 129751768203276) (lf 925773) (lf 925773)) (lf 2023543) (lf 1080977173353726030)))) (node (node (node (node (lf 1335435) (lf 954849988058611742) (lf 1335435) (lf 1335435)) (node (lf 925745) (lf 14161084424) (lf 925745) (lf 925745)) (node (lf 974937) (lf 792721505279934484) (lf 974937) (lf 974937)) (lf 13872496542763149099064)) (node (node (lf 112159649513604) (lf 1008908577555300392) (lf 112159649513604) (lf 112159649513604)) (node (lf 12953526455) (lf 14161362986) (lf 12953526455) (lf 12953526455)) (node (lf 15101305045) (lf 6494001601647080685604) (lf 15101305045) (lf 15101305045)) (lf 3211559)) (node (node (lf 12550627467) (lf 9371864823832450269238) (lf 12550627467) (lf 12550627467)) (node (lf 35738222010417) (lf 738665109706276872) (lf 35738222010417) (lf 35738222010417)) (node (lf 16040911015) (lf 9002803834970951778346) (lf 16040911015) (lf 16040911015)) (lf 3375481)) (node (node (lf 57727649128485) (lf 9371873836529263165504) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893214411) (lf 6493992581253686394892) (lf 13893214411) (lf 13893214411)) (node (lf 16040943823) (lf 1098982770468175932) (lf 16040943823) (lf 16040943823)) (lf 927848738104918074))) (node (node (node (lf 10000375941) (lf 7600896314765679738910) (lf 10000375941) (lf 10000375941)) (node (lf 133603213631667) (lf 14161117196) (lf 133603213631667) (lf 133603213631667)) (node (lf 1728663) (lf 90170691387428) (lf 1728663) (lf 1728663)) (lf 17114816755)) (node (node (lf 401423) (lf 1117002666804314152) (lf 401423) (lf 401423)) (node (lf 102816351084699) (lf 116011630624828) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709958095064) (lf 8707655926492527198244) (lf 123709958095064) (lf 123709958095064)) (lf 3408193)) (node (node (lf 10551960982613777399830) (lf 7600923351756606799930) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1614019) (lf 93467615510536) (lf 1614019) (lf 1614019)) (node (lf 136904835899593) (lf 8707908131370195288106) (lf 136904835899593) (lf 136904835899593)) (lf 3408255)) (node (node (lf 3288686605) (lf 8265069196502723313736) (lf 3288686605) (lf 3288686605)) (node (lf 1062970472097464516) (lf 765688906493804556) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507192107185) (lf 130857453863016) (lf 132507192107185) (lf 132507192107185)) (lf 954870336271843392))) (node (node (node (lf 11208351879) (lf 8855337962174994251806) (lf 11208351879) (lf 11208351879)) (node (lf 134152365310100) (lf 122606687879206) (lf 134152365310100) (lf 134152365310100)) (node (lf 991321) (lf 828759099197292592) (lf 991321) (lf 991321)) (lf 14093884496544365527102)) (node (node (lf 14295408773) (lf 1117015860944044072) (lf 14295408773) (lf 14295408773)) (node (lf 35738356211743) (lf 1062977070374420584) (lf 35738356211743) (lf 35738356211743)) (node (lf 1925315) (lf 127554355527716) (lf 1925315) (lf 1925315)) (lf 3490133)) (node (node (lf 303139) (lf 9371864826031473524794) (lf 303139) (lf 303139)) (node (lf 8412670170696942895236) (lf 882780298319200264) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040943787) (lf 1071953475719888944) (lf 16040943787) (lf 16040943787)) (lf 1008913529518686238)) (node (node (lf 7315169293) (lf 9150512914241415659596) (lf 7315169293) (lf 7315169293)) (node (lf 647245) (lf 101164465455116) (lf 647245) (lf 647245)) (lf 2007157) (lf 1117002671837872200))) (node (node (node (lf 1006739467) (lf 9150666011339979096094) (lf 1006739467) (lf 1006739467)) (node (lf 7010591510958326464662) (lf 122606552842276) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056413) (lf 127554087092284) (lf 2056413) (lf 2056413)) (lf 3178773)) (node (node (lf 1261056275651919880) (lf 7600923349557583544374) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 140200686117023) (lf 720654014831771656) (lf 140200686117023) (lf 140200686117023)) (node (lf 15638241445) (lf 828753594928267302) (lf 15638241445) (lf 15638241445)) (lf 3162467)) (node (node (lf 12282290311) (lf 7527172407557188288576) (lf 12282290311) (lf 12282290311)) (node (lf 7047028805) (lf 6789041407241773760524) (lf 7047028805) (lf 7047028805)) (node (lf 130307833233612) (lf 1062947375842558002) (lf 130307833233612) (lf 130307833233612)) (lf 900827140072210486)) (node (node (lf 12819193999) (lf 9372062995410194464846) (lf 12819193999) (lf 12819193999)) (node (lf 925793) (lf 855771899660582926) (lf 925793) (lf 925793)) (lf 8121147447) (lf 1008922877850550356)))) (node (node (node (node (lf 872488965) (lf 1144001175226744862) (lf 872488965) (lf 872488965)) (node (lf 16174817457) (lf 950349690724188172) (lf 16174817457) (lf 16174817457)) (node (lf 679959) (lf 8560081965106489327636) (lf 679959) (lf 679959)) (lf 1121531563521933528)) (node (node (lf 113810124955787) (lf 900825483422728232) (lf 113810124955787) (lf 113810124955787)) (node (lf 136352328261814) (lf 950367285326413872) (lf 136352328261814) (lf 136352328261814)) (node (lf 1810645) (lf 8707610890496253411364) (lf 1810645) (lf 1810645)) (lf 3244331)) (node (node (lf 10805747853) (lf 9371873831031705026614) (lf 10805747853) (lf 10805747853)) (node (lf 1441187618913452080) (lf 6272640657369000624136) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 66528037642343) (lf 828755793951522858) (lf 66528037642343) (lf 66528037642343)) (lf 3506553)) (node (node (lf 31339370061833) (lf 8855446067257749012544) (lf 31339370061833) (lf 31339370061833)) (node (lf 13893197963) (lf 8560027917512914272268) (lf 13893197963) (lf 13893197963)) (node (lf 9372026984762366017742) (lf 1062977062656868412) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 1008913531397734458))) (node (node (node (lf 13221666949) (lf 9371783745845017919518) (lf 13221666949) (lf 13221666949)) (node (lf 16443187379) (lf 1004396184921784334) (lf 16443187379) (lf 16443187379)) (node (lf 2023623) (lf 11007164452) (lf 2023623) (lf 2023623)) (lf 16846250171)) (node (node (lf 401417) (lf 1080976068271767592) (lf 401417) (lf 401417)) (node (lf 1126004372998078618) (lf 129757338239036) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123709958062240) (lf 8560118002699601379364) (lf 123709958062240) (lf 123709958062240)) (lf 3522881)) (node (node (lf 88521357582479) (lf 9150449853951027707962) (lf 88521357582479) (lf 88521357582479)) (node (lf 46734412161093) (lf 8560081958509419560968) (lf 46734412161093) (lf 46734412161093)) (node (lf 1080992019110461640) (lf 130853293113386) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 107212987236382)) (node (node (lf 7315218469) (lf 8265096218100487585864) (lf 7315218469) (lf 7315218469)) (node (lf 8707854107422429315212) (lf 6789194529629104635916) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1085498367919587504) (lf 134156391448686) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 1008913531800387648))) (node (node (node (lf 7305658333200028598407) (lf 8855355976573503766558) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339772796967) (lf 122607895838776) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101272265) (lf 1044931881311469616) (lf 15101272265) (lf 15101272265)) (lf 1148555360443547838)) (node (node (lf 253975) (lf 1144050653250650152) (lf 253975) (lf 253975)) (node (lf 69823216705591) (lf 1099008065611399276) (lf 69823216705591) (lf 69823216705591)) (node (lf 8929278100447367282850) (lf 134151425392676) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424599)) (node (node (lf 1351843) (lf 9150512904345811009594) (lf 1351843) (lf 1351843)) (node (lf 98531217785703672605851654) (lf 1098953083654209544) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941613) (lf 8560172052492199690288) (lf 1941613) (lf 1941613)) (lf 100066497314856)) (node (node (lf 12819243179) (lf 9150539935839179931724) (lf 12819243179) (lf 12819243179)) (node (lf 7584096335) (lf 1062926485121630220) (lf 7584096335) (lf 7584096335)) (lf 8121131093) (lf 954875284275494988))) (node (node (node (lf 10403029131) (lf 900819985864507432) (lf 10403029131) (lf 10403029131)) (node (lf 9076653869361651826838) (lf 14161313828) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728715) (lf 1044939577892864062) (lf 1728715) (lf 1728715)) (lf 3408153)) (node (node (lf 1269787) (lf 9371810780636921724982) (lf 1269787) (lf 1269787)) (node (lf 12819325087) (lf 738678308946083848) (lf 12819325087) (lf 12819325087)) (node (lf 16443547845) (lf 855775192826740774) (lf 16443547845) (lf 16443547845)) (lf 3211625)) (node (node (lf 26940786663461) (lf 8855337980866691924032) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527523827993837576) (lf 666609714691473420) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 13503584177088541573222) (lf 882806686598266936) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 1008906383028650038)) (node (node (lf 16040386703) (lf 9372026969911710318676) (lf 16040386703) (lf 16040386703)) (node (lf 1728707) (lf 8707601871202370748430) (lf 1728707) (lf 1728707)) (lf 16712130791) (lf 1080987068958376032))))))
set_option maxRecDepth 524288 in
private def p25615 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ada17ec2fd0226376477e4f0385c2373e2538dce9de7115c7794f019dba184a737c4a71cdd3bfe06a801c81a7036c0694efd896203ac089814a9c7712bc71d4efb872e122a77cc25904e2095a77bc095025d3a0e251848f0c5a3a0a343c6870e6604dc23686549deb0a5c1964ef381f23bc671c86129ddf1cac38c4eed845609e615d81dd04ef09dc22182789b9f373c09b4eeb88ee11e415f4ee987f2177c2064e75896239d2773c2c9063138ee17e8e3a9dcb032c771c10d02553b862f982d51cdd3b7e09b8e4706393b766f887189bdb128c228848f1bd9385e1fe8e169db700bc04b46ab8e6a1aaa76cc7190c2516562ca8e9e9daf3a0438b4ed586ba1b6e39a86db084d3a7e301860709bd39ae16b8e6b1d3d38561fe8e149da711b473c4ed18bae184a75dc4ab08be12da735c687059239aa360c62d1d763b4235fc6c10d7d3b4633e8e7b01f13b3e03480fa9b9b12a41718dcc9d9b128c2fb863505be3a0e32a8e830969371e25883031b8d3b1e255814f1d8d08de6fb82369d970b9419442ef820e0bba73bc401091508de17c82bf058208dc73b4ec98a2a14fa763c0eb060a3702762c6010c453b0e3168e789d8301a407b4ebd89623af26e6c62d1b9a020a75fc43b08863af61748dc69d771cd43998e7c9ce339c406f86f5026e1a3e360868e8d5b1c743564eb98dde3ade38e86809d6b17fc2fd84de9d67126c7504dcd9b9a39e2069c0d30039392672481369d631cac394864c8de31ad435e87350de61a1c378813708d212d2736c2d91cda39f2722ce450e653abe25882ff1b8d3ab62c783c89d5712bc17b81450912197a754c4af05ee3702753c6390c6e137a743c4f10a7d1a363468e8706353a96257863b06061992751c3fd093a104a750c3fd0825103e1a3840e9d3f038c7324c6d89e215ca18bcc6d062e316a74ec3fd081d3a6e37986f09d33374407c4e9781be399203ac4af06161644331407380e6000c03a4e518a663942314c50f09e218a274ac5950b32137a749c5e30bce137a748c5910cb93a3e11582ba9d1b18cc164864a9d1708ac15f4e898b06162426f4e59894e3962177c4b105de03ac0a24e59896a1bac39a86870e66396272ec44f07f23972743c6f30d79397e23185390c4d1b4e72f86d2897712ac23084ba9d0b18b46e18e791d071bac740c7350e6539fe30080eb04560a6413d4e7d894e17e416c86549cf7032c0954e79894e17e417186549cef06bc26f4e7585f603ac6e34e7382f20a0225dc153097539c622984b49cdf1954736c7331cd71cd435a83189cd30d841c74e678e561ca2732c4a905a6041409b44bb893612ea36ac71d0da9398e1fc8449081a37cc6e14e618e52397e39587369cbb103407c8e5b8da61cac33f4e59826e109432a4e578602197a72ac63b0bfa394e25782eb0cbd37b632584b51bda1ca2728c5fd095e14b426f86390b061972727c22b04f53936379868c9c971bc4379871e9c930c64723c6871c8b1cd435a4e438c5a192a2bcc4ab0af1390622d849f082138fe24e8347082138f6149845701f537861cf8de09c7718ec28cc6090cbd01760b0851900b938e638f86838de61a0a71bc4f10a7938d60b18e3482d7055c0b54e35810206c26ffc08909151ba62a88e328d9710b42178dfe8d2b1ba436546918d2a1a42719c3b1076a122a1d7c3af091519ee040867a8ccf0ccc20383428c5316d429f405d80ba05f2310c621085e18a208bc54f0ae5045608b81150039000633380009c63045415f422782b2097c11346698cd20002717c4fd0ae538b62ac848a8e2738ac2bb470b8aa215da1acc33707660d6237ec33309da101c1a2468581f619c6338868480b3016422246c9866e0d6234cc6c90e161c4a34ac7230d2919ae33586988cdf130c33786fc9c5715442a9848a8d3b1c9434e422581860892714c10d057d389e2808e2582be00e40b74e23866e010428183549c4313542b94e1f866e010428183568cf715540d8466d8cda19ea70ec5550ae5386e34b86a38e4a1a8a1e0c43104fd0eee1e08475077538666fa812e9c2f116c70ac49f08251b1e38a86c69c27057c020850302dd38462ad808b036115e624b8459097115d62ba84c70af1383e0ad804b02e5383639a86869c17382c70689af07ae26e2706c3ef07c626a2705c3f507d20f744ea4dbf9b7e36e26c7cdb70c1e363a704c0490a1605ca6dfcdbd0b4636fa703c10b1c0b022c2454e038ba213cc2f64087810e122a700c71b0e3a1ae26ffc4ab0cba12141e445458a8a204442c852310ad15162a2881d0a42206a2a2c5250a4e21da2a1c545098a150a6fec18b02fe2c626f2c4ab1bc9050e08381429bf712b46f14df9858637de31f863d09bd0e466e4814b0223044400e438b872210b41c54df58212042c00e4df38dda37c639586d29bdf04440464ded8e561bb26f5c39f07a137a617f89468843109421086549bcf12b41b08de5872e0f2a6f1c361079d37861b084ab0795377e31d86609bbb12ac24c84b69bb70e5c1db4dd9895e182431d86651baf07ec1604dd596422ce40c78b3e9ba703ec6e8c6870e6a19f26e7c6551b9b1a34379873a857b156c24542bb857a122415d4dcb8a0e15342c04dc981ca043c0a54dc7822605126e2c457051a184a6e1c4a30892123425a4dc1820e0512041c0e3026d01fe03f80830915) (q (ReplayFast.packedGroup 6 0x39347f0c7390105396608282e10c6a39627efc5f30c253f767258dc484f30b94115827906553f6e372869506813f6631d82be9fa3019c7e882950e3e1a0c07d4fd78942024c70c4fd581d6052c0ff827e9fa718b42f986470c22168c3294fd1852a148c30b4fcf835e0b027e6c09b02693f2e250848a9f4304147d046e9873212841dc83b702361ba27e4c2ed065538260718e089f8f18cc3594fc586d2029c6f24fc38d1e1c827e0ce9b09693efe31d86649f7b0d540974fbb86c20f222eac5fb0ba93ee627f83569e933d242064fb786ae13ec1de4fb582963ece04e80a300393ec604c8faf872e3d327d6c5fd0c4d3eae2fe865c8a07140c3644e03849e380c12c4fa985ba04147a04fa78b3a0f227d2c30902893e8e780840c9f430b84791435580760d527cfc4091f3b3ca43234f9b80fa025a7ccc49b02593e5e22181449f2b126c7c9c45f09713e460838f8f81d60c140a2472b8e5610327c6c485077d3e2e30483090cc93b467688ea09c1304147044f89809a01ba7c3c30b1f0b18ec32f4f83884a184a7c0c38d1eff10fc3134f7d876e00ec1ab4e5b9cb603d27bdc39909bd3de6302822f0ba93dde23684a69eeb06b41604f7380fe025a7b8c67d1da7383474080839da6020a386c609060e197a2c2c4590e190e761ce858507913dbe04082ba9edb18b42f986529ed739e476b8dc49ed33d6471c8f1a9ecf044c0a54f65806201ba7b1c4d10bd93d862ce83cc845b039c1164f5b81263d6a7afcf591c7237127a8c2e31ea239e27aec5f3094d3c7e2eb8f1e9e370a3478d4f5b87360ee27acc0e1051a03ea7abc5f31d053d5627c85729ea70e64245470581da1c127a8c73b1c9a04ea7a7c461096d3d362c983cc9be712342ef8dc31be610227a5c6eb1c1a04d27a4cdf10dda12d27a3c0d90bd93d16072801c9e0f17cc31684a69e0b10c40a1422d845a032276ec4ff06a93b6676e84089d9b0e5c1e44e63889e177c249840d1cba37c42128ed89c1318d416e8dce86eb17dc22783f90bbe124c6e287170e321b6c6f88375081137f607280c88e6b105471182588e57396c07b4677800219da392c5df1b891c8e11582768e3b0d841c3471b806200d4208471180a61112387c4f909f6187c21f83868e1b125c25b470581ce0072378c2891e0d128e25186f0872312c41c84703820a3c1237dc48d1cc51bce2288ecc844b06246fe415d82ba089232ac1911c1104e6254813884530574114417382b205ca0bac15902e906ae0ad81aa86830ccc1a0434386660d0a1a2c333068910361fc840c88130fe420444a7894e195209ec4a9027904d62548134827712a409d4657894e195a329c4a70ca5196e253865a88df1bcc23746758de619d2371c7250dc519a639286688d8b1c9436246798e4a19e2349c7250d251a8638786a08ce71c3c33946dd8e3a1b72370c71d0e35173639585cc8dbf1cac36f46b38e6a1b82358c7350d610d7e359835e8df31acc38646f78d661c0a261c7230985000639180008dcf1c8c38245cd8e221732261c6f709851b9637d84c28dc71be4261446f8dce11ba370c6e308dd1b7e372846e884f1b8421346dd8dbe109a366c6dd084d0d7e366835e9e8717cc781c635020a3c0a7a0c0e3026f12a409b440f88b612742074659894e19626e2c5f71b893aa60a68ea89c830ff472046fd80561bf20a1c4b10285377e2578dde9bd712b46f54357866e0d5a2eac4010ba9032620180c882df057c0b7417d82c205f225ec4ab097912e625584b8896f12ac25b441587fa1052208c3fd08210e8619d83a086ab0cdc1aa43cb895a0f2a25fc4ab097d0db619c836c8363058c0d843cd895a0f321e4c4ad07910f3e25683ce87a312b41e84665895e199232ec4af0cb9198625786608473059411c4149896205226e0c4b11b8105162588144828f12c40a3465f895e197a331c4af0cc53cfe22f8f2a9dfb0bec77e42ef829a0bba33dc1630cf538460b18e109e7b117c6ee4dc9896237221a5c34b07713bc62f98ef09e7718e431b85891ca23a4c3104f3981d60c140a5c4b102950dfe28e837e8827117424f83fd01b217a4209468588a61a146e14f37872e0ef2342c6850de93cd676b86129e6700bc0364f3181c209b2797c4ad06c21112796c19119353cae255849909713ca607e872e9e4f17f472bc4af0c76395a25ac4a309693c1606f8f049e4b115c14a806b0a4e03ec71c86149e4712a406f81369e433adc07d4e459c8a0c7278fc0cb1d411a06340871d0d720c6278cc5931bc53b8625386351dc11cce39a84a70e661952748c4af0b223c6238ac4af1d211a9638a86a49e3b18d425382df0bf2195272cce590832105c6e74f1b8bee185228cc4b10612146278cc30b0cc1378e25880a91bc5102e1fc840a9dbf12a476f4f1782be0942784c6270a261112756c5fd0c451a1e1288ead04a50a4616d85f3052212a406f84571e121a1a738c4a91ce13c5606f80f89e27019c07d408389520b8c0414f11834a2c72756c03d02dd1b5e1b08eac81fb1bcc36b40f581fa106407a4f0f9d6e1ae2207c3fd081d38fe1fe8e3e9e1b1afc18f4f0b8862110c3114dd599de06946ea4f098e6a1ad438b867d063a18540d180fa9e0f0384135819101f53c1631985f31e0539262548e489ddf184c394ceef0e51391e16980df0632391c7324dd99cce) (ReplayFast.packedGroup 6 0x1952508ca1114ee060c5424a6b88fa11ec238812b047a286687382be94272a0457181d51591282e5458a8103062862504ca0b14d629e40c88a0894172a1c505818514252a1e0c1819d150d441e25584b121f3055487c510580a201b2555caab1502071c564510382aa04aa56dca81143243ac56d5101836629da87fcabf153a072c53b50fd823e096287dc1bb150143e623e8471025543de280816ea1eb00e484550f3810206c401c84c702dd43968728a68a1e313dc71250ef8b9608a2876c1051e4543ae27b90e9806605ba873c1df0585439618788aca1c716ec110417b89a605ec00e50e180a2013410250dd813628e2866c4af0962433486e90cb21bf431c42650dda19a12bc258882311fe436e17088e0a1b3145486bc05102f943561928a68a17710ec21e90ba9b970f146e550d388fa11ec7454ae795ce2b22704c5f91c111a4634890c295cb15f457250d1891e3962866c4b1219a433e16d82d905aa2082866c4af0962433447882d3105d433625784b105a20b5c41f48ad895612c40aa480d895e12c440684af0962433440782e11159433625784b105a60b5440f50cb85c60b7c41850c9809242f2863c2dd128142a625684b1215116a62d490c58a0e14aa861c04b21791b3625684af09621b3443582df104d1b3625684af05c20b7448f45cd8b9a1b32473c4ad095e258417188e6901b223c40690c185b6227285fc50f095a12bc2a785b50b3d42f62868172a1770a5c13f50b987c20fdc46350b7848e04ba85ac47d08e204ba854c07d215142ce31386230a5a3a4a858c09b110542be0b990ad8a5642ae37b869aa1530134055426f81c60b8c7f1826ea14f118c03850a589fa15da851c0a91df9162e2c58367079137be24e83970ade0d441db409f813e37ba850c38309ea00d41ab509f89e213e430f5083978232c40eb8d54844f172c1134b19a10632fc64e818d1631420e841818103322c9a841cb4f030633e2590cb21032e062c0d18b0e9643420c0ce81851641426e84d909f1ab5420e8418b12a13f32ec0e98bcaa13b32e40e98bc8a137426c66681c917c9426e0e381cd174d42660dd8c7ca12f425c6578bbd03a634ba84bd089038206ec5d35089a112333284ac2592127031c11c5087a126421c5db81bf1735421e0e29086a1272f7c66481bd1a55424684881c103a632b2848cbbb03762e82847cda11a7206ec66b4e378b6a38da659cd11196606ec6a7508d8066422e27e816e9a670a9c69943db8ffe1f541ed87eaa1132f940de8d2ea10f075c65350858552314a841c191192d41be0a6906ea05b114425a500985e63702052c0a5013e007278fc03d0082104236ec49f1d3919de07185f708a20b8c816846ba01212d2081c10d025d00860108f23027611ac0818101008e1b7406783350ced38fe3708eb71e3d2fce22d840f1c7e175c0658bf2a103115c07c4f6988ae3da283fc10d02593c7e22b8dc51e3e03e25f9c5f717e541f60659078a0f711dc23c82c09da317dc22b8fa9020a1a2c74c86e101963b4283cc5910cc61984217860708ee104475084ff1d4d41de1e783cd0882121c0a5507588b638fa839c2f7065d41c601b803b082141be083812c9c5b06c47088e2c822341640a4814701d20442098ce9f0cc5049e0938479026141b6319864a8b2b197c2ca8660a0d7114c25a4e538c76394a834c107094204aa833c485076d41960898146a0c710c4220838ca0c307ec0a54f498bf23a0a6fec48d1e91043e0878dfca0bf0ba40a3505d81ca3af282dc6130e52193a82cc0e51b81415e083812a9de7175c7794daf85c636ba82ac4850cc13d160748f44a0a70b9c1974eab9f2e12e421784311d553e5e23c847705ee3e5c828c2f70cbd413e0178f889dab129476a4f018bbe3c02826c4990979412e22b80691eb1412605481469e033c04204504785ea198a822c2f5065d3d0608282dd1d33038c74c8f40a08717dc81450418ad61932289c51312dd40ee81d90432082343c0e98bb2a08706cc0e481c7176d41060dd81bd178140ee81d8cb1172e0704651503ba0762e540e68ca6a07f06cc0e581c71a5540f60dd81bf1aa940ee0db81b51735144e16e88748a23144c2888444a073113c22b845313f540de0dd81c71a3140d607080f8a06717cc8144ae795c6190c573440b867e102a818cf291c853cd63168f35094d40be2f985f712593e8e2ef8fa2a05b11a42338dcea057026c6075029889a409e2ef84931f452fce0708ef296e7371476b8f1c95ef2dcc57b80b917e540960868fd881af0d3c06b8e40a0470b94810c22b1dd5407e14d86011cbd40762ef8612a037118c29c83869e7717f432f8f3b0cc53b1614d8ec4a033399c3255017810a0072261c4c30d8540562aa8e2ea027180414d8e4f045618941298251007a13dc0b750118b261712807c609200140362c88660a01711d425b4f13852a3c4a804ced30dd5401e0288f32a00b0cec24550038a0217b2800c5910cc53ffe1758ffd8b22377a725c7251c96370a7fdc29b043e3f227fcc29b1fe93fde14e832a9feb087c7f9c2e706553fc62f386209fdf163c1e44fe985363fa27f6c5df1ebd3fae17a859d0cc53fa63008ead05e2189c32f86630bce143c7534f6980d214847b44fe7835a05dc00e4fd79fae00727f2c29704f1393e218842f05ca393a7f1c6af0d5a))) (q (q (ReplayFast.packedGroup 6 0x433e2b58466a1970b2c63c50bf8ad6191a39ac7351d410e9e1d386468e6b116c39a50bb95c6222285ace23082942a60af824e9e2b3c5475c906a9ddf177c777503d81be3c0a41fc2d705a623c2417d0cf105e20fa80dcdd908cd39a622f8e689d330b5c06f829315b6371438b87211c1a1afc74c4fc781be0a4c7d2c2db1eb63c1c39c873b1d6e393471e80b302753e7616d8e4908da39ba74cc13b01660c7273cc0e101f23a6433e846d1d0239e27afc2c71c8d3d7608282d31dbd3d6e2f982db063a3b7c35a846d0e6537467ae846d1e4535ee16980df21da374471e4d7785f21c8a535c49b08b229aa394c7290c8d346e65b8aa71a290a9e68d8d311af60a9c6ca4d1b9aee34ac1518d1a9aef0aa41528d769eb3348c3078d3a9ea30ce41ff84449db3113476c4d9783be077413f4c1d9aa235642038c1c9847308c6c884071b2d20be169882e9e5304240b2823909b637d278dc3f909221b7a789c5931f753bbe248844d0a420cfc76cced90c2d3b460828fc694af113452b4eab84b2093c2e882389bd702846f547438e821d0c00e4e8985fe4192727c49f021a38de06c812a9be7164c6fd4cef892a0cfc7804cb5835a025a573c49b15cd32767948408964310b425c4ae788b20364750440b8922102a572c0e9018a0072417c2d105aa20ba571c4571e252b6e22b8f5e959f038c7a8470f89e21c3a0bdc16102f52afe16c90ca957700c40364ab58aaa4292553c1b3207911262248df29533115c78d435f88ae3d6219ac33506bd2a563168e7c873f143c71b409f873e027a549c2971c9d2a2e2508f5a950b03ac7d246d7895e1b5a324c4590c9129f60a88eaa82731a3409c4a798c0e180c7538e890cc129de2f98eef1c8529ce12c824f0ba217b2537c337093e29ae06c8410862f0c5c188831318ad29a66c18bcf075a35fa533c453089e1fda531c45d0db91f8e2b585650fc5297e22c84971d392966320848a94af177c5104a41891204aa112cb211482089464e8195164d295617084a7149b109409b4a4b82ce421c0ea909085670acc2454a4591ce0cba3e2c7c507aa0f943e447c58fb60f643e24a4196422cfc65a818319dd28fe19b8339203528f624f8410947703ac13f4a3985264202510c4931f3a1032327c2430575192624b841088cf1924233864e943b0b741468ed09437119c2368e7094231a3c39e865694170d5c1db4a0989f2096247bc8f714122a3c0e38a6e941306d488048f7953a29cc0dd8a8c91cf0b9c33d48ad847e2aaa432c003001a025a413d0ff104e071c0ea8aa6904f29cc0e78a7c8a2708fc289882686b300ec27d8358904f12ac258815514b920362c6858709bd1b361e288f68a271b34289816e8d9b13f42808ae68a2700e401e90b488f722ac238c5df114908fe11f90d5047e077c4568a5914c60704238423f847e2b3a238ca59038606ec50e423fa1ca12bc28984ad047e265c258884d141222b4508423f9412288428982cf21ca11f423d84b1047e11c48668823057e1b3425884ab02aa286a366c23d220d11c628982cf087612ac21e84b104fe0a0411e90f8847f144c16790e5087612ac21e847108560b8436690d304fe0a0449d8283101a08ec11e823f1d42037c49c868500c2282a366c2e3059e12b423e847b219a23dc16081e101362932289ca09059e21942898a2121761b3417082e311ce28441938a3b14711b361678a212176087c25684b11532078c413451390ca144c50486cd1443077454c46cd859e42ec1f086cc942343740f08a588d9b12b425786cd12c12196167847d08f612bc25890d3058207745108865105e28441938a6a90cb11f423d82cf058207740f090d310ca284451c4a2188fa11ec16782c103ba07840f190d3043e28841718865147312b45268a8b156a42c40c68181031e2b6a510c4ad0962209e51c8a21104d28e62588a2115ca20aa510c8651421286e52f826114ad284655a8261151521961938a688a27087c50482cf095a11f423d84ab0962144c86982c103c607840ee8a11143621c45728864943712b425582e3125224642be809b1495284625684af095612c443a89f1125a026c51e826114820c9c51c4513859e12b425784ab0962284443a851313e224b404d90bb03ce077451f4a11843e0b3c25684ab0962284441c887110ca0b7c2be8829217607a40ee8a949423087c16784ad09560b84171896b12b623ac2be809b217607a40f38a4a94130b3c256847d08f612bc25581a70582282410f8ac9054a2844522896f12b60b8c04d88eb1442286a522c47d08f60b3c0d382c11412087c56482a5095e2914524c3f712e52916564847d08f60b3c0d382c11412087c1528a111476286c256809b07ee257251dc2e3043e0b3c0f781e72176239c57288ec943b295450e90f514cd28860f390ba942312b425584b1107620dc1ef8838941311f423d82cf034e0b0421d843d219a203451d827f050208ec52282091412284453b90a9037a28c2504c1bb0386070453e8a2121c642a45044a45834e43ec5428a7714f2061485f8aba9477439423e847b059e069c16081e7143628ec1528ac8947712b42588831013624da50dca450376070c0e08a3b149243d450d4a8784820afa540c16502c60b0a137c5f904dd29e653c8a8f037e2afa53cc1bb03aa2a4a52eca5d14c6071c52a465582b2) (ReplayFast.packedGroup 6 0x43fe26384d50bd943ee2fb90fea0f3054c196502f898e06c27f3c17704fd3f8601787549f9b037c7e64fa3838e336a7a0c6090cc53b462ba8c8e9d8710ac2454df389f213ec20a434d869a295e0a989fd893612f2401c4a91da10d361a683a707da200c14685f7019640a406c886c900720a406589fd1c7621d4316880293fb032c41c86331007036452b886c874f0fb41d3834d0922038c2fb80cb051a40a440180d921023adc7788fff13f9200e2fb80cb051a40a422b80d91e82258a1d3c3ed074d1d9e39486128eab020404b473582c61d9c7f343a7869a12441d38fff069a124406a80d101b20e9c22b80cb092a1d5439a8df3124208ac17282bb100609da6f9c62d14af15ac52b480382c61fdc7f3473590060a5446c43a7819603641d390dd1242398c17a821f05060caa1d3c0d9092a037c22b80cb074e258c2ef8e630e5637cc0348946874f0e9c24a80df08ae3b0c1708df313fa27242ef80690e550e9e24a84570e6a1c0c3198105095227f41d3868921d93b0e38188039cc627f23aac283052e40bc7d189208e6b25bc4b18f070da63ba21a6c49107da0d3439a875510063ffc43a48038c5a03842fb88030bae177c4368e1710323c9442a4803892a200c6e247559072115c3ab87551d8621d440c806705ea41e47f6886c9d873c7439c86e1153237142eb85df103221b42938e1710a91cd61a683ed09221cd47ff828d01c617dc1d18fe105c63b0c31687391ed63adc35685d70bbe09a4111825721f642d624f8e17216943ee57188cc9fc3038c46c84570bee019c7928adb1fda27242eb8e1713f93bc63458fe09ca734bc68c81c7195d388e17a8d988e6b1cd4711896f1d8618b47b587390bae177c37089631532385c7294e2385ea1e743cf845720f2258c7f68067112d1cd67118e090e69388e17a82dd0596366239ac2dd01c60a3422b84950bee0e8c2b582cb221e416c39385d70bbe1aac4fe8269093e385c20a82231c46095a390c32318f90d361f6849107460d3441490fb107212543198721059e0bc477888748e430a5c39088751072125422b83a30596024410f832922021cd2884c49f09151cd653b8bcf0bae177c091873510d91c863909101852a2062778d1091e0d398673391009ca7251c2938896869b0fb4248834d1ca60a5c77887211cc21c0c4e4806900e62d4a730c3a321f60a5c778872101be251c4b78e61222317cc7924ef1852a3984381829521ba2362730c3a321f6225a729c3e9120d1ace24a8e60869b0fb424883a3069a1acc2eb85df1c2e248414b90fb0e42258c38189fc8d67394c35982970e42125406f91111de22b8c33f8e67221d3bc622b896f1de22b8a888c2970e42225c38188d88e430bc430491110cc6361c0f185b70daf34940e18d8c8d67125406f8457095223ac08287030c6624b436b888715c619f433886b30e42107430946d787260e5436b89189ca7037c22b83a321f6221c57186710e42184c2f78e53205d447e316911d8c26200e86a8718869b0fb4248911d223e43746f9845b1c2e39041a68a6f0bca0a5486e80df112e0414381880322421c9c70681350132026c4f8880d1bf5448624a910e9be70a5406f84a9112e0414381863313fa0e9c34481350132026c6f989f0a23f0a54443511d852a0fb41d190fb110d37ae6f583cf2237029c00e4f1b893e3c6a730ce61221d446624f8414a22f0bac6ef511581fa1022889c3630a3529e653c9000a2230bc419543c1885e0f027b7cf6f012d443e3199100845b0424116510d85ea4002885ce67217d442673091009eb33d6469b510785e20cb2880c2cb2081234e06f8ae311a543ee14b82e521f304341158eeb0576093c09785458102151286ec2f1201d42fe2ef90bea1a7087c1974e7995c622123fdc2eb0655151601c80968923151473c82ef09221fec49489c508ae0a3486e82ef125217dc86950dd85de24a42fb814d020e33bc86e89f88ff743ec3fd80d921f143fe2f98930a1f71fec0a681070256127c87cc3f31381437624f812a8ff70bbc72587fa89230fb424889f901b2127c0a6905689230bbc49485f7051a434c17789290bee0a3424884570ffa1ffc0a681270bbe3c046e2833d0e32399c86e8a03217f18b485f50dd829a041c17b8ea920b2051c218844101d201f486e801ca1cf041c6e0814700fa2b9286ec02f0711435673390be9e37116c71f45458a8a39e61f6899e9c0b10bc7c247fb87ca24221d3ce671be2125422685df08120e9c78d45458ff615144158871052e115c24a83a3096a1bbc3708eb710360a5422b8ae300ce109407a86130196175c2ef886f093e1cd22a2c871092a038414684570c1a12d472586ef10de1b8424f8a991c7e116c2a247fb87da1fec13cc29701be381450185f31e0609e44b54e059c7625ac082860905e2037c46a8ae30cfa383409a8099013627bc2ce8665090a0f323fdc929051a17dc06f84570ff612a47028a0305c618b47618e791ed61ce439d85df1d6e3934010835ea1a7032c06c902913f13816494828d0bee037c8698e0512d63ea416e868b0dc23adc3568a9906be09b40c888d4a1a7032c06c8e6313f13816494810d05d618ec16083a321a60ff424f8e05025e18ec08683fd095e127c245855b0742025c838859d085e3efa869c45713f23fb403388d49c0b12bc31d8e050581)) (q (ReplayFast.packedGroup 6 0x38e623484b49c37123c25a4deb8b221b6220cc4191f0537862ce86d89bb30b8c86d4c0597962d140568c0499df399c1a6c495059a410207cc34d004203e24b4c21306391ee61638ee08f5b3a346ec83188d43156c1d0467f9bee122a0edc2db1e0d069e35f80d784260c6a010c7b90526035c010863b021a0c04160809104260b342b581a7063e076c35086ba8ce30c047fe42ab88b23aca06bc7b90526037c7d287b900420aac06b829301be0a8424d821301fa19c42eb87ad0cfe032c51c8eb70d720b3418f467f821a19fc09747ad8bbe249a33fc22b12d200e412b4671859a15ac80d831e81af126c08680d715ce03642eb812f1d320e8c04b807d1bc225a41eb891e85571ee4010810d074619fc3d6829301be3f1c33885df124e0b5c15546719f8e125406f84571d32243433889268cff1ee4010810d07461eb406f8fc70cfe177c1f489c28cff1254115810d05f20afc3158cef21aa19fa677ce3d15c6327603488b8933b0b3486747b988e21ee24b4c3a304560be47b747b987de126c3dc83e912fe0e94478c3d712f1200e1f4897a8f731ee414a83e9113d1ee601083a3021a1eb422b84950f72177c1f489830be6447a3dcc0df12f626742f98f2511491eb606c849b025e1c7622c90711db91b2e2f98f9c8c2f13ec278838681fb0a4c06f87ac804303f42c280210c2e1b2c1f787b88d97185c1498f5f01be1b2c38e85df12ca167410e8fbb090a1b6447487ad8bee0b5c11487998d720c7238ec2931ebe3a642ce8fbb090a1b641f788ec8db3182418386648d97185c1498f5f07de0fa44a4461785263d7c24d8ebb074a185a341c609060e400230bc3e907ae250a010c58500420a4c7af849b12d2185c4b98eef1d76253230bc2931ebe1b2c1498e630196177c7af87ad0f56125406f84570db2253422f83611d3223c42c9822d0d061e6438e83890a3a018430b8e391c791e6619e80351db2147473446d98bbe125406f84570ce30cfc20486d90ce201a471e402185263d7c01087bd0bbe1e623dec29308ae17cc16d8f228f730a4c7af83d712b91b2e1eb89608d070d846f540fd8b0a126c3dc8ebb01f911c624d8eba81fb03f41f48932874b163c36584b681fb1a0c14a8471052a44843938e0d21da0b3c7d4872f01fa125422b87bd193a0fe420483a5100532764bd83e713351ef64528409067e403c479468381be4484397868308ae03ec5718069113d1ee675d849508ae1ee449c89411266177c85f833f19391ee624a80df08ae3d0c890899d13061cbc2ef833f22291dfe24d84b68d5f182418386628d5b06cc66646038c5a18cc4a0426d8bee0a1c309422985261b8475b86ad1532371451c8e3d04d209b42e580c30452386c32a40f988ae03e414986af0f720b3c16982db05ae23ac496877f0f02043431d8e57092a0b0421785ef0c06181c0d782cd0ad6416c26f85df124206a606c81a88d5f1abc07c82930f73037c15546af8d5e03e239dc47722751abe24a82db059e0a4c1a686af021a08ac71d82bf059a18ac2b5864d0e62236435f86b1841a0c7a357c49505a60b3c149913f059a18242b5865f0c56193439886bf063e083444b466f84b213e4539446f8bbe192a155c495059a0aaa1c9c6b708da3ac2155c3190e76392207cc34d01f20a54453413d890e04ba07cc0df069a0e8c07c88f90bee04f449d846f0556268c3168f7707263daa155c10d11f217dc3df87bb0c760c0472b9025058210bc21f86030c0e088c0d784df04d20aac35780cb0d0642021c9c223072511be1a680f911f204f449d810d0f7e1eec16782e3134618ec8128e57058208cc217843f0c0e06bc26f82ab019603647318998855723e42fb849508ae18340d489991fda3c046778061067a25f41c684f7053e380a0d4c5eb1c2904f62fb8495069a1ef43dc80df08ae041431982dd059615ac887905b0e4e1cb42eb85df0bba176470686ab0d621b844cc813d04da0aac54c80d90a1606a470b866f12fa1a6c2938e0e81f30d3424a8457074603e41158e3b134617cc316911d0727175c2ef899901b242d412b40f9869a125449d863301f243b4730868881f30d3449d8703134618cc082849501be115c88787270e5e1cb470686830dc204d407c80fb0132032c2378393072a26442ce83d100d20d844be446f869a24ec08284a908de0fe420e913d0c2618542eb8e1706fa25f239dc6b708da15ac75840218526037c22b84a90be60b6c31684a71ba21ce439d87170cfa39343098e3d01f2177c010436b86d6146a6e8ce0d1d0237428a0c10b091544fe89f893b05b625ba89fc2d305c2268a520c477148144f64cc82d312c544ee244812ea2730a4c7af4a5989b6135c19d8a588a77132c269853a8a0701042814f0381be3c0c44a504582a6411289bc07316193f8e01b87549eef3f8c17182689e47184c38b8e0d1d023ddc7915095a12a094289ac4c7099219027dec49f082a385c6f98fbca267330c69281bb1b0d3b7622c8eb31dba1922898c11d091544be2aa81b0a25b44b417082dd125944b64b782e311d538161758e050971221614a828d11090d361f7834ca25716842ba5129889a3ba2893c28d124d4496086863b05810d36187813306993bb62ef8b0d116701a403388b29d970b947768eca8b9f173c3205123809a01b2880c563191922362fb85f31119) (ReplayFast.packedGroup 6 0x1e4c70d862d1d061bac1678e81223e194c2bd892701b22252493c67f06723b3244ad0750cee0fcc1f089028f27037c2f984510cee16842548e1b06e61bbc75b8e788e6b018c20783530f12103c2f984511c36037c3778eb715c612a403185a109660c3c09983a706e60d4c1728297045a08ac15d82770dca035439a478b835a3bfa3c4c29701b21b921a9c0df1e8619dc2f984b3061e04cc2d083a709520d4c1b988e901b241d41f988e286a7037c2f984b3061e04cc2d083a708a212a470d83730dde3adc3c485f30c5a114470d86eb1d02194c2bd86ef0dc21bb47338e83059e123c06c822d052e128410f878b082a09640af833706a51e2e2eb86470c22157c28e85c086a712847518415085e10c41a9827f02ee3f5a3c4c0df15c617cc781437388a2386c37786e10dda37c437585df0c22184c14a83728cff0ff425683970b1619fa3b3c4ad1df51b9611584a10206093c129809521ed1b5e36b8d868d0b3ec409a4449872e3c4a207c40f01be12cc187813300c616841d384510f26112448b83f3051a392c70d89b30ece2782224c40f0f26114470d86ed1be2225406f86ef1d6e2b8c0318685089241d41f988b88893114470d84491c961b92224c10d09421e243c5892708920cf41f0891f113b12b41cb858b1bb615bc2b68e76912b123c22880cb01b23c5477491268f2708b414b840f01be12cc187813300c616841d382ed0f26408c1158d77057605840bb81ad112a1f9c77f90f8912b114470d86ef1d6e2b8c3b6801d012a0354081479380c6103c06f84b3061e04cc2d083a708a21a1470d86ef1d6e2b8c461468580c6103c06f84511c361bac3778e0d1d6e2b8c3428135020a2272342c09901363ebc465440f8d0a12cc187813300c616841d3840e8ecf3c6c377440f81be11442c882f5043e400488b832b0bde0a0c5f9840f0f2a1e4c78a907d0ecd103e22883f31c361bbc3708eb70c262b8c2eb85df112a103c4484bf381be11440828bf31c3639c437782dd11033adc571888097e7041406f8451208e386c73886eb0dde0b747068eb7026a2b8c8584685a1ba018e259830f02660fdc1d3806322364524342867701be114470d86ef1d6e42ea342c0df12620fcc14689cd17e627fc342806711b9446e06f83f700c6114470d86ef1d6e446c3818ae31fca226288dc4511c361bbc75b80df15c62372779c39722a1234e83a840f01963bca372c6ef1d6e234a34dc3b1079119e6050911a8a3f361c284cd8d03aa330a1fdc4a1090e046c1df43f182f2081a1b9c48f08a20fe477484490db600ac272850906e60cd6295834104d71b1437f41018cda1b92031c4511c361bbc3709159061e12cc099916700c637141fb83a71c76244a031d16708a2386c3778eb701be2b8c18784b30266458c8ac82eb204a088c03185d708a2386c3778eb701be2b8c71d916901b2385c1f8887e80c7177c06f84511c361bbc75b86e10dd61aac70684a907e617dc1468a9906be09ac78a86550a3e018c03286970d3619e406783fb02021b6c09a809b066945a62ef84511c361bbc75b80df1cf1459e2288e1b0dde1b848ac810d0c7612bc250916722d645a46e283f712460ff4245839712370f8448d5169a2b218ec8b584511c361bbc75b80df15c612bc2eb83f722d2233a8b5d16708a2386c3778eb701be2b8c370872507ee22228a7c49f229d45a6250810d07fa453c06c83af0829459e71d9158a2cb1c1413f515981be45641878451096604cc70d86ef1d6e2b8c1fb9163874e22fa116c0d1045945661fb9158a2c30f4421f8662a2bf036420a515987c20fcc8ac895d129245762ce915aa2b311440829159072e16741e6809901be3d2e7a58e1aa2b311448ac8e1aa2b70e5c7dd5159820a1bbc75b86eb1c1a037c57181350136231a8abc3010b29455624283bc8cff37bc33f5153872e162c2568361073a39dc2b783491bb539de26f8df71ced4546250834720ea047c1dc50479fde10fc2c790469fdf0e5c7f7514f81b2040a8a6c13d0771452e297838aa293244c33b89e8a28f0a541468880846b08d40644f75822a3dd400e4e7385f239ca540c10d1501431e6ec90c711fd45160df8c4a8df31be434d50c185a643028a1c0f911793f067e086bca27f2c3461f8183188d44f607182d702751a4e349816aa27705940b08280907f0b6c41f512985a60b6c4a6431586220c5462c5121862e31d288fc16502c60aea88ece3b121d44560dd8c52a21f11dc32f50db835a082274ec4fb09f23a7286ac4fb0ae5433e83a824b081d42fe16e8e70a16b133c2b946d39e0e1b4c7595081890e04b282dc4d90ae5374e06f8dd302694106165864c8bcb137c2f28f789ce3123c73843a98be618b41d4476791ca392c4a843a99e020ea43b34f15891e3c5280ec04d0039403e226901c9f6f3edc1dc4ffd89263e962ef8e8c9f3b0c046ef4e37893e38da7c1c4511c360a4c7b7cedd0de93c8e1668ed184260c7a2b1c5631da13c361668c7c9ddf087418d40d7859a035a76ec2cd04263c321d0c49b1dc501fe03f83a08d1b032c81441378d1a04da1d2c3a50b1e11d423b83c9087e197236cce950db138e63758e391b9d3b662288e1a9d67124c8944eb18866122a74cc4931d1939a618090249cc30a4c7234b2189322c84766435186a2297a726c4df0ada38f61cc81af0ab9)))) (q (q (ReplayFast.packedGroup 6 0x2576083814692b325644ae81c703922f7a4aec959178a074c841495983aa075c0e58bc08837106c4ac8b9703b2420a4acc1cf2009106e65b8ba1039a33220c9c41b032e064c637441b98be066c62b43c788360f1c36f49278b8a170c48fc4f10a81242e24d81530971226e0a78dc091230dec1a0483f85a23b9a36cc92704a5149676b8a9486973a9c36c40a1814212cc0998155069617f47f58524905f043479447f1907e20ba387c4630e1d102e225840a8fdb0a3471f47a588ae3f421bac0e106e91cae2268fec8e0b113c395452581420d2c09984b302aa1284292870507c2118c2fe82f50cc6197c242863707ee1fbc3f68e950692427c1db47058a4a0f841fb83f313711a1686a83b88a4b04cc259815501420d2c246c5fd22190d2e22980df0696041424685251bce02647a546579c1a1bac70d45259e0614941f08eb08a4b3c0c0508133096605541f087f30fe20bd48068591043e400431c85c30ade3a7a246c0a1026612cc0aa8f03091a411c44d448d87c20fcc4dd434b8142020c781834b22ba0f844af434b81063c0c1f9894a8143149424680a10696434408280df08260fdc4ff8dc30dd6383409a80990136379c4fa434b891a028486883f707e62732050c48d0a4a020c3428a49121604cc25981550106128423583f711221e943d188ed12ca0e5c6f3915b053618046e1857b0dd6195c16780a103fe09fc38280950695242e0418ef311230fdc1f0895c8d0b1234041868490f7019c448468587ee0fcc4a4448d891a1bac7d8448d8a4a04cc25981551c1a12342f2810501be1a147d4810501be43b409a82cf0136247c10f829b065512364e785250106242c224848d1b860f844ac448d826612cc0aa80df091a3b4c1f08960891b114c3778eb70dda37c42468283053603ec033887a891b118c29c8e5f0c4210fc30085d7070e1234474490b810604cc25981550a4a0fcc4854a55885a3dfa4e7c4130a49242e4a68ed3121525d614d8fc892173fec47145e5820a3a04706863514a9149624785250dd641aa292cf031216020c2f283e120fa38342928de7013242c41fb89708a4b3c0c25990391c361bb4733848f0a4a39641b98a0692173c0c04185e507c241f4779889b87e60fdc4e545259c1a242c4b890a900e6150c292889a8bcb020c7819117072e1794789848f096640e425a86eb1c1a0fcc485c9cf1f42252a2f2cf030106445c779890b026612cc0aa85e5095a0ff4250848914b20a5c11680d90f2604bc0498095003a0da41ce85cf0c82174c12945e59bde0ff41cb858b09421d9c08c811b07720ef419b856d052e1e4c2f2490b92ea04141f9890b1b9a273a88bc0831e060f8483e50f7813642c608280df026942a6034894aa0fb257c86889f692eb23bc23589748ca7038c32950418b3a293271cc58f1c71376e16d862d1bb6386c20b84a717e61cf26edc2db1bb5128e25180d6a0471ad406b501985ae035a7dfc56f0b8d29361808fbe8e6711b480c86b68cb31ccc35a46579c1a3a0432b865908da2932802c1d1173514962928b6a8a6314c43134eb99d7203da78accc3064e32ea777c33b066e0efa758c3f713e5237603488b68f130b3477746e59d36386a246c33d0919020e041845301be04cc259815505d638ec31d8e551e06403470d86ef1d6e0fdc49788db0a6f019c29b46538bf2373a2cdc5390715165e2298f14810704cc25981551fca3ec409984b302aa3c0c25086e50f120a743778eb70dd63a0470682e7223e043406f845307c20fdc1f98083126223747588537851203ea041c3f307ee020c1a98785121212b41cb862d08c6456c2bd859b0b2e194c73b8e930bde14dc3124eb180c2019c465876d117212b41cb846322b60d842cd8597071e14dc73b47898dd61e243778eb701be114c03380fb05120fdc49747899d023834445808311bd1b963728eb089ff13fc1db46e5826612cc0aa82e5021a08ac15f863d05760a5c13b822d223e087c0bb81ad1fee1b943c480d5003a132c2f68686a00718b404d8ace9d6304cc25981551e063ac27ebc0df02753ac67588fb188a6386a758c21f05ce3fdc3758e0d1d023ac42c98fb101060f844fb4eb1843e0b9c7fb911f09423f5c75884851d9a162c19c8df70ade0edc27a85c09faf087c1738ff7021a128471c8eb09f630f8448e4eb187c227dc48e846b891e114c2354e39895a0e5c7588ecc87e30be41f882369437286c06f84510be6374471c4faf888209fa7aec0d5025d3d5e1098efa9dff14d477f4f1b88620a02781c1330966018c0aa4eff8a5e137a77dc28705ae0c72046c39b01193ba61ff90049d47070468c464b859a192a73cc0df05263d726edc6f517e71afc06b4a3988a23d5a493d003049d246e1f08978912b0fcc1fb897e9127369469681b91ab10fee1fd812e910305dc6bb479382ca42a239ac397079919de06f8a38891b1234204440f8806100411c43a7872e3ac41e843738c661594820435387ee246a031c40f00c60d4c06f8f4309660c3c09985a1074e11441b98e1b0dde3adc571889286e712cc18781330b420e9c33b85f30e6a0b9406f84b3061e04cc1d3845109520a5c87c80cb06e60a5478a437386e622ea39ac67705ca0a5c06c90f88cef037c33b84511c36220437743538942103c2f984b3061e04cc03185a1074e11441a9810d0e6a) (q (ReplayFast.packedGroup 6 0x109a00bc011002e02ac10242bd857a0b122aec4770ab9411e622819b185d3efe849823904b2001c0b74891804a22427c2c5351f7d374e009801b01de3d42628cee7164919fe229853781c214da24ec49d0cfd312e10f90528cab13cc2f684d10a81173e03381051ba5102e034840a875f13c42da857284ab173c32085d304a9011e01d83af1ee500060ad807b008e0002274c19109d1159e017912289d3142c1bd802509d23ac432a8567215930c661881c318f930c67c28c310abe2e0c7138c510c86312a816c04f00d93fb60c2850b009642ba1c1c38300e5312606190ee970731245c48b8303862e3a7eecc31187a070c61b4fbba0923e160ea91449f03142c0b94f5b848e049a797c5bb0ae9385e62681c118ed31266248c4f038231e2624c1d9208d245e48b89d993b231240e681b7189531265c481b51705276648b8c49170a070462c495989aa15da48bc863122e45b40da895893670dbc037491790c6312461881c71895218e87a8863122e313c0da8c78922f073c0dc8c4a90c7312463081c318b108a62fb822887233ecc1c847ed861e245c786814f0fda218a48bc9e51db227644f0891707e626ca4ecc6ef1d6e263c370829311862b8c212900e922f036437786e1131e12cc70b85d71b8a292448b85ef13b2373e0aa8f0c93b3116c1fe80eb1e5e0f844ec47ed81be0a4c4618f231e1e2b8a20fc0e10fd9107620f841d1b9d1cde22f900b1f75108639b86890c6a10847324f3588c63e02741c41701f538567b2806f005e04a26fec5fd1ca2187a498c287107d24be22689298bbe17cc79a492385ae0b7449e49139fba40b2484c5df1bf923ee2fe8f8491db17f47c34889a0aa4582415cdc103d6050a3ccc0df05263d6a3c2c0d91c29069e1498f2281ef222407b88fb059a069a33aceb70f31069e07b88fb0432069c476867512520a3c033831f0d723adc07a80cb0f0a248c22780fb0742037c0a7882a8f0b03dc47d8219051e0884209829f1a8d19d607b88fb04323ec437a86bf051e0c7a0d3c0f711f60b2433a81a705a620ac0a78929091e114c25a86f50d7e2224358c28f0d61069e33a80f711f60b243c2814f1252123c22984b5034e1bd23c2c82b020a03dc47d82c901be084c09b467581ee3c3447d43538cea1af207bc783105603dc167835312621e14347873d121224a425d8f07125d1e167d08784921303dc1678783105639c4082878585ce23b21a9c2f501ef1e1448980f71252054c79f8fed121103de3c1882b01be114c70d86ef1d6e03dc85d892e81ef03dc1a989308f0b1e0c415917301ee24c418784b3092224bc1a9c5fd0cc616741a940f78f0620ac07b8153125202848bb40f78ca21e0c41580df01ee24a425d892f01f243ec4898f3f12123c9444440f78f0620ac06f8453091e386c72c86ef11da3adc1f68913094203dc771435389760d4c49447838f0a1e0c1798e83125205346e091791e8a03548349176a2f30bcc0a6895d1d0601f483784a1125245de1f6891281ef032c07b806711113a0e08387830f0a0bcc7415175820e0ba47415173925212ec07c892ea2e3118c1c7516f82ca058413b489189ca2242855c1130c760c0c1604381887210b422084330a220e0429f417382e642ac294516d989231640dd8c32a2d73c0c07c43a7895a12841d34665861602a4332848509120f44220814a9e830bc419581e91e8137fe70885551bfe06c2736c2871cd945a60b281630589459e0838a84a2c7262c42480f913494576109820f042e22a28accb85015a2c0a8a8c18502d542d603f848a9cff131485a420582c2058c1024ca785f639fa553cca7207e2a9c6874ca7996233240dc8ca6a293361c66681811a0944860038238a0bf36ac3078da09dcf06640c68c9a82a3054482f4e8382a2126c8904ae588a63a0a0a2c113028a257406a8ee715ca04b4042907aa26f0ba40a6832ca24f1b9439750d385e6434a7cbc2f7029a041c7cb9121825641bc88dc0d51dcd445e7a984dea22b053c73a510d88c2439e24d814f0971394672886371f553f0624784531f824012858cf031e1942a6075889aa1230bfc15f4fd1860a3f42843c2851cd942162f982931cdd420e6d38ccd20fb06fc6974fdb8ade137a750c5e709e2188218bc3331fb50c568908317062a31aa6f9c2e703611a662fe86628ccf37cc20a8ea10766116c1aa435789ea0d5a2f0c4070cce1a642f05061987e445463e504998f206ec6275047838a312a02dc05d02fa016c222469183aa31820b5c69102d531964be83dd13212fee6328bfb015e2e42613c00d000a01b25cad087212207640e18b94805300a40168c26a0730e140395035800a05ba806c48902954016142883e9ff70a1481a4ecf88aa3b3a7f6c069226d3fae17990489fa303ac0548e5b820e052a205ce5b08151cce23487329eef17e47bb4c69990642146344fc98306065467a4f7f96c20dec6ce4f4b86c60e32794c0190016025a4b0c0170012025a0c9c19312c13c4e18181131f0a377c22190609de716ac2d38d6a9dcf047c8734ed789c6142c1be85ad0a553ac627286551d4f0d0474fc6c50d2d256661b81b31895106e4ac841a9baf044c31d8dd71d4938fe0838e369bdf15640d84de78962041c7744dcd884a19625cbc5df0f79292622b82930c25273e230877e92c330cc61a81a11875) (ReplayFast.packedGroup 6 0x116c53744218c92093452f43d988b229ba17bc0dd09363aec1ee87b081ff0f1c07f42c580da0e2207fc2c50bfa0f6407f82a101ba002c26d801b00261efc21082f720a21a64244865b047201b43c084d300261da40be806716562d8c1318b468cb70a6c7ea44218bfa12bc21083dd0faa407c252c3e30ffd10866e9846307ba1f52162c2c5078f0f8406e439585de1e0a162c3d9084203fc3df829d01ba0f1c162814d05e60cb2162c3d901fe1efc06e800b0032004c055875701360b143c083e30ffe407c03783950fa9108624984130fed0f1e1f08804858b17e406f82e1020a18d42528fa10d121a3c39e865b078e104c53382c50fed10765258b9487b303fc1ec84bb221a1d1a1ecc0dd07ae04cc07f80dd00160064009809b0156107425d8f3d00de0f6220ec4bb0f650f663d8839580d22bea0d3c6410936379a07fc1a707b21cbc16a80ff072a0a3c20e81051ce21da220ec395051e1cfa1cac2d5059218cc7af83191cde1d5c35e84170dc903fe1ff82a1034e12ac06e849b14b203fc1ec872f059218cc252800b00261d8c1ca8495083a1cfc036806716c1107616a8421083a1b7a3b1c3d90e861d3c7af828f0ec51d0e2308ddc8e5f1d747af828f0ed90f6626d81a70542135c32080dd1bce126c25083d907b720141ea87e687b303740d384db0542135c3208de7093e126c25082c90c660cdc16a83d90fee1f8484387812176118c3ea833f060a36421ecc2d509b60a8426b86411bce127c24d8a6709420b2470d86f50d7e0c6414783d70ec5069e0d383d901ba006400980ab059240aa1ecc1a707b2273c3ab43d98bfa0f64229848f1c361bb47338e8d0bae0a6478585fd07b20cdc24784531c361bb47338e8d0bae298c3a982990dde3adc257800b00263d44231874d0e7e429c147806b169a101c07a43d98016006c00c801301de28fc1ec87431f821d5a1ecc2c905a604147238e71050a1e020d3c4d709960fac2b983d9221a03740d383eb0eca1cbc74d83db1b861e021edc44f0bfa42bc2318e1b07b51d9624982c90c6619343f18751866e0cec25083b687d717f403a43d981ba069c142910d1f82124c2fe883f0d6e399c1b980750ffd069e88681a70fee17f47e0877d215e118c1ec87cc834f117453740dd8eca1fd40d3877b0fe612ac23085fd1dea1e5c51f80dd07d61ed419b90e70ea2374c73286891cce29ac14c87e91d5a175c74c477b8eca1fd40d383eb0f6a0cdc14987db0ea21f243cb814f22ce1dec2fb8a6b1d951f263b287f50f92069a3edc3eb0f6a0a4c3b287f5034e3d7c3cb87c98c761f16255849b021a3ba23b2c1a707d61ed43b287c50fd21f24393872d0e623a0437086bf152a3eec3bd87f30c021184857875105b625a23e4c3eb0f6a0b343e287e90926390c2ef87f3034e118419b800b0026126c75d8ddd0f9201bc3ed8069067e2d9a3e2c33714d6069a3b2c3eb0f6a0a3c3b241a787d61ed426b84db0fd6114c79487f51c361bac3778e810dc22a543bd81a70fd2286c3a88fbb0fe6180465390af0c82118c6f384a10f893eee14985f3201d286e79487f507d61ed43f584531c361bac7408a950ef60b6c2f28a1b0f2e1fcc115829905f235dc15d87651f0f0774166828f041a351a0d3cf290fea0fac3da87eb034e1d4416d8a1b08261fca0d3c3eb0f6a439479487f50fd6114c70d86eb1d022a543bd86f50d7e03ac7c381a70fe53e1e22e86011ea13d0e16390849e533d0c1f587b51e521fcc14987eb08a60cdc2478e1b0dda1bd473386bf1f0e1e5c41f8e8d0ef6175c2ef870d0fd211dc8af4f878c76149c24f87e91c9638ec3bd4f439e521fcc3f583eb0f6a42c43a84f298fd63d0c79487970c7617f4257810d1dd2128471d8dd308c61f127a1c7eb1e5223b43cb4f298bfa0fac3da8f290ea23f043bd90af08c60fcc3e44f2987d61ed408282d31ce13bd671d8f871ba53b2e3f48e3fa01e177c38c8e671d31149e25881131dd10ea62ef848f08a20ea21f5c5270fd60fac3f990ad1c7e393c29387eb07d61fcc8568e3f021a3b2c0658127025612847944ecb87d61fcc3f485270fd6242622889089c7f0fac3f98ecb0ef617dc1468f430ea2053471f87e90d1a3bd27a1cecb0ef61e5c16e81050a4e39c43f54ef587d6136c26585ed1d96006c11c800b16d305bc12b452787d61fcc19b8a6b0fd2177c26d84cb0bda126c0a9800b09a6004c7c987c90eca1504038852700d62da2765cecb0fd60a5c3cb83eb0fe60bbc856875101be3d0c88387f49d971e5c17787511dea0fac3f982f10e061fd251fc4ab08c23d421f5c4130fd212ec3f5829d07d61e5c72a87f5147e1d44742877b1d96020c8774a3f87d61e5c14e91368fdf3eec7ee43eb89761fac14e83ff054243ec3a884b1029a041c8a28a5909421f6c3e283eb147e1fba8a2c2f7065943ee25d87eb020a43ec85f877aa1f712ec3f590d10fea0a74178832d014243be1f687daa1771804857c4b101d63d42856c063029a1d424b9c2d312e5424e7158c6ca0ab12840964aeb807a05ba057c0af15d53d262298f488d0f3c5c343505388620bcc44d4f7581c23dd2114c2290d713c3e7878ece9eeb01a422a82850ceb19d407d4a8195023dd2824c29516a519de06586769deb054c77a46c181c21b02744c0a91d113b0614b8eca884f115476042c587f2))) (q (q (ReplayFast.packedGroup 6 0x128424f86c8827732fc0c88c9881ff13b42f040dd81ba03fc6ea81a1033e2c9a07fc0dd164633ac0d18cf881bb037407f818903162d3a07fc0dd167206446a440dd830e063c0c68b3e81372d4c0c18cc280e310dc24540638b3a199200dc30b0b3a02a4444401384da006c0a8813301fe183406e84db0032132c0098071058a04ec25080ab00c6201406f85f301360cdc1ee87d511a617b41d48c14866f0a543b442c581fe0544031807102a21db407f407181fe183426d84cb07b217b40a98071192509b60a8813301fe183406e84db0032132c00983c704da1efc1ec85ed0f6e177c055873e84db0f1c00d815101fe09b407c87e102763f1c402426d80361f1431d815101fe037419b800b0672004c1ee8fc7058a1f6200dc01b078e054407f80dd0f3e03e43ca8f3d07ba1e420d3c45f1215054607f801b04da115c1e3879f02a2041c24d814f09a61e3c14981a7150a0f643b9879b0bee39ec81341a7803609b40a883c7034e1e7a269c15100360f1c136879f0936041c25883ff14fa2962136c3c702a203fc269826d029a0bbc75e8781086217dc1468a6f0fee1a341e384d301fe0544136814d1d7a10c453787f705de1e0483487e10a422014292c28d092617dc807910b0e3114860a682e90226051c75f8dd684db134c1e3815101fe115c3df82930a421e042fb853b04da1fdc2ef900f0e2e1c647408e67152a201409d899d0fc109b619b849f082a149c2eb863b04da1494402453b8f0217dc3df8293019640a429d452181fe0f1c26987bf0526054407582fb1dfa14840658e630a7703643fb45218a4229bc217822b057607cc14045218c1a002c26d84cb0bda08ac5b444d382a20a9c0a8814f1d5e0542257c5f701c21b6a252c241048610521efc2fb1d150f6e78990aa82a3054406e83e10ead09d611582970db105461ec81510e8e03fc00d87450ea6177c24987c50c5618ec3ae85f30526403c38c8e670c95054600d874501fe0f6424d81530ea63b8c702844d01961d7436985f3059e409c141832c81ff054424d81511e9e03fa0a8c3c700361e7c0a8880506020f1c00d879f01fe054447d880482a30f1c06e84a5078e09d43df801b0f3e0b9c07f83c704ea1efc00d879f02a21d5c06e8019002602ac04d800b00263fe43c0806d0ed20b8c0338af884eb0f1c0a8801b0f3e03fc06e827504560a6417c8d7705763e1c3b442758eae400c3c0415182a20f1c13a801b0f3e03fc47688050c5a329c3c08329859a421a13ad10d01fd054607f910d078e1efc0a683c701ba0f8c86987fe827718ec257833b07fe04347e540ff81fe006c3d480dd021a04ec13a8099013605443ad427580361ea409d82e701fe1f1431d880902a6043476087870032004c13a80ab1b820a9e21890e684eb05443ad82e317ed04ee07f801b0f5203743e187c50c7620241ec87f9089e126c086813b0eb6053c7638787050a1b0209dc09b01be0b6c09d8e0d204503fe15380dc8037006c07f80dd04ea0a9e1f0880084eb09d40a9849b003603fc06e8ebb209a1b943eb401b84ea295c1ed801b04ea0ca43818805054e04cc06e8019002602ac04d82f518210f6e00d83db01b90ca600d80dd06521d8c3ff83db9db21bac70690f687530cdc2ef915f0fed0ca613a80ff07b2136c26585ed065201c61ec81530936002c0098f9300e23bb2194c27502a60b2c63d42a785ba43743c0401b803609d407f82cb06521d5c0a9904d054e1d3a194c633066e37b42eb85df0dbd0a9e19b800b09b6132c009864d07b21d3403787530bda0cfc03485df16c9006e00d827501ba0a9c10f814d20e60534177810709620a841ff8a59093e128422b82f306520a0c1ed83a90f021fdc16f892887530f7c16f877d07521de21efc92907aa1f7a17bc14d21a50a9e13a905321cd006e13a82a107fe006c255849b054e29f43b242a781fe09d400d83d909b6132c3ac87530bda177c153874d0a7614846dc42a782a60bda00dc0dd00361d5c1ef8758803703fc26584d30a7a09d400d82a71d520cdc005801300da418c3a88e0a854f135c2658572803709d417782a10036136c11c814d020e12c426b83ff0996296425085710c92257419781e10fc60a9a324c2f304e90bde79f874f0eb2135c26d84cb07b217b42b887530bbe440213ac3c70cb6193436e827508b61fdc17b86490526124c7d28edd0e6109d617b86490526037400c80130f7220142578609215e3d443ab815501560b4c04d8bf504ea2fda36ec6490cb60bdc1e3864d0f020a4c22b85f7066e24c435c86e104da403c2eb87f708b61b72326c33700160ce400982c588be0b12324c0ff05ee1934400865b0c921fe46e186f50d7e0b24768828f0ed5193617b80ff0cb6037432487f90926193439387311c1a1afc74b875b029e3e4480287868c9b126c1648633066e0cec326855f076e1cba3b6c0f90fc11d960838a588ec70f8c06e465b81ba0f7432d473f81363052397c3d70fc91b961e987e48cb7196c17b80ff0fae1b9489c874c8dcb03fc3eb814f1f221ddc16886e50616320a372c49b1bce18ac3ec82c71cd9196e17b865b0faa03fc3eb82c90c660cdc6f685d70bbe1a243e646df8d121d4a35ec0eb1cb51a3e6978d5b0372369a344c0d92231196e1ee80dc85ef0bdc1e387be8b9f115c14a85ce834f135c26d81a68c93) (ReplayFast.packedGroup 6 0xb4c09b42bd9bee0af426f47679f8a04543b3489b861a1fc46cc47e385b21f8a444c07316c121f60338c9c90bb019c14780fa905f044c17f91691f6920566fb9116901317fc75a8df71ea5201630082990c492006142828f110d1ffe29685c48ff338ac2b947f78b263b323faceb521651fce16c82d511d51fae0eb8b888fd338244b547e787760ef41a48f7a8ea712643a947e583c234ba206d03108191f7e10e821911b51e1e24c8f36829318241848a3a80c70c2c031905900261e1a031c30b00c602a422181488fbb1f74752478f8f1e356a331c6630cc2110c80647dd8606110c7b346819882317c0c88b028c0b351c6a7826119d90d4e14286811ff50c7e1478067063e0d4c060427b8c0a09ea3c5c485090e0afa3aeca9301ed1bc66ad83251b31195e16e8e228bf311dc24283b887a302e462b43738ada3f6a148c4f70a0218920a2c3d1002503f63f3829113c205144a8837310ba0bbc48782df0bf203f457289da86e705144a8829113c203f486889da828b195c07e89db0eba277c1b987df0fba1bc442e82e91cea417475e9065121e0fcc4d58ed90dde1b8475b81451f662a641af81270a3a018401d90628ebb1d7432bc98701fa276c1b9865710ba39d4487829113c20b647a4475d853a0dcc378875d10b91bc614889e101fa276c378846b121d1bc6760837381fa276c3ef87dd06e61f944c3814d10ba3c0c3c543738522278448785f901fa276c3f28987029a21741718ae485231fa442e8291130e0dcc4a880fd13b639544ef848f20d61bbc75b86e10dd61aac22882eb204a38ec111890f0bee2a6437888ba86e71fac4ef87e910ba0a444c3829d01fa276c24781050fbe1f74738906b059e1bb479d8e6706e51fae07e89db091e1fa442e8291130e3b6437586ed1c1a399c7d4890f21ba0dce1b989dc8fd31f944c387df0fba3e5a3f3c7e5130d069e24d814f097903f607e885d029e03f442e8f951356041c24d90e7086201a40a18b0d009a385207ec8bb034e277407e89870976277c0a980670a46242c58690391911069e0d389d101fa261c1d289e10fd226ac3f380df0be63c9445d47e9834e27442c98736834f03f44c383dd034e26aa3f3c4bb13bd1f9632b885d0fca278400d89d10fd2195c42e87e513c20c2c153c2a71135195e3f3829181fa276c229865701fa276c85889df1d2e1faa07ec0fd139e277a07ec29101fa27723f5cf2712a10a463f586710522278207ec21d0f3239e44f0895101fa44723f5d13912a10a4614888ba8fcf27843f2c7e705b20b6c3f2890f10ba274476387e987c2276a3f3c62d1176109616680d7051e019c212478b93be1da617c8299045a1da487c878b1d1d1f9616a82d905b6254448790a310b91f8e73e82851c89109673786b9084a105c79047e18fc21f8c66381d9173d1f8e0ea81d717b91f865f48cd503a6367a3edc18516451f6607c881a8ecf12643b347d782a641323eacf2d162d1f360c28cf68f932d84666819d1b411f165f28da70f6f071469747958f2a05fc0c187b6858711e416147c39aea337c0ca8b708f7f1efc3e181c703922f8a3e1d09d1ab11efe6658cb9039a2e923dbcb3b03762cb23dac78f1ab63a8c5e5478f8f1e34bc0e68bbc8d5b394c3da86ad1ab51ed681b81b519751ece19c833b0792004a3d8caa70f621ecc0da81cf19591ece65b81c319451ec6553903f03aa346a3d4c7a90f622efc0e78bd48f6307640e68d4a8f53351c5e781d11b051e7e1188e308f37163429785c48f2f02046f947958f2a338c0d98cec8f2b071c0dd8ce08f23164c009880c8f1f06dc0da8be48d431a8454e8a2903822a32350c6a1151e073451246a1836e06d4518468d8d1a1e3c3c881b70d411e463c78d2b039a2eea3c7c1cf03a206e45db47879f6604423c1cc31189d1e063008f0b04fd1df6300827e8a2314442a0477b9bde122a3bcc4c51ec5181e08682c08b3316643038a4c8eef1ddc8238c428eef1ddc637818118751dde0c2818f18691dce03488108edb093c755812b001e20ba3b5c3f707da22fa3b4c22b02ee09da3b2c28f0c711d8e07583051f691d76174832c8a430c0c29046398c7221f414688aa8c730a14149888a826318dc31c8e9502610aa66cc82a91af11d6e0b0816304050aa61548d2e82e7142c27381728eaf1d5c5924759820a42fa3abc7571a011a1634285748eaf067464d4753872e3df479b474f85fe3ed23a6c5550aed1d1e44188cb05c620523a2ca5115be101c56846a58c862b6234fc69f0d4a312239fc26b0a551cbe27381850a1614aa38ec36f00e51be60c1816a89a70dec26946e5890611cc09743ff805e0ffc201807d20391b7e36f8a7b038629b236fc1d503762a4236eca4f01e6283a36dc4291d851b2628690c30d831be42c046a1836a2f7a346c68d0d422ecc0e18bc08d4307640e28d0e8d1b2f1468a81c11aa9199629d898e8cb70fcc1fb89ae8c9b0ff4884464b9a1636e40c88b708c9325f44c08f03108117862508fb68a7b0fbc1fb89ac8a771fb44f5452787d225fa159c2b5056514860898fd886870dec1a144db8c76455a269c0251d610f6624983d8858b13bc16243af8a9e0eba1f8c08b0d41081610283f0892f11dc8aa43d9889a3c021e3c0e31eed0ea63058e72868b125c38e433785b63762162c02d068909b60bc827e82a3)) (q (ReplayFast.packedGroup 6 0x369c6ad82f70d1d15fe338849b1d7601cc5b0810d158a2b24105821f0afe16ec71589cf034e36841be864f214a1f22327c8b7102222e43cc889e8aff126c75d807316c204346d386630d9634140f281dd057634bc2bf8e130c9e36742108dab1166101c3a5c24118491b2e0c18191031a33346d08d8721e242da331c6631a5e06fc0e28ccd17ca43c47098da11efe15ac45746638b4207740f081e30ca734146078da90bdf15242ca43a5949229321aeca5f17c90bde0e581d1199a2f9401c8cb485df36745b08d0509d23682171c1cb1ab50b7e0f1907c8283050400b82df05f63bf4177874b0e42078474742df947e050400b82f70e960bfc3d68f191b3219c416f82d912220f5c48c42df93ca0f5c4f84141802e28fc51886710282356c1738d9905be3f94171431f805e04ba171c31f0f5a14e46d080b7181e0e94171835d110d0e9646c835d80ce065c5b08ccd067f00cc891431f8bde0b8c32942df8282356c10788188283087c51840ff9312266419f897c80eb0c2c2c88662802f005c1d2801706ba01d407f83051b320bdc075810702961d2c04c81411ab6086446c82d5112d050610582df05aa254c0a0889685bf279446c814181220c7a07fc075002e0d7407f8d5b042603fc6ad82f7134624ec47c82df0d9636640a08c0e8d9702cc63e814d134624ec47c8f1d0e723adc1af89a1082626642278537114d03fe10f80ff03d63664365874a81ff087c607874b0d9621144008d991b0e079468280ff0f5b01cc5b0877380ce299a07fc60d0b420dbc29c8da10d9233347098249048e08ec6ce8dab184a35e42e580fe8e972624453806701222d845f28741984e3b6a0a0c14118f901d61ae8683002e0d7403a83eb08863aa442283eb11f22684146882887cf36744858be486bb005c1ae83a5829e31f21aec3a5002e0d7400d83e7133e25ac50182d51b320c144b58a030c6a267c84380f687cf0f9c7e8874087cf0f9c535474180360d743a086cb1b32378c0f6821d1ab50f9e1f3853c8e830fbc4c446cb8fe625bc168892c874b0e94246c9e307ae27ba1d2c3ef14d90d760a68c7c8273060c68240179496123451889cf1462005c1ae83a509363aec365813914c626c41eb89ba82731d041f48957027225523a0cebb129644a409cc10502711b2e06f80f905261b2c29d41399d76164c25b842d079e026409c80bf017a2d848278be4874b126c75d897486bb126c75d831b80e608a45b040178d06005a114c0670ee5005e00b889b1522213200bca3109363aec2d08651074a16440098da90452118434c82cf06ba25d418d80171ca237f47d685bf0bae0a0c2af901b06310d762c88699059e11841d2897506ba208441980e1050a1d2a1aec0130b221d04728835d1f5a2094427828301c21d2e78783188e831d043a5801704163dd21aec4951ca237f47d685d705061eb2114ca31074a126c75d835d10962454114894b07ba257a114c0f911ca0b5c11449159cc2391c142891507ae24724bac07312a22d82425c84b01f225dc43ac3dd1309212e4c083dd13290d765638ac309363aec1d2835d108b1d94414c29f1b0d0d764258823108a0d7442047218426356a2bfc1bf19990c6e167820b03d6077c0f2831b181e34bc68286b5009601ec2a6850d1c1a15fc38487070cd61a740ba8fa90355195e8a188d68ca7279407c8a048bdf244407c892a891b123452586530cae087c4ba8d5b097644b44b487211532397c29c85ef1b42068444b903d11b1195e25d883910ea087c32b8d8706560bb441482891031195e14d872105be20a2329ca49091a195c547810518fa29f450282e10c6a194c5374657891a20e443a887310320a546c3896905be0a5c414448d9496123432b4a9980e62d840cf8a6780d222d232bca4914962a6454790dd14ce195c4954a6781f2299a54cc819043e083c6ad4a91861a431c6cc48bb820a22ea426c84d061a208c55f8d98951f254c07c896c951b06f45f24a8583d2341253ed16b13ca1c0c4a94a6f9b320bb44954a6794ce2442536c3e313a529ae1fa89ac94cf0b74146896894c701a44444a4b9496293252fc07301722d8252cc56b10bd2936110915d1ab501ae0358951149a0b54033881e949b01a4419406b92a24304035912892e7297c52c8973134d255e526898f05a6255a52fc84910f20b5441d4a5985b60b8449e4a4d85b60b8449a4a4b947e29260a98c7c947f15d44d58da6947707a48a44a3182aa31f2514c4c71c6928962648e209437156432049eb9272177c49f49e1986231e24efc3991c2237cc3c549dd839230da4edcbcf197a06f468f47eb98f21fac61b49d1979e32f40eb8d82935715942b589e286bb412c1ae84af0cf9261e74e87f883130624650495989922562136c60b04d925a66c387218e4236624a8c06900ce227a494c32718f908a6070829304520c6230ac5f7050e18523a7c1130e9d243e3078d5291f7001447d490b875a369a47dc39b1f6d0dce1b983b691db038411448cb8632380452440ff805603fa406c63f1c791d961878764868713941a1458f8b4e372a2c4c1911dad160e2c485830b1e004c26f44af88ae12ba364c4e71fd902be57b9159016602ba2f5cdf7101a39322cac3c50d9115f67a2882e86a317ac1a8433b8462043a19cc57d16dd051619c833b028904c609885949177) (ReplayFast.packedGroup 6 0x33da1a2c37b0d910d062858528867f43c40b7829d1fe10bde0aa89e085c73d140a1414b9e8a052a03fc12300fe012216fc579023e0d12162c2b90ba608e2135cecd085a3772055c03900820efa02cc0ab040a0162133cddf1bde1982132c153024d081602a80aa833f2b0455b8407149d05de0bb882482d705ac5ac819f1b0105ae0d181a11691050628a861d0281056e0ad8b170346331a0adc197032a2d620acc4ef005a0d04135872e80f30acc3bd40778a1a1b0486440498246046c245401f82c637dc6f74017840a007c02485b70a9e38bc00f8205009216dc5628ac9199a005c51d807916c207a468281851b4213c41c08629073e0e1430c844500ee34bc546802f205901e666681831509005e6668049003e081400b80771a5e2a340f48d05199a07bc60783af1b42142c03c8e9f1c1d012600b8205003e369c0248da102b605645f2416983ae2f920adc4e30746078c697815b0a960b7c66681691c4e384c6d58d9d066607a4682850b04c905a616f8ccd03c634bc2a583a302d22d840f48d050a16384c6ce8e271b5607a468281e31a5e159c0f68c0f00f6383c34b869d0d8a06ac37e874b055105a616f8ccd074607a468285890dfe1b144488e131b3901266d3801f040a01245f2878f040905660f187b680ef08140f1801e8093369c87882df1999007e00b8da902b205a48468b61003e36840248d0503220d742838b6107460ecc6ce8f7f0b4e139439f8890809308140ac8169211a2d8487a8be5015a198a00fc20502b205a48468b6109fa36a400b83a321e22f940b78e1300ee007c01e8d9d184a0ccc1628d2f02b615340b58d050a1a01241338697219206346c38249047636ac6bc84ed0985099e0ad83330d8a19a437e80c305ee36aa0b5c169040a43c45f281e70e9905a60ac8da9040a005c66681691b42099c682816b181e078469781bd17ca0ecc03c8d9d0d2a169c1bb87010e5d05ae66681691b42099c682818509ce05646d4801721861a5c362807917ca009c0b5407989ce0e8c1d98d9d005a01e2133cda902d2368466684e702b2081400b83a3067e34bc0de8be507663674016837706821b0c37382e282d333340ac8da9040a005c1d185bb09e2099c68282c51a5e06f45f283b3076a36741b88b6107023b340b490e32292159c1048c0f064a0f1425e826286e313bc016818300920de475390bc858b08140ac85bb0aaa31b2133c1e7181e077469781bd17ca02d48038b6084c7231c1fb88c482d308842b38321041105666d48205002e0e8c6d385490a560564697815b038a06fc5f28ccd21e2389c8748da11b56384c27085071b3a0ccc0b4900704ca34120b4cd9d0666369c6d48da11b56401c68282630096159c60741599b4e15241d1816921d643a40ee8e131b4213842808d051b3a141c0f08dab02b20ccc607804b04c609960c78d87048e08ec2bf8c2484c705642d185070a9242f47c086970bb21b8a0b4cda70a9233340ee8d0502d236842d181850e1505a666681dd1a0a14340f08c0f0096077c6cc84eb0a920e8c5618ac70b5205a42d283c50b021c24383866b0d8e05d4132826704c60b141c18d9c858b055c19982c506821b8c22585db06e218bc2e645a98a921694385452b9b52369c2a4801707462d842d485af1a5e056c0e28be521e2368427185071c2636747bf852b004a0c5c0d28e271b0e36ac11d85cb1af116be5b08da70a9208140ee8d050b5e36842d181910e1516be10290f10d962f922d4cb61199a16a42d78d048e17078438545af9b52060c6d381bf1a5e008c27585af02d6303a2d7c1e1040916a66d38ccd037e0cfc697452b96c214ac6ce457f9af2130e37e85cb09850cfe0ee820590520cfc8468205067e356c00b8ccd0afe36842d9909b0d5a07d40fd83b31a0a303c6ce858f86ee1b222bfc33f075e081619f8829002e1ecc8468da91ab60e8c5628ac9199a426c35683b31b3a00b427782051b42065c1bb834104d616a2102c3b5076219ec159802f040a448c103420589e2058c02890d903e600bc33d811504090cfe6ad8da70afe356c19f868f03f602dc607433f8b1e356c6d38da10b5e20044148da90a921a3c04088331a0a062c2ca833f181d20ce3d9803302be014400e816f098a08b40be47e5806644122c7c80121d620a22bfc1d117c914ae7bf889104d61f92171c58f0cc5005e00b857f05c61d0487a852a8e171654607452b999a20cc6d084e70f922d844148ac5159214ac1c5803b09f605443858f728a570df4259865b06aa14f42db8d9d1b52141c29586ff0d8a0fb444848339e5e20a65b080bf1ab50b8e2bf874105c520066d38d5b0396333232dc3ed0cb50b8e2bf82e316c200e404b807d10012096116801c85c7369c66682e31b4e33345b081bf1a5e0784400c0b5181d1fce0ee8d048fcb168c86247ad8d9234122bfcbe50f5a1f942bf8d5a8fcb1eb41d287e5211a369a3f2cbe50f1f07143c747ada1362f9466681bd0f1f34bc0f0874d8162303a2bfc1d10afe369a365c1e1015a303a331c1e7181d15fe27e874d0f1d0bde1218d7880f30ddc1a0407780f201dc17b43a596c20d7605d8be486ab13ec1aa42f78fca303a0a0c61900b5005e0a0849b002e0e9475d857f1ab60bdc1ae90f50cc61ab21aec35d1ab5198e086849b00e62d8465a80370256054c109895085ef))))) (q (q (q (ReplayFast.packedGroup 6 0x33540dd8d3693ab07540e18caa8f9b27540cd87cc93ab326c0c78cbc909f213c4ea819b033a2d4a4eacf11198513d627a870690db352c4368d6493a735946a981d9178521b60c78cf0887b21b407c89fa883707540ec8b98810f10740f1841a80ab002c21e843700aa0454043801c91fb024c04a889180163d146e047eb885610ec311409b91fa026c0c68890895b12b43d5416982d233345d381d919b505a63f581691b4d1fae0ea81d317dd1b2e36587ea8f57274c3d583d707c2278a4e9c3e307de0fdc4e947ab93de0fb44ea47719a262ee40e68d288c131eac3b8860902c2059418480eb0501279608f89e182c6057c81d4063829e267403187518936053c82b470788ee419a26bc00b02c6405a265c1d31955051684a8687224205ba009c2cb0e0d002e26b84cb002615cc3a8800a8033183c6b7400b8026135c26585730032002c04b814493bf0a5c11c499d820e053c7cc49878c5a28420a2c16f028925d66b88d5b1297075465d47b38572093a0a2c41d028a106a347c94b0d1e34640e18d708027004c2c987b292d30e6471583b68523179c14882588f7b0be47474063806e018a33bd0590e9625722d9c72d1ff915f62ef8b72855706b42be41db83b61ef439c85d71d6e19dc15545ab8b6616aa4aac1cf037234a4696860f1a3d252e34781b5039e34f21a0c18f068124b6841892d19b6070c657492d8376075469e492987c60f744bf491d9de635cc2d98db68b6316c46b285a51acd16c62d685a71ad916ae2d585b11b650d0e400834292372bd45d3819d17d5246648c8b7503b22ffa48cc1d503a62dea365c6cb03aa074c5c746cb9702076461e42f185e21b2c7a083c0922b357c60f84071ad11a4648a81c70d21245661981cf187924460ec8d7092172e145c481c7170105160f181e10289196e32d887091ff11d484047e985120f1a378c0672091196e3f48a0289d7196c27543fba2de0fea275c4eb138a0fa44f144098de231f21fdc17722c902e62ef8493094237c47338eb30812191c065833d0abe0fea05bcc05016e02cc05c8b7c91fb33f45958199194123e68ad8f88818f096406382508a6317fc23185309137413c103489183022c72427ccd71b1606645b5484d831e3102233cf710a6d068e6998d7c832b0b744b4418988ce065457f81a3187505fe0bf884d1f9206220bfc84d163a05fc595484d968a3f2465d46578cae20623e1cbef0c862fc2394c5f30c5a177c394900e832b119c0cb81951615192e3e184f70c95212e1678e70908b451c460483388a6037c75c906a869709b41a548298a9e167a412c2e7053a1c8c747817903ea404c0f981af028a3a4a411c21f1fed0a2e291828b1b152026299850490030fcc48d47f182ca3c5a13dc165099a057c26e85ed04a108be117827a8fcf2fac5eb860f17e11ede82f8d86894b384c252478f9252356a3c4c39b13bd0cfe01c833e842b0a3410a446f851e11ba1aac3b306a91dee21a88088edb3b8c3b647579dde1f9a3a6c5ff1e111d2e05480131f6518fe31f8fce8e7f40ec897841a8e6330c4640472f9c22286c245471187c2261228bc5170b8908060f582010b8104a606a84a102511c2e6108d61080e35ba384c40718b91c1e247870682530254094445d8bd2117430f413182621abc0094707a24e41b2380c453050a1bf67b78e1a8dcf0fcc1f689768dc70c2435e41878342061c62246dd9862323a365c29d05e245bc7f446af8b3a1aba364cd0903062db235bcad315c20eb451b45f58bea3c8a098c30702610cde3f883368c63159452c45f599de1ada2f8c3ef07ea25da2b4c28d01ed11be14a828911f9119e5818c5f033a30ca226cc5b171602e458443d1960a0f445c34337866e437c47f439387fa261a19bc337157e208a10ac5f71e6104de2b282150f1204dc23483928833037c45d440d960631741bd8c5e869b0d345f98730819b11342ef8493081902f61498f230d723adc37086b71cce37c422b85df0926398c807846f0832119c4ce8409019a17d42f886311d9e15a418b40b7816e02f4574446f892611ba363c49b029e3c1425c46c593020fa44c646c18926177c2268a768bc3291435643d5898a0f522edcf5d0bc10f967508eb51cbd0d0e1a1898887ab133c2bb41bd837a2bc21a1c5db07ca0f544bc4025804a0d0a34ec42d087e427a34ac3d707da2642335c7931d2519a601a8386837b2cc40de8b168cc701cc79984630cc3014c1c3462f894245320b9c04b02e518a6220851a839329d454d81c9145d16be2d781268c3b2dfc5ed840717c518660a681268bb725f41e989908b9b331c5ee81bd1a51172e1f688a08b5f04bc083815482d705ac6a98d47034a2cea0adc15b19622cec0ce8d528b53013c3884589a1d243ac2c0c5010c4115fe23b8f8c8a9707a40f286988a7b2cc45ad81c515e114ae775907e89db1b7455841bf9a3e360c0df8cbc89d70fd429e44c38986314467b44c38986060c7738cbc89872c5c0c08b4882b30dec0ac439f823e1fba1aec35d073e36040c08cc68897112c6cd837d16ad112e1bb837916b111161f483ed11690e0e1c18d9e873f0e7c1ae43af9a4e33140df8d94873f063c0c28cbc87030e043ab41d7981a2de40eb8bfc870b075c5ec4383998e06fc6944381870206140c88b168703331c5ac81831a010d766808c9b0336) (q (ReplayFast.packedGroup 6 0x1a940e381d515491a9655e81cb153515f6240847f0afa1a9455c46c196c22dc43218b6c8d67263c1f48982863f200c07e406f9eca0c7c037467780ee084c0f983e90cca204c3cc88c08cb70354068801c835708b414f40418082164c0d5461996321f3430c81990322069464c463184560a7a30cc19916322c540c78b0e898308ac3c543c38786130433b8b128983072c0e78b1687872d0458d81c716b501060f08041202107ce45c88110f3222da03bc89f07d22282020c04103c2029c2c9865b0c6201dc0e381cb0c3202fc5ad40778c62164c0f986190b26029c0f080410cb60f0c2608077168219de0ea8b3a8983355c0ea8d6c80ef060c01185a1219201dc34b84c10d2518c60f080411976164c05381e10082196c3188ccc8cb7126c042865b0e7e043409787371ec9196e01788f91fc118c60e78619017e2c6a30cc55509e209ac2bb41f3808207840f985930c32326c64b81cd172609ac7f080bf161d186667a81c71a0917062e0890b039a27722e0c90b18b2074c61945b189e215da26bc0d101aa135a020c1e10b260214020912f0b8501062c981e1061e029c04281af0b6201042bb859303c2170a187c4fd061d01060b18ecd09321e1c1cb843306ce13f41dc801f00821d9a2d8c1630072151408a8499093a292c70f889c83570f3c1e6842d201501ee2a6807b035516ae03e8057003915f656b8ad5091514de5508aa3091513962178f1a8557143c15544bb859a1ac224ac93f12763c0c418449181fa0fb41eb89ec891b07840ef895c82b32cdc6748d3902b234d221ec43d01f907fe0ff8f8a837306e42468d5d036a34c2246c1cf14ed06e66ca8d270372353a22ac1b10226052a08bc4fd022d10262d585b0872b07e43464335a11605bc187c4f70b810bce2dd8620821f091c11d810e85e313941bb850706690ba608388fd20a90a6e3a8829b13390b96250814d20de0ba447e42dd931612444d2429b85fe2912078c19505ba12ec078829b100e21dc50389e714c60e543598970853703c42ba815309360a6c318887910be0b9414680f705e2432c41d42f19dc641fc7f1827885cb1254394886f02a615e214dc751133a258456940f182a612ec79f80f11396215c1ca8751051a032c8218579138103c60a9849b097612e4218829b0936054c79f8069097210c4216857908aa402443c886f0be60fe424985df05ca03dc549883b059641b406686c10e4e03c476a82f110cd0b96146857d154e410a16ec19502a6126c25c845f09760b9445f819505ca12ec16e83e913cd0b960a9849b0972117c21684bb05ca272c03482f107ba27ca172c45f085a15e417289c1139a177c31687031ed61d744a442e581be01a41ee82e505e32c846f281fb03de01cc5818b07036a2c02172c9f50be63c9446342dd81be03e409989e90be63c943ec429ba01221da13cc2e51d1d06564cf8195072a21c407b829b04f2280214dc99f032a0e5443880f705360bcc4b582dd05e2280a179c99f032a03dc3fe882485bb267c16582e10812083c46a419591aa0bcc43882dd133e083c144830f094206544b5848d20fd06561658194891b083c144830f0942123429b8d870512019c0ec81d316a6330c8468d8c8a6f0b744cf83270f1e0b2c4b5829d0206453c5008247049627e42ef87be891b267c10782dd091a0c9c5e5448d85120b745eb430f85ba267c4f18575135602445ea8b8f064e2f12179c2dd133e1ff40a682f30cee035430c42dd933e1ff416e82e7061e053474488fd0f550c3e43880e3091a280446a899f061e12444f1828d0bee019c792872b138a234c4fc448d90e20b744cf8e550826280c4fc8ef1089e3adc29b88d485bb267c16e82f305ea196a16ec96b0596123443882dd1b3112364cf87fd020e05347f588fd09192b4e1798a4495933f0c89e42e38e960b8a45dc0df1175267e4cf8ac7859a005a45dc213058e22ea561c2f91fcd2afe7aa8258954f3b9441d4a9d9c7603da54cca97153206d40d98a7495332a6c0dd8a7093bf33fc5aa8d911b2613a46ca4109821a04244ef4a91806e04747198f72951f08ac1284a8d842e236a542c887051a235a540cd8701e6309253ecb61166e070457a48dd80ce237253ccd830c1e367a53bc1c31a21243e00c8a770386224c4878d4694ef345c686860f1a2529be09291308d231a4463c8c3703963162155c55709bd002e00582aa85e3002c17843fb80160fea33cc00b0cf1029600580a48697002c1a543e580160f92335c00b0cd505de0058176803f002c00f42e380160b8a0a5c00b02951fd600587f4902b002c40a437380160dca15ec00b057917ae00585ea8ecf002c3b3439180160e42417c00b105d1dee005877a8ed3002c3b44a6d80163ad23b1c00b0ec529ae0058fb48e9f002c3a74a67801629e2531c00b22e9297e0058f4489b7002c26d4a5980162a02526c00b1dfd2276005889c9497002c8a94a49801639da24ec00b09392916005911a822b002c08a41118016044251fc00b1e7528ee0058e9281a7002c0694237801608da51bc00b1c3128c60058df49423002c6fb49af801637e226fc00b09bd0076005801c917f272c07c89ae8fb31f6445f46b38d663c724fdc1b51eb100666b280191a9527c6266905a93df2c4464a818d194906660ea819916a2060459441998332060c67d49d593aa) (ReplayFast.packedGroup 6 0xe1a1fdc3fb038213fa050c8d70142207203fc575043e01fa2e6c5e1039111ae46f8657103a11ac445407f8b9a01fc84d45cd956a1732305c771038206dc6a945cd8b9a01fc3da44879772121c5ee45e1944e071c50f442b8f6e1f9c0e98cc319be183c66b410999d2300c2ca8d3e80ff173403f811f21ea178203fc60b0cf6155421590f512b215d42bb8fff09e213e43df810904ae171415580170b262aac03f87cd94fe071c55447bf8c16239c091832e8f330b2c44b41098256042412b460ba1ea1ab2215c57508563fd433d442ba1ea10ac12c811f20c110ee3058faf0a3510ae27c8577085643fc2a885530aaa43d41fe88ad00924182215c5510aa615542ba82b10856012487a9060885710ac21d88ad21e2189a158c429086a2b1454b8627036a06ec2dd90f514e10abe15882af1c651dee04a877a8a9b153463b479590260a54430477b812600723b5ca6514a6075453043fb87f62f3a3b3cccf17ce074c6ca47438b5a169c26547299b0607145e7471596522c940e18b1e8db300ac17846d3990207645c544eb8f5637ec27543698ed606541f788bc814f0da405383ca8d8f13f432ec4c302dd193e3278c7089ab06c426384d50289193e63581d9170d130e01e8039024d017e21b84330806017a1d7cc3518e2075463543a987520eba0c6c1bf0986066431c89ef031a070c64f46399622070c58d4637a26a3dca2edc02d03360bc22e6c21f0ae9172627e8aea8b570674597454d9c2e31345c681bb21ea30ea28bc19f03861d1225fcd211b0207040dd8bd321ea32fa253c4bf097a10bc887441b883627421e1c5cd0786070425344ff994a2ed40e98d1e89df2e840c08bae89972fb46d181d319b113065228750894f06ec5cf438393aa0e0a243c1b5178511be5bb80b515dd106e20d8bd503a63302212c1c317dd0fee5da81bb17310f0e2658bb8877b15546f941d79232075a04bc015000e025a1d4c3a9038606ec66743a99952075469843999ab624445e54373960206ec57f406f98fa323c0ea8c3e809b0134037434d83c23d9a19ac12b1fc604b218dc39909bd0c5e06f82db063a3b7c35a86b908da3a0475b8e83094d0bc62d382f08017058c00540ed81da2b0a161c4930e510aae2e98766854f05842d5427b82c60aaa11bc1650ba2137a106c293119504de1668136840310ec3bd417782c205da0dec4fd09ee16f20d9c0df05b60a3c106831d1dbe1ad435c846d1d023adc253841710b902fe24d81bd1d7618340d98069017d06f610082db046e18b4035834d037908de7e382018286126c75d82cd063507f68a5838b0a6a29220f9c477058506f616d862d084a23020d9c143093601ac7a781b28373019c5a241b390b20b6c4d8862d0699033636980cd062240ca0a1c751133a00dc0a7849b00d6050c25c41a7820e053c71b414388623e6c0a1417988de18e20adc8ed0639055e0ab83b70ade19ec11b822b0751055e2608e1080bf017c00e40bf859a2222035c74309321f5c6ee845f00e601ac22c8e1f151602fc21687f7086210bc1dc809521ea43c4383815720020a9c1fd815b02f2181c3cf8a5900be07ec2de41798e560cdc4ef415b854e3774217900108b2117c0358e1f09320ee487a83b7090e1c1c87880950fae056c0f485bc82b70cd40fa82c1066e06e20abc45908be387c24c83b921ea1c1c71284c921e20254545815f086210b410086c702ae017c0fe81e50669055e22c842f0fae1d0c32d801d0db208b41188715061902fe0af8431085a06ac14f823b0772025487a90f1003a05dc02f820109c901ae6ee845908be10c421787d709321d0c0d3806b021a02fc0b181ad02ae0a7c31882f90f160a042ed809502ed055e3a181a700d602fc0d681631bba10b422f80730862055c0ad80d501a2196c02f81f503ba05ec493415b88b21d0c3378e030b8e078c2de41578e861f5c6ee80bf08be01cc22c81e102ae25441e1866f2136047c4fe41579bba1d0c05f81f703c207ec22c83150b8a380c08f909a817f1d0c3eb81a700d6377422f807308b210c421684990e0609ec05f903b021a04bc47d85db0cb612140ad82c0817f1d0c6ee84590fae069c03587030932413408f8157017d056e0f281eb00bd055e3378e030f6207b42de40bf8c0e12143378a7309fe0962035cddd08be116424c81bd012a01ac4968e351c22131c505406b837a024c3eb8ddd08be10b43fb872b06e601cc21483a3095615b41aa83b1225e01ac58b8b571662055c01684ef03662cec2dd85b713fa112c5ac8b5d0092141c2a686410b920c5a035c1bd012644bc6ee845f06aa1d0c3eb842d0fee1cac1b9807312a201ac0f980bf041a056c6588cb3123e1e540bc830c817f02fc6a883790c9d07ce3eb8ddd08be1d0c21687f70e560dcc039820b0b761f24034864e837b1d0c3eb8ddd08be10b43fb872b06e601cc22c849911f61cfc10583bd225e16ec0de89510f9207cc1be80bb17b90ef61de8e1108390dce6ee845f08b210bc3eb84990e86164433886830cba0a7c24284890c6e176c84a827b012a1de47dc83728a2b145428b43b99c260eec1dc908b090e3d723c7c2cd12a106fe0df878f194a0754691478f8376070c66047678572286a3aecc9d04520f1c43f83dd11051cae16682cb126e0f7449947038f7a0a7a352c6a514e229ec0e78a748d4b))) (q (q (ReplayFast.packedGroup 6 0x42403880c7043e055415e83a1020e258404b811f04b23aac2f1863f0f2229b451d852d08ba07840ee86291cb51176141810912590e860ef82ff083a025c25342bd80e2031c71290e91c260dac10f81e503be273c0f081e302aa41dc10f8343059a0e920f2c1e5139e0e842dc80711c4a43a40b7803d03ca384c1b5815f0212087c2d78475048a1fd421683c9068629f403382bc874307940af8109070b16f431085e30f210dae29c8f34848b11d42ae40c78cba031a100c6d318e9031e08480c70d9506363b3818d03b207545ce418d870a3312063c0710212031c01b87550fdd031e03880971d56096412785d11c9e17b41d081090fde25843c8821f03ba06bc26f8a6d0a5a146c1b1877706ce0af41a140718212031c0388e25094202540c6811b023a1db20c6c109018e07940388093012a128471285e3047e087c10083eb031a047c3c98a5f048a100c19d872f12590af6142888707c2220a122c7930e9e3aaa0c6c093012a41a424680d105c600440b08f33031a1d7c1428760840301c40498095094238942f1806b047e087c0aa876d0fde1dac12280d102c6078c0ef81dd003a299c39782bd04020daa038c23f08ba10740f081df00d6087c24b84a10b5e0914365811902aa0afc72d8e1100e11176035821f049a12842d741f3857224b2063c6870fe204240f2845d1c4a07cc12c80c703c60774040803709aa0074406823314da137c1b5c52d06d5117608483bb1c2605a20f9ce25073e0962084c21f0212058c0ee855502f216dc2dd82f31d4205ee52a8a6d0a3628ea084c5bb021207947508a5502f615dc0f991710b12425a0f9c5bb14aa0e744e782f3043e425c2c485c9048616bc0f9834314fa09f41638a8082f707944e785bb14aa3a8417981090d8616dc10f856d09420f94536845d147616bc47d851b01a203540bd41e5843e05e2084c21f02f2087c2dd82f30bd20d6452a8ea1021216dc4e7866322e207942bb869b0c4907962b6839d0685042611f86c303ca21941ea817d012e43d42db85bb0b421d943a082f31d4228ec12f85470aa2154c42780490a960494755860703d6042484c8c3e8a97154404b8e2b1522043475541e5a1ea16dc2dd821f00d615b42b783b30eca29b417987f514aa198c51d84310d36213c28d81e703ca152c72d81550d6e320a361c5b70b76087c266815f09b213743c987f10aee01ac36183b31e8e198c1c58a550d36189442782850ebd1b0e0af909687f70fec4ed46b78e8e1adc1f088868d6f0b6416b881e875f05541d746a39c2600ec3aa81be8d2f25445a9465f83ba18e666b8ca103222c72312c80118c9172e2e588a68a2f159c1044225844a16dc0f183830a2e06740c287148a2f145c31281910c722c5a312cc95038615f22e6c18f034a2c3a2bec7d5033a06145924517993e33540c88b1a838b145c2be81c503b2347a2becbb503861ca228bcd2317aa07046c142678102077c13344a7823e3aaa132c24704c90eb61d69045064e0c84253450d82a6413403f44ed83c624b223fc7b708e6070c69c44738dae0efe6de860f1b690eb617a907886f7389434641c98b9a07240e681d314e10ac64a886c084fb01a443d419f898226720bac5570b7d009606f8136800317840398175004a00e40af811f04fa00040e18a9703ba02040f0805e800305d4012811f033e00045598a1501e6294213ec00109d900960ba819f0fae09044098ae1004a30c20bac19f07fa178470f817507fa11fc23983bf0d6e03f20cfc5c909fa1f9a0bac17521ea067a12fc40107fa0ac42f6419f8dca17240bac1750482120c239812f07fa178470f81750486067c12f81c304fa2a5a199c1af09bd09f604081dd007217840af81e100e6017a12fc17507fa178470f824104861d120bac27d155e11cc1998483157a1f6454b812f03ba2a240008ab3049a201c12f81e303c22b74523850d009605d434b86a3044e077c1518aca84fb0ccc13e81dd0fb22a5a13ec6250ffa10d421b800104fa11fc23983fd0bc2387c19983bf0906145c32f86c3049a097c3b881d9156e283c1d6890106f61fdc2be46258ffa000423f847307fa178470f8333077e093487586250c86201a3fec3330dc91b0e51681d91561197e55681d91455145e54181d914450cce4098025152e0ccc57081c30ff90cce00082819c4e094a012c03902be07740408e3503c2131c874805e80030ff42f08e1f102200e487a8e2702de091c11d84c7102638d454b8517102211cc241824702560c9c11d8039102612040af8403086a10dc00082a703d61d2c140865f066e2b32000c5e11022091c039803902de131c11d88131c6a2a5c87890f507fa387c0128ad114a22abc56a8a47142a030c0004025902200e40b784c70476204c71a8a97048e389c87883fd0bc2387c0e1819f155a293c55c8a4301862adc0008073141d0006199802b004a000436148138906120450c4811890611cc85b45e19c2617823ecc7d9157a07145174807946a076456f4803890611cc09647fd823e2982312c4350852189455b8ac115622ae45178a83075a183c0c788c08fef13dc34347e79c4a1b923ecc1c3038228ca3ebc48308e604aa3dfc7bf0432086c4cd47bf914a08744674771945e190c51a465782f231ca0dbca97036e28bc0da8a26836f07040db8a9a8bc310cc214838921d6) (ReplayFast.packedGroup 6 0x15bc27c807b0b6e1314432817d099a0824040865b03330a7c12c41819fc2145a084c04b00f6087c08483a903020e7c19b810d08ee440a084c00903c6042410f829f0a6616f2084c04b0012131c10f810904b200dc1cf8e350eaa047c250823f03320ebc40481788333043412882ab0ed6011a0c6cac514fe07545704109801213cc08441818752181c19b410989da16f2025c009099a131c262821f095601ac0cc8225009621943a0817d09363d3c0bc80c7037e1a8c02083f10eaa38d401b810d04b207f427986190ced031e27c90fd13f9012e11281990096107408483fa809708940cc807b0012138410f85a103c607840ee8041018e16ec75084f9021210ac0258181059a26520c0c06b07ae199405f898c809707741ae804a818f106c0c681d7047a02c45d68b9b0302031a11ec0b1062208f40ea84cb09de0f143a3423d97262e8c13086cc844b002427b850109fa066410f81bd0c42078c1124199843e1dfc230829e80f7077c03d819903da07160e28008844b05e436b41c5837a24b20ccc00909fa0424899407b843e0a7c4e78009043e0a7c2f3830d054207b40f581df02aa30c40cc87ef0f06322c5fc8c8d048e08ec03d8c190d3e319a0ccc1ed03d6002410f856f0e1e1a741e78f0d068505ee847857d0c7206ec15e4159859a18920a0c0ff028207545b68c131a1236d41a28db082830bbc6d340ff99ae334c6508b1d09d2336a014d08f028200a407f8da91b3a1f2417841419836337466986390db103fe0dd8158804f2f9484b8ccd03c2077401384e7181e454468240098012087c0bc829f1b0e087c0048179053e050471280ff00e205ec0c1cd250376330a0bdce250b4207840ee85550aee0ecc6c48c0b19fa362c2c78cc2828303fc10f8d87028207845eb80b1181505061fd8e1321d20e2c3c78aef03822cba038c0ff00e207840ee81410836384c87480ad815a05ec67b8d8114d22d242698d7e815b2f5460480ad16a105ee0ec8aef17562f4c2748bd082e7361c6c681d917ad03fe2dd807103c203fc0a0ce250a3d03fe20d90e908de36340ec8d8680e306fc71281c4801301c411f8009139e03fc0b9817b016a060c0cc85bb0a7201cc0a0419983aa06ec0b381990b6e07a41c1818519cd06660e981bb043e06640f3805d044a0f3c8b88624844b01cc02884630cd201b20ccc31b033208942de419982ce0f0c0c28ba88307087c0b181e303c207740c185bb0aaa29b40cc86250e6a15da0ccc4630495060e0f181d5043e16f429c895100e62db20bdcd870376060c0f181dd02f616f40cc853900e505ee0b185bb0aaa05ec179418382ce06fc27f85bb044a16ac25f417381fe273c0f240ff801203fc09cc16702720b34844892d02a318342d085bb0b6e36a46d0850709ce08942948b610dfe008c34941398c1a16840f081dd027216ec1668c0f1b4205cc682413983c607740f085a1059a194c6d340ff939e00240b3823f00e203fc0ea813902a208f42de814103ba1b220a0c1d50376059c0df86df166a05040c18ce6847b06ec10f85bb047a0af218dc31b19ca060c599431b833a061458f42bd9a72067459b423d83a6059c0b181df03c207742aa891b010244fc0aa8455012a15da09cc1d5037601cc2318539027216dc112823d02c607742aa8a6d0497187c8898a3a847b059c84b42258e820ecc33141398b7a078c69e40ff801208fc0388d87016b059c2d08ac5016a01cc1b785391b4203fc0c287f3212d03fe2b390070f5a303a05ac1670f922d840a08138802302442b58cc91c4a2f7a004c9cf0012333471290e90749002600482cd03c9002607f8ccd0012035405a85bb044a00440b0816300da425c08f854d057a0dca112c0b5001203fc1129097001203fc08f8c3e8233046431342258b761554536865f00e6118c1f281198496187a05ac07101fe24b40b18cc3001208f412580d501fe02d429c841306ae14b408c84a10e0e0edc2ea831a823303fc00480d101aa087c08c801d02d202044964119801a2194365841d02aa04640ef81e1029502d605a81510b7902d606a807300da118c00883850496187c2fd87910b79002607f8009163a089405a8c00844b07840f3892d0b7618e20a8c1e90b72089201ac2c712a10026039853908c603fc6668413047e00d43318387087e014c1b1861f00da178c004879109be16f42aa9096806b01cc29c8463043e00d40a8806d0b5e00441ac85bd03c6161c36f8a6d0b510dae0ef81e11cb503fe20980711c263894874816f0cba00f41d080ff06d609242cd83ab15e2187445943ab9c260eac05d8b56875702ec1d58b5f15fa0ee620380fc86d72f3c05d8b4881ff03fc1d0873b1c26087c16682cb07720dac04886e7131103fe1d0873b1c26104c10f82cd059603fc1dcc23b02aa041c848893b07da24d207fc21f06d62f4437380fe874312841dc42bd832230ba0f2c21f114e0f841f985cb1146112444f404b8b42078c0f081dd1b0a301c67b804b0b2a3e042a48d810b76360a063cbad17c217bc5ef40718506042403881df03ca24b2038c283057a0a0c03883a108c2031c084816912c2025c08f811b0fea18fc75543a18506031c038823f0212087c0aa82bd020e0fac1d0845d083a07846e48e5b086210dc23a8e111d560484397848b0bc6174c343447582c618fc3fa445d8506)) (q (ReplayFast.packedGroup 6 0x5e432740b18002078c13340ad806a002427b84c7002a00040ee81e103c6384c10f80e507d61f740bc8e350362309c056407b81d60daa000c21f000216440f781ed002a01ec05886bd05ed02c603d80010b2200542dc8593006a384c0af821f045a04f41dd8159071600cc058815502a104f60008591002a00d4116807b02be087c01c80b102aa1b7203dc0010b2200540f681e9006a01d624d84b7078208ec27240239c2643ac0114001806a01d4000821f047e01ec0e28683027a0bdc035849b1d7601cc0b6853d12a202fc43e416d9c4a00e431b413d838a08b403a803502be02c401c87c480eb04f40bd824508f211dc01a8e1302be087c36e812302aa3a4403a801503ce07ac09f80a3045a0e44019816d14fa05cc0c1824904763de427284df149a3d2a0c1c22f04da137a0c0c2990ef905ee01a8181027a00d40af821f045a05ec2d780d5016205545c1417b806a06f4712413d88e200d410f849b00f616f40de89cf21e205bc2a0872b007a04f42c541578f7a1caa0a8c741170501ee3de807b002902c6083876280f70c04892404f812a024c0bb403580f6087c0a8815500de00d410f807b02a20554058817b03be19ec027810d20420cd2027c0b1006a05ec02781dd0b76087c03d815102aa0e8c1d98c8519122c342698c46809f19ec0ef81631fc23ccc1da83b3009e04340ab417b843e01ec0a8815520c105ce10f8951058e1ef413e4035843e01ec0a8815518fa02c400480150b223e7413387ef0b7615bc27d874106e60e2c01a827c82a302c410f81510012005407284cd0b22099c18583eb02f206fc5228a0882a3041c075836b125a12c40758305043e01ec1b58e5b02a202c47c78123023e159c0f781e71fa21a0c2dd817b053205ca0bdc5bb04b210ec13b84f904be38ac11b417385061c0c0d5874b007602541c5834302e62cdc5b081bb163905ce13e88dd058e3b843e48c9c82a302c434184d909ba258488f913b086a24b43208e32827322d41f688ae821f01ac0878067101e228401088aa821f01ac05f853b00ce207c01088de818f2d840ea8b6c80f7043c00a80b100d6126c255821f1e9e12f425b8429085e10c403d81df03ba020402083f11b2e139402486311bdd01ee49680b100d6126c25b8429097a047c08d8f4f021e0054255821f0abe16ec2db8e2b018e0a0c381857709f23be4058806b09363d3c75d82df021e2194799821f00f602fc29d80b507d20e04163894c80f701ec36282c3063d031e25580b100d6126c25e811b096e10a471580c70aed043e058821f0b221a0c4e78009053e05e413380c7037d02c6058849b212e077c0879001085e12da087c0b109363d3c05890970082050c035821f021e02fc29d83d713ee0084435410f8162425c020849b00d6087c75d810f07d221d2087c8f112ed02d646183e9117102c684b81e102d216ec0ee80b503ca00a40588c0f03a63002072c21f002a0fac14f40b5816a0394083807580ea3ce400a40e5843e373a05ac1e1212d01ee4c786b307ae1cdc4cb402997d62e9c0c28bb0802b00540a1802880b70a7c0bc80ac804f164c05483ce804700cc039806d08be198200ac02300f600a400484c5004e00542dd856f00b61c3c039836b016a425c0bd886502f902d610f82cd00ed016e004801509f2009c011807b0052132410f829f02f2060c02d9094802b009c011807b0052087c4158015053e05e4284405b83be0d3200ac0090a6600a426685e7002a1412013c07b0052009c21b84b100121314218844300b603a4266821f0b4205a44968f330102078452f803b006e050429984f30331009e22184410862008c004821f0c2e427c039829f02f20b3434b402380f600a4258800909c21334262821f158a009c087843108860394074805b1a0a008c2db84f909f6427c09c8689053e03543374023999a05a44968f3303c607845b08da9181e008c37c40278012131c01381691c6a24b2013cccd0012132410f85bb0b6e13e46d08da9212a009c14f80b502a1043e00484cd05fe044c7b381e1013a02a405182bb0c0e24b432d810f09f615bc7de8c251b5636742038490802b005417f8f6703c20aec20e8231007f00ec3a740158052041c25880090992131c89a8015047205cc01f8256802b005420181b1083a048c0234173820e002426684c9047229ac12b81df023e107209cc11305fe1d2c86d814a821f13e40f9407b82e6087c004802900f613dc2808107027207ac09f8621099a043c0b68a6a8273087c004802900f613dc28081d70272396a0ebc1ed030306f40044173843e0024014807b09ee140441581398862110c30f407b89fa133414f817902e61b5c083803903be0784040814a8097070c3218d408053087c00484c700f600a427e804b02aa384c09c8201024e0cdc120852a827304e40c08ee30942151483d4181821a09040928a8705761c1c19a4139866e38d43984109831e3e0203ec73b1c5100a6014804b043e01f40aa86ca80fb012c10f807d053e055432b407d843e00240258029212e0774387815500e601f2014c109001213ec2dd807b0b6e15bc262886502fa06041c5804b043e00a40aa807d843e44fc61f8b0d02722542014c109001213ec2dd807b0b6e15bc262886502fa06041c5804b099a16840eb81e100fa05ec32d84450051075e10f80090212) (ReplayFast.packedGroup 6 0x128403f850302da1f0c0ec8c2b1b7a36c4203843d01fb0fb407e416d9b56367461283e7077105267fa9014825b0b9c00a411d834a087a000c23b023a08ec1218001002a188427b816f1c260904086812f024e008c192807f20f6043e0f081e3021d000631085bb000104767f980148113049c192807c8093072c6d340158092047400a807e8093022402486ac8113047433d909b0093047403f84a10092155433d912f03ba00240448c27025a005c1938e1d039a31b40728ea1085605b43cc4049915a047403f8149212e0ecc1d89061064a0c9c08f86e9009208243c981bf04a908261d988ad023e1ba455f411d844224b4104811d21e2089408f8123064e0c9411086d70452090c3108e13094a08c402580168463369c1df8d3d1b5a36f46158db1054a101c4b3422984120474112811f064e0a02112c6dd044304741048e35098e38940378e35098e077c71281dd047e0c9c08f8075049e10dc21a827f081d047634782091c2238d487985590239087e0cc8b40841302440a281e303c205a47098009021d02ae25080aa840f0cfc0a241c3838635020e8cbcd03a2350a102c1cf129508061939060838f0e6c8a041bb81260254171417f864a41820a4c1bb152d0236085808c822341640b082a7022104e60a48eaa816b00243d84077a1361ab433d81fd038e19c400f807f1fc205fc84d86ad0eaa00ec1c58077027202fc05a41fd8d5a155400f85b0838f1ab42aa801f0b621ab40fa85c4803f007c84d86ad0cf60ed41d8856f0ada426c3568163155601e41598201027b16343cd85151135017e09e8150803f426c356867b07620ed400f83b30ade15b404a88ad021a1ab40b1909b010201ac1d1889d149207f42c6851500be08140e38ccd16c236746d483711a0908166b18b45197633d41b88d72838f071c66883130c4901e63e68ac480bf058c03c81f700bd08060868a48803f3fd414186ad00fe15b484d81c50ce23f94473882302c602041da83b1076615bc03588ad023e043444e8a490b1a1e6c28a85c5040e01cc0bf814d040a007c32a846504ae1444111875d142d007e08686890c9a0a5c141807f0ade284431d806b091218ac23b855f0bae092400f877921361274867835500e6104428a817f088e0534050888d0c261c5c38c871f1c1a399c74d86471db211a440c8fcd118906465b68db5032234220f9c1f306f22cdc0da8b4483e7358c0da8d3483df00cc86b84c502dd06c60d88da483db0c0488f84da803f093400f909a838b1e5c19741bd88022a640b1855509bd007e12686ad0aaa13e40e685770762007c268858d0ffe3d1a00fc11f0102093400f81bc837729fc0dd8ac48273111409c83f31179067600488d702db0fdc46d411d8d4a209c08e40018002188209dccdd03aa36ea08ec0490d2100063f5813b21e2096400087b10d4a02040b6811d024a2a3c716416d827643c400087b10a5a14cc040801f0d4a1fac12c87f109aa0944119816d09bd04ee000813b0b8616e41ca413b82760004195413b8a6605a40b7813b007a094a09dc5330fe214b40b7803d033a04ec1198332833b01c43464145802e051469e81d9177904ee048800104a613dc09d8ec9038a3efc0ce82ed0f0106760388090828b0704212413b812213dc23180711d8a188c2fd814481cb039458c813b0fb62c5209dc19d027507ae0758dc083d330ac61685a31851079626684d90ae2016a0ebc6751b9a0c720bac1750d19073627c8e1c812302441cc41c58992134429f41bf8ade299a0deca5d14de294c52d81c714c1022e2638df30112022c159848b05ea44d20d8cd5903a22f8a0d5c78b1c21066e0e68af28333073c0ec8aec83071ec43468e2521e214040bdc90f02f625544fd8a7882f7224c0e781b51a7505ce305848682db156c5374035946200d432d416791b20f1c443415984c642e41f1819482af08a404188b482a319ec15c8e32827b122423e848308f20adc6ff410f877613aa076c6951311039658c819b0b9902c608684a1102902460488bef039e2f92048c1d1039a369a005c11305fe1e7c00582c080f718040764075810238446f7804880e30024110405b82be058c3d840559252264c1fa8978806b024c82a402389423bda008c011018a371a008c63b0606371c02a895c8013087c01a8e13000216ec2db84fd211a00241c58011004615dc2aa855302ae3d341e481e70002008c01a84fd0aee154c1ea86c702de000c70985bb211a0e2c004821f06da3d340f580a900ea0552011c001006a005687a83a0802300d4000908d21ea0e92000c00103ba00d400a806b0a8a008c008805b0936040a02dc2471aed008e01a8001002a01ac2a2802303ba0784709821f001213dc4e7805a8023000401a81dd03be004413b824905320054341806b0a8a008c10f90a9093601c403d80bf1d760ac203dc06b0cca043c0488af0802300543418001006a07740ef8243048208ec8548781002201c600080150082087c238872a8023000401a801500d6151424d812f021606c42638e130842077c0b3821f00e201ec00880fc80f71874611809112ae1e5200ac00103ba077c01a821f002a01ec0aa80b1027a09dc12080e4827b091c072c65d1452049a058c22b0e463bac056c2471dc5005600081df03c600d40af821f002a02b40aa80b101ca1a6414f40e5947e)))) (q (q (q (ReplayFast.packedGroup 6 0x237419c88c8808f0cac0e4903b01163872014c01500520b9c1964029807a02240008029002a043403f84a1025e012c84b83250aaa38a431e80471eaa0942023c56f1e8e0942014c0151fea005402382ad0656155401e800118da3d54215820b029a022401e807f0002077405080292292074c78a8ca1031e335a023c097007b000401e90610a1a005400088ad011201fc1da811f04b219bc27c83fd021a3fd43fc403d80fe0004473832d023e00f42558ddd049e10a402f403d8002012c004855502c601fc63680470079012e19586ad11ce426a00fc153002a043419383230d5a426c03c8aab023e18fc024807f003e05447aa8256809325d402580491999012e1028fa2805b32246238c85192230fc0c2802d05e1011e00a8047002a000415a817f0d59006600a82e7002a00f400c804780020cb408f848104121ecc496403d802a0b94173801500020434196811f003218fc55f8015021a000419582c103c607841d381dd065a1284509818d008e00f41c58f3300a60e1c1e0820b074600040ac835d0276026c78a8cdb0b4a012a04dc1d51b6a36342ed8db0807b00540008073013603fc01e80c6812f000484b4089802a3fcc00c801500020b9c086863f011201140b44089812e006400a82e7065a043431f80010112047c0ee81e303c20964335853101561cd40ac40ab80e6026a04bc01500320b9c196810d01560afc31f80010112047c0ee81e3226e048c1158865012e03bc02284ad031a42d412c866b0bfe1d341b3861b0a3502ae00c801505ce0cb408680010112047c3d940898c7e24b4022cea10ae500667fa8014800b05a4000c00500120064000833f03860222002c04509ee05bc00c8001053a0cac00283bd21e20242022c0190002011405680ab1fee043c8458005077902ae80a829d0c421404121816f0f1202aa056c019015a000414e804500fe043c08480dd03e20caa087c29d02ea18840a485012069042603f801900020a740af83690966118431086270a0229b42ab83ad036102b6000829d0b0243a2022c33f000100f60348156803302b400c807f09fa17240b781530046043400a4019840e00060568153003202b401e8001008a022680a8e13021e0242022c01503960aea01ec0891c4a140426490f1007243d400a8019015a384c0a6811f0d1209d40228109007a05ac0b3817b023a1d5201ec0451c4a132470985010d120054056811f04ea0224878803921ea0c940ce812d037e00f43aa416b91a22a342b2870a82cf085c2b28d4a8213206c0ca8f0311b5012e14480f6808b38942648e130a021a2400a80ad023e09d426290f1007243d402287410eaa219400b817d0095011600c8015011202b40968e250a02047c12982230992384c344827521e243d4022808301e208440b3828b0a46248448a81bf03c604220b3ca050fd224aa096c2eb1bbe44940f1832a808b38942648e130a021a2400a80ad023e09d40a680890032011443b83f710e5011671285011c261a240a684c721e243d40df87970656078c0848045032904266df85231b1e16946da4045808a03da044c03921ea00540568e13064608ec77582bb0f160edc3aa40459c9621ba01ec0ad029a0054050816b0106233446c88870bbe36ba00cc0890386005408680ad029a384c34481d1025a00641938247052e08ec09782bb21ea00e471290f10eaa16fc7c281f500e6005c01e80a102d6020c3b986c0807b0644321864a8033070c00a812d011200f402280090031011613c8723035a05da00cc12d03860054044803d02de13f405681d10032011400c81c3002a1fec044803d02de13f47098689015a053408f825304460424050811d02d6020c0b3416b9016205c7258818823b2a14041828d1015042623587550305011670981030f5205b442283ed1509006609681c3002a022401e816f09ee13f426280ad03a2053415085a1008a042406e80610e82000408180cb041e0062084d0d702fa05ac43287a9041e0472022c12d038600543fd8089007a05bc27e80ad03a2384c086814d02be2274022810902db043408f857f150d04260b88253044604240b6887307c221a20b6c083140a09bc495410989fa060c0fa830e808b070c70980ad011207440af803d02de13dc27e84c9098a1a2406e80730eae047c0228109041e30744428d468213083c43682950c863532022c1c3011204b401e816f09fa13dc06e806d008a138470986890b420764107886d0c8635a40b681091a9907661078c1d0c0a2492096c1c30259074600a81230242000403e832304a502260e18015021a1404121824d1c4a05bc044802300fe024208ec11d13a500f601c803d0002094a0e5c3250f69012e02581908387054c05641498d1a37cc19540ad815a05243638b82829302b40a48265038105260e18015015a052463e41c3815a3d6a0e0c32d03be0cc2056ce25098e07042a28e350f2e1284056832c837f06fc3db41c190c607041968a57025906fe23986d7037e070a0e0c32104760aec52b8014837f183c23f4149972207640e08c8f0292314a0d8c40901e105b66838d03039e33ca00cc7a913a600640d881d902d906c627181d119da06c4113860f0d521bdc1a040199b4e00646a28d6f1aba0974322892b106620b20b6cbc9178a190c5e04001847600541218001048204348a79137025e) (ReplayFast.packedGroup 6 0x92008cac7002100e607b803585f2447c0114029851e019c18b402380fa0a646bb804f0ed1004600080230022128403940118002008c00884531c361bbc75b80290cfe227a014c0010052041c3d788f3045a00d406a8762806b0004116803f12f6008c01481070f5e16bc01a85d70bbe260414c825900721d8a01ac001004600440148453006a329c0098932806b00040118011006a260c247862d08a6386c3768e670c8e157c37786e10dd63a044c085f31eda3f4c308857b00f225fa01fc0010046004401a89830052114c70d86ef0dc21bb473386eb1d0218b42478107082603644c085af147217cc7b682cf0af600fc47986bd009a01942eb8fd30c8e18444bf807b8abe01e628e85bc80cb000433382b0807f0004011802901b216bc2098981002200d44c184531c361bbc370848f0f5e1bcc6e2841f1266175c218833b007e105201ac029003600040118801002100a6000802300221b9c00080230022019401a80290c7604342508e39100100d6000898300ca04344208023002201e425080830256032c03f800100ca043442080230022020c250812b019604a43d78413006a25ec742859711e60a0c03d407f8002008c00889811212393c4bd40798002008c039c6e700210196000884100460044499806521a2260a032c001108224cc0828023002200a42c880651302192476c86eb1c1a3ea44798deb08ee12240958e37019624244bd40658046004442586988053000401188950021008e000802912ee008c42089cf00422602014c00100462104014839700ca3d8404c859d1d9a10fc8208933139e26042e7889e80cb00a41358001130600a40118841093615ec039893300ca379421684b680e73e84170898680cb00044c1862d0046210404c8acf11e607ec3de4029800201ac4bf83e300f1008e000814312fe26743a8814f01a217c400087af037500660048028802300044be801110aa019448382d70046271c00c88ed1ead0196000897d0032251c00888551c76022a008c00100ca04cc01189c712fa006c0084065800204cc01189c712fa01944838fd10021019600089c912fa0b6400089c90046271c044897c804700044be8023139218b40328329120d019600080230032251c4be808b194e2152011c0191e4e251a00cc001003221544be82c905a601cc4e481551ebe31d41428307120d0066000897d0c66041c099807313921f44032822d0dc600644e3807f0526029406a8022803300044be80731392019437187d1061203ac11682c9020e104c14c8181137e28fc1178195043a1d8c1a581e701aa179c00c4065920e0004070897d050a20fc03286b9138e3adc20989bf089e217445a4073800218d44be82d500e63d0c4e34073800225f416a809b10aa02740398906813b00044be86350651026e00088bb12f901ce000897d060a01cc3b988b5051e0a645a5408b80022724099815501be084c16d82cd026e3164004819480fb08ac14c82f90f7a220403e81ad0cb50046008808b1f062152045c01100fe3e0c3e789c9052618b404482cf05aa0b644a389070d7a0274051808b00de26fa045c0eb0fa2041c06982350ec6008e01185f513590226000829308ae3c1c49787390e7a26fc06c86e10d7e127c2d78fdf06321ee42eb86430cce37a46d6407f802201fc044808b012f0b2400b408b80f2146431d83e1128d02267c1890680ff01fc03289470a420c0c3e887cf020e08cc31f85991cae01bc26f842f035226fa032c00101c2115c3e987cf0bee0a1c1648e3f05a224c41068353137e1ad435c85d70bba1764065849f0d561b8475b85af042a09a430a835f0cce019428580c31b4e033c2b0810080ff0a1c7b78ed88023161400888530e9201ba008c29300f21d44065801100fe410c4e180bf07c6270203fc07f1d8e241203fc75101960334759890d0daa44543968ffd129900463a880cb133a00dc0a7849b22ce01fc48287751d66004436a85b311c501fe3a880cb133a00dc0a7829308ae126c82187cb09820044167894505920d4a03cc00112f201e44db807f13760a4c04489bd011621443a8814f0196459c481904301b226d2045c00112f201fc4dd8079136e126c25587c7227203e44a189a9021a01ac4dc82cd00de15944da8da708b20e4a044c00100fe26ec03c89b712f202244288b9703b626d2044c00100fe25e403c89b713761d440a780cb0af203344da407f80f2273c4db4079800225e47d886f50d7e12ec458407798c61c2460b406f859a02f2025c4a1025d011e083814a808b04344d7403d800203b41f6871080773adc35c84ba805b114c06f84a280530b34390401f80020a7a00cc2591c26307200ac0df1d9d001603b80488003001400a8001003d005652b8015189600040378a57002a043400c800100fe155470e83a320aa31b40e284fb03c6077401640198002001410086ac800b0004014892d007a00547fa8045065a001408f8001007a022400c85431c0641d4720834f0ea900660008029007a00547f98005008a0cb40f081dd023e078c0b180190eaa3f8401d80ff0282159406381e901e63632022c001005200f400a8ff3064a01ba01ec029000224b40a981c0800b0014014c001007a00a4255807f00d6126402383ad096603c484b806b1e7a39fc74380730aaa07340f181dd008a10ac13580e511be)) (q (ReplayFast.packedGroup 6 0x37c2098963089e00ec07d4039802a006c1f5895b07c6000200ac0d312de225c10c862d002a1f8c475401592de18b406988970432019c14781b31072041c0758039059e396c04c8075002a013c4ad4075912e12ec069404f8d721aec75b867301ea030406583d7011e012c4a9403983ae0c7420b8658805b05f40b5402987d2035a011c6830001005616d8fd11071002e142815a80032b1c000818d010500060a580010962005417d8e75222a06542298023013600a4055816d0c5a3b64376804f1d1e1204016809d001602e2016c4b101b201d48a74029802a329c0004023802a0bf4000401581ee00542098001221a065404e8dc30dde3adc33f80ee802b000400a812302da053c87387510af205c403f80cb0816027200ac0ab002a026c07b814b00020a6c0ca84511db21bbc37081711fbe1c941f985d7013a04c4344401587b600060118001002a0654014802d01563b6437586ef1c1a1b8401c80f70bee3ea404185691cae07b4807842f0352027201cc029000200e4357810e807f05f41e5402d800217f40148015032a008c0168083007e1d6407b403f800200a42fe802d010600e4087859d0046041400a8195091e378424280df20d61bac706813501320f3201cc01507c20652016c015032a00a4000904107c2043a014c02d0046000401f8028805b008c00a819500520b4c22980df1f621bbc75b885d113100a600a8195005a008a00ac02902ee273c055818f01ee008c0c880390106055424c85f721da1a2c3708eb7002a01fc50e900f013900e60c88499029600044e780ab0046063c07b80e30c760c042cc9125204a06bc3cf823309be0d4404e85df0926397406581030ef63f1408783dd00fe02d401c816b09ee007c7014191939e06440554177939e12cc0bb4191852a03ba0c7c0010052063471d8082831b0b2c00b40938942071a046c0930119060e089909082f71fb409b4011871e00420b5c387002105661c4801082af0d3c0084131868e004206bc539002102f62978010816b0d2400840b38a6a004204bc45b002100e61b28010806b118c0084029800200a471d80290002008c07b82d706020b3410980711a9d00a64e78023005203dc0b88e6b05ae25c44768efb006a2b6c6e280b3159100a60118001139e00a416989710f461e8401c806f12c900e622c81a9026100a601180df139e00a44b88293016a00d62eb85df15ce2592014c023059244e43ef841880472b1c05e4001958e00d424d8ebb0002055c091400181de00d405e80df0136000401c8011004644440554023889e119c07b801101be019c3168493080a118430082990052008c21186cf0cfa1c9c21380cb052205ac08787530abe191c2eb840706fe201201ccf3d0069008e0a585e5004500a60a5903d0047008c0414001800200e404e4001812e00e44ff88cf000200a204bc86f0073161401acac7007206542298e1b0dd600d405e809b015602746e88f031c9e056201cc195091e00d46e186ed1be22b1c05e809b015605b472c8eb31e0612847728082806b06540bd803510f200e404b883a8073104c4378dc30dd63a0454a8038806b06540bd8413006a376c4ff4035832a05ec6e186f50d7e00d480c80f6806b06540bd8dc30dea1afc01a815901ad05ee04d8195091e104c04e80bd1d0a396407b80350105039e073823480eb41a4005c00b00e905c607b8285051a02aa02ad0eb086617841ff83cb002205c4109805482e3120c2408a9f06ee14da0b7c1f3002d05a61c5801102d20ddc1be8b3c82d30e2c0088b3f06f2357a0a6c017043e06640cd4127800a2ad4048410b859a0b2c06940c9a1c228c204ac7b10aa2154c26784c7037a23dc245400b820e020404a8a5f05fe002c5358a4505720322057c0790bf1021632d8a3680b30e340084057824e015c018912317f5015e02b8127048e170202bc057015e07dc4ec4057824e015c34685c92075015e09380d5015e278404284d71122015c12085c080af0c540018803015e015c007800d021627842958277089a0f440a681690cf205c42fe805908c605ea085cf99021a042c093873f098617240b7902f0d1906061c5844b002102d616680b482ff0354017812682fb0d8400840b59c921ccc18c407f88be004203ecebb00210106020807f00fa02d2000c0010f7d0156000805482f7000431241798002172a0bbc00122c505d6000849482e300040bc416d80020b720b5c001125105a6000833682cf00044f54159800225ca0abc0010a4d0556000892282a7000423d4021800200820a8c0010c05053600090cc829700043e041498002229a0a0c0010f7501c60008070827700040aa41378002263a099c001114104be0008984825b00044214129800223d2091c001131504760008988821f00044c941098002228a080c001126d03fe000899081e7000449c40f180022662077c001115103b6000893e81cb000444740e18002238206ec0011269034e000893a819b00043c640c78002211a05ec001109102b60008830815700044d240a18002268204ec0011335026e00089a6811700044d1408980022502041c001127901fe004901109ee01f4004804106f501f603e84f100d615dc1ce842d0efd01f6004901080f3384c004800480e70004289406587160042027c11307bd013683a8010807f0b5c54e402585ae) (ReplayFast.packedGroup 6 0x20bc00140978f220002049d07f000502362d08c6c811316843424087854244ba041c001113a000a03dc0010ce2000a03bce4f000501d672b800280df0a8433d406d85423842035ca110005018e2dc800080c316d4000405d8b0e000202cc1130005015e2d0859e80a3170c000404f821a000a026c2330005011e17f8002808b31b486a80648073171c8468004805b0eec709802c806f02f400040198b8a0062010c0450005006648e80008013041c0048147024200640b1803901d203ac062843709620b14703865a801302a40044019801200e40748047148a027c32d4009806e002400c8021133a1eaa010c04d023e29140b28020806f013400c8039086e041c258804f023e00dc52281250222136426e911f216a080c0f285910c81013e026903b0d1a13f400c8039086e041c258805702421c4a026c163033e291400c804d00121eaa026c1270aea024200cc03901d203ac0628437096200640b282e9027e196c04982c50119006601c80e9008e005c00c865b035a0b2c0014019809a0062020c15f13e2107201ccdc11cb60354068804101a203546e0811f1cb600e472d81e1009e396c20e89f10e95013e0af874a809b01340d1404782ca058c88f80030552011c026c2a505463472023c16502c6447c00181a305510106004803993ca1d2a016c7e1010e1d0a015c04100010096218844102d500562e380008023245c00a801121e2015a00fc22b0005005600886910aaa07f46364011841e317c008868118820614619908d004a004462f8c41030a30cc1248c6318b2190c6304011804a004411d8039005a0044012801500ba07bc709840d00b200d400f40158542305c62a80c304b605743538e13049219b462e80770056033a008c02d02c23164012818900a20054138827318aa008400882a3000606b42e0802f022a039c00e4015a1ae00542e08691027a39fa01ccc5518b2000c48b82a303e2316a016c025048e06240288aba804b00e40128c5f18ae06940168b02804b064c01290f500ad00e601c818718de062c621403998be213462b402d8fca064a012c025039e31c40d08c86804b31ac0d08c76804331a400cc2bb000500560f88916802331fc61c819718b5002e06b800080072b1c00180dd00320182001c0e50042000c03580010436002c23084ab0942019c03883e3020215941fa83971e5605f41e48de5002a159c08d8a0d0022424c5a04015872e01ac00a8786804303940338071041e0084011c71d16890086005803507ee00041f080d700f200b40804019939e002e01c80190046009401c802300160064027802100d6010404783dd129d008e00c804f004600e402390b1000603e403588e4808f008c3b780190072013c0008047004223941fa8063009a01bc47440478072006402790b10005006601c8019008e002c0a1806b0082023c41a83d3106d011e00c8023104200e4027829308ae050c37e80028033008c00080191042018c3a8804680c700e4011804f0526032c73180d911d1006601c804f001600047b4807f21ce00641f783e3106a20dc1cb817d1f4d013e011803900321e9c477800b009e018c41e404f8072008c47780250072008c477800b0082257c01dc3dd011d0096012800080470064011804f003100e600c803901da013c0008075000600ec06e80ed003200e4027800100ea01861f6800280770fcc1f0810102fa3fba01cc061000603b40708039015a03e406e806b000212a4146806d00fe00ea036c06b1ed20002030c0ed0136038201dc03b00da01340794039851a17dc3a881a7019640a4079401980c2000400c8061000203b401c80758966050c03580ad01f2037201cc0ed011217cc22b815100c20004001848f15ca386c16786eb0dda1bbc7408e670dc23db42bd808302ea026c07080eb045a396c01c81670c8e01ec308403987e6127c06c80cd012e00e403a80a501ba0f5c080409b88ae386c37786e1091e1c941f98913013603ca041c0890be6000c57282cf019a020c08381eb05d238dc07080dd0a4a03ca041c00308ae386c3778eb7015a037c57180e480fb0fd403e40618106018204dc5d70139020e1fa80830135027604b8784813704ec047c49b00f9020e0a7804680c331f4166808301ba12841fb800307ea0182041c5a10746158a027cac7009d018603f84b8809f013c07680ad01be018400180f901ba01b41fa807f00ea059c3d280e480eb04c451e406d8196036406f80ed08ae03cc0b384931d661c1436880691c1a01b42368565144101b606f8fcd026a040404c817d1bc901860768457009e02b42478f03096a1bb46f8806100da04ac23b870c80db1224386406181963acc06c80f2809f194412d86090612067c023c3f7000500fe1cb803e8087124c7cf403b8bbe0fe42fb8dc515b60f6438b806106ea0cf4257835b02b100e683880db0e363c7c0ab8042806701ac000401b8002035c01640158a9e1a12006c17d079e164c000400b8e02000e0018896800f00240004003801600e4001801f002a1b8c04c810701a60a3c03382190036256c085804f0d61000e00580070146000a005c0d302763c32001c00d000600e44b680d3043200543ce80470dc60b3c00588ea800f005401d806d000e03540bf802f00661cec09d8eab027207fc371403b80721bc44b6403981a60a3c03380391072))) (q (q (ReplayFast.packedGroup 5 0x44563800b02a6324a00ec001158e00547e8803c801700d40058804803705f401340198bfa187c08c85e30bce1cec0518faa802b00ec00080c50056005400c885a802b000424d8f4f005600544eb801987d2023a00ac001005612cc07c808f025e01a405f8d7b00f605ea001c003018d003e00080d70f69000e00080030239002601a801a800703e4050400180e200240018015001201e4001800102d24234004800480030024000815f0009000600480790942000c00081810596013c04180650426083c1ee81088003002400180008013002410b80031ad616b46b840098012085c00180ab07660ec40b4800f00de006402980a707ea05ac217891d00ea011200cc009042e000c1d98169005e003c04080b5003a26cc0078555001201bc1d980ab000600640b5842f123a01d40fd803f00ad006600480030806003c0378555015610e40be805f015a015c00c400f8d5a002410b8003076605a401783b1076a02d406080c300e6015406489688013085c0018009001e40ec0b980c309fa169c5e390e901762d0a007c4a100120fd400180d10aaa13ec01c8089151617e43178025006223fc0368021001e014c04d807f0275008625089e101090026016800380e2002400184a100fa085c6ad83f701610026001800700120144048805d01721a3a004c00700f2034c545808721ea1ed2001c0210012000c2508033000a00dc87a813b012500de00284f700f21a3c1db805104f601340fc81aa8043000c0034009806e0084001800700f2014400290eb02de43d402c80b7015e07dc0678009009500de00180630a1e018402d803709ea01aa01bc00300c600dc27b8004806f018c03080408043000c05980370092001c023875b00d6008404f4049816600dc031806100b601ac020c05b012e008602680ce8007000c010807101b243c40244021800603641fa83bb026242840388217029a02dc05d81fb178a16945e34003804201040a284f1014a02ac03881b70d42000a010c02100e243c43d8402180e213c405a80ab00d602341d883b507660fd40278021017a025436d807301aa43ac219815881b313c4068407f80fe05aa022c5a1105100e62d08044800300e400040298052000202ac5a100a901062d08040816702cc00040af815e0002058c2a10215000e058800281af049c000407980f20002002c00500010356157800281a707f400040d18b423872067c1830005009e0138000819b38a400140bf817e0002062c1430001030e2d081168183168471740bd8c0e000a05cc2a11c6902d62d089f0815b39a400140ab8b4239fa052c5a11449028e2c18000813f000c2f580008137) (ReplayFast.packedGroup 3 0xc2298ac7091e12d43778eb70cfe00741f6812880130fb4001c001158e0054005803d158e0054004801b000500265638015082603c4004862d001e022a004c001158e005408e856b000e175c1f4844f00860cf400483d701fd003e0008ac7002a04741f48035002e00a40a087410031001e003800100e21d040074007800e005e56380150292083c03881b880172b1c00a8149041e01c40338022800f002c002c71d000e01a45a2800100d2005c0e781b5000a2db455a8b368017063403d8453091e12d4375800b00022b1c00a803d07da003409b812901523b4c0964011825219fc099400b813a001c00a801d0276)) (q (ReplayFast.packedGroup 2 0x1400a800b027601da002c0010006002c563800507da04b2002c00308a6001c2eb80130002000c2298e1b0dd63834563800f059e0f847eb8099001204bc002800c801f000400180fd0002000c2298e1b0dde3adc00a800b0276001c2eb8ac70df6032c52080cd003e0024008400b80022b1c00a81790002) (ReplayFast.packedGroup 1 0x4003800500e235c2000c0012256000a003c217000500162b28003800e175c00184530026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25615 : (runProg 6 (evenMask 217) (s25615,get4 s25615 0) p25615).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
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
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h22 h40 h62 h64 h76 h78 h84 h87 h90 h94 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u104 := (R u40 Z2049 40)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s25615 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4700,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1194 87),Z5863,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7081 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u65 Z226 65),(R Z5355 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1412,(R (R Z6348 u64 64) u128 128),Z1412,Z1412⟩,⟨(R u109 Z2323 109),(R Z7373 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3434⟩,⟨⟨(R u45 Z631 45),Z5672,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u87 Z1613 87),(R Z6766 u16 16),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2557 113),(R Z7534 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3799⟩,⟨⟨Z991,Z5758,Z991,Z991⟩,⟨Z1873,(R Z6917 u16 16),Z1873,Z1873⟩,⟨(R Z2810 u23 23),(R Z7736 u94 94),(R Z2810 u23 23),(R Z2810 u23 23)⟩,Z4496⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5247,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u86 86),Z6044,(R (R (R Z1253 u72 72) u84 84) u86 86),(R (R (R Z1253 u72 72) u84 84) u86 86)⟩,⟨(R u43 Z2221 43),Z7234,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u87 Z342 87),(R Z5374 u84 84),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1466,Z6474,Z1466,Z1466⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z7410 u64 64) u128 128),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3531⟩,⟨⟨(R u78 Z710 78),Z5693,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1656,Z6794,Z1656,Z1656⟩,⟨Z2645,Z7592,Z2645,Z2645⟩,Z3864⟩,⟨⟨Z1007,Z5780,Z1007,Z1007⟩,⟨Z1939,Z6942,Z1939,Z1939⟩,⟨Z2840,(R (R (R Z7790 u64 64) u94 94) u128 128),Z2840,Z2840⟩,Z4537⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5268,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u90 Z1341 90),Z6132,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2239 107),(R Z7308 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3153 u126 126)⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R Z5394 u84 84),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R Z1516 u94 94),(R Z6594 u94 94),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u49 Z2491 49),Z7449,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3620⟩,⟨⟨Z758,Z5716,Z758,Z758⟩,⟨Z1754,Z6825,Z1754,Z1754⟩,⟨(R Z2678 u84 84),(R (R Z7632 u64 64) u128 128),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z4206⟩,⟨⟨(R u22 Z1103 22),Z5803,(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨(R Z1995 u104 104),(R Z6973 u94 94),(R Z1995 u104 104),(R Z1995 u104 104)⟩,(R Z2889 u104 104),Z4574⟩⟩,⟨⟨⟨Z141,Z5289,Z141,Z141⟩,⟨Z1365,(R (R Z6258 u16 16) u94 94),Z1365,Z1365⟩,⟨(R u107 Z2274 107),(R Z7339 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z5653,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1588,(R (R Z6698 u64 64) u128 128),Z1588,Z1588⟩,⟨Z2522,Z7489,Z2522,Z2522⟩,Z3724⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5737,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1815 107),(R (R (R Z6855 u64 64) u94 94) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u62 (R u22 Z2743 22) 62),Z7669,(R u62 (R u22 Z2743 22) 62),(R u62 (R u22 Z2743 22) 62)⟩,(R Z4274 u84 84)⟩,⟨⟨(R u87 Z1177 87),Z5827,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u40 (R u8 Z2058 8) 40),(R Z7006 u94 94),(R u40 (R u8 Z2058 8) 40),(R u40 (R u8 Z2058 8) 40)⟩,(R Z2970 u26 26),Z4632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4728,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z1200 87),Z5972,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2176,Z7133,Z2176,Z2176⟩,(R u107 Z3044 107)⟩,⟨⟨(R u65 Z237 65),(R Z5359 u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u12 Z1421 12),Z6386,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2327 109),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3462⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5676,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1617,(R Z6771 u16 16),Z1617,Z1617⟩,⟨(R u49 Z2578 49),(R (R Z7563 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3821⟩,⟨⟨Z995,Z5763,Z995,Z995⟩,⟨(R Z1885 u104 104),(R (R Z6923 u16 16) u94 94),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2818,(R (R Z7753 u64 64) u128 128),Z2818,Z2818⟩,Z4510⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5253,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1279 u26 26),Z6056,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u107 Z2226 107),(R (R Z7286 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u87 Z346 87),(R Z5378 u84 84),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1477,(R (R Z6490 u64 64) u128 128),Z1477,Z1477⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7415,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3561⟩,⟨⟨(R u78 Z719 78),Z5698,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R Z1672 u94 94),Z6802,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨Z2650,(R Z7600 u94 94),Z2650,Z2650⟩,Z3874⟩,⟨⟨(R u22 Z1051 22),Z5789,(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨(R u40 Z1955 40),Z6946,(R u40 Z1955 40),(R u40 Z1955 40)⟩,⟨Z2847,(R (R (R Z7795 u64 64) u94 94) u128 128),Z2847,Z2847⟩,Z4544⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5273,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u90 Z1348 90),Z6156,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u43 Z2243 43),(R Z7320 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R (R u62 Z3180 62) u64 64)⟩,⟨⟨Z455,(R Z5400 u84 84),Z455,Z455⟩,⟨(R u62 Z1523 62),(R (R (R Z6600 u64 64) u94 94) u128 128),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u113 Z2508 113),(R Z7457 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3637⟩,⟨⟨Z775,Z5721,Z775,Z775⟩,⟨Z1769,(R Z6839 u94 94),Z1769,Z1769⟩,⟨(R u49 Z2682 49),Z7647,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4217⟩,⟨⟨(R u22 Z1107 22),Z5810,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R Z2043 u104 104),Z6980,(R Z2043 u104 104),(R Z2043 u104 104)⟩,Z2893,Z4596⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z5295,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1383,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1383,Z1383⟩,⟨(R u45 Z2301 45),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3319⟩,⟨⟨(R u107 Z556 107),Z5657,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1601,Z6713,Z1601,Z1601⟩,⟨(R u49 Z2528 49),(R (R Z7500 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3756⟩,⟨⟨(R u22 Z895 22),Z5742,(R u22 Z895 22),(R u22 Z895 22)⟩,⟨(R u107 Z1828 107),Z6876,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u62 (R u22 Z2752 22) 62),Z7680,(R u62 (R u22 Z2752 22) 62),(R u62 (R u22 Z2752 22) 62)⟩,(R Z4296 u84 84)⟩,⟨⟨(R u87 Z1181 87),Z5834,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u40 (R u8 Z2062 8) 40),Z7027,(R u40 (R u8 Z2062 8) 40),(R u40 (R u8 Z2062 8) 40)⟩,(R u90 Z2988 90),Z4652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5199 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u22 Z1214 22),(R Z5996 u94 94),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2203,(R (R Z7151 u64 64) u128 128),Z2203,Z2203⟩,(R Z3073 u64 64)⟩,⟨⟨(R u22 (R u8 Z263 8) 22),(R Z5364 u84 84),(R u22 (R u8 Z263 8) 22),(R u22 (R u8 Z263 8) 22)⟩,⟨Z1431,Z6434,Z1431,Z1431⟩,⟨(R u45 Z2334 45),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3488⟩,⟨⟨(R u109 Z659 109),Z5682,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1626,Z6780,Z1626,Z1626⟩,⟨(R u113 Z2603 113),Z7570,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3835⟩,⟨⟨Z999,Z5769,Z999,Z999⟩,⟨(R Z1889 u104 104),(R (R (R Z6931 u16 16) u64 64) u128 128),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u87 Z2822 87),(R Z7769 u94 94),(R u87 Z2822 87),(R u87 Z2822 87)⟩,Z4520⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5258,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 Z1286 90),(R Z6068 u94 94),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u107 Z2230 107),(R Z7294 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u62 (R u45 Z3113 45) 62)⟩,⟨⟨(R u40 (R u8 Z357 8) 40),(R Z5383 u84 84),(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨Z1505,(R Z6534 u94 94),Z1505,Z1505⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7425 u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3589⟩,⟨⟨(R (R u78 Z723 78) u94 94),Z5704,(R (R u78 Z723 78) u94 94),(R (R u78 Z723 78) u94 94)⟩,⟨(R (R Z1677 u94 94) u128 128),(R Z6809 u94 94),(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨Z2662,Z7608,Z2662,Z2662⟩,Z3879⟩,⟨⟨(R Z1093 u86 86),Z5793,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1979,(R (R Z6958 u64 64) u128 128),Z1979,Z1979⟩,⟨(R u40 Z2856 40),(R (R Z7829 u64 64) u128 128),(R u40 Z2856 40),(R u40 Z2856 40)⟩,Z4556⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5278,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u90 Z1355 90) u94 94),Z6218,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u43 Z2248 43),(R Z7330 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3211⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z5405 u84 84),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1573,Z6638,Z1573,Z1573⟩,⟨(R u113 Z2512 113),(R (R Z7467 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3707⟩,⟨⟨Z813,Z5726,Z813,Z813⟩,⟨Z1774,Z6844,Z1774,Z1774⟩,⟨(R u113 Z2712 113),(R Z7653 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z4228⟩,⟨⟨(R u22 Z1111 22),Z5817,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2048,Z6994,Z2048,Z2048⟩,(R u113 Z2928 113),Z4602⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z5303,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1388,Z6302,Z1388,Z1388⟩,⟨(R u109 Z2313 109),(R Z7358 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3339⟩,⟨⟨(R u12 Z568 12),Z5662,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1605,(R Z6722 u94 94),Z1605,Z1605⟩,⟨(R u113 Z2549 113),Z7508,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3762⟩,⟨⟨Z936,Z5747,Z936,Z936⟩,⟨(R u40 Z1838 40),(R (R Z6883 u64 64) u128 128),(R u40 Z1838 40),(R u40 Z1838 40)⟩,⟨(R Z2781 u126 126),(R (R Z7684 u64 64) u128 128),(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z4470⟩,⟨⟨(R u87 Z1185 87),Z5846,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u40 Z2066 40),(R (R Z7036 u64 64) u128 128),(R u40 Z2066 40),(R u40 Z2066 40)⟩,(R u43 Z3002 43),Z4662⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5203 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u8 Z1218 8),(R (R Z6028 u64 64) u128 128),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u43 Z2214 43),(R Z7184 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3087⟩,⟨⟨Z300,(R Z5369 u84 84),Z300,Z300⟩,⟨(R u90 Z1443 90),(R (R Z6448 u64 64) u128 128),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u109 Z2357 109),Z7401,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3501⟩,⟨⟨(R u78 Z698 78),Z5688,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R (R Z1648 u16 16) u64 64),Z6788,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2617 113),(R (R Z7577 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3859⟩,⟨⟨Z1003,Z5774,Z1003,Z1003⟩,⟨(R u109 Z1924 109),Z6936,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u87 Z2831 87),(R (R (R Z7775 u64 64) u94 94) u128 128),(R u87 Z2831 87),(R u87 Z2831 87)⟩,Z4529⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5263,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1306,(R Z6108 u16 16),Z1306,Z1306⟩,⟨(R u107 Z2235 107),(R Z7299 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u8 Z365 8),(R Z5389 u84 84),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1510,(R Z6582 u94 94),Z1510,Z1510⟩,⟨(R Z2483 u104 104),Z7432,(R Z2483 u104 104),(R Z2483 u104 104)⟩,Z3616⟩,⟨⟨(R Z748 u16 16),Z5711,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6819,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2671,(R (R Z7626 u64 64) u128 128),Z2671,Z2671⟩,Z3883⟩,⟨⟨(R u22 Z1099 22),Z5798,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R Z1991 u104 104),Z6966,(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2873,(R (R Z7848 u64 64) u128 128),Z2873,Z2873⟩,Z4569⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5282,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z6244 u16 16),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u107 Z2269 107),(R (R Z7334 u16 16) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z5411 u84 84),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1579,Z6682,Z1579,Z1579⟩,⟨(R u113 Z2517 113),Z7483,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3715⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5732,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1782,(R Z6851 u94 94),Z1782,Z1782⟩,⟨(R u113 Z2725 113),(R Z7658 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z4240⟩,⟨⟨(R u22 Z1115 22),Z5822,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R u40 Z2054 40),(R Z7001 u94 94),(R u40 Z2054 40),(R u40 Z2054 40)⟩,(R u62 Z2947 62),Z4620⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5309,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1408,Z6332,Z1408,Z1408⟩,⟨(R u109 Z2317 109),(R (R Z7366 u16 16) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3413⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z5667,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u87 Z1609 87),Z6740,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2553 113),Z7526,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3767⟩,⟨⟨(R u87 Z980 87),Z5754,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u40 Z1850 40),(R Z6892 u94 94),(R u40 Z1850 40),(R u40 Z1850 40)⟩,⟨(R (R Z2786 u86 86) u126 126),(R (R (R Z7704 u64 64) u94 94) u128 128),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩,Z4484⟩,⟨⟨(R u87 Z1189 87),Z5853,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7064 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u43 Z3018 43),Z4684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4706,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1196 87),Z5865,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7106 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u65 Z227 65),(R Z5356 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1413,(R Z6366 u94 94),Z1413,Z1413⟩,⟨(R u109 Z2324 109),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3437⟩,⟨⟨(R u45 Z633 45),Z5673,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1614,(R Z6767 u16 16),Z1614,Z1614⟩,⟨(R u113 Z2558 113),(R Z7537 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3800⟩,⟨⟨Z992,Z5760,Z992,Z992⟩,⟨Z1879,(R Z6919 u16 16),Z1879,Z1879⟩,⟨Z2815,(R Z7737 u94 94),Z2815,Z2815⟩,Z4498⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5248,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1254,Z6046,Z1254,Z1254⟩,⟨(R u43 Z2222 43),(R Z7257 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u87 Z343 87),(R Z5375 u84 84),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1467,Z6476,Z1467,Z1467⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7411,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3555⟩,⟨⟨(R u78 Z712 78),Z5694,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1657,Z6796,Z1657,Z1657⟩,⟨Z2646,Z7593,Z2646,Z2646⟩,Z3866⟩,⟨⟨Z1008,Z5782,Z1008,Z1008⟩,⟨Z1943,Z6943,Z1943,Z1943⟩,⟨Z2841,(R Z7791 u94 94),Z2841,Z2841⟩,Z4538⟩⟩,⟨⟨⟨Z87,Z5269,Z87,Z87⟩,⟨(R u90 Z1342 90),(R Z6134 u94 94),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2240 107),(R Z7310 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u62 Z3176 62)⟩,⟨⟨(R u1 Z414 1),(R Z5396 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1517 u94 94),(R (R (R Z6597 u64 64) u94 94) u128 128),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u49 Z2505 49),(R (R Z7452 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3632⟩,⟨⟨Z772,Z5718,Z772,Z772⟩,⟨Z1755,Z6826,Z1755,Z1755⟩,⟨(R Z2679 u84 84),(R Z7634 u94 94),(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z4208⟩,⟨⟨(R u22 Z1104 22),Z5806,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1996,Z6977,Z1996,Z1996⟩,(R (R Z2890 u104 104) u128 128),Z4580⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z5291,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1371,(R (R Z6260 u16 16) u94 94),Z1371,Z1371⟩,⟨(R u107 Z2276 107),(R Z7341 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u43 Z531 43),Z5654,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1591,(R (R Z6700 u64 64) u128 128),Z1591,Z1591⟩,⟨(R u49 Z2523 49),(R Z7492 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3733⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5738,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1818 107),(R (R Z6862 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u62 Z2748 62),(R (R Z7672 u64 64) u128 128),(R u62 Z2748 62),(R u62 Z2748 62)⟩,(R Z4284 u84 84)⟩,⟨⟨(R u87 Z1178 87),Z5828,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u40 (R u8 Z2059 8) 40),(R Z7007 u94 94),(R u40 (R u8 Z2059 8) 40),(R u40 (R u8 Z2059 8) 40)⟩,(R u90 Z2976 90),Z4636⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5196 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1201,Z5976,Z1201,Z1201⟩,⟨Z2177,(R (R Z7136 u64 64) u128 128),Z2177,Z2177⟩,(R u107 Z3045 107)⟩,⟨⟨(R u65 Z239 65),(R Z5360 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1422,(R (R Z6400 u64 64) u128 128),Z1422,Z1422⟩,⟨(R u109 Z2328 109),(R Z7392 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3463⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z5677,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u87 Z1618 87),(R Z6774 u16 16),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2579 49),(R (R Z7566 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3823⟩,⟨⟨Z996,Z5764,Z996,Z996⟩,⟨(R Z1886 u104 104),(R Z6924 u16 16),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨Z2819,(R (R Z7762 u64 64) u128 128),Z2819,Z2819⟩,Z4512⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5254,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z1281 90),Z6058,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u107 Z2227 107),(R (R Z7289 u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3105⟩,⟨⟨(R Z348 u72 72),(R Z5379 u84 84),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1490,(R (R Z6492 u64 64) u128 128),Z1490,Z1490⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7418,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3572⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z5699,(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨(R (R Z1673 u94 94) u128 128),(R (R Z6805 u64 64) u128 128),(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨Z2651,(R Z7601 u94 94),Z2651,Z2651⟩,Z3875⟩,⟨⟨(R Z1068 u23 23),Z5790,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u40 Z1956 40),Z6949,(R u40 Z1956 40),(R u40 Z1956 40)⟩,⟨(R u40 Z2850 40),(R (R (R Z7796 u64 64) u94 94) u128 128),(R u40 Z2850 40),(R u40 Z2850 40)⟩,Z4550⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5274,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u90 Z1349 90),Z6160,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u43 Z2244 43),(R (R Z7323 u16 16) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R (R u62 Z3181 62) u64 64)⟩,⟨⟨Z459,(R Z5402 u84 84),Z459,Z459⟩,⟨(R u62 (R u22 Z1528 22) 62),Z6614,(R u62 (R u22 Z1528 22) 62),(R u62 (R u22 Z1528 22) 62)⟩,⟨(R u113 Z2509 113),(R Z7459 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3639⟩,⟨⟨Z776,Z5722,Z776,Z776⟩,⟨Z1770,Z6840,Z1770,Z1770⟩,⟨(R u49 Z2688 49),Z7648,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z4218⟩,⟨⟨(R u22 Z1108 22),Z5811,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R Z2044 u104 104),(R (R Z6981 u64 64) u128 128),(R Z2044 u104 104),(R Z2044 u104 104)⟩,(R u49 Z2902 49),Z4598⟩⟩,⟨⟨⟨(R u12 Z161 12),Z5297,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1384,Z6296,Z1384,Z1384⟩,⟨(R u45 Z2308 45),(R (R Z7353 u16 16) u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3322⟩,⟨⟨(R u107 Z557 107),Z5658,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1602,(R Z6715 u16 16),Z1602,Z1602⟩,⟨(R u49 Z2529 49),Z7502,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3758⟩,⟨⟨(R Z907 u26 26),Z5743,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u107 Z1830 107),(R (R Z6877 u64 64) u128 128),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u62 (R u22 Z2754 22) 62),(R (R Z7681 u64 64) u128 128),(R u62 (R u22 Z2754 22) 62),(R u62 (R u22 Z2754 22) 62)⟩,(R Z4304 u84 84)⟩,⟨⟨(R u87 Z1182 87),Z5836,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u40 Z2063 40),(R (R Z7030 u64 64) u128 128),(R u40 Z2063 40),(R u40 Z2063 40)⟩,(R u90 Z2992 90),Z4656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5200 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u22 (R u8 Z1215 8) 22),Z6012,(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨Z2204,(R (R Z7169 u64 64) u128 128),Z2204,Z2204⟩,(R Z3075 u64 64)⟩,⟨⟨(R u78 Z282 78),(R Z5365 u84 84),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u12 Z1432 12),Z6436,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3489⟩,⟨⟨(R u109 Z660 109),Z5683,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1627,Z6781,Z1627,Z1627⟩,⟨(R u113 Z2604 113),Z7573,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3847⟩,⟨⟨Z1000,Z5770,Z1000,Z1000⟩,⟨Z1890,Z6932,Z1890,Z1890⟩,⟨(R u87 Z2823 87),(R Z7771 u94 94),(R u87 Z2823 87),(R u87 Z2823 87)⟩,Z4522⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5259,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u90 Z1287 90),Z6086,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u107 Z2232 107),(R Z7295 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨(R u8 Z359 8),(R Z5384 u84 84),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1506,Z6554,Z1506,Z1506⟩,⟨Z2435,Z7426,Z2435,Z2435⟩,Z3613⟩,⟨⟨Z724,Z5708,Z724,Z724⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6813,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2665,(R (R Z7611 u64 64) u128 128),Z2665,Z2665⟩,Z3880⟩,⟨⟨(R u22 Z1096 22),Z5795,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1988,Z6959,Z1988,Z1988⟩,⟨(R u40 Z2859 40),Z7843,(R u40 Z2859 40),(R u40 Z2859 40)⟩,Z4560⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5279,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z6234 u16 16),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u43 (R u12 Z2249 12) 43),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u78 Z492 78),(R Z5407 u84 84),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1575,(R (R Z6650 u64 64) u128 128),Z1575,Z1575⟩,⟨(R u113 Z2513 113),(R (R Z7473 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3708⟩,⟨⟨(R u78 Z819 78),Z5727,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1775,(R (R Z6847 u64 64) u128 128),Z1775,Z1775⟩,⟨(R u113 Z2713 113),(R Z7655 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4232⟩,⟨⟨(R u22 Z1112 22),Z5818,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R u40 Z2050 40),Z6996,(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R u113 Z2937 113),Z4603⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z5304,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1391,Z6304,Z1391,Z1391⟩,⟨(R u109 Z2314 109),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3395⟩,⟨⟨(R u12 Z579 12),Z5663,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u87 Z1606 87),Z6727,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2550 113),Z7510,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3763⟩,⟨⟨(R Z959 u23 23),Z5749,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1840,(R Z6885 u16 16),Z1840,Z1840⟩,⟨(R (R Z2782 u86 86) u126 126),(R (R Z7686 u64 64) u128 128),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩,Z4472⟩,⟨⟨(R u87 Z1186 87),Z5847,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u40 (R u8 Z2067 8) 40),(R Z7056 u16 16),(R u40 (R u8 Z2067 8) 40),(R u40 (R u8 Z2067 8) 40)⟩,(R u43 Z3005 43),Z4664⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5204 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u8 Z1220 8),Z6032,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u43 Z2216 43),(R (R Z7201 u64 64) u128 128),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3092⟩,⟨⟨(R u8 Z309 8),(R Z5370 u84 84),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1446,(R Z6458 u94 94),Z1446,Z1446⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7402 u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3506⟩,⟨⟨(R u78 Z699 78),Z5689,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R Z1649 u16 16) u64 64),Z6789,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨Z2626,Z7584,Z2626,Z2626⟩,Z3860⟩,⟨⟨Z1004,Z5775,Z1004,Z1004⟩,⟨(R u109 Z1925 109),(R Z6937 u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u87 Z2832 87),(R Z7777 u94 94),(R u87 Z2832 87),(R u87 Z2832 87)⟩,Z4532⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5264,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 Z1335 90),Z6112,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u107 Z2236 107),(R Z7302 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u40 (R u8 Z366 8) 40),(R Z5391 u84 84),(R u40 (R u8 Z366 8) 40),(R u40 (R u8 Z366 8) 40)⟩,⟨(R Z1513 u94 94),(R Z6584 u94 94),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R Z2484 u128 128),(R (R Z7433 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3617⟩,⟨⟨(R Z749 u16 16),Z5712,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6820 u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2675,Z7628,Z2675,Z2675⟩,Z3885⟩,⟨⟨(R u22 Z1100 22),Z5799,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R Z1992 u104 104),Z6967,(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨Z2879,(R (R Z7850 u64 64) u128 128),Z2879,Z2879⟩,Z4570⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5285,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1360,(R Z6246 u16 16),Z1360,Z1360⟩,⟨(R u107 Z2270 107),(R Z7335 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3237⟩,⟨⟨(R u90 Z505 90),(R Z5412 u84 84),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1582,(R (R Z6688 u64 64) u128 128),Z1582,Z1582⟩,⟨(R u113 Z2518 113),(R (R Z7485 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3716⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5733,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1784,(R Z6852 u94 94),Z1784,Z1784⟩,⟨(R u113 Z2726 113),(R (R (R Z7659 u64 64) u94 94) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4244⟩,⟨⟨(R u22 Z1119 22),Z5823,(R u22 Z1119 22),(R u22 Z1119 22)⟩,⟨(R u40 Z2055 40),(R Z7002 u94 94),(R u40 Z2055 40),(R u40 Z2055 40)⟩,(R u62 Z2952 62),Z4624⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5352 u84 84),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1409,Z6334,Z1409,Z1409⟩,⟨(R u109 Z2320 109),(R (R Z7368 u16 16) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3418⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z5668,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1610,(R (R Z6747 u64 64) u128 128),Z1610,Z1610⟩,⟨(R u113 Z2554 113),Z7527,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3773⟩,⟨⟨(R u87 Z981 87),Z5755,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1853,Z6897,Z1853,Z1853⟩,⟨Z2787,Z7708,Z2787,Z2787⟩,Z4488⟩,⟨⟨(R u87 Z1190 87),Z5854,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u107 Z3028 107),Z4693⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4708,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1197 87),Z5867,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2155,(R (R Z7117 u64 64) u128 128),Z2155,Z2155⟩,(R u107 Z3041 107)⟩,⟨⟨(R u65 Z232 65),(R Z5357 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u12 Z1419 12),(R Z6368 u94 94),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2325 109),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3439⟩,⟨⟨(R u45 Z634 45),Z5674,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u87 Z1615 87),(R Z6769 u16 16),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨Z2574,(R (R (R Z7538 u64 64) u94 94) u128 128),Z2574,Z2574⟩,Z3818⟩,⟨⟨Z993,Z5761,Z993,Z993⟩,⟨Z1883,(R Z6920 u16 16),Z1883,Z1883⟩,⟨Z2816,(R Z7738 u94 94),Z2816,Z2816⟩,Z4500⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5250,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1275 u26 26),Z6052,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u43 Z2224 43),(R (R (R Z7264 u64 64) u94 94) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3102⟩,⟨⟨Z344,(R Z5376 u84 84),Z344,Z344⟩,⟨Z1468,Z6478,Z1468,Z1468⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7413,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3557⟩,⟨⟨(R u78 Z715 78),Z5695,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1659,(R Z6797 u94 94),Z1659,Z1659⟩,⟨Z2647,(R (R Z7596 u64 64) u128 128),Z2647,Z2647⟩,Z3868⟩,⟨⟨Z1009,Z5783,Z1009,Z1009⟩,⟨(R u40 Z1944 40),Z6944,(R u40 Z1944 40),(R u40 Z1944 40)⟩,⟨(R u40 Z2843 40),(R Z7792 u94 94),(R u40 Z2843 40),(R u40 Z2843 40)⟩,Z4540⟩⟩,⟨⟨⟨Z88,Z5270,Z88,Z88⟩,⟨(R u90 Z1343 90),(R Z6136 u94 94),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2241 107),(R Z7315 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u62 Z3177 62)⟩,⟨⟨(R u65 Z434 65),(R Z5398 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1518,(R (R (R Z6598 u64 64) u94 94) u128 128),Z1518,Z1518⟩,⟨(R u113 Z2506 113),(R Z7453 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3633⟩,⟨⟨Z773,Z5719,Z773,Z773⟩,⟨Z1756,(R (R Z6828 u64 64) u128 128),Z1756,Z1756⟩,⟨(R Z2680 u84 84),Z7639,(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z4212⟩,⟨⟨(R u22 Z1105 22),Z5807,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u40 Z2006 40),Z6978,(R u40 Z2006 40),(R u40 Z2006 40)⟩,(R (R Z2891 u104 104) u128 128),Z4592⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z5293,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1377,(R Z6278 u16 16),Z1377,Z1377⟩,⟨(R Z2294 u76 76),(R (R (R Z7342 u16 16) u64 64) u128 128),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3263⟩,⟨⟨(R u107 Z551 107),Z5655,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1599,(R (R Z6708 u64 64) u128 128),Z1599,Z1599⟩,⟨(R u49 Z2525 49),Z7496,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3735⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5739,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1819 107),Z6867,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u62 (R u22 Z2749 22) 62),Z7678,(R u62 (R u22 Z2749 22) 62),(R u62 (R u22 Z2749 22) 62)⟩,(R Z4288 u84 84)⟩,⟨⟨(R u87 Z1179 87),Z5831,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u40 Z2060 40),(R (R (R Z7008 u64 64) u94 94) u128 128),(R u40 Z2060 40),(R u40 Z2060 40)⟩,(R u90 Z2982 90),Z4640⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5197 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 Z1212 22),Z5982,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2178,(R Z7141 u94 94),Z2178,Z2178⟩,Z3052⟩,⟨⟨Z244,(R Z5362 u84 84),Z244,Z244⟩,⟨(R u12 Z1423 12),Z6404,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u45 Z2330 45),(R Z7393 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3465⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z5679,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1621,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1621,Z1621⟩,⟨(R u49 Z2588 49),Z7568,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3825⟩,⟨⟨Z997,Z5765,Z997,Z997⟩,⟨Z1887,(R Z6927 u16 16),Z1887,Z1887⟩,⟨(R u87 Z2820 87),(R (R Z7765 u64 64) u128 128),(R u87 Z2820 87),(R u87 Z2820 87)⟩,Z4514⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5255,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 Z1283 90),Z6062,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u107 Z2228 107),(R (R Z7291 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨(R u8 Z354 8),(R Z5381 u84 84),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1503,(R Z6498 u94 94),Z1503,Z1503⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7419,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3575⟩,⟨⟨(R (R u78 Z721 78) u94 94),Z5701,(R (R u78 Z721 78) u94 94),(R (R u78 Z721 78) u94 94)⟩,⟨(R (R Z1674 u94 94) u128 128),Z6806,(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨Z2659,(R Z7603 u94 94),Z2659,Z2659⟩,Z3876⟩,⟨⟨(R u87 Z1082 87),Z5791,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1962,(R Z6950 u94 94),Z1962,Z1962⟩,⟨(R u40 Z2852 40),(R (R Z7814 u64 64) u128 128),(R u40 Z2852 40),(R u40 Z2852 40)⟩,Z4552⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5276,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u90 Z1353 90),(R (R Z6168 u64 64) u128 128),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2245 43),(R Z7327 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R (R u62 Z3182 62) u64 64)⟩,⟨⟨(R u12 Z474 12),(R Z5403 u84 84),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R u62 (R u22 Z1534 22) 62),(R (R Z6626 u64 64) u128 128),(R u62 (R u22 Z1534 22) 62),(R u62 (R u22 Z1534 22) 62)⟩,⟨(R u113 Z2510 113),(R (R (R Z7460 u64 64) u94 94) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3651⟩,⟨⟨(R u78 Z806 78),Z5724,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1771,Z6841,Z1771,Z1771⟩,⟨(R u49 Z2694 49),Z7650,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z4220⟩,⟨⟨(R u22 Z1109 22),Z5813,(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨(R Z2046 u104 104),(R Z6983 u94 94),(R Z2046 u104 104),(R Z2046 u104 104)⟩,Z2916,Z4600⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z5298,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1385,Z6298,Z1385,Z1385⟩,⟨(R u45 Z2311 45),(R Z7354 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3326⟩,⟨⟨(R u107 Z558 107),Z5659,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u87 Z1603 87),Z6719,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u49 Z2530 49),(R Z7503 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3759⟩,⟨⟨(R u90 Z929 90),Z5744,(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1833,(R (R Z6880 u64 64) u128 128),Z1833,Z1833⟩,⟨Z2763,Z7682,Z2763,Z2763⟩,(R Z4312 u84 84)⟩,⟨⟨(R u87 Z1183 87),Z5838,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u40 (R u8 Z2064 8) 40),Z7031,(R u40 (R u8 Z2064 8) 40),(R u40 (R u8 Z2064 8) 40)⟩,(R Z2993 u126 126),Z4658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5201 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1216 22),Z6014,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2206,(R (R Z7172 u64 64) u128 128),Z2206,Z2206⟩,(R Z3077 u64 64)⟩,⟨⟨(R u78 Z291 78),(R Z5367 u84 84),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u12 Z1433 12),Z6440,(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7398,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3498⟩,⟨⟨(R u109 Z663 109),Z5684,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1630,Z6783,Z1630,Z1630⟩,⟨(R u113 Z2605 113),Z7574,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3854⟩,⟨⟨Z1001,Z5771,Z1001,Z1001⟩,⟨(R u45 Z1892 45),Z6933,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u87 Z2828 87),(R Z7772 u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩,Z4524⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5260,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1292,Z6094,Z1292,Z1292⟩,⟨(R u107 Z2233 107),(R Z7297 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u40 (R u8 Z360 8) 40),(R Z5385 u84 84),(R u40 (R u8 Z360 8) 40),(R u40 (R u8 Z360 8) 40)⟩,⟨Z1507,(R (R Z6568 u64 64) u128 128),Z1507,Z1507⟩,⟨(R (R Z2458 u16 16) u64 64),Z7429,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3614⟩,⟨⟨(R Z746 u16 16),Z5709,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6814,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2666,(R (R Z7617 u64 64) u128 128),Z2666,Z2666⟩,Z3881⟩,⟨⟨(R u22 Z1097 22),Z5796,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1989,Z6961,Z1989,Z1989⟩,⟨Z2867,(R (R Z7845 u64 64) u128 128),Z2867,Z2867⟩,Z4564⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5280,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u90 Z1357 90),(R Z6236 u16 16),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z7332 u16 16),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z5408 u84 84),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1576,Z6674,Z1576,Z1576⟩,⟨(R u113 Z2515 113),Z7479,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3710⟩,⟨⟨(R (R Z828 u72 72) u76 76),Z5729,(R (R Z828 u72 72) u76 76),(R (R Z828 u72 72) u76 76)⟩,⟨Z1780,(R Z6848 u94 94),Z1780,Z1780⟩,⟨(R u113 Z2714 113),(R Z7656 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4234⟩,⟨⟨(R u22 Z1113 22),Z5819,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u40 Z2051 40),Z6997,(R u40 Z2051 40),(R u40 Z2051 40)⟩,Z2942,Z4604⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z5306,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1392,(R Z6314 u94 94),Z1392,Z1392⟩,⟨(R u109 Z2315 109),(R (R Z7362 u16 16) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3397⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z5664,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u87 Z1607 87),(R (R Z6730 u64 64) u128 128),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2551 113),(R (R Z7511 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3764⟩,⟨⟨(R Z962 u23 23),Z5751,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1841,Z6886,Z1841,Z1841⟩,⟨(R (R Z2784 u86 86) u126 126),(R (R Z7687 u64 64) u128 128),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩,Z4478⟩,⟨⟨(R u87 Z1187 87),Z5849,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u40 (R u8 Z2068 8) 40),(R Z7058 u16 16),(R u40 (R u8 Z2068 8) 40),(R u40 (R u8 Z2068 8) 40)⟩,(R u43 Z3007 43),Z4672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5205 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u8 Z1221 8),(R Z6040 u16 16),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u43 Z2217 43),(R Z7229 u94 94),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3098⟩,⟨⟨(R u87 Z340 87),(R Z5372 u84 84),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u90 Z1452 90),(R Z6460 u94 94),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u109 Z2360 109),Z7406,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3519⟩,⟨⟨(R u78 Z702 78),Z5690,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z6792 u64 64) u128 128),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2628,(R (R Z7587 u64 64) u128 128),Z2628,Z2628⟩,Z3861⟩,⟨⟨Z1005,Z5778,Z1005,Z1005⟩,⟨(R u109 Z1930 109),Z6938,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u87 Z2833 87),(R (R (R Z7781 u64 64) u94 94) u128 128),(R u87 Z2833 87),(R u87 Z2833 87)⟩,Z4534⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5265,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u90 Z1336 90),Z6116,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u107 Z2237 107),(R Z7303 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u40 (R u8 Z369 8) 40),(R Z5392 u84 84),(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,⟨(R Z1514 u94 94),(R Z6586 u94 94),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R (R Z2485 u104 104) u128 128),(R Z7444 u94 94),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,Z3618⟩,⟨⟨Z750,Z5713,Z750,Z750⟩,⟨Z1731,Z6822,Z1731,Z1731⟩,⟨(R Z2676 u84 84),(R (R Z7629 u64 64) u128 128),(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3886⟩,⟨⟨(R u22 Z1101 22),Z5801,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R Z1993 u104 104),(R (R Z6970 u64 64) u128 128),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨(R (R Z2887 u104 104) u128 128),(R (R Z7851 u64 64) u128 128),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩,Z4571⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5286,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1361,(R Z6248 u16 16),Z1361,Z1361⟩,⟨(R u107 Z2271 107),(R Z7336 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R Z3258 u128 128)⟩,⟨⟨Z512,(R Z5414 u84 84),Z512,Z512⟩,⟨Z1584,Z6690,Z1584,Z1584⟩,⟨(R u113 Z2519 113),(R (R Z7487 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3718⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5734,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u43 Z1789 43),(R Z6853 u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2731,Z7663,Z2731,Z2731⟩,Z4252⟩,⟨⟨(R u87 Z1175 87),Z5824,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u40 (R u8 Z2056 8) 40),(R Z7004 u94 94),(R u40 (R u8 Z2056 8) 40),(R u40 (R u8 Z2056 8) 40)⟩,(R u62 Z2957 62),Z4626⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5353 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1410,Z6336,Z1410,Z1410⟩,⟨(R u109 Z2321 109),(R (R (R (R Z7369 u16 16) u64 64) u94 94) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3432⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z5669,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1611,(R Z6755 u94 94),Z1611,Z1611⟩,⟨(R u113 Z2555 113),(R (R Z7530 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3774⟩,⟨⟨(R Z986 u84 84),Z5756,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u40 Z1856 40),(R (R Z6900 u64 64) u128 128),(R u40 Z1856 40),(R u40 Z1856 40)⟩,⟨Z2795,(R (R Z7711 u64 64) u128 128),Z2795,Z2795⟩,Z4492⟩,⟨⟨(R u87 Z1192 87),Z5856,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7073 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u107 Z3031 107),Z4694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4710,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1199 87),Z5870,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2175,(R Z7128 u94 94),Z2175,Z2175⟩,(R u107 Z3042 107)⟩,⟨⟨(R u65 Z233 65),(R Z5358 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1420,Z6384,Z1420,Z1420⟩,⟨(R u109 Z2326 109),(R Z7388 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3460⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5675,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u87 Z1616 87),(R (R Z6770 u16 16) u94 94),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u49 Z2576 49),Z7562,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3820⟩,⟨⟨Z994,Z5762,Z994,Z994⟩,⟨(R Z1884 u104 104),(R Z6922 u16 16),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u87 Z2817 87),(R (R (R Z7740 u64 64) u94 94) u128 128),(R u87 Z2817 87),(R u87 Z2817 87)⟩,Z4504⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5251,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1276 u26 26),Z6054,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u43 Z2225 43),(R (R Z7277 u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u87 Z345 87),(R Z5377 u84 84),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1471,Z6480,Z1471,Z1471⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7414 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3560⟩,⟨⟨(R (R u78 Z718 78) u94 94),Z5697,(R (R u78 Z718 78) u94 94),(R (R u78 Z718 78) u94 94)⟩,⟨Z1668,Z6801,Z1668,Z1668⟩,⟨Z2648,(R Z7597 u94 94),Z2648,Z2648⟩,Z3873⟩,⟨⟨Z1042,Z5785,Z1042,Z1042⟩,⟨Z1949,(R (R Z6945 u64 64) u128 128),Z1949,Z1949⟩,⟨(R u40 Z2846 40),(R (R (R Z7793 u64 64) u94 94) u128 128),(R u40 Z2846 40),(R u40 Z2846 40)⟩,Z4542⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5272,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u90 Z1347 90),Z6154,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2242,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2242,Z2242⟩,(R (R u62 Z3179 62) u64 64)⟩,⟨⟨(R u65 Z440 65),(R Z5399 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u22 Z1521 22),(R (R (R Z6599 u64 64) u94 94) u128 128),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u113 Z2507 113),(R Z7456 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3635⟩,⟨⟨Z774,Z5720,Z774,Z774⟩,⟨Z1768,(R (R Z6838 u64 64) u128 128),Z1768,Z1768⟩,⟨Z2681,(R Z7643 u94 94),Z2681,Z2681⟩,Z4216⟩,⟨⟨(R u22 Z1106 22),Z5808,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z2008,Z6979,Z2008,Z2008⟩,(R (R Z2892 u104 104) u128 128),Z4593⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z5294,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1378,(R Z6280 u16 16),Z1378,Z1378⟩,⟨(R u45 Z2300 45),(R Z7349 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3317⟩,⟨⟨(R u107 Z554 107),Z5656,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u87 Z1600 87),(R (R Z6712 u64 64) u128 128),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u49 Z2526 49),Z7497,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3739⟩,⟨⟨Z883,Z5740,Z883,Z883⟩,⟨(R u107 Z1827 107),(R (R Z6868 u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u22 Z2750 22),Z7679,(R u22 Z2750 22),(R u22 Z2750 22)⟩,(R Z4292 u84 84)⟩,⟨⟨(R u87 Z1180 87),Z5832,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u40 Z2061 40),Z7012,(R u40 Z2061 40),(R u40 Z2061 40)⟩,(R u90 Z2987 90),Z4648⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5198 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 (R u8 Z1213 8) 22),(R Z5994 u94 94),(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨Z2202,(R (R (R Z7144 u64 64) u94 94) u128 128),Z2202,Z2202⟩,Z3067⟩,⟨⟨Z247,(R Z5363 u84 84),Z247,Z247⟩,⟨(R u12 Z1430 12),(R Z6416 u94 94),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3467⟩,⟨⟨(R u109 Z657 109),Z5681,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1625,Z6779,Z1625,Z1625⟩,⟨(R u113 Z2602 113),(R Z7569 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3830⟩,⟨⟨Z998,Z5767,Z998,Z998⟩,⟨(R Z1888 u104 104),(R Z6928 u16 16),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2821,(R (R Z7767 u64 64) u128 128),Z2821,Z2821⟩,Z4516⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5257,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u90 Z1284 90),(R Z6066 u94 94),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u107 Z2229 107),(R Z7293 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u62 (R u45 Z3111 45) 62)⟩,⟨⟨(R u8 Z356 8),(R Z5382 u84 84),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1504,Z6518,Z1504,Z1504⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7422 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3578⟩,⟨⟨(R (R u78 Z722 78) u94 94),Z5702,(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨(R (R Z1675 u94 94) u128 128),Z6808,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨Z2660,(R (R (R Z7604 u64 64) u94 94) u128 128),Z2660,Z2660⟩,Z3878⟩,⟨⟨(R u87 Z1083 87),Z5792,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1976,Z6955,Z1976,Z1976⟩,⟨Z2853,(R (R Z7817 u64 64) u128 128),Z2853,Z2853⟩,Z4554⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5277,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z6198 u94 94),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z7328 u16 16),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,(R (R u62 Z3184 62) u64 64)⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z5404 u84 84),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1572,(R (R Z6628 u64 64) u128 128),Z1572,Z1572⟩,⟨(R u113 Z2511 113),Z7464,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3652⟩,⟨⟨(R u78 Z807 78),Z5725,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1772,Z6843,Z1772,Z1772⟩,⟨(R u113 Z2708 113),(R Z7652 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4224⟩,⟨⟨(R u22 Z1110 22),Z5815,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R Z2047 u104 104),(R Z6992 u94 94),(R Z2047 u104 104),(R Z2047 u104 104)⟩,(R u113 Z2924 113),Z4601⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z5299,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1386,Z6300,Z1386,Z1386⟩,⟨(R u45 Z2312 45),(R Z7357 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3328⟩,⟨⟨(R Z559 u76 76),Z5660,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1604,Z6721,Z1604,Z1604⟩,⟨(R u49 Z2532 49),Z7507,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3760⟩,⟨⟨(R (R Z932 u84 84) u86 86),Z5746,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1837,(R (R Z6882 u64 64) u128 128),Z1837,Z1837⟩,⟨Z2772,Z7683,Z2772,Z2772⟩,Z4469⟩,⟨⟨(R u87 Z1184 87),Z5843,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u40 (R u8 Z2065 8) 40),(R (R Z7033 u64 64) u128 128),(R u40 (R u8 Z2065 8) 40),(R u40 (R u8 Z2065 8) 40)⟩,Z2999,Z4660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5202 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 (R u8 Z1217 8) 22),(R (R Z6026 u64 64) u128 128),(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨(R u43 Z2213 43),(R Z7176 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z3078 u64 64)⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R Z5368 u84 84),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R u90 Z1440 90),(R (R Z6446 u64 64) u128 128),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u109 Z2356 109),Z7399,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3500⟩,⟨⟨(R u109 Z664 109),Z5686,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1636,(R Z6784 u94 94),Z1636,Z1636⟩,⟨(R u113 Z2614 113),Z7576,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3858⟩,⟨⟨Z1002,Z5773,Z1002,Z1002⟩,⟨(R u109 Z1918 109),Z6934,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u87 Z2829 87),(R Z7774 u94 94),(R u87 Z2829 87),(R u87 Z2829 87)⟩,Z4528⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5261,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1293,(R (R Z6098 u64 64) u128 128),Z1293,Z1293⟩,⟨(R u107 Z2234 107),(R (R Z7298 u16 16) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u40 (R u8 Z363 8) 40),(R Z5387 u84 84),(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨Z1509,(R Z6574 u94 94),Z1509,Z1509⟩,⟨(R (R Z2482 u104 104) u128 128),Z7430,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,Z3615⟩,⟨⟨(R Z747 u16 16),Z5710,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6817 u64 64) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2668,Z7623,Z2668,Z2668⟩,Z3882⟩,⟨⟨(R u22 Z1098 22),Z5797,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R Z1990 u104 104),(R Z6962 u94 94),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2870,(R (R Z7847 u64 64) u128 128),Z2870,Z2870⟩,Z4568⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5281,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z6240 u16 16),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 (R u12 Z2252 12) 43),(R Z7333 u16 16),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u78 Z503 78),(R Z5409 u84 84),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1578,Z6676,Z1578,Z1578⟩,⟨(R u113 Z2516 113),(R (R Z7482 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3713⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5731,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1781,(R Z6849 u94 94),Z1781,Z1781⟩,⟨(R u113 Z2720 113),(R Z7657 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4236⟩,⟨⟨(R u22 Z1114 22),Z5820,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u40 (R u8 Z2053 8) 40),(R (R Z7000 u64 64) u128 128),(R u40 (R u8 Z2053 8) 40),(R u40 (R u8 Z2053 8) 40)⟩,Z2946,Z4612⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5307,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1407,(R Z6316 u94 94),Z1407,Z1407⟩,⟨(R u109 Z2316 109),(R (R Z7365 u16 16) u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3412⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5665,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1608,(R Z6732 u16 16),Z1608,Z1608⟩,⟨(R u113 Z2552 113),(R Z7522 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3765⟩,⟨⟨(R u87 Z979 87),Z5753,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u40 Z1849 40),Z6891,(R u40 Z1849 40),(R u40 Z1849 40)⟩,⟨(R (R Z2785 u86 86) u126 126),(R Z7701 u94 94),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩,Z4480⟩,⟨⟨(R u87 Z1188 87),Z5851,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u40 (R u8 Z2069 8) 40),(R Z7060 u16 16),(R u40 (R u8 Z2069 8) 40),(R u40 (R u8 Z2069 8) 40)⟩,(R u43 Z3009 43),Z4676⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5207 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z1236 87),Z6042,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u43 Z2218 43),Z7233,(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R Z3099 u128 128)⟩,⟨⟨Z341,(R Z5373 u84 84),Z341,Z341⟩,⟨(R (R Z1464 u76 76) u84 84),Z6466,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7407,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3521⟩,⟨⟨(R u78 Z708 78),Z5692,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R (R Z1651 u16 16) u64 64),Z6793,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨Z2633,(R Z7588 u94 94),Z2633,Z2633⟩,Z3863⟩,⟨⟨Z1006,Z5779,Z1006,Z1006⟩,⟨(R u109 Z1931 109),Z6941,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2834,(R Z7787 u94 94),Z2834,Z2834⟩,Z4536⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5267,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u90 Z1337 90),Z6120,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u107 Z2238 107),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u40 (R u8 Z372 8) 40),(R Z5393 u84 84),(R u40 (R u8 Z372 8) 40),(R u40 (R u8 Z372 8) 40)⟩,⟨(R Z1515 u94 94),(R Z6588 u94 94),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R (R Z2486 u104 104) u128 128),Z7448,(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,Z3619⟩,⟨⟨Z755,Z5714,Z755,Z755⟩,⟨Z1742,Z6824,Z1742,Z1742⟩,⟨(R Z2677 u84 84),(R (R Z7631 u64 64) u128 128),(R Z2677 u84 84),(R Z2677 u84 84)⟩,(R Z4192 u84 84)⟩,⟨⟨(R u22 Z1102 22),Z5802,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1994,Z6972,Z1994,Z1994⟩,⟨(R Z2888 u128 128),(R (R Z7852 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩,Z4572⟩⟩,⟨⟨⟨Z139,Z5288,Z139,Z139⟩,⟨Z1362,(R Z6256 u16 16),Z1362,Z1362⟩,⟨(R u107 Z2273 107),(R Z7338 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R Z5416 u84 84),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1585,Z6694,Z1585,Z1585⟩,⟨(R u113 Z2521 113),(R (R Z7488 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3719⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5735,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1807,(R Z6854 u94 94),Z1807,Z1807⟩,⟨Z2734,Z7668,Z2734,Z2734⟩,(R Z4266 u84 84)⟩,⟨⟨(R u87 Z1176 87),Z5825,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u40 Z2057 40),(R Z7005 u94 94),(R u40 Z2057 40),(R u40 Z2057 40)⟩,(R u62 Z2958 62),Z4628⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5354 u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1411,(R (R Z6346 u64 64) u128 128),Z1411,Z1411⟩,⟨(R u109 Z2322 109),(R Z7372 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3433⟩,⟨⟨Z618,Z5671,Z618,Z618⟩,⟨(R u87 Z1612 87),(R Z6764 u16 16),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2556 113),(R Z7531 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3794⟩,⟨⟨Z990,Z5757,Z990,Z990⟩,⟨Z1861,(R Z6908 u94 94),Z1861,Z1861⟩,⟨(R Z2809 u23 23),(R Z7734 u94 94),(R Z2809 u23 23),(R Z2809 u23 23)⟩,Z4494⟩,⟨⟨(R u87 Z1193 87),Z5859,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7078,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u107 Z3033 107),Z4696⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25615 ok25615)
