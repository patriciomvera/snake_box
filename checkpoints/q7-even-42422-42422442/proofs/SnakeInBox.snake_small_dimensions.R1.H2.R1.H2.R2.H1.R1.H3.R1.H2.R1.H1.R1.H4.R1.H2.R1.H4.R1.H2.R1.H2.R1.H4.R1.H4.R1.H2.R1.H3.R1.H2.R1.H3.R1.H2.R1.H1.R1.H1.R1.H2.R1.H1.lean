import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s32975 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506485) (lf 8781478931584518651940) (lf 57349)) (node (lf 11611185285) (lf 954842292282884112) (lf 11611185285) (lf 11611185285)) (node (lf 4362575921) (lf 1080977167783411776) (lf 4362575921) (lf 4362575921)) (node (lf 1925283) (lf 93465468026892) (lf 1925283) (lf 1925283))) (node (node (lf 110511187370119) (lf 3178857) (lf 7010564482205951082538) (lf 110511187370119)) (node (lf 59927477723173) (lf 819742000042917918) (lf 59927477723173) (lf 59927477723173)) (node (lf 8634004080183119200394) (lf 122608297689100) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1080994218402152652) (lf 6936768483318561112078) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 114908697059465) (lf 10939531310) (lf 7010609522600271380530) (lf 114908697059465)) (node (lf 63225878454323) (lf 1144008871808598060) (lf 63225878454323) (lf 63225878454323)) (node (lf 132505178595529) (lf 6493893499862860808200) (lf 132505178595529) (lf 132505178595529)) (node (lf 2007157) (lf 6936777493816350752788) (lf 2007157) (lf 2007157))) (node (node (lf 6789122479188201341064) (lf 131948912312387) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11511056563710617616408) (lf 954863182198292534) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1777877) (lf 8707800026287440527368) (lf 1777877) (lf 1777877)) (node (lf 3195139) (lf 846777895753318456) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1204363) (lf 3350935) (lf 8707800041680603316260) (lf 1204363)) (node (lf 11879637157) (lf 83571205586968) (lf 11879637157) (lf 11879637157)) (node (lf 117111747322053) (lf 918844283468480584) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676933) (lf 846777889042399244) (lf 15906676933) (lf 15906676933))) (node (node (lf 10403045515) (lf 3195253) (lf 855777394668585002) (lf 10403045515)) (node (lf 1062952877965025450) (lf 918821191845249054) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 990906280989769924) (lf 122608298491966) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 140203907735783) (lf 846754802251038734) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12013756563) (lf 107214598307894) (lf 8781713126461723738162) (lf 12013756563)) (node (lf 64325524299827) (lf 113254932676654) (lf 64325524299827) (lf 64325524299827)) (node (lf 1990867) (lf 828750301493657608) (lf 1990867) (lf 1990867)) (node (lf 2023607) (lf 8707718968091217477652) (lf 2023607) (lf 2023607))) (node (node (lf 12684894363) (lf 9371630615761105649680) (lf 12684894363) (lf 12684894363)) (node (lf 35738222026797) (lf 927841587118587958) (lf 35738222026797) (lf 35738222026797)) (node (lf 2056413) (lf 1071934784021839884) (lf 2056413) (lf 2056413)) (node (lf 3178765) (lf 1062953976402378814) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000343173) (lf 3391821) (lf 8781442903887011250214) (lf 10000343173)) (node (lf 1400875) (lf 954846689523925016) (lf 1400875) (lf 1400875)) (node (lf 15503843527) (lf 954875279510765644) (lf 15503843527) (lf 15503843527)) (node (lf 13282160193960349040712) (lf 134148204068876) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 43432789811215) (lf 89619861864464) (lf 7010591507102250238000) (lf 43432789811215)) (node (lf 34637770743823) (lf 1144008871808188460) (lf 34637770743823) (lf 34637770743823)) (node (lf 113813078204559) (lf 950367284923760682) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856913489) (lf 936836693356052500) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2080579607) (lf 113262784528448) (lf 7674701321951836094524) (lf 2080579607)) (node (lf 93091568025198314593337364) (lf 139646433230894) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 729159) (lf 7674593206973476683784) (lf 729159) (lf 729159)) (node (lf 8389615675) (lf 936838893184614436) (lf 8389615675) (lf 8389615675))) (node (node (lf 10551960982613777367054) (lf 1143993478645399568) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823350956091) (lf 139646432968762) (lf 69823350956091) (lf 69823350956091)) (node (lf 6241820749) (lf 97867272699916) (lf 6241820749) (lf 6241820749)) (node (lf 3490073) (lf 6567806592340562624548) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208351879) (lf 3391835) (lf 936839988938145830) (lf 11208351879)) (node (lf 33538393350187) (lf 1080947481775046680) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912455614601) (lf 1080980467123880020) (lf 114912455614601) (lf 114912455614601)) (node (lf 15772246187) (lf 7010501416418004992014) (lf 15772246187) (lf 15772246187))) (node (node (lf 927828394321764486) (lf 107212987695134) (lf 882802290967740464) (lf 927828394321764486)) (node (lf 62125695672337) (lf 954857684640202796) (lf 62125695672337) (lf 62125695672337)) (node (lf 62128917192783) (lf 639585914816921608) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507191877809) (lf 747678908983590932) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10330428896601853558792) (lf 1144024269602144328) (lf 9003074060844199149628) (lf 10330428896601853558792)) (node (lf 105015777091735) (lf 8322023476) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728663) (lf 6936804508817045258248) (lf 1728663) (lf 1728663)) (node (lf 1148555360443678942) (lf 846770199171924010) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10805780625) (lf 79171280175120) (lf 10805780625) (lf 10805780625)) (node (lf 69823216607263) (lf 139646433460282) (lf 69823216607263) (lf 69823216607263)) (node (lf 876645) (lf 90166933094412) (lf 876645) (lf 876645)) (node (lf 3309863) (lf 8707655926492527198244) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548871) (lf 3424567) (lf 7674692301558441803812) (lf 548871)) (node (lf 1368103) (lf 1143993478645809168) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 1080980466318344256) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 828759092217905164) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110510650499205) (lf 3309929) (lf 6936804527508742930474) (lf 110510650499205)) (node (lf 103915728511147) (lf 86867861520414) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535388872717) (lf 950349690858405902) (lf 44535388872717) (lf 44535388872717)) (node (lf 1067481769849749676) (lf 792711606722494478) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 114909770817673) (lf 100066497314868) (lf 8781496953679609561138) (lf 114909770817673)) (node (lf 92487031301390908245950482) (lf 6442876974) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912724066449) (lf 7674485120582419595272) (lf 114912724066449) (lf 114912724066449)) (node (lf 13724936101521842143284) (lf 9002812830075578630164) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 7969822190145161576584) (lf 139648916504672) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12416639129) (lf 918834384642506806) (lf 12416639129) (lf 12416639129)) (node (lf 1777817) (lf 666610811518697484) (lf 1777817) (lf 1777817)) (node (lf 3285391) (lf 101165808025656) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7158066364012550996100) (lf 3506497) (lf 9003083054849314373668) (lf 7158066364012550996100)) (node (lf 11879637129) (lf 1080947480969248792) (lf 11879637129) (lf 11879637129)) (node (lf 117111747289221) (lf 9371873840927309676616) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369543845) (lf 936852081955274764) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624500363) (lf 3449251) (lf 1071950177185366058) (lf 13624500363)) (node (lf 34637904994347) (lf 954849988864278558) (lf 34637904994347) (lf 34637904994347)) (node (lf 1062970472298815684) (lf 1004407181514620964) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 140203773452495) (lf 855762001505796110) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 29138736029701) (lf 10939269178) (lf 7674692312553558081592) (lf 29138736029701)) (node (lf 33538930286629) (lf 8322023470) (lf 33538930286629) (lf 33538930286629)) (node (lf 102762974726248130400632900) (lf 936836692550746120) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114783927) (lf 8707800032884510294036) (lf 17114783927) (lf 17114783927))) (node (node (lf 14832607393) (lf 9371657637358869921808) (lf 14832607393) (lf 14832607393)) (node (lf 68723570860077) (lf 1080963973644025910) (lf 68723570860077) (lf 68723570860077)) (node (lf 1826971) (lf 747678904554258444) (lf 1826971) (lf 1826971)) (node (lf 3326221) (lf 1062963872007028816) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221666949) (lf 3440975) (lf 7674647266661679644710) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 1143997876692058136) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1646665) (lf 1080976069077368908) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 6936642382528994508814) (lf 1925227) (lf 1925227))) (node (node (lf 43433863667727) (lf 89619862355984) (lf 7010609521500759752752) (lf 43433863667727)) (node (lf 61027123585063) (lf 94564442865708) (lf 61027123585063) (lf 61027123585063)) (node (lf 8191291231262545068174) (lf 1071972721200316458) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584194665) (lf 6567779561946705330196) (lf 7584194665) (lf 7584194665))) (node (node (lf 10671562903) (lf 13087014976) (lf 9002866895261339729980) (lf 10671562903)) (node (lf 34638441930803) (lf 918834384642424884) (lf 34638441930803) (lf 34638441930803)) (node (lf 679959) (lf 7010528434717234380808) (lf 679959) (lf 679959)) (node (lf 139654823035114) (lf 1098968479770247204) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 105014166282391) (lf 1080943082922737680) (lf 105014166282391) (lf 105014166282391)) (node (lf 35738356146207) (lf 112158508154938) (lf 35738356146207) (lf 35738356146207)) (node (lf 1810645) (lf 107762877497356) (lf 1810645) (lf 1810645)) (node (lf 3440927) (lf 7231889378995314442276) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1122313) (lf 3408225) (lf 9003083055948826001446) (lf 1122313)) (node (lf 24741897609229) (lf 774706005648179230) (lf 24741897609229) (lf 24741897609229)) (node (lf 7969930299079227113608) (lf 139646433460320) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 110016824881924623630630988) (lf 6789149494732342476814) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 26939175854093) (lf 94562295316515) (lf 8781587024572645507120) (lf 26939175854093)) (node (lf 11216124826914795126800) (lf 1144008871808335916) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62127843418185) (lf 792708304429219848) (lf 62127843418185) (lf 62127843418185)) (node (lf 1085498367919390896) (lf 7231889370199221420052) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10330573028832560988168) (lf 1144026468625399884) (lf 9002893917958615629886) (lf 10330573028832560988168)) (node (lf 135802505322663) (lf 112156629106740) (lf 135802505322663) (lf 135802505322663)) (node (lf 2023623) (lf 7231970428395444469768) (lf 2023623) (lf 2023623)) (node (lf 8523849841) (lf 1098971778305130538) (lf 8523849841) (lf 8523849841))) (node (node (lf 352291) (lf 7527172381168909221904) (lf 352291) (lf 352291)) (node (lf 17047216310) (lf 109957605818432) (lf 17047216310) (lf 17047216310)) (node (lf 106994141370981130044981282) (lf 846767993437601804) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244331) (lf 6936777502612443775012) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138821) (lf 3277113) (lf 9002857874867945439268) (lf 1138821)) (node (lf 10847144912193109418018) (lf 711652310450946072) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 46734412161093) (lf 8322285632) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 936845484885409804) (lf 7047258181) (lf 7047258181))) (node (node (lf 110511187435657) (lf 3244397) (lf 9002839863767970807850) (lf 110511187435657)) (node (lf 130304812884139) (lf 918821190502973470) (lf 130304812884139) (lf 130304812884139)) (node (lf 100344237589254090412032012) (lf 950357387439915022) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129856897103) (lf 8781451897892126474254) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 936845490254913678) (lf 10939531316) (lf 8707718984583891894322) (lf 936845490254913678)) (node (lf 133052920774802) (lf 100059853537326) (lf 133052920774802) (lf 133052920774802)) (node (lf 941365585509941392) (lf 6272559592575707807752) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023543) (lf 8707691946493453205524) (lf 2023543) (lf 2023543))) (node (node (lf 3959676955) (lf 139648916504700) (lf 3959676955) (lf 3959676955)) (node (lf 33539064487979) (lf 1080963973643763766) (lf 33539064487979) (lf 33539064487979)) (node (lf 761883) (lf 765690004797243404) (lf 761883) (lf 761883)) (node (lf 3350935) (lf 882808891795603516) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3195205) (lf 9002776811174164250662) (lf 2483101701)) (node (lf 12416491657) (lf 819738701508034584) (lf 12416491657) (lf 12416491657)) (node (lf 8412634141899923931268) (lf 109959485063240) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927719) (lf 1098981670956531724) (lf 7449927719) (lf 7449927719))) (node (node (lf 9887652990688889487364) (lf 3391869) (lf 7010564485504485965872) (lf 9887652990688889487364)) (node (lf 26941189316623) (lf 1144001175227203614) (lf 26941189316623) (lf 26941189316623)) (node (lf 100948774286038799349235726) (lf 950362886608748582) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1144046262788341966) (lf 738678309751390228) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 10182981059645083369476) (lf 131952334995514) (lf 7674701319752812838968) (lf 10182981059645083369476)) (node (lf 64325255864357) (lf 112156629106734) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704738771093) (lf 6936714436824497684488) (lf 134704738771093) (lf 134704738771093)) (node (lf 16510779608) (lf 747687708834709540) (lf 16510779608) (lf 16510779608))) (node (node (lf 990895282853200020) (lf 774698309066784784) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 68723570810925) (lf 1144014369366966326) (lf 68723570810925) (lf 68723570810925)) (node (lf 2056395) (lf 846758097832804364) (lf 2056395) (lf 2056395)) (node (lf 3522833) (lf 6494001601647080685604) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1006706695) (lf 3391829) (lf 7231970444888118886438) (lf 1006706695)) (node (lf 129204227498123) (lf 918817895189413912) (lf 129204227498123) (lf 129204227498123)) (node (lf 44535120437257) (lf 9371900865823608832078) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960235) (lf 792721504877281294) (lf 16040960235) (lf 16040960235))) (node (node (lf 87420906365063) (lf 89620398997528) (lf 8707709976285125509168) (lf 87420906365063)) (node (lf 35737416622125) (lf 819749696624312364) (lf 35737416622125) (lf 35737416622125)) (node (lf 1712209) (lf 1004407182319927344) (lf 1712209) (lf 1712209)) (node (lf 7584194609) (lf 7231862348601457147924) (lf 7584194609) (lf 7584194609))) (node (node (lf 12282159251) (lf 10939760704) (lf 8781532987974186729532) (lf 12282159251)) (node (lf 65424633258023) (lf 6442926132) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038938879508502) (lf 7010555456314998652936) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8389369917) (lf 846768000148668454) (lf 8389369917) (lf 8389369917))) (node (node (lf 8191075032088930599054) (lf 819734305340571664) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 34638576148511) (lf 1144027563506122810) (lf 34638576148511) (lf 34638576148511)) (node (lf 1040479) (lf 747687700647411724) (lf 1040479) (lf 1040479)) (node (lf 3195173) (lf 9002776810074652622884) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9739988966106397196292) (lf 3514795) (lf 7010555475006696325162) (lf 9739988966106397196292)) (node (lf 59926403964941) (lf 86867861422110) (lf 59926403964941) (lf 59926403964941)) (node (lf 972891882211803272) (lf 950373879711924232) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 110016824881924623227781164) (lf 8781397854696597929998) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 44533509398543) (lf 918828892922937388) (lf 1098975073887125552) (lf 44533509398543)) (node (lf 16174686381) (lf 900814491796176940) (lf 16174686381) (lf 16174686381)) (node (lf 62127843418129) (lf 936823494652559368) (lf 62127843418129) (lf 62127843418129)) (node (lf 7986913395) (lf 6936768486617095995412) (lf 7986913395) (lf 7986913395))) (node (node (lf 101715631349911) (lf 116554675683363) (lf 1098986069003403332) (lf 101715631349911)) (node (lf 9076626847213796245654) (lf 116554675683380) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777753) (lf 8781496930589865377800) (lf 1777753) (lf 1777753)) (node (lf 8523751489) (lf 936845490254381104) (lf 8523751489) (lf 8523751489))) (node (node (lf 1400995) (lf 900799098633388048) (lf 1400995) (lf 1400995)) (node (lf 139650796011678) (lf 927853678659469376) (lf 139650796011678) (lf 139650796011678)) (node (lf 1876163) (lf 1071947978161569804) (lf 1876163) (lf 1876163)) (node (lf 3244337) (lf 8707664933691781955620) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138823) (lf 3506491) (lf 9002866882067200196644) (lf 1138823)) (node (lf 12282290311) (lf 774702707113295896) (lf 12282290311) (lf 12282290311)) (node (lf 46734412128261) (lf 139646433460288) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852564549) (lf 846774590507466764) (lf 7852564549) (lf 7852564549))) (node (node (lf 1138699) (lf 3285391) (lf 846770195413827626) (lf 1138699)) (node (lf 130304812884133) (lf 1080950779504230430) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323589) (lf 950352989795991572) (lf 130306155323589) (lf 130306155323589)) (node (lf 110621361578709332567834702) (lf 8781478919489890746382) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 3422724115) (lf 139651063988276) (lf 8707800049377184710706) (lf 3422724115)) (node (lf 31339638579221) (lf 8321974318) (lf 31339638579221) (lf 31339638579221)) (node (lf 1080978823225868432) (lf 9002677715489687502856) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 13798732086116386390070) (lf 8707709960891962720276) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1269899) (lf 7379382255796850196496) (lf 1269899) (lf 1269899)) (node (lf 94905178124558541550665754) (lf 918834385984782390) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825608356753915930) (lf 846754799297871884) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3211529) (lf 1071960076145508412) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630618117) (lf 3408201) (lf 7010555472807673069606) (lf 4630618117)) (node (lf 96768164659336) (lf 83571205685272) (lf 96768164659336) (lf 96768164659336)) (node (lf 5302198343) (lf 927853679867445324) (lf 5302198343) (lf 5302198343)) (node (lf 16577781927) (lf 1098986069003108364) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887797121270128132100) (lf 3539325) (lf 8707664940288851722288) (lf 9887797121270128132100)) (node (lf 61026184060943) (lf 94562295332908) (lf 61026184060943) (lf 61026184060943)) (node (lf 131405666967755) (lf 950360687853895722) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584211053) (lf 828750302298963988) (lf 7584211053) (lf 7584211053))) (node (node (lf 14295441557) (lf 109964249595968) (lf 1062950674377801784) (lf 14295441557)) (node (lf 64325524299797) (lf 1080980466318344238) (lf 64325524299797) (lf 64325524299797)) (node (lf 8117540287063797563540) (lf 6272640657369000624136) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16510550200) (lf 828752502127525924) (lf 16510550200) (lf 16510550200))) (node (node (lf 1302559) (lf 79168729890832) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 116553870213178) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 81370839941132) (lf 1810525) (lf 1810525)) (node (lf 3293461) (lf 7674593222366639472676) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10134560903) (lf 3539285) (lf 8781496947082539794470) (lf 10134560903)) (node (lf 1053936882281627786) (lf 954846692208443416) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 99135754527527676485877768) (lf 1144027563506499662) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16846282987) (lf 6125057700878335901710) (lf 16846282987) (lf 16846282987))) (node (node (lf 711647915559436422) (lf 1144021517937393688) (lf 855780693203468336) (lf 711647915559436422)) (node (lf 62126769446959) (lf 94566321963052) (lf 62126769446959) (lf 62126769446959)) (node (lf 44535523155985) (lf 1062972120223285308) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129454063665) (lf 6272640663966070390804) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6715326495144419672198) (lf 139651063988288) (lf 8781587031169715273788) (lf 6715326495144419672198)) (node (lf 105015777091763) (lf 113254932676660) (lf 105015777091763) (lf 105015777091763)) (node (lf 2023641) (lf 9002803816279254106120) (lf 2023641) (lf 2023641)) (node (lf 115457101795695841518534718) (lf 1071947981517602854) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8191210140077751713934) (lf 900799095143661584) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 69823216705567) (lf 131948912312378) (lf 69823216705567) (lf 69823216705567)) (node (lf 1826975) (lf 846766893925957644) (lf 1826975) (lf 1826975)) (node (lf 3326245) (lf 7010555471708161441828) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9740205143287027277828) (lf 3228003) (lf 8707655929791062081578) (lf 9740205143287027277828)) (node (lf 33538393350157) (lf 86867861471262) (lf 33538393350157) (lf 33538393350157)) (node (lf 15772262603) (lf 122606552645644) (lf 15772262603) (lf 15772262603)) (node (lf 132507057823949) (lf 7674611224670521081870) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 44533509398537) (lf 107213927448620) (lf 7674674294856513683506) (lf 44533509398537)) (node (lf 1466419) (lf 954857685445673004) (lf 1466419) (lf 1466419)) (node (lf 62128917192721) (lf 5460875831733246869512) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443662515) (lf 792714905257377812) (lf 16443662515) (lf 16443662515))) (node (node (lf 101715094446217) (lf 116561319788628) (lf 8781713142954398154832) (lf 101715094446217)) (node (lf 35737953558581) (lf 139646433230900) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510288969) (lf 855758702970912776) (lf 6510288969) (lf 6510288969)) (node (lf 8389402689) (lf 855781796473192498) (lf 8389402689) (lf 8389402689))) (node (node (lf 10773348927599370608674) (lf 918813497142902800) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4362592313) (lf 112158508154944) (lf 4362592313) (lf 4362592313)) (node (lf 1892547) (lf 828755793682972684) (lf 1892547) (lf 1892547)) (node (lf 3227955) (lf 7010591500505180471332) (lf 3227955) (lf 3227955)))))) (node (node (node (node (node (lf 90117) (lf 3522869) (lf 9002839860469435924516) (lf 90117)) (node (lf 15369347237) (lf 954842294161932304) (lf 15369347237) (lf 15369347237)) (node (lf 4362543153) (lf 113258019799104) (lf 4362543153) (lf 4362543153)) (node (lf 1990851) (lf 1062942977795899404) (lf 1990851) (lf 1990851))) (node (node (lf 13490004103) (lf 3211625) (lf 7231925411090868355114) (lf 13490004103)) (node (lf 59926403915789) (lf 819742001921966110) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 129757338238988) (lf 1679437) (lf 1679437)) (node (lf 1080994218402152620) (lf 7010555459613533536270) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 97317584773263) (lf 13087014958) (lf 7674692309255023198258) (lf 97317584773263)) (node (lf 32439284424723) (lf 1080958476891324460) (lf 32439284424723) (lf 32439284424723)) (node (lf 114912858284177) (lf 6936615357632695353352) (lf 114912858284177) (lf 114912858284177)) (node (lf 68727329300533) (lf 7010564470111323176980) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 7969714099905612644488) (lf 131954482479200) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1405158271937331252) (lf 100062001053750) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 14564368537) (lf 8781587002582412951560) (lf 14564368537) (lf 14564368537)) (node (lf 3219847) (lf 855785095008075832) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335435) (lf 3375425) (lf 9002947946860493013028) (lf 1335435)) (node (lf 12416508069) (lf 83567179104280) (lf 12416508069) (lf 12416508069)) (node (lf 125907840344261) (lf 927851480844189768) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676901) (lf 101162049536012) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476787339) (lf 3228021) (lf 9002866885365735079978) (lf 11476787339)) (node (lf 1062952877763674276) (lf 918821193724297246) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1062963875027697860) (lf 950352990869733412) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507192058063) (lf 8707709957593427836942) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7748434236364146507923) (lf 100066497888310) (lf 9003083062545895768114) (lf 7748434236364146507923)) (node (lf 29140480991253) (lf 116553870213166) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728659) (lf 846764700003172360) (lf 1728659) (lf 1728659)) (node (lf 17114783987) (lf 9002866873271107174420) (lf 17114783987) (lf 17114783987))) (node (node (lf 12684845205) (lf 711647910256951312) (lf 12684845205) (lf 12684845205)) (node (lf 68723839311931) (lf 9371873831031705026614) (lf 68723839311931) (lf 68723839311931)) (node (lf 1810587) (lf 1098956382188716044) (lf 1810587) (lf 1810587)) (node (lf 3195149) (lf 1098982773421408318) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074084997) (lf 3457357) (lf 9002803832771928522790) (lf 11074084997)) (node (lf 32438747504683) (lf 83569326686232) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893165191) (lf 1080976068271931468) (lf 13893165191) (lf 13893165191)) (node (lf 1621353597059760200) (lf 720657313769357326) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 43433863553039) (lf 107212047908880) (lf 7231952435987167510576) (lf 43433863553039)) (node (lf 61027123585067) (lf 94561892728876) (lf 61027123585067) (lf 61027123585067)) (node (lf 131405532717199) (lf 950373881993625642) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856913457) (lf 1062937482922655764) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3691192343) (lf 116559171977280) (lf 855787290273235004) (lf 3691192343)) (node (lf 93091568025196665124454420) (lf 131949717749806) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 974937) (lf 6494019600652427411464) (lf 974937) (lf 974937)) (node (lf 8523833403) (lf 90170691747876) (lf 8523833403) (lf 8523833403))) (node (node (lf 86441664369572064459407374) (lf 819734300642934800) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356211759) (lf 109959484866618) (lf 35738356211759) (lf 35738356211759)) (node (lf 8389369941) (lf 101165807632396) (lf 8389369941) (lf 8389369941)) (node (lf 3522841) (lf 6789167521225479897124) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13355835527) (lf 3490139) (lf 9002947947960004640806) (lf 13355835527)) (node (lf 26941055131661) (lf 1143997876692549656) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311039013061) (lf 1144030862041382996) (lf 119311039013061) (lf 119311039013061)) (node (lf 1941613) (lf 7231862345302922264590) (lf 1941613) (lf 1941613))) (node (node (lf 927828394254614662) (lf 89620801880094) (lf 9002893910262034235440) (lf 927828394254614662)) (node (lf 62126769446929) (lf 94564442964012) (lf 62126769446929) (lf 62126769446929)) (node (lf 53331750412305) (lf 666607512983797768) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507057660081) (lf 6567806583544469602324) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10330573011789929414664) (lf 112163273048140) (lf 7674728344649111994430) (lf 10330573011789929414664)) (node (lf 105015642841255) (lf 139646432968756) (lf 105015642841255) (lf 105015642841255)) (node (lf 1827015) (lf 7674674271766769500168) (lf 1827015) (lf 1827015)) (node (lf 1148555360443547838) (lf 855777398426681386) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 88521290481808) (lf 1080943082922835984) (lf 88521290481808) (lf 88521290481808)) (node (lf 96114251527134608856891438) (lf 918844280247222336) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 876647) (lf 1062939679260966924) (lf 876647) (lf 876647)) (node (lf 3326247) (lf 8781442902787499622436) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 155659) (lf 3506487) (lf 846766896878944292) (lf 155659)) (node (lf 30239724199943) (lf 1080943083728535568) (lf 30239724199943) (lf 30239724199943)) (node (lf 1630403) (lf 116556554731584) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 846773490995822604) (lf 1876069) (lf 1876069))) (node (node (lf 10268778629) (lf 3342697) (lf 7231952432688632627242) (lf 10268778629)) (node (lf 130304007577771) (lf 86869740568606) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928820162573) (lf 950352989393338382) (lf 59928820162573) (lf 59928820162573)) (node (lf 1080994217999302828) (lf 6789203537927871021070) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 114910844690577) (lf 10939269172) (lf 9002857882564526833714) (lf 114910844690577)) (node (lf 100067571941522) (lf 131948911951918) (lf 100067571941522) (lf 100067571941522)) (node (lf 132505178579089) (lf 9002650693891923230728) (lf 132505178579089) (lf 132505178579089)) (node (lf 16443662549) (lf 7010591491709087449108) (lf 16443662549) (lf 16443662549))) (node (node (lf 7969822190145161560200) (lf 139651063988320) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1515673) (lf 927841584031465526) (lf 1515673) (lf 1515673)) (node (lf 761939) (lf 87970459795468) (lf 761939) (lf 761939)) (node (lf 3293443) (lf 1062950677867495480) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1089541) (lf 3522881) (lf 6567806593440074252326) (lf 1089541)) (node (lf 12416508041) (lf 83571205636120) (lf 12416508041) (lf 12416508041)) (node (lf 125907840311429) (lf 954873078608461896) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892455) (lf 103361072824332) (lf 1892455) (lf 1892455))) (node (node (lf 909820593553129611) (lf 3187075) (lf 1098971775352242218) (lf 909820593553129611)) (node (lf 26941189349391) (lf 954849990743326750) (lf 26941189349391) (lf 26941189349391)) (node (lf 1695823) (lf 1062972118612672548) (lf 1695823) (lf 1695823)) (node (lf 1144046262788374758) (lf 7674728318260832927758) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 46730922074117) (lf 13086752826) (lf 846777891995222072) (lf 46730922074117)) (node (lf 33538930286613) (lf 139646432968750) (lf 33538930286613) (lf 33538930286613)) (node (lf 102762089264516544363790356) (lf 1098966279136378888) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577781943) (lf 9002947938064399990804) (lf 16577781943) (lf 16577781943))) (node (node (lf 14832607381) (lf 774698305040252944) (lf 14832607381) (lf 14832607381)) (node (lf 35738221977645) (lf 100063880413238) (lf 35738221977645) (lf 35738221977645)) (node (lf 1728715) (lf 765693303332175884) (lf 1728715) (lf 1728715)) (node (lf 3162383) (lf 1098992669026058320) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221798021) (lf 3457359) (lf 801732000116785190) (lf 13221798021)) (node (lf 90068884532267570048622626) (lf 900803494800850968) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 40136939708425) (lf 1144026463994871884) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449976939) (lf 7010429358823966933006) (lf 7449976939) (lf 7449976939))) (node (node (lf 81605370723245044522893318) (lf 107212048400400) (lf 7231970450385677025328) (lf 81605370723245044522893318)) (node (lf 61026049777679) (lf 1080958476085526572) (lf 61026049777679) (lf 61026049777679)) (node (lf 8781650092566125297806) (lf 1098994318964588586) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129722695761) (lf 6789140490831622602772) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10268893319) (lf 131952334995520) (lf 7674728343549600366652) (lf 10268893319)) (node (lf 31339772796967) (lf 100062001020980) (lf 31339772796967) (lf 31339772796967)) (node (lf 974919) (lf 7674611221371986198536) (lf 974919) (lf 974919)) (node (lf 8389566573) (lf 765703206855852070) (lf 8389566573) (lf 8389566573))) (node (node (lf 105014166282383) (lf 79173159125008) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823350956079) (lf 954876376337989690) (lf 69823350956079) (lf 69823350956079)) (node (lf 1810637) (lf 114359947362316) (lf 1810637) (lf 1810637)) (node (lf 3473695) (lf 7674611236765148987428) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13745036271623) (lf 3440993) (lf 6567833617236861780010) (lf 13745036271623)) (node (lf 59926403964965) (lf 819741997224280094) (lf 59926403964965) (lf 59926403964965)) (node (lf 936859236700815496) (lf 1144046255204171888) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 110016824881924623630630956) (lf 6936723447322287325198) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 44531361898509) (lf 94568939257900) (lf 9002947953457562779696) (lf 44531361898509)) (node (lf 11216124835161333678096) (lf 7527172396562072010796) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 44535388905489) (lf 801715503818178568) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507124760752) (lf 765693307493105684) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10330573028832560971784) (lf 113262784675918) (lf 9002947961154144174142) (lf 10330573028832560971784)) (node (lf 7010591510958326464662) (lf 112158508154932) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1630359) (lf 7674692286165279014920) (lf 1630359) (lf 1630359)) (node (lf 8523849825) (lf 846773497706807344) (lf 8523849825) (lf 8523849825))) (node (node (lf 417827) (lf 7600959357463881646096) (lf 417827) (lf 417827)) (node (lf 139650796011678) (lf 1080973869248479296) (lf 139650796011678) (lf 139650796011678)) (node (lf 1892581) (lf 855775192826560524) (lf 1892581) (lf 1892581)) (node (lf 3326251) (lf 7010564478907416199204) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 7231979450987862016036) (lf 1204357)) (node (lf 10847144907794593103878) (lf 711652312329994264) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 55531042054213) (lf 139646433230912) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047258149) (lf 96764002959372) (lf 7047258149) (lf 7047258149))) (node (node (lf 13490069641) (lf 3309933) (lf 7010609518202224869418) (lf 13490069641)) (node (lf 103915728511141) (lf 927828389891932190) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724082885) (lf 950362884998135822) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826572574799) (lf 6936804512115580141582) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7674638256168252850312) (lf 13087014964) (lf 9002866889763781591090) (lf 7674638256168252850312)) (node (lf 1089971177395601554) (lf 100063880069166) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8855378520966094717072) (lf 6493920521460625080328) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 7986896951) (lf 9002839851673342902292) (lf 7986896951) (lf 7986896951))) (node (node (lf 3959644179) (lf 139651063988348) (lf 3959644179) (lf 3959644179)) (node (lf 34638576115755) (lf 100063880151094) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007691) (lf 792711602964119564) (lf 1007691) (lf 1007691)) (node (lf 3514795) (lf 936852087324147772) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 3227973) (lf 6567833615037838524454) (lf 4630585349)) (node (lf 12416589961) (lf 819738703387082776) (lf 12416589961) (lf 12416589961)) (node (lf 8412670170696942895236) (lf 1144024264971386952) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577847527) (lf 882809985133166604) (lf 16577847527) (lf 16577847527))) (node (node (lf 9887797105876965343236) (lf 3416479) (lf 7231925414389403238448) (lf 9887797105876965343236)) (node (lf 61026184060967) (lf 1080950780309930014) (lf 61026184060967) (lf 61026184060967)) (node (lf 100949364644900102929465358) (lf 1004407181648838694) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1144045712696983758) (lf 747685509006147604) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10268876947) (lf 10939760698) (lf 882806689014251576) (lf 10268876947)) (node (lf 64325255864341) (lf 112158508154926) (lf 64325255864341) (lf 64325255864341)) (node (lf 134705007206597) (lf 7674584199774221926408) (lf 134705007206597) (lf 134705007206597)) (node (lf 16510779576) (lf 765702107344224292) (lf 16510779576) (lf 16510779576))) (node (node (lf 120958896832666) (lf 9371720687753653223440) (lf 120958896832666) (lf 120958896832666)) (node (lf 11658630518499585720364) (lf 109955995140154) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1663131) (lf 855765297221763084) (lf 1663131) (lf 1663131)) (node (lf 3178773) (lf 6936723459416915230756) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2617319431) (lf 3424597) (lf 7674692302657953431590) (lf 2617319431)) (node (lf 94569476931722) (lf 927825092565123096) (lf 94569476931722) (lf 94569476931722)) (node (lf 57729259970569) (lf 1080977167783559246) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846266603) (lf 801728704132038670) (lf 16846266603) (lf 16846266603))) (node (node (lf 113809185431687) (lf 107212585041944) (lf 8781496952580097933360) (lf 113809185431687)) (node (lf 26941189365777) (lf 819749698503360556) (lf 26941189365777) (lf 26941189365777)) (node (lf 44535523156041) (lf 1071979318672736304) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129722499121) (lf 7674584206371291693076) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10671546503) (lf 8322048064) (lf 9002893916859104002108) (lf 10671546503)) (node (lf 93694038668630720082395158) (lf 8321974324) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1777875) (lf 7231916385199915925512) (lf 1777875) (lf 1777875)) (node (lf 68727329366077) (lf 855775199403425830) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8191210140627843104918) (lf 79169132642320) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 69823216705591) (lf 116554675683386) (lf 69823216705591) (lf 69823216705591)) (node (lf 778271) (lf 765702099425329164) (lf 778271) (lf 778271)) (node (lf 3227941) (lf 6567833613938326896676) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9740205138888510980100) (lf 3539297) (lf 7231916403891613597738) (lf 9740205138888510980100)) (node (lf 33538393350181) (lf 86869740470302) (lf 33538393350181) (lf 33538393350181)) (node (lf 1663051) (lf 1004417075240370184) (lf 1663051) (lf 1663051)) (node (lf 132507057873101) (lf 6789167509130851991566) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 26939175837705) (lf 94568939520044) (lf 8781713125362212110384) (lf 26939175837705)) (node (lf 132503030833297) (lf 918828890305691692) (lf 132503030833297) (lf 132503030833297)) (node (lf 62128917192777) (lf 1062924286097981448) (lf 62128917192777) (lf 62128917192777)) (node (lf 7852679219) (lf 7010555462912068419604) (lf 7852679219) (lf 7852679219))) (node (node (lf 101715094462601) (lf 116559172075604) (lf 1062963868517335120) (lf 101715094462601)) (node (lf 9076653869361651826838) (lf 116556554731572) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288981) (lf 9002857859474782650376) (lf 6510288981) (lf 6510288981)) (node (lf 8523620417) (lf 96767761514544) (lf 8523620417) (lf 8523620417))) (node (node (lf 1466531) (lf 7600977371862391160848) (lf 1466531) (lf 1466531)) (node (lf 35738356260921) (lf 954875276826345536) (lf 35738356260921) (lf 35738356260921)) (node (lf 1876131) (lf 1098969576328445964) (lf 1876131) (lf 1876131)) (node (lf 3309873) (lf 8781451909986754379812) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1204359) (lf 3178813) (lf 882795693897973796) (lf 1204359)) (node (lf 15503646887) (lf 83567179055128) (lf 15503646887) (lf 15503646887)) (node (lf 97926681079912863791333380) (lf 7600977402648716738632) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 936846584397053964) (lf 7852564517) (lf 7852564517))) (node (node (lf 1006739467) (lf 3342703) (lf 8707709972986590625834) (lf 1006739467)) (node (lf 846773498580123812) (lf 86869740617758) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 130306960662733) (lf 1004407180440879124) (lf 130306960662733) (lf 130306960662733)) (node (lf 110621361578709332567834670) (lf 7010609502809062080526) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10134659219) (lf 100066497396790) (lf 9002947954557074407474) (lf 10134659219)) (node (lf 64325255864371) (lf 139646432919598) (lf 64325255864371) (lf 64325255864371)) (node (lf 696403) (lf 738678308946083848) (lf 696403) (lf 696403)) (node (lf 2023667) (lf 9002857866071852417044) (lf 2023667) (lf 2023667))) (node (node (lf 10671579283) (lf 684626314640162832) (lf 10671579283) (lf 10671579283)) (node (lf 94905178124558541550600218) (lf 918834387863830582) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827037) (lf 882783596853706764) (lf 1827037) (lf 1827037)) (node (lf 3227913) (lf 1098981673909780540) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483200005) (lf 3424585) (lf 7231916401692590342182) (lf 2483200005)) (node (lf 101166211170440) (lf 900803493190172696) (lf 101166211170440) (lf 101166211170440)) (node (lf 13893181639) (lf 8855365009061525962828) (lf 13893181639) (lf 13893181639)) (node (lf 15503777959) (lf 114356189265932) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887797121270329483268) (lf 3359103) (lf 8781451916583824146480) (lf 9887797121270329483268)) (node (lf 34637770743847) (lf 918828887084220460) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912858300559) (lf 950362886877184042) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856946257) (lf 846764700808478740) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14295408773) (lf 112161125400640) (lf 1071957873766760504) (lf 14295408773)) (node (lf 64324987297813) (lf 116556554731566) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406036) (lf 6494001586253917896712) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16376332472) (lf 846766900637040676) (lf 16376332472) (lf 16376332472))) (node (node (lf 10551960965571011592206) (lf 79169132544016) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738356244535) (lf 6442975290) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321749) (lf 90170691190796) (lf 6510321749) (lf 6510321749)) (node (lf 3375385) (lf 747687705076613156) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208302727) (lf 3359063) (lf 7231979452087373643814) (lf 11208302727)) (node (lf 128654337392778) (lf 1080947480969609240) (lf 128654337392778) (lf 128654337392778)) (node (lf 99135754527527676485861384) (lf 1080980466318442580) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040943819) (lf 6493992582353198022670) (lf 16040943819) (lf 16040943819))) (node (node (lf 7600770206283894702214) (lf 89620801388574) (lf 8781505959779352690736) (lf 7600770206283894702214)) (node (lf 62125695688721) (lf 900814488306450476) (lf 62125695688721) (lf 62125695688721)) (node (lf 53331750412361) (lf 950367286265937982) (lf 53331750412361) (lf 53331750412361)) (node (lf 7583965233) (lf 6494001592850987663380) (lf 7583965233) (lf 7583965233))) (node (node (lf 1253401) (lf 109964249792584) (lf 1062952873401057340) (lf 1253401)) (node (lf 101717107957927) (lf 116553870213172) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777815) (lf 6936777487219280986120) (lf 1777815) (lf 1777815)) (node (lf 140204578889919) (lf 1098969579281874982) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 10805829785) (lf 918813493921579024) (lf 10805829785) (lf 10805829785)) (node (lf 34638307647519) (lf 8322285626) (lf 34638307647519) (lf 34638307647519)) (node (lf 6510288977) (lf 855774093314916364) (lf 6510288977) (lf 6510288977)) (node (lf 3162407) (lf 7231916400593078714404) (lf 3162407) (lf 3162407)))) (node (node (node (lf 84122371432583) (lf 3260771) (lf 9002803834970951778346) (lf 84122371432583)) (node (lf 59927477755949) (lf 86869740519454) (lf 59927477755949) (lf 59927477755949)) (node (lf 13758980235) (lf 116009885581324) (lf 13758980235) (lf 13758980235)) (node (lf 132507057823917) (lf 765690008958222350) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10035389073414974177288) (lf 107214597963822) (lf 8707691962986127622194) (lf 10035389073414974177288)) (node (lf 32439284441139) (lf 954857687324721196) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912858317001) (lf 720654014831771656) (lf 114912858317001) (lf 114912858317001)) (node (lf 16577880243) (lf 8707655917696434176020) (lf 16577880243) (lf 16577880243))) (node (node (lf 119309428007061) (lf 1144030866671910996) (lf 1071986461069115496) (lf 119309428007061)) (node (lf 31339772813337) (lf 131949717749812) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510288921) (lf 8781505937789120135176) (lf 6510288921) (lf 6510288921)) (node (lf 7584096321) (lf 936846589766008882) (lf 7584096321) (lf 7584096321))) (node (node (lf 10773348923200854310916) (lf 927820694518611984) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362592305) (lf 1144026463994478656) (lf 4362592305) (lf 4362592305)) (node (lf 1892515) (lf 846770192460890124) (lf 1892515) (lf 1892515)) (node (lf 3375413) (lf 7231952429390097743908) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 90119) (lf 3359031) (lf 7010609514903689986084) (lf 90119)) (node (lf 15369281669) (lf 1080943082923098128) (lf 15369281669) (lf 15369281669)) (node (lf 11806208975238779568176) (lf 1144027563506122816) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990819) (lf 1098971775351734284) (lf 1990819) (lf 1990819))) (node (node (lf 84122371432581) (lf 3228009) (lf 801734199140040746) (lf 84122371432581)) (node (lf 59927477723149) (lf 9371765731446508404766) (lf 59927477723149) (lf 59927477723149)) (node (lf 59928820162635) (lf 950340894765252622) (lf 59928820162635) (lf 59928820162635)) (node (lf 8855504637150434525356) (lf 7231916388498450808846) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 114909770817679) (lf 10939760686) (lf 846774593460338738) (lf 114909770817679)) (node (lf 92484965266054652776169490) (lf 1144008871808827436) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 132505178595473) (lf 7010402333927667777544) (lf 132505178595473) (lf 132505178595473)) (node (lf 68727329169461) (lf 7674647256766074994708) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7969822190145161576596) (lf 10939760736) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416639129) (lf 100063880101942) (lf 12416639129) (lf 12416639129)) (node (lf 1777865) (lf 9002947931467330224136) (lf 1777865) (lf 1777865)) (node (lf 3227907) (lf 882806692772347960) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597579) (lf 3408193) (lf 1071946878650482724) (lf 1597579)) (node (lf 11208532105) (lf 900803493190074392) (lf 11208532105) (lf 11208532105)) (node (lf 117111478853765) (lf 8855365006862502707272) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547845) (lf 855787287454646284) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624270987) (lf 3252619) (lf 882798992432857130) (lf 13624270987)) (node (lf 1062952877965025444) (lf 927828391100006430) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1062970472298815690) (lf 950356289404665892) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 140203907735759) (lf 8781496933888400261134) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1220629) (lf 107214598537270) (lf 7010609525898806263864) (lf 1220629)) (node (lf 64324987412517) (lf 6442975278) (lf 64324987412517) (lf 64324987412517)) (node (lf 1744981) (lf 855771899257929736) (lf 1744981) (lf 1744981)) (node (lf 16577880247) (lf 882786897804951572) (lf 16577880247) (lf 16577880247))) (node (node (lf 12684894357) (lf 711647912404434960) (lf 12684894357) (lf 12684894357)) (node (lf 33539064504365) (lf 954863183003811894) (lf 33539064504365) (lf 33539064504365)) (node (lf 1827019) (lf 87970862497804) (lf 1827019) (lf 1827019)) (node (lf 3244301) (lf 936856485370658884) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221568645) (lf 3359055) (lf 6936777503711955402790) (lf 13221568645)) (node (lf 32438747488267) (lf 1080947480969347096) (lf 32438747488267) (lf 32438747488267)) (node (lf 15503777927) (lf 112158508318796) (lf 15503777927) (lf 15503777927)) (node (lf 1621357445551800392) (lf 6493920524759159963662) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 43432789794827) (lf 89619862126608) (lf 828759095439196208) (lf 43432789794827)) (node (lf 61026049810447) (lf 94562295382060) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405532684431) (lf 116009886089258) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584210993) (lf 1098966279941685268) (lf 7584210993) (lf 7584210993))) (node (node (lf 3691241495) (lf 116561319460928) (lf 8707718990081450033212) (lf 3691241495)) (node (lf 93091568025198314593222676) (lf 139646433460270) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 729111) (lf 6789167505832317108232) (lf 729111) (lf 729111)) (node (lf 17114816755) (lf 1062939682751217700) (lf 17114816755) (lf 17114816755))) (node (node (lf 105014166282395) (lf 79169132593168) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738356211743) (lf 1144024264971190330) (lf 35738356211743) (lf 35738356211743)) (node (lf 8389369933) (lf 103364830920716) (lf 8389369933) (lf 8389369933)) (node (lf 3359007) (lf 6936741473815424745508) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 1071947978162110502) (lf 11208417415)) (node (lf 59926672416811) (lf 774706001621647390) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912455598217) (lf 131949717749856) (lf 114912455598217) (lf 114912455598217)) (node (lf 68727060930637) (lf 7674584203072756809742) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1187857) (lf 107212987924510) (lf 936845486496284720) (lf 1187857)) (node (lf 11215908654132681342992) (lf 1080958476085624876) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 62127843434513) (lf 87970057125896) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507124990160) (lf 6789167512429386874900) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 10330573028832560988180) (lf 112161125793868) (lf 882809987549134910) (lf 10330573028832560988180)) (node (lf 105015642841239) (lf 109957605818420) (lf 105015642841239) (lf 105015642841239)) (node (lf 2023647) (lf 8707691939896383438856) (lf 2023647) (lf 2023647)) (node (lf 1148555359906676926) (lf 882798996190953514) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 303139) (lf 79173159223312) (lf 303139) (lf 303139)) (node (lf 140200551833759) (lf 927851479636181056) (lf 140200551833759) (lf 140200551833759)) (node (lf 942183) (lf 1098968476816801804) (lf 942183) (lf 942183)) (node (lf 3162411) (lf 9002803831672416895012) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178809) (lf 8707709969688055742500) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 1143993478646038544) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663171) (lf 1144030862041055296) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 855780690384781324) (lf 7315726437) (lf 7315726437))) (node (node (lf 13490004101) (lf 3178861) (lf 828755796904312874) (lf 13490004101)) (node (lf 103915460059301) (lf 1144001175226892318) (lf 103915460059301) (lf 103915460059301)) (node (lf 59928551661581) (lf 792711605313208334) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 7010564466812788293646) (lf 1957999) (lf 1957999))) (node (node (lf 792721505079378056) (lf 13086752820) (lf 7674701316454277955634) (lf 792721505079378056)) (node (lf 133053122240674) (lf 8321925166) (lf 133053122240674) (lf 133053122240674)) (node (lf 132505178546321) (lf 720657313366704136) (lf 132505178546321) (lf 132505178546321)) (node (lf 16443547861) (lf 7231952420594004721684) (lf 16443547861) (lf 16443547861))) (node (node (lf 1269787) (lf 131952335093872) (lf 1269787) (lf 1269787)) (node (lf 34638710399027) (lf 954863182198341686) (lf 34638710399027) (lf 34638710399027)) (node (lf 761931) (lf 738668406630367244) (lf 761931) (lf 761931)) (node (lf 3318163) (lf 1071957877122252856) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 3547567) (lf 6936741474914936373286) (lf 872488965)) (node (lf 12416589989) (lf 819738699360550936) (lf 12416589989) (lf 12416589989)) (node (lf 8412670172896167502018) (lf 954873080487510088) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449944167) (lf 1062952873400696844) (lf 7449944167) (lf 7449944167))) (node (node (lf 42332338626571) (lf 3219847) (lf 6789203556619568693296) (lf 42332338626571)) (node (lf 61026184060971) (lf 1080950779504492574) (lf 61026184060971) (lf 61026184060971)) (node (lf 61028331806735) (lf 1071972720797663268) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080995317913796814) (lf 8707800029585975410702) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 46732801155093) (lf 10939531322) (lf 8707709980683172020280) (lf 46732801155093)) (node (lf 64325524332597) (lf 109957605818414) (lf 64325524332597) (lf 64325524332597)) (node (lf 102762974726248130400632852) (lf 6272631650169745866760) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577896633) (lf 1098959680724336660) (lf 16577896633) (lf 16577896633))) (node (node (lf 103364831690900) (lf 7527046280379342618640) (lf 103364831690900) (lf 103364831690900)) (node (lf 68723839311925) (lf 1144014369366736950) (lf 68723839311925) (lf 68723839311925)) (node (lf 2056403) (lf 792714901499052044) (lf 2056403) (lf 2056403)) (node (lf 3375377) (lf 129753110380648) (lf 3375377) (lf 3375377)))) (node (node (node (lf 882795696851320965) (lf 3490127) (lf 8781451911086266007590) (lf 882795696851320965)) (node (lf 90068884478223274941366282) (lf 900803496679899160) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120453641) (lf 954876377143345230) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742763) (lf 7674512145478718750734) (lf 7315742763) (lf 7315742763))) (node (node (lf 87420906365067) (lf 89620398735384) (lf 7674692308155511570480) (lf 87420906365067)) (node (lf 61027123585039) (lf 94566321913900) (lf 61027123585039) (lf 61027123585039)) (node (lf 8781650092566125265038) (lf 950362887279837232) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129722695729) (lf 6936714443421567451156) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12282175639) (lf 131954482479168) (lf 882808888037507132) (lf 12282175639)) (node (lf 34638441930791) (lf 100063880069172) (lf 34638441930791) (lf 34638441930791)) (node (lf 581655) (lf 8781415865796572561416) (lf 581655) (lf 581655)) (node (lf 8389566525) (lf 801732003874881574) (lf 8389566525) (lf 8389566525))) (node (node (lf 105014032031887) (lf 819734301314039824) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823350956063) (lf 113256140750906) (lf 69823350956063) (lf 69823350956063)) (node (lf 794719) (lf 129753110380556) (lf 794719) (lf 794719)) (node (lf 3490079) (lf 765702103586127908) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13745036271621) (lf 3473761) (lf 6789194546121779052586) (lf 13745036271621)) (node (lf 33538124898317) (lf 86865311285278) (lf 33538124898317) (lf 33538124898317)) (node (lf 972888033719779464) (lf 950349690455752712) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 110016382146554406048989228) (lf 7010510423617259749390) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 26939175854089) (lf 94562496806956) (lf 1062946276331290672) (lf 26939175854089)) (node (lf 11216124835161333661712) (lf 7822320301741961707564) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 62128917192781) (lf 846751500762972168) (lf 62128917192781) (lf 62128917192781)) (node (lf 132506990543024) (lf 6567833605142233874452) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 88520954929301) (lf 113260637421646) (lf 936856481612562500) (lf 88520954929301)) (node (lf 9076653869361651925158) (lf 113256140750900) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2023575) (lf 846751503716155400) (lf 2023575) (lf 2023575)) (node (lf 8523849793) (lf 855780696961564720) (lf 8523849793) (lf 8523849793))) (node (node (lf 1351843) (lf 900799096754339856) (lf 1351843) (lf 1351843)) (node (lf 17047216286) (lf 109959484866624) (lf 17047216286) (lf 17047216286)) (node (lf 1925349) (lf 882796790993436684) (lf 1925349) (lf 1925349)) (node (lf 3178801) (lf 7231925407792333471780) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 7674701308757696561188) (lf 1335429)) (node (lf 10847144912192639614982) (lf 774702703086764056) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 46734143692805) (lf 131949717749824) (lf 46734143692805) (lf 46734143692805)) (node (lf 7315693637) (lf 1062946276330831884) (lf 7315693637) (lf 7315693637))) (node (node (lf 13490135177) (lf 3342701) (lf 7231970447087142141994) (lf 13490135177)) (node (lf 130304007577765) (lf 954849988058808350) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323595) (lf 1004407180038225934) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129856700463) (lf 7231952417295469838350) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 936845490254913672) (lf 10939760692) (lf 882803390479368242) (lf 936845490254913672)) (node (lf 33538930286643) (lf 4295442478) (lf 33538930286643) (lf 33538930286643)) (node (lf 1080978823360118928) (lf 6567707497755597504520) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8523800631) (lf 7010609506107596963860) (lf 8523800631) (lf 8523800631))) (node (node (lf 1302683) (lf 684626311284719632) (lf 1302683) (lf 1302683)) (node (lf 94902964506261946789871642) (lf 1144014369366474806) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 614427) (lf 801718802353078284) (lf 614427) (lf 614427)) (node (lf 3547567) (lf 103364831281212) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3293509) (lf 6789194543922755797030) (lf 1409392645)) (node (lf 828759099600830600) (lf 83567179153432) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8412670172895966150788) (lf 1080973870054113352) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911047) (lf 104460584468492) (lf 16040911047) (lf 16040911047))) (node (node (lf 81000834017446539126980612) (lf 3441021) (lf 7674647272159237783600) (lf 81000834017446539126980612)) (node (lf 34637904994319) (lf 1144001175227432990) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364644900102929432590) (lf 950356289807319082) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1974385) (lf 765699907515662356) (lf 1974385) (lf 1974385))) (node (node (lf 14295408787) (lf 13087244346) (lf 936849884542795832) (lf 14295408787)) (node (lf 33538661720085) (lf 113258019799086) (lf 33538661720085) (lf 33538661720085)) (node (lf 134704470204565) (lf 8781388844198808289288) (lf 134704470204565) (lf 134704470204565)) (node (lf 135256306548920) (lf 792723705108496420) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 120958896783508) (lf 79168327237648) (lf 120958896783508) (lf 120958896783508)) (node (lf 11658900736126696718380) (lf 112155286831162) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 2056347) (lf 882786895388639244) (lf 2056347) (lf 2056347)) (node (lf 3195157) (lf 7010510435711887654948) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2617368583) (lf 3473749) (lf 846767996390572070) (lf 2617368583)) (node (lf 128654404575394) (lf 927825094444171288) (lf 128654404575394) (lf 128654404575394)) (node (lf 57729796874249) (lf 113258019946574) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726091) (lf 846764700405825550) (lf 15906726091) (lf 15906726091))) (node (node (lf 113810124972175) (lf 89620399226904) (lf 9002857881465015205936) (lf 113810124972175)) (node (lf 62125695688749) (lf 94562295431212) (lf 62125695688749) (lf 62125695688749)) (node (lf 53331750412365) (lf 1004407182454145074) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584161873) (lf 8707601874500905631764) (lf 7584161873) (lf 7584161873))) (node (node (lf 12282224791) (lf 13087244352) (lf 936852083566051388) (lf 12282224791)) (node (lf 93696104730989123407855654) (lf 109955995140148) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827033) (lf 7674638242969750470664) (lf 1827033) (lf 1827033)) (node (lf 114852565098911132447113276) (lf 882796797167697958) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8191210140627843104910) (lf 79171280125968) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 34638576082975) (lf 116556554731578) (lf 34638576082975) (lf 34638576082975)) (node (lf 1827023) (lf 792723697592205324) (lf 1827023) (lf 1827023)) (node (lf 3260709) (lf 6789194542823244169252) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9740205143286557491204) (lf 3162467) (lf 7674638261661448142890) (lf 9740205143286557491204)) (node (lf 26941055082509) (lf 1144001175226794014) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302231115) (lf 116008409006092) (lf 5302231115) (lf 5302231115)) (node (lf 132507057873069) (lf 6936741461720796839950) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 44531361882121) (lf 107213927219244) (lf 9003083061446384140336) (lf 44531361882121)) (node (lf 16174686353) (lf 927836087681400876) (lf 16174686353) (lf 16174686353)) (node (lf 53331750363153) (lf 1071931485486940168) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577896691) (lf 7231916391796985692180) (lf 16577896691) (lf 16577896691))) (node (node (lf 88520954912905) (lf 116554675683395) (lf 1071971067906293840) (lf 88520954912905)) (node (lf 9076653868811560468630) (lf 131948912312372) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385289) (lf 7231979435594699227144) (lf 5973385289) (lf 5973385289)) (node (lf 8389533793) (lf 828760198708920370) (lf 8389533793) (lf 8389533793))) (node (node (lf 1351717) (lf 918813495263854608) (lf 1351717) (lf 1351717)) (node (lf 35738356260913) (lf 112156629106752) (lf 35738356260913) (lf 35738356260913)) (node (lf 1925351) (lf 792726996127137804) (lf 1925351) (lf 1925351)) (node (lf 3162419) (lf 9002812838871671652388) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1335431) (lf 3244349) (lf 8781532974780047196196) (lf 1335431)) (node (lf 15503515783) (lf 83569326538776) (lf 15503515783) (lf 15503515783)) (node (lf 97926681115941660810297348) (lf 918844281589432392) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 97863514603532) (lf 6778560549) (lf 6778560549))) (node (node (lf 2885787659) (lf 3482023) (lf 8781496949281563050026) (lf 2885787659)) (node (lf 8707709976289488486564) (lf 1144001175226941470) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960629957) (lf 116009886548010) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203907735787) (lf 7231970431693979353102) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12013707411) (lf 107214598045750) (lf 1071954575231877170) (lf 12013707411)) (node (lf 33538661834789) (lf 109955995140142) (lf 33538661834789) (lf 33538661834789)) (node (lf 1745107) (lf 792721504474628104) (lf 1745107) (lf 1745107)) (node (lf 2089207) (lf 7231979442191768993812) (lf 2089207) (lf 2089207))) (node (node (lf 10671579275) (lf 8855121781696298680336) (lf 10671579275) (lf 10671579275)) (node (lf 1548349) (lf 7822347328837284118582) (lf 1548349) (lf 1548349)) (node (lf 1810643) (lf 936826793187459084) (lf 1810643) (lf 1810643)) (node (lf 3293449) (lf 882809991307231294) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630683653) (lf 3539273) (lf 7674638259462424887334) (lf 4630683653)) (node (lf 101166882275464) (lf 918817891968090136) (lf 101166882275464) (lf 101166882275464)) (node (lf 15503794375) (lf 927853681746493516) (lf 15503794375) (lf 15503794375)) (node (lf 1108016365720617126) (lf 1062963868517138444) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1171471) (lf 3383707) (lf 9002812845468741419056) (lf 1171471)) (node (lf 25841409253391) (lf 94564442816556) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405666967751) (lf 950363986388828202) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129856946225) (lf 855771900063236116) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 954846693886673028) (lf 112163272884288) (lf 1098979471933636664) (lf 954846693886673028)) (node (lf 93089501971846011145191444) (lf 131948912312366) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002017000365523092) (lf 6936723444023752441864) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056315) (lf 855774099891798052) (lf 2056315) (lf 2056315))) (node (node (lf 10551960982613777399830) (lf 79171280027664) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738356244527) (lf 131948912050234) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510321741) (lf 93469226123276) (lf 6510321741) (lf 6510321741)) (node (lf 3408153) (lf 8781397866791225835556) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355786375) (lf 3490135) (lf 882796793409601574) (lf 13355786375)) (node (lf 1417261) (lf 83571205996568) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 116556554829908) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040943787) (lf 6789140487533087719438) (lf 16040943787) (lf 16040943787))) (node (node (lf 927820697673220230) (lf 107212987432990) (lf 9002866888664269963312) (lf 927820697673220230)) (node (lf 35737416605713) (lf 918828887084367916) (lf 35737416605713) (lf 35737416605713)) (node (lf 62127843434569) (lf 1004410481794383934) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192107217) (lf 7231871355800711905300) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 13745439023113) (lf 109962102538312) (lf 1071960072790016060) (lf 13745439023113)) (node (lf 101717107957911) (lf 6442975284) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728711) (lf 7674647250169005228040) (lf 1728711) (lf 1728711)) (node (lf 140204578824383) (lf 792727003643379754) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 10805829777) (lf 927820693310537744) (lf 10805829777) (lf 10805829777)) (node (lf 69823216672815) (lf 139646433230906) (lf 69823216672815) (lf 69823216672815)) (node (lf 12986944728738600517712) (lf 882795691481792524) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211559) (lf 7674638258362913259556) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9731907719) (lf 3309923) (lf 6789203553321033809962) (lf 9731907719)) (node (lf 59926672416781) (lf 819741997492781086) (lf 59926672416781) (lf 59926672416781)) (node (lf 15772278987) (lf 116010422517772) (lf 15772278987) (lf 15772278987)) (node (lf 132507057627309) (lf 6567833601843698991118) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10035389090457605750792) (lf 10939269166) (lf 8781478939281100046386) (lf 10035389090457605750792)) (node (lf 30240126951443) (lf 1080958476085887020) (lf 30240126951443) (lf 30240126951443)) (node (lf 132505178595533) (lf 6124958618387998687240) (lf 132505178595533) (lf 132505178595533)) (node (lf 16846315699) (lf 9002803822876323872788) (lf 16846315699) (lf 16846315699))) (node (node (lf 101715631349897) (lf 131948912312355) (lf 1099009158747635816) (lf 101715631349897)) (node (lf 35737953558553) (lf 139646433460276) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973286937) (lf 7674728314962298044424) (lf 5973286937) (lf 5973286937)) (node (lf 3162371) (lf 1062947379332612146) (lf 3162371) (lf 3162371))) (node (node (lf 10773348927598900822020) (lf 8855364976076177129488) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 35738222010417) (lf 954876376337989696) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990891) (lf 882798990016725004) (lf 1990891) (lf 1990891)) (node (lf 3391797) (lf 7674674287159932289060) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 155655) (lf 3408183) (lf 7231970443788607258660) (lf 155655)) (node (lf 1026915284114751620) (lf 79173159485456) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 565315) (lf 116554675683392) (lf 565315) (lf 565315)) (node (lf 1597603) (lf 801737494051029004) (lf 1597603) (lf 1597603))) (node (node (lf 9731907717) (lf 3260777) (lf 9002812842170206535722) (lf 9731907717)) (node (lf 97318390292645) (lf 86865714036766) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928820162629) (lf 122606285078542) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080994218401956012) (lf 7674638246268285353998) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 114910844559503) (lf 13087244334) (lf 8707709977384637136946) (lf 114910844559503)) (node (lf 92487031319406406334308386) (lf 4295393326) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 132505178579145) (lf 7231763262812585050120) (lf 132505178579145) (lf 132505178579145)) (node (lf 64328208916533) (lf 8707664924895688933396) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 7969822186296669536392) (lf 13087244384) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1515703) (lf 1144014369366425654) (lf 1515703) (lf 1515703)) (node (lf 14564270233) (lf 1098953083654569992) (lf 14564270233) (lf 14564270233)) (node (lf 3252619) (lf 936849888300892216) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597587) (lf 3440961) (lf 8781713118765142343716) (lf 1597587)) (node (lf 12416589991) (lf 83569326587928) (lf 12416589991) (lf 12416589991)) (node (lf 125908377247941) (lf 927851482723237960) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547813) (lf 882808885621522444) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476885643) (lf 3277175) (lf 936842187961401386) (lf 11476885643)) (node (lf 26941189349415) (lf 927828392979054622) (lf 26941189349415) (lf 26941189349415)) (node (lf 1062970472097464516) (lf 1004406082002976804) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140203773485263) (lf 7674701296663068655630) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 46730922074131) (lf 1144021519950659638) (lf 7231970454783723536440) (lf 46730922074131)) (node (lf 64324987412501) (lf 131948912050222) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135043605) (lf 882793497022201864) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783975) (lf 936830093333495828) (lf 17114783975) (lf 17114783975))) (node (node (lf 14832378005) (lf 711647914283483152) (lf 14832378005) (lf 14832378005)) (node (lf 68723570860085) (lf 954863184882860086) (lf 68723570860085) (lf 68723570860085)) (node (lf 2056415) (lf 738671705165299724) (lf 2056415) (lf 2056415)) (node (lf 3293453) (lf 1098986071956291652) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074183301) (lf 3408207) (lf 7231925408891845099558) (lf 11074183301)) (node (lf 58827831894059) (lf 83571205734424) (lf 58827831894059) (lf 58827831894059)) (node (lf 8486430125394151096454) (lf 1144026463994642508) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1621357445551784008) (lf 6789068429939049660430) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 43432789794823) (lf 107212048171024) (lf 8707691961886615994416) (lf 43432789794823)) (node (lf 34637770711055) (lf 918828887084269612) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781650092566125297862) (lf 1062965521945559082) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856716849) (lf 6493992585651732906004) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10268893331) (lf 10939531328) (lf 8781505966376422457404) (lf 10268893331)) (node (lf 1499191) (lf 100059853537332) (lf 1499191) (lf 1499191)) (node (lf 680007) (lf 6936741458422261956616) (lf 680007) (lf 680007)) (node (lf 17114816747) (lf 1071946882005975076) (lf 17114816747) (lf 17114816747))) (node (node (lf 88521357582479) (lf 79171280076816) (lf 88521357582479) (lf 88521357582479)) (node (lf 69823350956087) (lf 112156629106746) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832804045) (lf 104464342564876) (lf 14832804045) (lf 14832804045)) (node (lf 3408159) (lf 7010528450110397169700) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13356032135) (lf 3375457) (lf 1098969576328986662) (lf 13356032135)) (node (lf 33538124898341) (lf 774706003769131038) (lf 33538124898341) (lf 33538124898341)) (node (lf 972891882211819716) (lf 1144046255204073568) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 68726792233005) (lf 6494001589552452780046) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9346855575561) (lf 1144021518340046878) (lf 8707800048277673082928) (lf 9346855575561)) (node (lf 11216124835161333678124) (lf 94566322012204) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 53331750395977) (lf 765686706262343688) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507124990128) (lf 7010528441314304147476) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 84628054252196339615170568) (lf 112163273277516) (lf 8781532989073698357310) (lf 84628054252196339615170568)) (node (lf 105015642742935) (lf 109959484866612) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826967) (lf 7010609499510527197192) (lf 1826967) (lf 1826967)) (node (lf 1148553160883421374) (lf 1071950180540858410) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 319523) (lf 1143993478645547024) (lf 319523) (lf 319523)) (node (lf 12819284126) (lf 954873077803057216) (lf 12819284126) (lf 12819284126)) (node (lf 942187) (lf 801731996492808204) (lf 942187) (lf 942187)) (node (lf 3195179) (lf 6789203550022498926628) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1106053) (lf 3211577) (lf 8781496945983028166692) (lf 1106053)) (node (lf 10846928735012479320070) (lf 711652308303462424) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1613893) (lf 131948912312384) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 882802288551657484) (lf 7852597349) (lf 7852597349))) (node (node (lf 10268844169) (lf 3195245) (lf 8707691958588081111082) (lf 10268844169)) (node (lf 130303739125925) (lf 900806791725056030) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114947140) (lf 950356287928270862) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129856929871) (lf 7674647253467540111374) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 936845489248256136) (lf 112163272884276) (lf 855781792715096114) (lf 936845489248256136)) (node (lf 1089971177395601554) (lf 100059450884142) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1080978823360118984) (lf 6051198663690790535176) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 134706416615636) (lf 7674674278363839266836) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 2080595987) (lf 131954482577520) (lf 2080595987) (lf 2080595987)) (node (lf 34638710399019) (lf 100062001102902) (lf 34638710399019) (lf 34638710399019)) (node (lf 1007709) (lf 747675606019325964) (lf 1007709) (lf 1007709)) (node (lf 3326211) (lf 1098979474886524984) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409359877) (lf 3178821) (lf 765703203097755686) (lf 1409359877)) (node (lf 11879620745) (lf 7822239225953552613400) (lf 11879620745) (lf 11879620745)) (node (lf 7822338331541218279556) (lf 1080973869248675912) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274535) (lf 1071960072789655564) (lf 7047274535) (lf 7047274535))) (node (node (lf 42334217707533) (lf 3375485) (lf 6936777509209513541680) (lf 42334217707533)) (node (lf 34637904994343) (lf 86869740879902) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364644900102929465414) (lf 950352991003951142) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1144046262788374734) (lf 8781587005880947834894) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 46732801122309) (lf 13087014970) (lf 8781496956978144444472) (lf 46732801122309)) (node (lf 31339638464533) (lf 109959484866606) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771141) (lf 6567779555349635563528) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443449529) (lf 9003074038853966594068) (lf 16443449529) (lf 16443449529))) (node (node (lf 120957017735316) (lf 774698307187736592) (lf 120957017735316) (lf 120957017735316)) (node (lf 68723839311917) (lf 1080963974449463350) (lf 68723839311917) (lf 68723839311917)) (node (lf 1728667) (lf 828743699054886924) (lf 1728667) (lf 1728667)) (node (lf 3457297) (lf 6272640672762163413028) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1105927) (lf 3375445) (lf 7010609516003201613862) (lf 1105927)) (node (lf 90068884532266470469812234) (lf 918817893310365720) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 57729796874309) (lf 954876379022393422) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449960491) (lf 738678309348737038) (lf 7449960491) (lf 7449960491))) (node (node (lf 113809185431691) (lf 107212584779800) (lf 846773493948710960) (lf 113809185431691)) (node (lf 1450033) (lf 819749694476828716) (lf 1450033) (lf 1450033)) (node (lf 8781650092016033906830) (lf 1004406082808283184) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584194641) (lf 7010501419716539875348) (lf 7584194641) (lf 7584194641))) (node (node (lf 10671546515) (lf 8322023459) (lf 8707746011679214305340) (lf 10671546515)) (node (lf 65425170178103) (lf 4295442484) (lf 65425170178103) (lf 65425170178103)) (node (lf 974871) (lf 6936768480020026228744) (lf 974871) (lf 974871)) (node (lf 8389500989) (lf 828753601639153702) (lf 8389500989) (lf 8389500989))) (node (node (lf 105014031999119) (lf 819734303461523472) (lf 105014031999119) (lf 105014031999119)) (node (lf 34638576148527) (lf 113258019799098) (lf 34638576148527) (lf 34638576148527)) (node (lf 778319) (lf 134151156957196) (lf 778319) (lf 778319)) (node (lf 3178789) (lf 8707628904894762926116) (lf 3178789) (lf 3178789)))) (node (node (node (lf 40133852274697) (lf 3490145) (lf 6936768498711723900970) (lf 40133852274697)) (node (lf 59927477723179) (lf 86865713938462) (lf 59927477723179) (lf 59927477723179)) (node (lf 972891882211819656) (lf 950352988990685192) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 110016824868412175078228012) (lf 7674593210272011567118) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 44531361898505) (lf 107213926957100) (lf 1071953475720249392) (lf 44531361898505)) (node (lf 11879686289) (lf 900814489917128748) (lf 11879686289) (lf 11879686289)) (node (lf 53331750395921) (lf 882780298318807048) (lf 53331750395921) (lf 53331750395921)) (node (lf 1990771) (lf 6789194534027151147028) (lf 1990771) (lf 1990771))) (node (node (lf 84122774184073) (lf 113262784905294) (lf 8707800059272789360708) (lf 84122774184073)) (node (lf 9076653869361651925142) (lf 113258019799092) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002143725928598) (lf 8707709954294892953608) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8523751521) (lf 882802294725836848) (lf 8523751521) (lf 8523751521))) (node (node (lf 1368227) (lf 8855337954478412857360) (lf 1368227) (lf 1368227)) (node (lf 139650796011678) (lf 1144024264971190336) (lf 139650796011678) (lf 139650796011678)) (node (lf 1990885) (lf 91266444738572) (lf 1990885) (lf 1990885)) (node (lf 3211569) (lf 7674647265562168016932) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1597573) (lf 3440955) (lf 8781505953182282924068) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 774702705234247704) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 55531042086981) (lf 1144046255204073536) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693605) (lf 1098975073886666764) (lf 7315693605) (lf 7315693605))) (node (node (lf 7379382255801213173892) (lf 3162479) (lf 7674692304856976687146) (lf 7379382255801213173892)) (node (lf 130304812916909) (lf 86867861569566) (lf 130304812916909) (lf 130304812916909)) (node (lf 130305886871749) (lf 950350790772703252) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826438094895) (lf 8707691943194918322190) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1204243) (lf 13087244340) (lf 936846586007912498) (lf 1204243)) (node (lf 31339638579237) (lf 6442926126) (lf 31339638579237) (lf 31339638579237)) (node (lf 1080978823360086160) (lf 7674512142180183867400) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 7986798647) (lf 7231970434992514236436) (lf 7986798647) (lf 7986798647))) (node (node (lf 1269907) (lf 684626312492679184) (lf 1269907) (lf 1269907)) (node (lf 94905178124558541550665770) (lf 900819989354315830) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1007643) (lf 828740400519954444) (lf 1007643) (lf 1007643)) (node (lf 3178761) (lf 1062952876890751036) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483134469) (lf 3342661) (lf 6936768496512700645414) (lf 2483134469)) (node (lf 101166882275492) (lf 83569326637080) (lf 101166882275492) (lf 101166882275492)) (node (lf 1630279) (lf 1144024264971616328) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 1071964470836232204) (lf 16040911015) (lf 16040911015))) (node (node (lf 9887797121270329483274) (lf 3506557) (lf 801737497674924080) (lf 9887797121270329483274)) (node (lf 61027123601455) (lf 94561490026540) (lf 61027123601455) (lf 61027123601455)) (node (lf 100949364644899552838074382) (lf 950357389318963242) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129856946281) (lf 801728704534691860) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10268876933) (lf 109962102112320) (lf 8707800052675719594040) (lf 10268876933)) (node (lf 64325524299813) (lf 116554675683374) (lf 64325524299813) (lf 64325524299813)) (node (lf 9003002018649834406084) (lf 9002749773083725561864) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 135256306548920) (lf 801730904363253796) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 120958896832660) (lf 819734300642885648) (lf 120958896832660) (lf 120958896832660)) (node (lf 1548460) (lf 113254932676666) (lf 1548460) (lf 1548460)) (node (lf 9224371956932425629850) (lf 936830091722391564) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3277077) (lf 7231871364596804927524) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9597689991) (lf 3490133) (lf 8707709970787567370278) (lf 9597689991)) (node (lf 1053936882281627786) (lf 954846690329395224) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 99135164195684672269221896) (lf 1080977168588996686) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906726059) (lf 936836692953399310) (lf 15906726059) (lf 15906726059))) (node (node (lf 113810124955787) (lf 107212585271320) (lf 7674701315354766327856) (lf 113810124955787)) (node (lf 35737416622097) (lf 94564442914860) (lf 35737416622097) (lf 35737416622097)) (node (lf 62127843434573) (lf 1004407183125233724) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584161841) (lf 9002749779680795328532) (lf 7584161841) (lf 7584161841))) (node (node (lf 12282159239) (lf 139648916504640) (lf 8707800054874742849596) (lf 12282159239)) (node (lf 93696104730989123407855638) (lf 112155286831156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777863) (lf 8781442887394336833544) (lf 1777863) (lf 1777863)) (node (lf 2089087) (lf 1062940782262845478) (lf 2089087) (lf 2089087))) (node (node (lf 8191210140627843072142) (lf 79173159174160) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 69823216705583) (lf 1144030862041055290) (lf 69823216705583) (lf 69823216705583)) (node (lf 2089183) (lf 801730896981164044) (lf 2089183) (lf 2089183)) (node (lf 3309861) (lf 6936768495413189017636) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740205143287027277830) (lf 3195235) (lf 792726999885283370) (lf 9740205143287027277830)) (node (lf 59926672416805) (lf 86865713987614) (lf 59926672416805) (lf 59926672416805)) (node (lf 13893214411) (lf 116009482878988) (lf 13893214411) (lf 13893214411)) (node (lf 130307900154029) (lf 7010528438015769264142) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 44533509398541) (lf 94568939749420) (lf 7010591508201761865778) (lf 44533509398541)) (node (lf 131953275011216) (lf 927836089560449068) (lf 131953275011216) (lf 131953275011216)) (node (lf 62127843385361) (lf 1098953083653816328) (lf 62127843385361) (lf 62127843385361)) (node (lf 16846332147) (lf 7674638249566820237332) (lf 16846332147) (lf 16846332147))) (node (node (lf 101715631349909) (lf 116561319559252) (lf 1098992666073170000) (lf 101715631349909)) (node (lf 1515577) (lf 8322285620) (lf 1515577) (lf 1515577)) (node (lf 5973385241) (lf 7674701293364533772296) (lf 5973385241) (lf 5973385241)) (node (lf 8389533761) (lf 846774597218435122) (lf 8389533761) (lf 8389533761))) (node (node (lf 10773132750418740527108) (lf 8855355968876922372112) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 35738356228145) (lf 1080976068271767616) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990887) (lf 801734195516096524) (lf 1990887) (lf 1990887)) (node (lf 3195187) (lf 6936804524210208047140) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1597575) (lf 3211583) (lf 936838889426518052) (lf 1597575)) (node (lf 1035927981061849222) (lf 1080947480969199640) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926681115943859833552900) (lf 8855355999663247949896) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443613413) (lf 1071954575231434764) (lf 16443613413) (lf 16443613413))) (node (node (lf 2885804043) (lf 3178869) (lf 7674701312056231444522) (lf 2885804043)) (node (lf 1062946280693907620) (lf 900806793335734302) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854109071898132676) (lf 116011228725310) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507192090831) (lf 7674692289463813898254) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12013723795) (lf 100066497658934) (lf 1098976173398753330) (lf 12013723795)) (node (lf 33538661834773) (lf 112155286831150) (lf 33538661834773) (lf 33538661834773)) (node (lf 1728707) (lf 801728703729385480) (lf 1728707) (lf 1728707)) (node (lf 2023655) (lf 7674701299961603538964) (lf 2023655) (lf 2023655))) (node (node (lf 10805797013) (lf 684626316519211024) (lf 10805797013) (lf 10805797013)) (node (lf 35738222026805) (lf 927841585239539766) (lf 35738222026805) (lf 35738222026805)) (node (lf 1810635) (lf 78072305008652) (lf 1810635) (lf 1810635)) (node (lf 3326217) (lf 104464342908990) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630814725) (lf 3375437) (lf 792724800862027814) (lf 4630814725)) (node (lf 101166882259080) (lf 927825091357048856) (lf 101166882259080) (lf 101166882259080)) (node (lf 13490512007) (lf 954875277631717452) (lf 13490512007) (lf 13490512007)) (node (lf 1621357445551800420) (lf 1098992666072973324) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 25840603766799) (lf 3506559) (lf 6936804530807277813808) (lf 25840603766799)) (node (lf 61026049810471) (lf 94566321864748) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405666967695) (lf 1004407181917274154) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584211049) (lf 882793497827508244) (lf 7584211049) (lf 7584211049))) (node (node (lf 1237015) (lf 113260637044800) (lf 7231979464182001549372) (lf 1237015)) (node (lf 93091568025198314593337380) (lf 8322285614) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 729171) (lf 7010510420318724866056) (lf 729171) (lf 729171)) (node (lf 8523849851) (lf 882795697656070180) (lf 8523849851) (lf 8523849851))) (node (node (lf 10551960982613777399822) (lf 79173159075856) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35738356244511) (lf 8322023482) (lf 35738356244511) (lf 35738356244511)) (node (lf 8389402717) (lf 96767761055756) (lf 8389402717) (lf 8389402717)) (node (lf 3424537) (lf 6494019616045590200356) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10134610055) (lf 3359067) (lf 9002893904764476096550) (lf 10134610055)) (node (lf 26941055131685) (lf 1143997876692320280) (lf 26941055131685) (lf 26941055131685)) (node (lf 110514274869385) (lf 1144030862041153620) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846250155) (lf 6936714440123032567822) (lf 16846250155) (lf 16846250155))) (node (node (lf 927828394321764490) (lf 89620801650718) (lf 7674728336952530599984) (lf 927828394321764490)) (node (lf 62126769446957) (lf 927836086473326636) (lf 62126769446957) (lf 62126769446957)) (node (lf 44535523123217) (lf 122608298033214) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507192107185) (lf 7674593213570546450452) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 31337759285257) (lf 109964250021960) (lf 8781713131959281877052) (lf 31337759285257)) (node (lf 105015777091751) (lf 131948912050228) (lf 105015777091751) (lf 105015777091751)) (node (lf 2023635) (lf 9002812823478508863496) (lf 2023635) (lf 2023635)) (node (lf 140204310388927) (lf 801734202898137130) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 88521357598865) (lf 954842291477413904) (lf 88521357598865) (lf 88521357598865)) (node (lf 69823216672799) (lf 131949717749818) (lf 69823216672799) (lf 69823216672799)) (node (lf 843877) (lf 936838887815544844) (lf 843877) (lf 843877)) (node (lf 3227943) (lf 792723701350400036) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10268778631) (lf 3342691) (lf 6936777505910978658346) (lf 10268778631)) (node (lf 33538124849165) (lf 819741997895434270) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893197963) (lf 122608163454988) (lf 13893197963) (lf 13893197963)) (node (lf 130307497500845) (lf 6789194530728616263694) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 88520417992841) (lf 13086752814) (lf 9002839868166017318962) (lf 88520417992841)) (node (lf 63225610018867) (lf 94566322274348) (lf 63225610018867) (lf 63225610018867)) (node (lf 114912858316945) (lf 6272532570977943535624) (lf 114912858316945) (lf 114912858316945)) (node (lf 9224480056519836713138) (lf 6789203541226405904404) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 119309428072601) (lf 131952334995552) (lf 119309428072601) (lf 119309428072601)) (node (lf 35737953542169) (lf 100059853570102) (lf 35737953542169) (lf 35737953542169)) (node (lf 14564368585) (lf 936823496263729160) (lf 14564368585) (lf 14564368585)) (node (lf 3187075) (lf 1098976176351641650) (lf 3187075) (lf 3187075))) (node (node (lf 88255274414894044026257412) (lf 927820696397660176) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362575929) (lf 113256140750912) (lf 4362575929) (lf 4362575929)) (node (lf 1925315) (lf 936842186350477324) (lf 1925315) (lf 1925315)) (node (lf 3424565) (lf 8707691955289546227748) (lf 3424565) (lf 3424565)))))))
set_option maxRecDepth 524288 in
private def p32975 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x189c37c820700260c3a8f8c24108e2355412e91f11ac6088c6a091b91afe18bc8fb8d810c9a1834366824b23f71f948fcc77f110218fa8fbc25d08e2355414c8d6b19e219bc3f2877f0fda1b5c8efc40105cd2d2612084711aaa477c8f88b491ac547c612e84711aaa0cac6b5829919e2360404e864d049e1f943bf8881111a35fc30686cd23d319b4241848d1afa1fe42248644a3c335548dc86d108060b9a8efd1dd1ac60ccc2998d84a3bb09048edc4711aaa2d261118d41237235fc31782110fba1e0c3f38ac799e219be04e8263049114ce0f691de88e307b4299822d1ac619bc68b91e108e126b63ee88a3915a1f9a238c22108e122860f68011040d1ece0f6820688e311c46c287b31b02189c29981ed040e00440258cf11afa128c2468ac704e2094c6a547b38a661ecc43ac3b71ad51ece3d9853303da21d46a5889f8cae095243ac26d19e11ece116839d238a14cc56244719a8211c429987b31aba0d1c0f689ac8ff31024025862908611e36204804b0c5210ca384c65704b111c63378d170a6607b423885270e1111c66a0853303da11c4384cd7d009618a410344719afe18bc30781e70cde345c01e87090d6a18fc44088830efe1e0c3ed87b508e2001c09847098cde345c01e8d7f0c5e14cc0f387090efe1f6c23880551a121e346944709880e183c4178881113e107c31f8709090619943438d808fef22ac3f247b38a6608b46b1834b03ce1bcc3378d1702320c243fb87830fba1fd43bf88811afe183c31784710c7e015469486b51a121e3608182f68cdf14cc0f680470cde360431182068cdf33c433180470a6608b40f6820723ba17bc3148627044235f4251848d23b6358c6a08d5d06962d2439083710ab61cda254c01904ad128e254859f094514ce0f6825d052a0a4c1438d811ad633c46a5864d013a47a443a8d7d081218a4110822d1a82358c6bf862f0a66345c3fc866f08661e343d9466f8c1a102429285351b0a1d4c19687091142228c3c1878711062244321866f0892120c21847b388121ecc21a47f983d2045c08e8d5d07220d2c12787e9114a0c543fc83048f6700a42e5847b09491e3600d843f027a161c23745339afe18346b184090c9a33c46b5825d024a00d419587b323e235743c68483086210d42bf853308de10fc3d3d1a503691e3637c809d0c9a07a405c87a10f4e1dfc3c687e51126093c33783a306221c3c5ab81210b8e06d28f8cd850ea6345c01a809d0c9a097463891f10cde02e48fac89323e721943d351f18812120c218843523df15fc8f6c5c90a751ece01a8409013a07a41c88119049e1f943bf87a10f6602e409884830a4a10d28f5c7a523a72294419487599e200e414a8d81091a0a4c1438d4b013a09740f6822105de35046bf862f10ea1dfc8e948759b0233c430a8407013a19340f48d6b0fb61f9443a91c9049a093c2f48d0905760e443778d771aba0c4400d8021023a048406c81cb035947a604e864d03d209740f680130056012c0238d7d1a2e101c30a848d01721e843d2877f0f0e1f94419824f083e0e442938d5d23c636128f3c09d04e202e255dc8a50fa523c656388f106320c8c6b18d3323ba35541118abaa3cb04748f1c6f9062147768ee8d1723c208b46b151e186320ccc6ae8d8523bf189c37c83110026081a8eec047040e08b42f786271ac6361418d8d5d23b7047418851d9814623c48ebc2070bda095a8eac09d23a61dfc3ed87e5042209241a382fb061635728e9c7a101712aee6a088f1059e2aec8e8d1b905620acc6848d830146473e32e8256a39b182c3118d810c9a1b3412591cb8cda1f94455888c935b0c2c18680130bde081a345ccf1059e342408780e913591a1e34385ed0d1547260f48055057a084a8e3c5f50d0135363d68d49917a1f1206fc0df003203824f5c9eb1a9a352427484d313f927ae8e38d4913de135c4f551c7a38e307c26c8c24a38f13c42728c1aa38b35ac1ff8d629af707cc6abc1970621353627b84eb09be30ea6a4c9f313ee13744f44d3f80a618bc1094d3b9a7634fc6a882c31aad34fe15682a91af534ee6a18d4d056e352269ccd3b1a72350c1578d489a77471469f82a91a75471615d82a71aa1470e0cc80a90b6d34168e191c51a920aac68251c5856a0aa467f51c39aa234041608d428d0b18243518684a38315542a980a1014a16da8dfc0a30cae096a8dec6370ca21aca8ddc2f3022146e66a08d55054e352a8dbc01f001e18942194d1981a246d250fc2e305ae287a687cd0f1a320c8c69b4d0f864e0c9468751b5832a07428cdc5d5233546ce32e86aca3630c4c2fe825aa35f46540ec91ad833a00a2238c62f042911ae238855708d546ae20485350c4a10d28d4c65b0cb216da8d3c587030d46960cb81990051468e434864791662142322c6470bbe19128d0c19d0155124623a8490a33f11fc267484d83da07bc11d47938f2621328cec5d5087611dc27d84c8a33710ec26651998dfa0c42358c65d04b51abe35885f50d5d465e0b4818b8f8a22f43dd41818316156c0c0466b8c9a19aa8cac14f03360762860c2d72181464e1bc83bb05f60d5a8c8c5690ab20254236518f85f60e7c1a0518d832a074a8c5c3bb221b0bec8865189828a06f28c3cd831b021af46aa51858c0217b48c1c047040d46060f482c3071e092a8bfc1e503f5) (ReplayFast.packedGroup 6 0x16da338c8ab0fe919be0b485338f2a1f0a1fac5b109490e4e21a8d7c8657102421a430180ce15ba102c64d03d20274246820484b31e8c103c8ad0fdd08168e5824c801307b419580091ac6483c6ae85331b0a0ccc1024009865607b40048627040e004c02391e31a2e357418f887480130cac1fa800903da36141808d5d072635ac33783391a96096468b43019afe183c1118d410c5e0cac1fa800908e207b418082fb064e345c02382070c4618a46c08d7d080e09646a591b90c9a08442f487dd115a21da12cd185008e07b412c921b0d150e4e1db832b87ea00242388d5503da09743388d4b072635741958d63044635048dc8d7f0c5e19bc6b5829919e2360404e864d0c1a1b348fd824c8cdf0e3c6bb8359061a0c2c37c811d1b0a0ce468b432b872635740f6832b1b020a64337432b86ee0e4c6ae86711a9609741fa847103da19341958d6b19e202743a98d850666345c08e830b240a09343f287e70efe1e0c3f687dd24011d4e3388d4b04ba0e4c6ae8cf1013a19341fa84711aaa07b437c830d240a09343f2877f0fda480c8f043938ce2352c12e83f500120bec1c88d6b053233c46c0809d0c9a1d4c6b1831b1b0a0c6468b83f504ba19c400482fb1a960e446b58cf1013a0a646c0864d0ea6358c1c98d770402080c2388d5503da31c463992190f0e35fc30686cd0cda2234447877f0f061f94441824d05560ab46848d8300c218dc10f836706d248343878d7f1aaa1bb43c84879898a15ba3c8c6031b021b342018bf70c8a128c22484328f0f352c32691b9049a1f943bf87ed23c11d4e6a58471044635048dc8d7f0c5e08444d6824c8ce3080412e83f5001211c46aa828f051a36046b58cf1074e0cac6ae831f2422485c19082fb1a2e358c6c28223243235046bf862f0422183436687e30ce21e4444a432b87ea00241cf84711aaa07b43c3811d1a2e0ce41958d851ac61be4111830d1a8235fc1a383590ea51e1e1fa8009073e11c46aa81ed23c60c2c6c28347065a358c11183591a8235fc3a9cd770c5e1b3415791d705cd1bce45587da87eb07b40f381e903d635046a58d5d0446358c1fa828d0cdf35ac195832d1a2e47946c243f583d635740f491f11a95081668b8047023a482a004c3f51aba47440048d63062a0c6418d9211241e35ac68b8d851a9609741008299103e33c46c087e50c9a1dfc4469219040a19b43068d7e840b11c43688d548013081400482ff851a0a3c2389212801347346bf82231a8218bc8e883f51aba352c3a9881f05fe1f9c3c187dd042600243378d810c1a473a337c2231a8235fc31791d1040a352c40f87e70f061f741098009000a00043f4878710f21f943bf87a107ea35743a982ff0402080c8e684711aaa0a646b58cf1063e0c8468b8d850cde35f48d58483017119be3f687a10c2217a4324866f0172120c340466f8d6a477a102d1cd1afe088c6a0862f23a20fd46ae84711aaa07b43798011002600ac0258205008e33c46be8d17080e18444788d4b23ba19bc8ea82ff0fd2120c24687871b0221e42f486490d1123c638488f0a3b347e43ed48f19afa33c46c084a3091a23c2379d1cd1afe088c6a0862f23a20fd46ae81ed040e182c31186290c4e36046be8d85080e1bcc8e7868b1a95475e3f882110fbf1e1c3ef468b83da081c3148d7d0c4636042388d5519e2128c24691d90d15473e904864d0fd621fe2f4879110fd47362388d55239e47346a551cf84ba07b490d91d7239e09742388d55040a33c413e8d810cae1bac34151cfa43609740f691cea43709742388d5503da00441038cf10c4609f46c051d187ea35742388d5503da486c12e920f1ac6088c8e88d40a41f07b418c831b1a2e483c6c2521b87ea35742388d5503da485c6a591b90446358c6bf831506320c6c6b58d171b0a011c3138207053233c46c0809d0c1a1b34326824f0fca1dfc446866d2433120c24691ab1af9485e2388d5503da48446b182231a820acc1588d831a12485632e80a304b5484e6b58d7f1aaa360436684011b0235ac376874f182948460f6831506320c6c6b58d171b0a0a34907c0470c4e081a906c5310a6a15bc2358b498816018c2628635088d0fd60f68b491a2e011c08e83f52417081c2f78310a413193412552078d022b1e32986550b6d207e2388ac71aa90f8e3f7881f05ce0f8c35a86cd0d861d5c6c08d830ca21aaa902cd4b240a35521fac3f51a9609745a48d17023a11c46aa81ed23c60c2c6c283470ea6358c1968d6b053233c46c0809d0c9a093c3f287e70efe1e0c3f687dd240248168dc82a906c635da900cd63023a07b418886fd0c060c2c02384711aaa4804901c3631afe35dc36683f705cd48061a38c7118e63504107804f00aa00a468480a50142476e0d585b68ea7476c6a543f59692345c08e84711aaa07b4146828f1ad636048f1830b1b0a0cb43a98d6306b235dc1fa8bbea3ff1f6c45587ec96932d246a591f1051a35ac19583391ac6361437c81ed070e0c328fec021062147c60f691f10bda17bc188802104b147c60f682070022004c18885fd04b12d262388d55169247361318cf096932d241a391f123ee36141998d631afe09042388223237235046aa91fd0c4618a48e68d811afa123467851fd8c5e07b410380130056012c1878cf11afa17f48ea8483091a1a246c051f783da)) (q (ReplayFast.packedGroup 6 0x22ac3f285f7043618dc6c1868b1aee0e0c0108834870707cc18942ff876a352c678809d001234cc01b82971b02193430b825d06b6358c0f981e503f61f3c3e888ab115a1f94407824f05fe35dc1e783bd1afe0e3c8f18d8506620e0a1c7c35b1ac60024699811d1a2e0cbc32442ff876a352c14b8d810c9a225c0fc8d41019601840f98363043e0fa417785f70c5618dc3ab8d7f0626360c35b80210d3212ac06e40cb83f235041da8d4b03e6342406582c1058a35dc6c182e786c618dc1d942498d923052065c3b51a96027c0fc8d4105fe09741ad8d6303e6002469981e5042e35ac194824906c607dc3e788ab0fca1eac126864d0c9e36046c186df0c6e1ab410f84ab009e032c0dc83e683ef002469981e503ed092612e80091a6607946bb838f04921f9445582e719e1085e1da8d4b04ba002469981e5052e360467886170c9a00dc3ef824c83f30ed46a5825d06b6358c0048d33042e206c68481f90fcf0cbc1988d171b0a10d637c84c483f3015415e81e5086a084c2ef85e303f2207c1c9443583ca1f6c3ee88ab115a1f3c3f381f90bc20e4a10bc0091a6609740f28d7705760d341f18d6b0652085c45587cf03ef10d40fb43e384ba002469981e5052e36041f18cf0903b036402f856e903734a408187b98396078a324c1e50c2607e41c187d1115a203a17fc2ff19e10e4e04f82bd04990c4615f863110350bfe32483b51a9609741ad8d63001234cc0f28037013a0c446c082970ca235ac6c1832905fe1f3c45587e5049a1a2c15f8d771a820d8c39d42ff84ba0bfa188c0091a66185c01b85fd04ba0d6c6b181f303ca0e4c2928311022e047468b832f0f7204c21c9c3b51a9602742ff85fd0bda09741ad8d6303e620741c98013062120760048d330c2e00dc2fe85ed03ca02e43d288a50fa607fc19888768727120c2468392876b33c41448d6b04ba0a2c6c0874f001234cc0f28617006e0d6c6b18d6b065207fc3e988a5103a47141da488d83e60d8c18991b10bee006410f48878b9206ca43ac0a304ad085e3ed87e5042d20d644a80d8903f1fdc3e7430f83e61be4187481190ca20d23f4c6f30f9d1ee63dc81ff10ca1f5a3efc7e9114a1f4c0fd43e38c9a027417387f704990d6e3ef81f3001234cc0f283e3068e0d641ad8d771a8210d46bf86130c5e07ec3e788ab0fb60854108805505760b246848d4b242a360a1f1c7df07c607cc0048d3303ca0c3418585ef0c061be40098117023a361468b861b00760cec0ff87d10faa22b444c88830f6e04c429285271afa10cc11384491afe3504406c62f0c851fd66a5826919e11f7e12e887504970024699827f19e1085e15d838f049609242f18005042d19ae364866a8f1310fc0144783813a02e23bfc4070a4e10721f1c3e306b607cc3bf85f707670ecc10f477f83e60d6c186473b83e617d42fe821f00360c4a345c64f2301179e00c8021043e17dc18944c5823a11c60f98310886b0024699803719e10fde04d80e901610f8e00482388767006c18543918c2e45fa183c57f0add0b9e1738d7e85ff002469981e503ed0b9e3e780091a6600dc172c61322fd038602491aa801307b42388d55239a0bfc6a581e90d16088c6b18d7f060e00246b583fd01c235dc1c7881f0fca1f9c3bf87830fda0b9c17286c31b0618dc67880e91a12018410f834707c503862388d550d16088c6b180091ad60ff41838d7f239a461418391830d1607b43ef8d5d06c60c2c186801b0bee087a004c30723060804101868b1afe088c6b182ff1a9607a48e6800908e2355414c8d8119e2243c32686cd0c1a0274102824d1afa1f943bf87ed111a0b9c174866d07ee039407484831aee34a468487f9086a072c030857f1616038423784c50dd10c1e8c1868b1afe088c6b182ff1a964734004847118e60d1c90291871aba1cec1838391048e35ac14c8d8119e218341c1880f10221e0c3c4888f110e47a2183c73b08e20bfc63992051aba352c1a3918303d24734004880d0bce19341838d810fea0a643bf83b31ad5203639d82ff18e60d1c34582231ac6352c0f491cd001233c404e824f0fca1dfc40683828e7711c46aa868b0446100c6b147338e66156439d51858fca1dfc3f69184a3071a2c1118d6308e235542019182a3971fc4442c8a5110931ce34582ff1a9611c46aa81ed18e546e63288682a30f11c46aa86d71afd460e8e68009158931ce15682ab1b06342431b8061043d1a2e63991830d15461636b82e6a307473417f8d4b1a8211c48dc8d7f0c5e460c40d877f111a22046aa82991b0233c4366860d040a19043368d7d0892120c3fc518385fe11c48dc91cd00122adc17f8d4b0c9a360414c8c739ad60bfc23891b9001235542008b068fbf0bfc6a587df18e30274678481b83d21f6c3f28213000a09323d1c8ad0f451f7e17f8d4b03d2473440f824d072219346b582991b011f0e3f487df23910ece40d83b28d170bfc23891b90d151df63be800c8d1747340048ab6856f0adc17342ff85fe4734004847103da1a2c12b86570cba461c3e1468b85fe4734345490f99e236042048d7d094612344874acb83ce0d2c183468b80221a2a3c0c781001923c63118682912b072c69448778e1e36123e1c6e915951e5632f85b68f2322944484787a3fe0baa30cc4070c32149c20f475383da460a24ec49d092e) (ReplayFast.packedGroup 6 0x1d823b2c5d70ec934ce0048d328197032c6ae430d83e60c320ebc5d903ad46362ec918c83a317640e841d38bb2074a0eac5d903a91d8e2eb87628ecf175c3b34d578e46355a8cac5d9232948f602284a0a47716fc57341d98bb20762585c5d9161520ce4198164a307175c8c152398282050c5328c73159d48de21e856ea46b1cc438083770fb648760968ac48a77172c0d744a98b9214741bb857b244214ec254852f15ba103c212923500d2117c0b4813f028248742b752358e1614342e488eb11de48c42378adf0ac610fc21e847509aa469434c848f0cc61b92910c8eb11de049409d813502ca04fc0a08a650bb207744489220a46706ec2ca84b0a45b48c456f846f08da1424207922d15b948c621d850308dd48be56e8adf245b1994915c475091d48a600d813ca44f2b3c912c1430bcf15ec2e681691b02179a911c477094935de0a08d76a443223c0144c738bae0f94639521f8b9204ec0d7521d8bb2299290dc5d5087615ba90cc71d242f1dac57452158b02484e3b58ae924231c7439c520f902a1f1a447c5d9111d20ce0a18ace8f231e44419520d908a22da905c7010e6548263ba8ae481a303340688028a40b174c0a081bc907722a441d48298e361cc23e6c7cd10521012901c823080948060a481df0122060a8fdc7bf02c147e639083890e710d6e2ec83e506b514ae28d852aa3e31c243d647358e420e2439a51ef8e3a1cd28f6c4ed09e6138456e8adb233a2b7a3c5c00d10ca1e2a8c4c14102c9460e26884e309de2b7c8c18adc9163174c1ed918890af10ec458484590e2215a3d8c82d0f611c2645e884482d707c4384416182d615140b051e98f7e209a8f0c51d0951477e2eb871d0ec54776280919a86db11dc2db436b86d615b41b651d782821f6a8eac139029a160c0c251d1897e037a8e7c08500f600a28e2c1912389473628e91eea38b0d5c1cc8807102b22cc40a51b18a3610442944805917a201242dc8bd10b615428d5c7230e4e18228c3c51d23d920ae416882a90972274425518580de05a28c1c6a5087611dc26344cd8a0a13328c0c54d02c53a9e03781629b0b10447d24d838af213d42ee4809915220226c0c86b0f7f22a43df4d7f8e3e1c6c3044d7d826a00a2458c6a5098d22562e681910bba219c45e814107aa22523e2c8b10f8935de2bd85cd0322062c0de4d638e8e1d143044d578a421d1437f4d558b9a139c2ee4d4b858a434a6a0c51d0b8e14ea68cc51d0a7534262e584ff08ee1282678c145101d31ce0aa8b0a8a6f147429b486f90e221ba185c11d0615062e0c5816498e305044074b0b83ba4632561c153087e15ba55bc2fb2201243e34e86a10c1122ee1bd8356916322f443348958f8a06f23d5c5890f5522460a98d18911f067406681d090a30dfc42847db8aee146c3ed488d90de20a6438882890a3146c2bb8141025a05943dd87bd117a22cc3e28851037a164429648778b0a1ce2429c8bd117520e60c887410ba6051417d83d10732205445987c7037904ce09b8133005120d621d846e903722cc458480f8ba60efc0c881bc8feb0bec1a047e788b6214445988388fcb0bec1cc47df9152214a3edc52d02ca1f4e42888b30f791f060a481848f5705340c246998a3a1c348d486088d1721c43e6466b8f8a22f441146498b021cd22f3c57b0bb907ee01f81fa8a5f15fc2e485388953171c210853887f30aac75343e380e61f6c4558796876718ec31c856e86cb1974355435b8e521d8a188c60f0c7d0b9e2fe86011aad092e43887c0840f097434140cb81960d6c0fcc009047d07de10387d0819707e4065835b001208ea065c1f3076635ac12581f70f9e22ac3e888ad11061f6c0658d4b0622360c173836486230d943f281f3001234cc0f2864f06220bfc6a08d0906c6018410f8d7f0c56184c189c6bf0c7d032e1b280cb03e6002469981e504a6095401080a30bfa1974189888d1a12360c1a38d410596015410743b5814e16da1d9c0cb076d0e3e0f985e6870318dc32e84a9043d0d961b281f91aee35fc1ad80cb1ac600246998ac307f219241e78ab686cb002469981f301960d946c0889f0fe90d960048d33050633c20fcc35b1ac600243f38d3281970d6c6b180091a66079412e80cb02b607e414482971a96360467886170c9a00dc04e81fb0f9e1f4445588ad0fca203c126824f06ca35dc1e783bd0fce0e021b2c1f90512352c678809d04ba002469981e5052e360401b86171afe07ec3e988a51122032c1c78d7d0cd60d941ad874b1b0a1be431284350e1e14bc0c3438f801234cc01b861703ca07ec3e988a50f4a123405c436582920d941f341f983f20ed46a541f986b6002411d835b1ac600246998d6b065209740f282ef03ee1f3c45587e503f218dc1c78d831a120bfe32782c5013e09320fcc0cb02b635ac12e835b1ac60024699832903ee1f44456880f03f207cc1d9421783e60c2a0fcc35b1ac600246998329068e0d8c1c083f31aed032e12e81f3076a352c0fc8d410196018410b8d6b05de0f8c1c7821e842f0bfc1da8d4b18e2085a1f1c2ff03f235041da8d4b06b6358c0048d3306c635dc1f18d6b06520fcc58342ff83e607e46a080cb1afe01841da8d4b04ba0d6c6b180091a660bfc6b5832905de0e3c10f834706c635dc1f98648871f01841ad8d63001234cc19481f70f9e))) (q (q (ReplayFast.packedGroup 6 0x346429d91b98c4a10c26c1cae31b0616ec50a857b10660ddc2ee88690c8e46be905852c9b07149441980c7142a23ac477812502be34a403e80870126469456d853b1b05463e21c84b49b0b1a5425a4d8395ba10bc6c24ac3a2fe07dc17648ed88ea12c2474c595096120ce4198ae2917b053c091489f870e225e31b821e912b46a4356483390662b9a42fcac5142a15ec2dd812d0bba36043424833942a031c7c38387159e050c562857b11d623bc2df85dd10d61efc0b28125025a2b842e485811a321c2c38687750ed62b9457482f5121e1baa3c0c78b10bd1c6602586290f651bc691d92408d2711d425746918f322b82347c5690e6d1a1650a8377070e20ca2f4c5690e711276024843088331c343d9823e882f11dc264434f884211aa069c4950b6d031e50a81dd14ca2b8c0a0857b018e04241a78ae101a61a121a7c0c70216042450a8ae30af617242c0834f15ba16f4920886b0f7e105c29c922115ce0ddc90a4417942a2b742de924110d221044338709081e105c56d8ae70eea2b942828adf087211d4257848f0d1a198c37344178b02143422e8ae5245a2b9a1a7c0c7031e2b8a069ca150af62b842dd924110ce21a443586470f7e063c56e834f01a6360c56d40d38e12352428d8a150282174c07288ed11d2112428685030b0a11b45728adf086e11d444a885b095e014406287810a5614b40b2841708321bc4069434f95c228542078ac2831f142c44e40d38d221a4c34785e90e32217c1a7878b031e4812063ca1515c615ec0ee8a650282031c44b85c90b022b140698add0b7a49042f3886b0f7e058c092832f1a3214e4699870d008a024c21840d3942a2b8c2c0849d0b9215ec47588ef01a603fc03e80870126227c29c88ab894204d423d8028893b15ec41d886b0939227e2078adb1156115c252843908ee2b7a069cae303ba299406982f5113d225e50a8ae30af60774532814115c21a162dd924110d61efc90e816289531e143d240c7942a2b8c2bd81dd14ca01a422582f5018e2b842e48581113e2b742de924110ce21a443588410f7e12a434285370a721c3409d92210f660ddc11f468595b616042e482f5142a050447588ef0ff2225c11f8adf06ee488468c86250e161bb434286ea895316042378569095221da44fc5810b9223ac477889f0a6e14e4250870b0e1a04ec09a847908f61ecc3048029043a08e244fc10f142a15ec0a08429084e1ecc11f8387159e227c433849c913f02f46a481c107b62ae2063ca150af6031a225c89d15c5034e5718a150af62b9424e886708962b6c0ee8a650282034c44b8d0915bd127691d85dc81a72b8c572844b15b628540ee8a65028223ac4778867112e2b7c2e48477094a175421384290a3a1a0c44f8653021e127406991a4912f1c246a484391179112e2c08a1508d6108456e85bd248221a4420889715cd031e2dd924110ce21a46a487090c8e031c56d844b15ba360e2088ac3a43a14aa225ca15018e2b6c0a087990a56103c2258d0915be22f644a80c915711e6690e8a14818f01a450a814101ca23b447484490b0a48c4237846b15be10dc20788950a5603140638781805e049c03987810f3122ce21d8466915b132c352921691572b6c20780450c42115c21884370872125c2648ade915301040228538914f01742b748a5884e14da44fc5c708ee040c25284a10996109c8dc489da4122b9a44dc1510051226624784af0e1220fa44bc46b2462103c210922e8d331c2c34c48958b9e48ca342c6510d09222e2ec91ae90fb15ec44a48518ba62142102c271040921ee1bc918e90af140442b44cd8baa1332438c5cd1b0507ee30e81fa90cb1764561482d83e2227a1c9c1e707250e060f883808613008c8fe41bf8ba606fa107c1e7041d0c160f58308849b07ac182421383ce084a108c1e7042107a60f4824c849f07a4127441b880e106a20ec4070839107e203841e83ff07940ff44b18b9e12c2296c51b0a5914a628d85288387174c0e141bb8ba606ea0e0c5d303811d662e88758896f173c25b44b58b9e12d2257c5cf095d12ce2e784b283fb07940fe4803905a200a2ccc8710b31154643885508f0b22943c2479b914a1e6a3c0c8ad0f0120c645688308f6b22b43da47d1915a1f42421c89d10851ebe44e87ae8fff22a43ff478f91661e3a420c8b310811ff645987fc90bb22f442e4813917a204a410c8211135218e410888a906f208441b479d90ca1e7238cc8990e311ede44c87b68efb22ac3be48619156225a38cc8a70e3117a643d85e890bf21f42f4459990c6166242ec85f0b311e3e43085988aa321742a8400d8f1e00323c2c78500194916317821583ce0852921c145037b174c0de52418af617762e685dc86bb1be408f835d070548fe0ca81db0292074a8fcc58923f148062c392008f570e243d5430b83e60c2a297c51d0a5d186601e861885ff07a417f487583e221d2448c5d9112146d62ec91b4a37f07c48df51e383e6478a8cfc637236546662ea919e9abb07cc8cc46b183e21ac2216c409085910ce20484328dff148437f41238a46048a10fc1ef043d094e0f882528a7b147429e45398a3a14e2240c40d090110be204842e8863102421844c98baa1322223c40b088d096e0f8825a84ab07c412a425783e2095a265c5d50995131e2ea84c6899f175426747618bae) (ReplayFast.packedGroup 6 0x197412b48f18cae23c293acad5096949ce1bd87daa4e304b4937c37b02c949b627e84caa4d710342db52698872030c25a52678b761772932c6a5098d498e208914aa4c335244d5525f8e8a1c3a92ec3db017e070292dcd630ec149660c8925787aa06fa92ac61f0ca21822929c0110b961e9a928d1eb0835493e06081baa49b20dc3ec524b8d521a9c30452498c4210c2923c3231c3948ee223856ea4731d0442e5235881e129a532ca65037548ce6a481bea4631894216522f88f6129a916c43b098d489e0a58182a44301fc0a59180a43b142c2524ae98e361bfa0c2c589071648542b6818495cf18942194ae3818206fa063cae3018e2b9c3b5921715d1486621c8692a42f1c7490ac58907161ce2909c38b0e6548262198621094947f6030821e83f3113c22981f8a3db1f142ee51e58292223c4488132a35f1c743b0518388ee133a8c0c5890716061a75dc6290655360e27785dc95cb15b40c44ae1909621b2562cac50a592b6e2958ac58c8e21a42ee4a658a9a12c250ac4d50d2526ae1e88191248523ae21d85148fcf016c11b469187ca074a342c4110b821f9c295444b82860dec0b340c795ce112c3428ae515c6031c47589aa8d0b031c4d584f915c5112e50a844b0af62b8a225cae7158a2b842258ae30b7e177443587bf0d222852225cae7158a2b8450a80c7135601bc56d8ae30b7e177443587bf0afe01a422581250d0a299429a87328897112c2e483b7036d2b165738ae30b8617744348647142a22ac5624d7d9076115a56ec45b08b2149c8c048ab8b8604b4382852c8897112c57347df82aa1ca41f2836e88972b8c3ef8ae10b7e112a248c54d02d1112e50a844b15b615f424884d10bba21ac3df80c7135601bc348c58111562b1434887388fbf2b8c2e18a1508962b6c2be849109a21774435921d0fbd217e2d884a68897112c2e48ae110be2b9a225cae7089612445718a150af613442838add0b7a177443587bf018e078c0ca885f15c235f434292149afb04941db81b490bf1614225849115c6141c56e85bd2432217a567c045012d1f7e50a85770f7e1f7c34291ae90bf285456787390286217a694c057012d2b7e02c856e95ab212c3e54acf942a48d439c4ab9825a1f6a348c7210d21299634287d38bd211b234fc7d302c111f6304847d0d3e131a456c041012d217e1c38ace898746a426184808d2323bc567449195c62b9c2df8a15018e26ac3488add09de217c5708581115a16fc50a857b018e26ac27785dd10d221044338709092222ac90948ef82860dec0b44491818e26ac034846b08de103c21b843b15be11d424880e70961217e2df8a150af6031c4d58add09de1774434864710be23bc56d8411241614a2477c0c713562b74277885f142a16142df857b0bba21a432387330e0214a420785e908cd1a462258ae315ce031c4d5869111d713d456d9183242d226e23d84a08d23031c3488ae115c62b9c2df8a15135623ac477889b115b2b6c0379215115728541bb8387244d226e2c085cb08420d3c8f0808d010622aa348cae30d222b9a419c43909611a4642f85bf142a15ec2ee88690c8e1a443994799808a10ba378c61f0d051a46380921d0a5919ce0ab889a818f2b9c0638ae30d222b9417a84d111d623bc33986f100fa021c0498adb09b6139c56f8add08ee172c68491a5094a04440d78679019e35f421946f1818e1a4457282f509a20452348c4f309c22b6c44e8ade8ce72b8c2df80c709a21bc456f869115ca227456d84e715ba11dc33980ff115919ce57185bf0de22b7c063869115ca227456d84e715ba19cc50a857b08ee227417a80c709a228540ee85cb1a12299408784a5028202f433c8ab90f322b8421487b3047e0e1c3428acf0f760f6c6a481c08f33103c292852b0866216402585330d0a08fa348d1ed09e603fc4198ada8ce7031c3488ae5113a2b6c2738add08ee0bd409280c709a223ac47785cb094a19e4339879915c216046a0870b0c121a8c375489d812620ce2c292308d23031c27984ed15b61a4456e46f1942a15ec06384d109b6135456d8add01261614235846f069e103c2b48ae10d2214ac42c85330d0a21da348c093018e13441a786908d1f1044295848f1086215220cc80510261c241a984af096a16542c982bd073505760a78028818f2b8c0ae80c6831f1a3425a40c7942a20cc378886b0f7e15ec063818f00d204046c18162831f2b5450a857b031e2b84378886b0f7e1a1409d8a15158a15ec378886b0f7e48841bd8acf0e42106444e418f942a15ec2dd885f0bba21a4323852d0a561c04207868f15b6104456e818f10652b560638ae7158a2b541db83a71d751a3e2c2868f08d905765718125018e23ac477879915c216040ae807d010e024c8fe415d82ba2b1418c81250b02172468c870b142a057c06391e51af6347a0aeca1515ce16fc0ae85e72472485a0aeca150af604943cc8ae115ce16fc2ee88671a922b14063815d23ca34a456a83b7159e0e9c1c38f80a3cb172406381ae9b0704fc0a091b514c934a60c6819515aa29941e881bc906734a40638ec11b062b844198a1511d604ec562837b159e1c84904870d0f663d0418b91e51ef548262c083770e6d10662c082f508321cda694c0c7142a20cc0af81251a52024c043807d1b062b8447588ef0b0247f62e491a50a72)) (q (ReplayFast.packedGroup 6 0x162428f840b0e424a0e0a6856e837b4a0c0de53738c1225243bb8986a6e33adc1928eb0a6df24f42088944a6db25a44b0841112f5033e067847f09914dae89b86810ca61d8293bc5011165165e34686e6872f14d42194395872e165c1ca4d3f814649da653c4eb17d1320e3b58c02920b2414483860898ff030c5534c79994e31fc63c82811905079e0f38d3ea6d34b4c31f536786be0fba582caff0ee62c1266cc1912409329e653828304fe3362430c861110101c63eb879d00e132ae3ce87d6994f329c1428caaa63f098c98f4aeb891a2baa635cc6b0ee631929b2c76b17814d8e4ac936192aa4d7e3b58948a697175c2ec892b12b20f6446e4c878182321a1e9c5d70bb24d2c9af83d326874d0c54e535fa696175c2ec8a7f172a4d761ec8b7e840b185410253578bb24cfc9ab83e107ae2a1a9abc5d70bb22a741ea8bc0a67f4cfc9ab535387c22f024f3c9e70ed6278299ac5d726ba4d4c99a877918cd4d4e2eb877726a54d763b4876d26694d6e59080c113754d661e683df16214d5e2eb85d926ae2c6c1e68a6ca6af175c2ec83bf078229d25a0c7790eda2d029aacb250ed62caa9a9c77518254d4607380b0a69f039c0288070a69b2a743b58a96a69717649a583c7879a0f1c1e08a7ca697175c2ec934b170e0efc542534b8bae17641dd83c515194d268f983f6a68f1f5c8f980b087a70f7c1e98a86a68b175c2ec8b1514de0f64595533380a64cca9a1c3d117814d0636b82e88ee31dec3b8877718d14cfe2eb85d907960f241de8a8ca67b193c0f4533b8d8618b432053398a6a4a5a99bc05505964cca99ac5d7182e30543b58c0ea66718c410953318cee1822997c65d0c6e1aca996c0a30d614cae43392678ae6499a994c7c503814c9e2ea85d90146153e03080e286ab162439c435386aa153c1a9416f82de4a8a992c039083647ac0595323806245fa990c657051621d296ac62d25a94c7e04e88a2a5ab184c96a931aa63b194431b86dd097e1ab298dc03722fd4c663fc8431008a08fa8ffc4650ff1228e32782ad05d2228c0f450f980aa43e212cc2e904b202d287cc62f05620ba48ff82128bbf177c2f1866c8f3f20dc3cf4fff813a0a9c0f44ffd8ada1d843b1863706ce087a787cfff1e1e3ff419190f8a62f0cbc18c8fd29fff3ffc782832f1fdd3ffe18b83191da53fc67ff832f06323fc27ffcfff064643ea60dc4ed18354c5626b84dd1839306e27084f3183544de32886809e533ca4810832f226d4c4e3518441098d4c4606b91a0a61f187c398530d8a8215342ee87c503794c2e2e581b4a6132b84257530782724c162e481aea607382c7eb828321a14c061528254a5ff042425052fd827214e297dcfe504fe385a97cd2f9201638ac13a90cea5f34be470982731bc14be613f82791fbd386635285110dd9375e6eb8e1920fe09fc6fb4e1984ce09a470c4dd79f823fa41368dd69f973f2c80482691c513f2e13682671bbd37fe84b8dff04fe3f2a978d2f925e237ec1358dd8a5e309c497852f99c5a4034134909aa5ef4bdc136827f1f9d4bde70182671bc54bd68818e1b050a44626dac03b007e00dc6da52f38daa1902562c57315894a0e2b99282a5e30a0c7e250ff90b2200c1a24fe78cba095277fceff1fce3fd41998ec89fcf0cc41978f089dff43fc77f833b1fcd47f631b91fca5df12cc2c6c58d0bb94bb63b287670e4e358a975c6ed097e1b9a974c047009614e2973c5ed0d594b962e48536a5c71a9428286eaa5c316fc2de8b6aa5bf0c3437e86fb0ec5478628b85150aff15fc8f046558caa12020dbc5c9027606da8d6c1950365034696480d0910f469444340d181a2075e96481d703aa054c8d652dda3561d9a96dc5c9032a06ba96cc08700fa00a20d6c1ad0b4606da94ac4f525294b5e28086a50dd54b5632092d390c61f62968c55b0ad611b2955c09325554b3e3e2924090730e9c41c52cda41e0e62965d24d083522f60cd88bca593053c8c652c78c262b0a962ca3305f628e2961c64100e64b063ce8888a57f12fc28a52bd89aa4aee23a84b28fb704b43ed415d82a6057295cc31d1e0549ce0969272a56f065c24085b6a56b065c10b5275a4ea070a959c19703611f6e2e187daa50b14b49428340a5632aec3d252af853646fc15252ada50a1fd2955c50d08d54a9695292ad255641bc13f8df4a55b097c13a82731bf54aae13382691c154a969528fd71baa09b47df52a5a54a374c13c8fc4a553097c13b827321354a9e133826b21a14a9613182611bb14a8e08d8158a453003c91452a1808e4a7e31387b2a53b4a741e983df14d94a761ed83cf07ba2a3294dc2fb07a23de294cc011004204f28ebc5bb23ad062e0a0818b24094a5e024832aa52b01bc2f352938b8214b2948c5bb0a594a1e2b985770aea292a7cdc2fb139d3dde7cd8f7706424a1a947cf5f054e3d321f8c5d90bae0fc2944c14302c93e6e7cd92891efd4a3608e813ca517104429552738b8649ca944c31d1e914a1e19b8f369eef3ddc1928f3aa50b211440047f5874e1fd26c5c24b02c9228e45187ee99f7362c67d80f31ca114be21d850108dd1096212813b0a5d4a0e3e29266a5031614233527382861c14939527f8a16043a93ec011012d1a3e2ba868ea4f7028c014487f899246ca035c2db01f9003643f806b001949e625f8516a4ef) (q (ReplayFast.packedGroup 6 0x27fe06489fea8e3172c2d984a6a8df20c4441546da47a06d292bc19124ad48b623b84fb245951ae03780fc8b1b1f2c6a4884b10ce163425853cda79a219aa26c5b1094a141c2da85b1289a06d2532c4e30b7a17744338d490e1229926c1c5bd1b0551a62c885dc94cb11d40608a64a85b172ca16546790ce4902977c7cb1a92212c43392eea4cb11dc27e9264a4af02fc92b546588ee215aa31c50524c9500ea0184a0a8c306449cc545f825a475aa2ac4f328a951762708be4a8b711042b753bf89da4efa6abcd57121d2b962ac8ae48e4f1c9c3b1545989e613b45f15457a2c22532a2ac4db1801514e2738b1ca8a31884195544f8822295aa26c4a7072f01241cb4b0f878a2c3a3f1c8210fc5512e29c91b91a3151264338a158e12285222fc45f0add1f163e28cd8a88f043408a80bd09a212c2542c3cd150947369d991cca88b19f417982a4a88710e42698456a883135c5ff543f8c42187c29b527589ba10e40649274a87b1884341543b87ce1d8a9fcc5690ab24fe2a1cc3d5165550de2fa8682a86b023c17a8114a47b172c2d9923d234950ce2d981b2a4eb0f5434a9274a8631ffc40b4d8588723612a17c8130f75465e0a09197037550b621084a0a85713545db520fa41e0e6aa04cbc328122f224fcca0313e210444fc5209a4121282a14d42905ae0b645055429937e0b8c5a151f5966a03044df466da3ea19b2a13c2d701f92c3e1e48b0ea84b142c088542388ee13fc2524ae383222b8aa10c0930229507e03080d8a433134c90c4a1f943e265416c899ca83b108497e541ba45222b2a0cc39f17b5489e983858302724bf40cc8197085200a48e792269afb35f44355417876e505633e84a4a61310e426d9308a46748cc41154138a1a1bb2476c4d511d94d76177821f04710f7e1ef935ca8231cac91b45878c4210b2040c58703c204e4212808125fa10248d29306a76f19842404549818211d42e285d303220efc3a081bf276e1f1c2a4878ea81f452c2468e28a81b0b6c50d540b8bd61ab23c4c40b0f1150262088bd4a76f174c9db54078e521d829dbc475018213649db81bb0a8e1e3c3e342d585aa26eaa02c73f0e822f0203cc47500f10f8e0f3805307c54fce2d093f2a80716cc0da540185e60a8256ac4d70192070c56a93b8a7ff1ac49f093fd833216da9fdc2ef05354fe6049846e9b17362c40053f7895e217642588548d2711d4384885d0a8e1a4a9e7c6a5279d4fd608a84bf02194fce2da81b4a7e30f5459253ef8bda19ec12d829ea38f087c2208637099d3cbe2f591c69e5b3bf479786cd1e5911fe206847f02654fb69d681329f9717e420585ff081a3f2a9f5c05701b13aee0258ebaa7d31b743b053e7808e4f429f2c5ed0bde1d229f1c465115210c29f0c0a904b54f7e21f8306a7bb07b40f8829aa79715642ad83708a7b14f49e553db808e04f2927c5590ab60dba7f8c6f70e91020e21f808308d93c1e0a0924e9dab3fc47888ed5062e3c1a9ecc6a90a294f5e3948766a7ab15542db453d8c3e188429e53d38bde17f434052398ba648e29e8c6230f654f3e28284caa79b352492e53cba39a10c429e53c98b9216da9e3c5d508760c1a4ccc4e709de26623f3c7e7047d4f161ea8cd8a78719d430447e78fce025a70cce190dcd4f0603485e6a403479490053bf89aa3002475c46d11d611aa9dec621252d4eee21d80cea737132c267843b0a3127be27389ee970f160c9cd4a85878a0efc5c343c7878e2a1454653b98d2a4aea9dbc475018206ec9dacad509614ece09a813b00514ec61cf83a307422b329d7cfe1254e41e29d6c19903654eae205851f0add4ade0108523256d4ea697e858323724e6a9d3d0ff2525048e0a38122a74b16842da81aea747066423f80aaa74307cc0f78370a73f157c290847106e14e76790848d1b652a161df8a8493f713c427684d713f501e628d85c10f1d01de03b800100f148e60c89238870b05340478385031102060a5808103054e6e09c9186a51717049454a8587760f04542530783c24c1a3edc7050fb54d660518252a3cb07748f244c38b3e130a342c5750d094d5e1f09358a68b4d5c9a24fff84c63ffa98ac4e126292b162dd8ac4a54f097c953525d828a497294ec757253948762e5921ca71f175c9c743978c4a0e5a7fec0651ff905be02c816ea62311fc988489b8b96226a348c1550d2122ae2bb88aa90af175c42b41fb83ca07ea9ccc12d0af616ec296884f1a92481256dc5730b762b6a448c1dd11214e5e0ca81db03611c9e39387231ac6243c3b243078a3a0c1a9cac4db272710e425753918b6e130e05284c28f83076c3e0445f80ba117c223489988ea2262035c06f00d54e3e28f840b0b121c742b7538d928a1de44bc48fb877a0eec47d538ba25a38842469126a713172c0d95161881210342e5850b0941454e8a99161091a38c2972c58125c94e1e2e59172a5fb172497e51758e9216da8b9c409081a129a35ed17321ca1af48ba4f139dfe3c4c18b8ed69f971aac26740918a1a02426ffcfcb1bfd4e160fa92f105024bda9c1d30105394a0e394928295c70f645715381a1963a741559094a5fb160c97e4469908621b2048c409081602442c38468a6ff14149bec40d08164992940c40908164a029b9d3730ef61dd44aa8608a6f716049bcc5c90a714dde2c08538a6eb) (ReplayFast.packedGroup 6 0x3cd2a3fc2711f7d50de2f594369ebb3d741348dbea5ef118402e8446a54f2c5453783d11621490e2b791a928fd442e35291aea1ff52347f387609feb3fd495492a720dd3fd67eb900d04ca3f120bfc3ad06fe04b487f88aa82e305fc0b8856e9fd3185c141931a95c305341b74a018bd61c3c39b49df9402277a501cae10bb928065008779140505b63e387cb0f1e212c2a384b6823705b408d813c9e370de43e692429afb15e421c84db1afa1772609c8a928950c4636483108f871f0c1c9476f8e3a1d9a3b4c76f181e304c3b48c109e130c8c1938f489e03328464f856e9daf1de457e4ecd8cfa128a653cca713c13b26764910b1e020cdc18e8f089d933b247669011064e3fa2766c31f06723fd2764cec91d9a0c8476b4f01a2163c041928f1aa2170cec19a832322154bc697892f7050a09bc6e954eda9da00ec01f8f16a9db3b3401e9006995700cc6558072a9d7184c0fe54e9842600140f454e78b6a0762944c37d2511539635291ab24b546162be9184a9c716f42779240a9c3066c0e854df83ba46d2a6ec19503b11a7e34f928aa76b04b434f88aaa61b03241e481bf261a4ed2a6dc359042d5366a6a88eb0a313e6e4ea8f9b138d535e21e846ca9ab161428c54d38036008406e4cab995607eaa68c0a304b52b560c88ad4a99f08fc11b805b043d1e7e308845300ee1e7c20d54cd89320a82a65c6f9061953260c8814507a2070aa63c5cb08ee13f4a0a522783c2489aa50c051005a039c03954838c22079c20d88310fb94c0e0798d228a8b4c0ca5044598a8a153422c41818302062409b85610ace052ca41526b8bb2065493554c586fe1f6a221c4c70996110c06c54c3a6ee1c3aa60c09b016936d602a82b10425369e6da94c11b4e00f46ee54c1806a00e47684ecb9d960c9c80141d5832a0752981d4c1260609cc13a8e2ca607530470a827f26055306140828304ee382aa50d4c1294237541429302a94309eca5054c19fc2378c13c900ca97f3d2475885271e7d52f61d9923aa91b197c12a54758a3a51d2a45d21b278e51d6290870e80d713dc035546b89ea51aaa34c4ef23da49729f0c72904b6197c3b053b98ad60742905c4e329624bbc886c86715c53146016860d091a30a6229841a981b017c031856f02f616049144bef842e0c3400d85f7043d2e1e072947917d213dc60746618cc2095a1efd48d23f20f7ca46876f09fa108c5f7858903720fac60689ab07a21f1c3238b87178a50745eb92770a5e103c0be920b26892e1e60684f510e2499c2df8bd7170e1c2c5b0830d22192fbe1ef88671a922fbc0c89257185231449d0cb290eea2c9a936cb910eea2e4a628c71d0d4a49b43b380bd077206fa614c8671a9230a45f74c379236117e0a6872108bd30a692b8b2b0ed62ca2606cb950ed62e4a5f7d48d242e108a5e8cbbd150b1dd45df442397821dac5df43df837252341ef84d109c613d454287730ef22f4438e858912da25bc613887702fa0e24237846b287610f42114bd189c631625d1c37908092a165db91f917162d6441c8c0288bf0e249d043df87be485ca4643dfa91a0f7c22f9267150a1dcc628941d18b252f46144a8597fa507460194bd17c9117ea4683df10ce352422f89ab150a1dcc8fc8ba2950b35244d591f91715117e1ef8bb70ee62f421efc0c1291a2a1493383df08be2b8ca598bc5283a2f5e5eb87730ef2318a5ebcc0b0ed630325e2cc370ed61de45f7445f87b20efc1e88c0d08be2e521efca85291a47e493380c107be2b8ca598bc5283a2f5c5dc876d17a92f165e2876b186d2b8e0e081bf0a8a51a2542c8671a92522c542925715c60efc5954a8590ce522ca4691f907bd117e1c48721077205341b985890a3a4bf409c818704364cfc22f43df950a0f7c5e052ef8f964bbc42585410969108e2118d62914b1c342c088a489af135c9dc43c7950a0f1a261c5b309854a462b99290a68b15cca3a528b8aea4a2a99fd33f26891cee33093e0871f0d8c1c7873b04b510661e7841895bb15f456e4887836e221aa1ed43d094152f62df8870a977110426754b98dd6126437354b38af213d406094b2a91b0394a4654b78df21c3a2f4c5570bd14cae27194b1265552d63bd8a0aa96710e42c654b189c6522aa57c67d0a0e1292a56cc610ef6302a62bcc570ef6300aa55c37b28bd52a60968ac4a7f316149fc8730a94f1dcc4c84c3797da1dcc61b54a586fe0dec5c954a38c4e1c3aa50c27d1bb1527e38f8738a7b7009c00b813c823b04749ed4e878c3e1c3a6cecd9d01e63a1aa4ec5230a420e0aa4dc77b29331de45bd54978e3a1cc2a4acb5f0eea2d8260bca470eea29123b7c76f18321dd460b476f8ede1dac60a549396c61dac5b054918ed6291aa47cae1096152360dc81e2a79b4f34933545d89c2032434a92ef03815156a2e945517d55176279945c9a8316046a0548b8e12352406088e9838206fc2a688e8a77705040e045038a064eeaa44c3d516fd521e2859416a90b11ec05544798cfa129423c93e105e20a82935c51f24d549b6352926ca90746942db548193b2138c5f25479a8f2276427c8beaa8ff18d4356547d894e128c23b8516a8f713d426d89dc874b0e945df547989ea13cc4f154778c4a129aa3ac5bb0a5151ce23b84fd09491ba628386e8a4db11dc936436d8baa0db2214c4290a71))))) (q (q (q (ReplayFast.packedGroup 6 0x1ddc3bc89411306151c268928112b6137c26988c722c2258a2a3d10d0eee1de44a0898318e21f2c3d7884b0f921efc3e381910e82056c012801f0a8e258c8b080db118e078c06090031cae141c4ad51a785ae10122a3c5cf08ea17143c7854709620324481510d91ca31c46a4886703220efc2ff86030c0e17e42f8937302b62504012801f130e263c2bd919112ce458406d88cb018244328c8c4d52a8944364c380e509c6299453381e312ce257c2838e56a1431dcc83fc76d130d400e0a080c12a093ff62869280893f1024206849e9e270f94012801f02aa31cc06e94dc92df0bec1dd90f692d710249bc4941928225ac3bc896e9daf3bfc78983190646400a754c7210bb205549d54ea78c06181c2f885ff0bf24dca044c089022921d632b88749cf719ec9e1477f8c1e114c3bf4d4d8c4e52da672cd090d592c060a1926e95ff03a46724afb85ea1bb257cc06f0d3d2bde0ee93889177050c17d88ba95eb0354a6f4af38b02461a578c14929fd1a7e1bf869e95df0dfc096918895b315f47534ad187ca4f5a035c141017e01ac0e142b595a20aac15a90a095a33aa41548e7a959b072c06f4ac98ad21c6c23e4abf9ffa2af618094bc94d3170c83f4a67818252cca58910c943315b48c8809501c2469a4d8c6ed24aa1baa4d7c7fd0f7905fe0bf8b0080d7353403548f9a612499a47bc1dd07cd05fe4d78a670b7605fc47b80c711f21c7443b8af1157a1c0453489b110e213d443488730c8e1ec49a2841115e63b5c50c873900de155c9328af72a0e2afa55ec8f70e6529a6380817f14ce2af41dc871d11ee0d5450c8ad9018e2b349d883b706fe21447c081dd14d12af638e80c711ee2afc56683b715b20ef41cf8355224a0dfc50c4a6782fe2bec47b871d2211285e2de9468935f05fc57f400b8066002a0bfd54111ee05fc39948f38e0a04b4455837b255905fe55e9217142e05fc4d788f3018e1a3438e88f711f20b5c43b86a515de2bd447ac06f0872030c26f80fd23e212d2479c17f135e485c50b88f511e623dc3b791af232e2bbc2be806f2466358c564870d15f204b445588590a66112c56883e514ce031a919c71d11ee46bc3a285eb22914716a959184a32f1c7443b51498e1e44262c0873882ff485c50b88f7018e23e417a92110b022be40bf823f00d22b241bf93b482ff1c040fa817f159141fe2ba852c893f172c24f50458a12129276bc71d06a92ebe81b8e81057a41ba56bc5af0365299e5648ad714ce2ebc57c4b05808204f234fc12d0d3d2c0e919840495fb06448cb4ad38aee2eba55bc2fb238923de06388f911ee2b243bc8acc91f323e457f877b160523e63bb8ed691ef2c0457e838725be0edc063838b2a8623dc47c8779075a285c568904515f20f0c382914891f32b4c56c83c327622ada47bcb0115fa1dbcaa1871d0ec61d140638581292e1c34582877911f223dc4874b058716285c8228afe96032c04063488d880a22349334afdaa860e1c1c580c72a962c0457e8aff0ef62c0c1f380c7070e2b4c0a18acd11ee23e41bb8ad9076e4ec417d907f292e1c04582954715f541fe0ca857b028616142c08af115f616ec0969295251226c43de81dd2712191c9458af295fb031caa1838707162c04aa587770ef22bf45648ad1208a525c2c0927315f1411638080c715920eb41c38ad111e623d41bb83b715ae0bec5828af9025a4ab44554b05870e1c34385890f061a46bc884948d20fe0afc1569045044e42ba580cb050ef21db4580554b818e28643bc8a16aa930e7c20255478b762ae2aa2c5bd0bb9550e55f8abd2a831de4063444380a2114c03992c10c89073632886df0de102860e680a10886037a593cb27167a1de45a1553fa9262d72a9ec15f005e01d2a9dc25d05ed54e65ae876d16f11e461a383828eff00f43bf46698f2219a2a9bc62f23b135ee2628d7b035d54d60229248984330845f18779183954ce2b48730aa6354c4799827f1ec154c613682691e7554be2fe870eaa5b09741db4dbdaa5a36f412f8dbaaa5b09d41318f32a8df51bc322552ba3d210125d7c3bf03222eba474c8470f8e23a23e9c5850fa554a62c295278e420e1c39c55258c3a1074926d24d03f5548e43b8b64801b01b4006550daa1a4a2aa90c15d0add547e09c8583030d511e21c8475288d2df65be951996ba485ca8c551d8e3a12c425984370d1a15bca8dc5ad235d54665be951796f21db45bb4b7da42e2d8c5b0877316f92d8e3b58b62aa2b16ec2df8b72aa27065429d55118ef22df2a87c77912292d8e3bc8b62aa1b213c3849218aa174b4c32255098d2e1d62a83c0c3284d47b692b84ef23d919ae202866b18e154160379185080603f25d7c37f175304b40c54b9197222eba32dc65b09012e465c887791751540e2f5870f0e6153a62c2921aa44f1bdc2db51c98b9606548f281ae8103489c04093a898531614237400b8c2230a2002c00b000a0d2c18285e50429178e318864f057e53a21c9c6f30fee47242f18392aa03426482a82bd1d4153fe0ed91b4a3b3476410954fd89ce499aa7dd38f12b153e60ca8690a9ef05240e854f585b62ca2587c0a501b929f66df80e71a3929ae58794f514fa0ef453554f587760f0c53651eba3d602e2a79c45326494a0e2eb9282a9e3065446e88db23492c3e1df8b0ea9df12349924f5d9eba) (ReplayFast.packedGroup 6 0x83e1088cbd069a157c1bb856104120dcc2f2824d196e0c145658007041e0ef45a3424d8abe0ddc2b0820906e65272108ccbd069a157c1bb856104120dcc290852304220854003824d070632da126ccbd069a157c1bb856104120dcc2d6824d07ae0ef43b18b9484cf0a041338cc6a363154c9ea407180620cbc0af807103f9378e1308e2c84db09b46f18df504de382a6f1c28504e241ba136ce1520f209b48684dd39ba609d413e82631f9d374e6e98de304be380a6e9c26504ee374a8c0c61f28e9307e27a84f9183d036628e93c8804b007c01280d8a2c315d48d85119953a2a5c3b58a9aa21b072c08181e321ff47e41f3507f8b96482260ecc1d09e213b44f64c1d93d213e460e50038ad21d7c26344c18baa157426085b69f972fb42088c0a9f53006c01080d89f4b51f428c4f7d87ce501c1f649ad8c9e0afc99989ad03d13dd6717900f0506457a7b7c36317dd3d767ae82d705c62cf27aec9bd05b228126dfcf711ede3dcc79a8dbf0912113c5324dbd9b7a3d724ffc3870619240e8fa80bf13fd200e4018902883b114c20e4f678dc24afa7b2ca6b254d3d6601994828f3f00cc3cf4a65807e29927aac02d269d299e26f8a669e2700fca924f078e5243fa77fc27526350306060920a9ce3148c7384df1804a37c220fc61d083d23c614788f0924b16f44924efb86b20c3276bcfcb004d130e2d584c2815302a49db466181521982452c5c711493b369be80269d974dfc0134ec385ae0b4c0634ea98a1a4fe274cc65d27fd3a460ee81109ce315849cf468f8b821a3a6f8c02324a5107e01f841e9b4307740d64d05846e05f411c430187e2087c032830090db1c7c1aa47af8bd617dc38f91488f5b1eb43d78d4910da2b8a152c545054a05fa15bc3fb056d01d60af8074990f172c2e4832a94cb187496581fa93fb27f49588fe893fb00dc24580eb0169048609091e28853171c21449af8bda54ba4ccc4d513f925ee7d4848d1f4925e64cc899b09d6292a4b5c617264519a630a8669083d25867618f7d06463d124afd0b91fc20c8c77d494192820acc1588da0928337c415c8d8e922f0c8c48b4935926a3d641568f4a926b0acc1538f669257023c8c04927a592085c7bc48fb81920f240df402791f6009c49749198ee62582486c57924321c2449340fb90e61ec407d49078b0a11b2461c779118523fe4af876b12c123ee013892b0ef224d2472c5c726ed200e47f8779120d151e2a389550ed625622ffc5b5036516362858ecc8963134c23a843910ce21cc384882b243212c415c840486af064493a409187ca0d6c0aa94e6804f250400b85ff004a007c1ab8091004e03942c6880309c6233c4aa85bf248221cc3d888ff04b60374061887d11ba239407e82cf11f654a41f280971a0923ee46788e511f62472472c06f11ca161449c48fb919e490443587bf0af623bc48648e58812102c034806f08da24e2401c35712911a4e46b806f12bd16364a083570122009c2c6935f06ae25522c6c8d9131624644c984e30bfe180c2df87492482219c4348d490c8e22ac4bd85c924d6239c0c88f068a7310e426d858c88333b5c77f831b064a3b2a013c96b06ae17fc30186070bf217c4461895911f60d5c4a4893d0b7a2504472893909b6024446785cf12aa1d0401388dd032249044338d490d26481434683b90edd009e1ab8955129224f42de894111ca24e426d84390122233c2ff80250bf2007c63981dd123a050c01388ff04b6087c29c86630cce031c1799401053e0e740fa890d05f60dec373868d08321fec3a5833e8a7324f421c84090a724dbc44c8f65057e3d5229cc7410812160497285c90a7224343808125074e0bec1bd834110061d52013c357123a009c301838312aa24f44a089491272136c2ff85f1129a1a04287866522320bec48648e586ae17fc30186070bf217c47fe88e492d70d5c9b0494587d22c2a493c867232124962e2898691d31dac46b483f9d223a641a58e708a7f05fc9c292f081b7068c8ed409181b602441ab89411292230c29f88dd107e255229fc94909c610240c8814507a206f497e894481b702442c483571282147c2058025003e2524461891d029a4a0c9ba8ea929f64d2c46e80db0e86321c29f83df127914fe2de847509c6173c0c880c111d2299429f878e81230d5c0488940922f0cbc7ba409192aa17fc30186070bf217c4048893d11f74dcca2b48e5a6e6253241fc1490ed653ea048c4751292135420485ff0c06181c2fc85f125fa25143b5937329f625340a4809111ba24e42e2851b082215d491c883f109e123c3a5852886af0d5c47288d3242e41fc4c548e591f61de447289170ef20efc0c88773200624940de813f028a4e3c8fc8926924b102497e8978922f1de41ab88d69007200c45c48fb8ef20d5c2a388d702924e3a2a3c7790ee6264a1abc3570ee61de44c983570ef215ec2a390031e2624940a1837d11f64e34933886b0f7e0594096891691f724941be84090b02245c972896b073e0bec3808125068221ee4d7928886af25042a38409221a261c4bb87410746160497285c91d521c0429c891311f62484092837f05f621ec48181430ff62014409870906ae0d4c1cc83950a960af42ca82bf096d44364c385470eda262c789892124e6244a801c94109b61344940895e8a8f44343bc88e1221a)) (q (ReplayFast.packedGroup 6 0x1d66608c7b000e32d42d5859d198e129c13e8aea80e731bc0028ca300e232e438c8cc108a6001c65a851d0a4e1dfc576882f04461bcc5f38caf05a2079a038cc7b198a31bc0028ca3005e0ddc0388c9902be154c2b08187000e32d428e855d01e601cc75d878d0e3211bc14c85070a12331c366899c80e7001c65a8c6f01e633140028ca3005e0ddc0388c9902be154c2b081870aba3304236879f08a612345128cc70666460466540718a3a148c2b08553008e04f40d28188805f00bc290852308e232ec0028ca30b5e14742ce80b5008e04f40d98177041e32e2017c5210a4611c4038834700e632e41af8caf18f6001c65a8005194608c46628c6f01e600b4017407398f632dc65d80051946157c2b08377062a0dc403a822518dd01c663d85210a4611c465b8cbb000a328c0388c6f044a08c46578cb906960c542d7859d069a06d2038c5210a4611c465b8cbb000a328c0388caf00e6088c03a40b58b5e16740da4075800e32d407980691976001465185af0b3a32e41fe81b50a3a148c2b08553008e04f40c481e1138901ce0028ca3062a088c65c4071805a001c65a80f3000e01a40028ca30a3a15742a980711d761e3438c94cd08dd01c6662862f000e32d40298cc108a601cc3cb8c9d0de601c2017c053000a328c28e92450fc21e74039844908a61e346604007800a328c2908523000e31bc017829318f632ec110822d05de32bc65c84711ce232dc107831506960dcc4e1402f800e31bc0028ca3016a4a8464c802f044208b46578cb9198a014c31780c71982114c03a87970de608541a3834b23ee32da063c0050e32328a05ac0051946157c2a9822d0e6d001e002822f1945001628e8523000a32e405a800704923262022c62f1b69001e0038ccb018e07d40228005197208cc05a4045a3020a7a01dc04528a1001e063825d00763314309833b03fe02d40028cb9000e33041088caf0466331405a80450fb2218c06381f50a3a32d412684330892119410486d919850936310829e842302d4002822b19710826309862f0c81001e063825d00763314309833b03fe1f543db87cf0de602d40028cb90a42148c293822b195e04c40038119248a1e4465b40b5841232d46378031000a32e46628613049a1f5c3ec879d10c602d40728211089211540378cc318f63d541828c8b198e0c4c31f862f06210c4e35a86b70a2e12fc6644211841232d46628c6f006209343ec88630c26001465c8227101a32ba05acc6f006209343eb879d23e6082465a80c704ba001465c832919860d2466483130dc2112463d8211090602d404d8c8b06df041c93c42118892084428c4349800a32e46378031041232d4309824d0fae1e743ec88630652330c3168349060a331c35b863e869318b435f864086531154189c07300a60c461138cae841331bc1048cc3006209343ec886306223312104cc6f059e08241898cc4841331bc018824d0fae1e741678209191631ec079807300a632bc6628cb5018e09740fa8c7b053e4c7466486c325a90c4e06381f5060a0a7a188c6d908aa1912182c51d0892114c66084990b0d0936063825d049a45fa133c51d0a4609260bc8b04818f031c2af87010aa61cc20f2c4531eb1031e6659181198e05fc1418c7a80e336d41884005800a32d40f28cbb04e607d414d817e800b079465d83ff000a32bc0388cc90c6e07bc1bb85210a3e157c2a980c70ca2182430f8736818f079465d8267018e331c65d874f05e2092466242778dbe1944356421182163272038c071000a32bc1148c6f198a00c4309862d29d61f644318312841f32f41f983770abe158465b836f071a0d245bf420980a203b403941e586ee157c2a9873703ca32d40fa9181198e09dc8c081fd853e05fa0f2c1e518de00141148cae83cb07941bb855f0aa61cda0f2cc7b00e2460466385530fba0ddc2b08069030e32640af81f5050605fc14f82f114521b24662407186520cbc5658cba800b0ddc10480051ce20842002c24d18f6083c0fe87cf0de619c43eb8305198200fc03881e5000a0e742d7851d0a4616740da81b3008205d409e434d8082147c28e85230b3a242409e817500fe4fb2002ccbb193a101c0d28c99046a08241bb855f0ac20dc465b800502321e2c02a83119916072c1f342358a42148c238407183fa0c14660803f0fae1e748f9820f04120ddc637805306e601c40398c99193a0694637845119860dcc01f81f50a3a32ec13f8235021644344ef8c8b08225302182c7d910c61f5c3ce91f3041e07d428e8c7b006e17941888cbb04fe0c14637805306e601cc224842f090602ea182ccc50c5e0d34661830508924bca182c5ab0a3a1674182434d8a3a11942178499054605fa188c7d70f3a31ec2f287d910c614741a691db18de11943cc8cc515ce12643178ccb0622331a8edc20f00a60dcc0388acb99321f760d28c9c86e7039c1b945e5841e01140248c6f1932014c0af80711eaa0dce0798c8b193a443465a434d98f6330c1a68045009231bc64c805301ea01c21a6ccc30fb2218c2d5851d0b3a331431792f308920c16904842e83fb09340fe420f841e09363098cc4841f083c3ee87d10abe0ddc2b0820906e608440fec1fd006e31ea107c55f06ee15841048373042232f41a6820f0ce21f3c12692451989093600094eb1989084618b949d196d) (q (ReplayFast.packedGroup 6 0x2ce617182d716714656a699194a3330b5c50e51618ef2275a1a7c7792969044e283834e819f033c08951258eda2f5c62e51218a3a50fc9034b3597ae317a599c95d121a25b2597cb35166624345974c49a2421dec3bc8c48a243310c3bb8c44a1ef2c3c62d877718b943562648026a17b1ddc5bb4dcb9b962f62563cac70d0542b633e817ea137538408950798806449281ac71f0e3639ea813c7791569312e9278738987f1db45574a198ad230fc50c4ac185e205fa4e0c76d140d26ce4d982d705ba2b024d9c9b305a22702623cc470eda1dcc6224c47988e1de462540778c8a4b0403b458d8b1a05fa7fcc70106ee1cca7fac55b0ada1cc27f0c387047d3f562c292769f9f0e1c3994f818eda3e025d8cbb10eda1dcc5d54f818ee629725d8cbb10ef22eb27b2ca630ef2297a570c72115c13d668f48ba29eab04348d0808725b20574a704c6b843608da3b8c77118d61de43b68c669e9311d426a930c9e171a948ee45938b260e6273fc67f266139c62f594ce98831374620408d811a08e2734c0571019074e2ac855b03a539862e387609a973a046a5906e8ecb1d9c3b2856d29cd051e00d814724750a767308f8084c30a74130490f921e07f2012c02507ce1c9a730c4031ed538c65258779149938563bc88d29c07289c1bc8a308a73032429c88fa804b103401241d38ec616d40e94df58ef2284a6f2c6cf219933d62fb8cf4852f0a5c0bf4de39ac646ba6e9c777140d372e3bb8bda9b6b0d4c15383949b17415436490569b0b16143984cf58bfa1ab2559c45519150d36559834c80f323ec03c87c699971dec3bc8a6097bf1ddc52e4ab38ef61de4559434d869a2aba41ec77b0ef22f7a3c0cb910ef61ddc5d5466f8b6246ba26fc06f09be03f2106c20b041a1e020c4c66f1079052e0a58188999310f43594cc78dba33d2662c71d19874c3c9b54cc1a73614523cbc7330e361c3a393c7970e4d32f6a4691ae9977142c33e86ec988303246c24c3f8a0e02546144bf3899e009a587d4ad0ef21dd46044abd83220f5496693c486d32fcc61f877918810d9e1b3836915791576813915f063a4482260c0630aba16dc2608b0e883f493420f4cb9802a00742c48585012d133652f876d14b9044e06a81dd0a0a133413682f525b2044a65bc7732a2132d65249491148532be5eb8c0699473c2c7fc832321ed327664e8e7f057a40d264ec2a7055639a213cc6a503ba09e2266c1dd0999326617a8110899b035428284cd0ad62c1423b8c98931326144c4876d128d32662f9860123761a2457d44cd81aa46d213cc0d50a0a132c26685b3277109ce13c8c9904e609d47184c99a5f6435213cd0111fca09e46f24787867642f2022c2b10f0e0112645c0530c5e4b0a307c60f071931ee84e82b91ce9110e019844284db103413645a38b3e168c05542eb8d46038a13dd1cb05d509be205840d098e009a130c17f1fea31ec137826104f63f3a137cfe104de3efa63dcff525520a049d7426584ca05fa637c5572a65313e2e0916084db102c582802680f3173c03c426584da099462782631bc5313e132909b04f2380a132c27b04fa09946fd4b43856240b2199c3331e912c1628284c895db010c9e8490f9ba6243a575c04315974a7c3994a6b9f8e0aac730490f921e29ac141947e94d737541358df4945328a45358eef064642b2535c32f062e3bb2514cfd5262e3b1a4e4c235139128960c8920f1355190651286411e05289618b83191d9d27f620884e715b5272609085b693870b3c07c80ed1b39135e06184d681af035c8cc499d9e823e1c18b8f7a8b8f16c43ae84ce8a6f171c2c0853692f7171c917496f832a487a07dc0fb24cd243e6e98fe120f209a470a490986f225ba449c28313f921865358f6510c20f3c1ed8a8690c3522453f4837834a4632417c585292d204637c8efa8923157c8d48d7e88af15f441d87bf0922115a20dc6150072106a406c0a301b907a632782bf03d11abe2eb85d50d5d0f8e01683e28feb51d439847d58f521f5459247e18b8e0db23eec5810add1f5659e8777167d1ede4bd8dca8f534e843bc877b16851e7e6b9874b1add1e5e3a28747121e4b723c8c45f123d1e2e3328c0e8eff0bec5c747358b021cd2012c40b004e3b2c01286a5099d1cde3ba8bba8e6b1c343984671a9a63572325c1251b161fd2321c45f124519061978fea8bcb313c3528c608bbf0d5c54d451f85e605fa232c2b1209d0ffe3bc8a7887fb1de45ba43f38c1a192c31f88610d350c061d98300871b015431782b123b10dce3138d628307473c0c1434d8eee2ab21a4c3c9077a2a2a194c2bd058a416218ac29b06274a940bf43118c4608e2182c29d1fea05fa14cd43d0d0d0a463bd8b90851b162439a424d88ca1e62108c29102fd083e146817e83ff006435841e7a6921f5a063c62b0892190a05ac64f000e1b0c31687eb00eb208434d4073853205fa003c2ad267900160028ca3000e157c2a9807184621ce2003c07119720e2c003402f906e1ea405d4007800a328c0178c6f000e32d46628c7b01e601cc12e8299198e183436680751982114c628848d1022224c44485df0c8101d60028ca30b561474291859d1d761e3402584a5027a141c2848c99133a272409689de80e733140028ca318de15742a98719198211b4229807523024f9c66580731931) (ReplayFast.packedGroup 6 0x1724974944b024a0d143fd88010e12092c90c91891525049e25492e50d0a04940934c05820a37147b38f968d0b04ac657950d17fe199e6418c0480fb4d3c07284d1054a07b411e938b00d201f408081090806221c0d6812b195e049420886850cce4df674e90f920a14d8e4f289c5139a49cc4cb536187f6450c74d913f0886359a8edc2a50ff21bb4132865d0952144497586a303da4d3c9b086270c121c2c9b18403271608c415091daa6c704ac65789e70822389c0748e9ca6c31ccc9afc23105424d6e4f391dba3b62822913cd7f0c121cc42909226a4c7279c657812b09d6498a333c4112a1a453c3338c02a6ab1764a90535182ba46d29a7c5471316261c3b6936287a70f4c66b533d82ba07624f3c9e713c9411631986b2a0231a9401386a10bae3c5e67d8f079ac6148474c43819e0e0e0255fc6a5004e1a8434e85d719f646ac6b18521157d2d0e5a18e75054e39aa5a1c2ab168535be68182ab1a8d311e07c80f31c51263e11b8637299d0fce7d98e5f2016183c80842b7854a0adc37390d121a61ae43b491af0eae433c31683f31ade08c41118d4f206e1f8c165906f255a3a024c1c94d131e1de44c14bfb88a6432a3e2c7c5248112a66238bfa856f12a415286e7056e3c5a05dc7ef0f4602de05b800301750ade2e581ed056e4e1c9a48769235e16c42538629044646bc38e85590b621cc42539045072d4b766048a45182a49cc5af42b784460e2c3b482b7235e1dbc2da93890f720ae45935153832a4e2278bc2a50dce3c5a10dc7471ac64b7410d83e69e3306541f344a9854a3c642544ab7828a2ada78cc6e704623c5e3b48db1a35e35be38e8745129d27ae71782b31bd112a615284a90dce1da48d7876f0e3a16842da8745036607744a78953870e0f9a4a7c7390e661604a5145598aae15643cfc63d24b512a625486e70f3d197e32f8ff08f3f16149a4876911d61c74289c0e10e6112a637382a509521b9c1328769235e16c43a394d1273512a63fc89eb0a2645548a58e2922ae0024229933c84fb028ca0f412b978a2fa2093ccaf17f632d46d891530256049c3cf85271c4e453c74e827d0e96014404d83f712a6253c2544bfb97f22fec3b58bf482bf36c40af8d6e9b633c646d8848d1e2d0ae615c905905623a929a5cc11266e3112334c5270cd14d263b493f3235d35be6768d6f091a35a29a2cced01ee00224fbc9f713c64cde201938a9ac333b46b78d611ad2100c2468bf685434cdc67680e91a0509961508264a67b03cc017533781da03cc6cc5333832e04f283cc3fb20f1452639991af0e3a1d148a453318aae1cc22f1c7f70bc51e7e6b492e51ae61e7c2938c0aa64b4d545944e4982be392263dcc7b055a0aac752532393c62fdc2778c0e85730acc15c8e6aa62f18b431890548fd34cdc3f481fa83ef41440fb904e97e7102c5f9531588a6299215bc6d10d8a457a0fbc1fb03ee0ada3c1c2690f054c26145882ca607193413887c2a5f71e0c958931a8f0700dc3c14fff8bc23ffa979c0e921f1084e1538212a4a31fdc0034209854e184c31782091102220c37987d1042600048bf49e993d2307e2778c1e933326644fb441b8136106a4f7c03901ee122492880ba883703ac978402f807209f4246802f083527a64f484ed13dd4bc622784890c224c9296ac60d091a53ca4f4c9f709e627a28eec09b26a1380e701837d23b92bbe2bb8aeea59b0784047838b15ca4852965c647189d4b0e5fa8c0708222fa2960c1ff112d2cc62c28864965b2cc45968411166d39863528e60a55b197ca684c23a62a308c2748c38934713a44fa40bf93464d6c05f80c913b9268e4d18a93018629ba954ca4f289e292a3bfc77f17754a4e096857725254a9e32b873b076b0ed412d4cc38e3a535466147958e761e523c5c78b17e94a7e366860d2a6d37266d28dc90a4e373a940c65f0e9145d6358865d014e45d27fbce211fee09a4844527996ae10445aa5275a01e38bc134909ca4df4c0c6e2526b88aa43327acd28907863d627cccf99057e3d82339c673278d39c61018e70a4ab13fc08752538d1a2432926d09922860aec82a5245840605fa91dc473279d483e16b920ea467009c06a826d1dad47b66a780e71d011ba633e86e88fc7193c0298631057e084c3f1869a962f0eec1e18b16a3930b4416e89bc9ecf12347c84aff8cfa2bfa56bc5bd23d925be17a9412883b184420e48938136224a3b8c1071ecd16762ce8ad68ed31dc43b442e583ba25ba018c03105c9106e246841a9dff184c77f4df1803237c2261c5a5098533ee350869d0d4a009c3044ba98bae547255bc3d1156d28062fb8a0095931c7c5644aff8b42513253ec577175102862d980a08e57076c8e4472599f629f40768afe88fb1cac2b4872508f91c8e391943aa43f0dfc0b0520f817e2c0a5d1c2d71745482e17d8e8c8a7315e429c52098baa1caca2d512588ea44920c1c14903be223c0c152078e020cfa8fad1ab27d1090e402881306a60e5415e82431cfa47c6177817ea3d3102c2068bf29f470bbc0864f1b878a3c6a0abc15704320dc279ecfa31e7a0c947bc446988d2123a8eec37f1695476e3bc8773141928264e08a08a3b3009c282826ea39f142ca0a51cb8b021cc28ddc76d156144962698832a04f1604a934c3f987e1dcc8134c3f987e2ac259ad1251669)))) (q (q (ReplayFast.packedGroup 6 0xa0e03e82f105050b368078e5f059a4012751cdc51bca3cea164cea322ba0b248a14ea39d460b248078de51c5d3a8e8028de51c4931e63168c8a8d4f124c3538c791bcb18bc309863f25a64c6a63cd15d05963a82267d2ad235d0a0e0bf8f7518f20a8c33086e51bca2d0417a8f07044e08a4399935905060b34778865f0bd2133c4a785110c4a54a443b83ef0e36065406c870e85073a8c6cc82831cbd3c1e6f28b4102fe0a8c29f8ccfa6b2333a778d005228a0a0c7124ccf89261a9c1418cce9bcb32f41514ccfa2be0b2c7514ccda91a1d8229fc53f20ad29ce4818a729867527c10f4bc5978a40443b68c329917184c9b480309907351c17f8d0298a3351c6b882c51a052d069928b41167e1dcc5a247dd8a3a1f72624cf991ea10b0e62482c320b20aec84e4c49a126451c15f904e85870b24161902c929f133c483851091131a142088b3490631104288479d8912453a353d00f0596397a29fcde905063eca249ce2f05963662151c2a30a7d122e8ab9009050638a2243cde901d639aa194d40f0916121c71342b7856e416481682c51cd50ade15b8329057e3a9215bd09d059639d2059d15905963a7a041c6a724964dcc4c1407d856e01f415280830ed2434470582650cba433c364860d0166120c2e5849301ca508c12a91b304ba18ac05b863f110a1e92249d0cf0cba382c38e84930b9651f43c685810e6214d48e440b3a19e183436480b301ca18cc246848b219643343fc91ff089222746a7919f005a322c81b463398922fda059d0cf0d921c740598493889216143228739111208c43ce8d4f29424cb4740446398922fdc5fc877517e902ce05985191bc90c165ec883d177902ce3fc851921963c1c866409b8136039c96a4083856e01f41328083054a3c5c15b807d04ca382c86890cf0c1a1ad4152830501ca25bc99687f91d02432c04d848d0072110c0598d4f0f4a089444290370c5e18fa182c2b700fa099470580830e3a0a949968e191d0221dc04d823119060c12041c2650cba382c86890cf0c1a1bb435a82a5199a333c04185cb09fa1acc2fb862b0c6618fc441883108c6124c8ba44639c16433c86890cb18a2253c6a74083a1a2433c30686ed0d6a12a424690cb0ff247fc2318449282614047788d4f010640dc0168e8101ce322a808cbc518613bc635a90cf08921914444879d2a5218dc1128223043e353c85f87330fa6013c070953d1de13c1e991848718913b0e8f68e0a9907039c6a74465a17e40dc1a590ae860b01f486890cf0c1a0c1415b8e19089253bc86586291d761724808430583da07c418243b58e1619220ffc0a90769057e623934480fb0adc03e815f04ca197412a81ff0ed21c742eb82a503da09949c3820304020b548d98aeb046211949c481ad0b3a0434606cc0d234911960ff82a504ca4e1c0f687690bae080c16a8c8303ba46cc5758387164e467c996846485c30d3454c42df8bee18cca8141ff84ca0a94357865d03da172c8b9876903fe080c16a86ad265a2bac1188c83054227da16ac5cb0d523c1c92541ff82fe07fc17082df05a907fe4fb8ec3164d057e03e82b7265e099464181ff054a1c74593815f044a08c439c87330ab616046a68371266e537c232533784621c7439c855b044a16043998d4d06e22e4404780ff2695057e59381ff054a057c1c38223265a04340ee846587ce11928c4c5f72a05119643084651d35268661a8779185d057e4c181ff054a19740f6871d0bae4cb4086810f03ba078426887390e6608f42c285810e02189c9188637233e358c25c89a123124cdc5fb815f148907fe0ff82649ac3425c1539052929f08c44a741ff854a320c4fb81ff04624cb415049f7940a0d3c4f141ff99061c7439c873306aa16142c094d5246227dc6238d61008607fc04b534b853a4b72997c07d0ed1320e36886d722b501f615b807d19060a941328f178b963c5c3308719094d3c5e0f686a5004e1a842eb85cb04063c5a8e4cdf104b5320e3768265054a13f432e850b0d664cb49af8aeb8f5e1cca4d9c9b313ce3b0c99249b382fe26cc3b991c880fb0adc15282650dda1ad464180e5265a01f4112810904622bac12e91db9f2a3d4487c8e5480fb0adc152826500fa1bb4641932d0a1a134408681dd23b6080c7f351db8ff207b435086a5004e485c38e868d1ac640442e481a723b64b361c3943aa44f30445c78b5d24e6301a8edc7330e0246249c5815f080628fc521890d147546261b48f9723124d2c5fa8aa116d20504a625189a9522d5c7cdc77916d53e5e51e8a4f0ef22942641c2b7054a099403e86ed09a207b490b871d265a3864417952910ee1c04313823106ee33ec80882a10e1616e44ef936319063d9c2bb812d250a52a47cd4f67938e1de44e54c83933e30163bc899a82bf057c9c549a18c4e07b40d3819f27b646c491341539342267c3b5899a80fb099415282b70dda01f49a785850a0219740f6952902a618a40258c871afe1fd439880e127e63a641f483d282a71974359858529ae08c4a4f40838cba20348e886b302a6020c2ec863327be3aea342c12b082232ba093d37d229901f615287f9056e1bb4132865d0d6a1a348ed80e50a0a4b34254932f00fa0e1c1188c05021a07743fc868d0d6617ac2fb83ef26c20ddc25487f903ea04ac65a953f0afa049c380872f0e1e) (ReplayFast.packedGroup 6 0x362a4ddcbe909a62ffa3cfd1ab0f3d0d964dd89bd0ef226fa050c0a105ea0d92050c0a106cb38b43ea42b7a66218f2050c07d0dc60adc1b2876f235e443405085a103650d961b282b785e205fc03e86e304de0adc77891af19721d141198387061a224c6eb89b5136e0bec4dc4cb98e3a08ec74d87391972156274dc61f0e6539d68058e2b04d242626e2d5311b8939563ce87d49b1740dc83782bf21a535be0da819503c5352e3ab87689a7b27843ba89e48007000c0034d03a4de3daa63dcc7b1a95333e019802d1c4d32ae7eb8d4f219631246554cc99a9e3a048658443219d31268658453219d2b2e6b78d4e914f229c691489391262b2a4b5cc29025521b68fc886d043d09ae135896a85430a847614c1d9fae107c8654ac3958634c2005c45328de002a5d7cbaf057637ec07a9096975f450407a8e2496870af46fd4b2787261f3a165c2cb2a6d25ae1c987cf12d52b0e0fd8d68914f37140738e549127224c71480e71d3d224e07a80ef1b31217e74f82bd212d016602c88a68f3b2d0c5d7479995864022319cd231b8a03d47c946178b0216143c643f58b420fd229fc5a110bd109e6f48d3d01ea414a1b2cc4916810a1e3e7839084a71b3c12942158b0a30a441a8cc880fb01f410a8287084e0884113853f183a1ccc15186370cba0d9438e83810e720bbc2c294d50b9647241cb947c884f0a1c10a807d084e08b46c58ccf0e661da438e87390ab616046a683710a260d2c88386c92209109e03e82a30c2e340c21345138f0249b45c74427854607c410a87690c2e197438e85d7050e01f429f863304660e2c28985cb22e6472439d84270d61144e38e85150a261464a6c94d527e606b4398876303c618940e4948a8c671ce4a6a85cb1126472230bcc1d050d0b562e59422850f085403e828704420a8c16a82ef0ed20e0465e42d5850e01f4113821504420a8c39981ef0ed2260c2eb871d0e72161430b919f0c66172c16a862528f918ce2c2858124621e6230bc07d042a0a1c11387330ed21c7439c8585269246bc1cb85a10b62129c3cc42878c2e085403e87690e3a0a1c11682ef0e661ce495085810b0a06b43c6810b09461e743194287842a1da438e8983050e185c0f6807d05ee08b41018aeb0e721ccc6b185530ab616042c28d4d0ec61c3c3c683710bfa0f9c35681950f32172c1b647998c6653543ce4287842a185c03e8769235e1dbc2d085b10b6a06cc143810b094a18cc3ce87f9045a465a143d10d164e0bdc14382b68c2f0a8c30b807d0f32340e1778fe68f33085415186170d5e1da438e89830cba07c43cc85cb2392224c1c5873b0d621294213c4a72532108421382d50a2d33362e586a6912708ec39983550e7201042c08585012e46dca3e479980fa0854151861705ee09743b4871d0c661e641198ccd0ec64cb49f985131125333603e82a30c2e08543b4871d0c661e641c58ccd03c608cc17b825d03e2443444981c90a321454a6a94d90d52486c39886250a42020a666c07d0546185c10a87690e3a18cc3cc823305ee09740d68513265a224a289d4d50a2653623ccc21504761ce42c094d50b0a1e643ce46a7a75a1ac230bc2a3042a2c9c3b4871d235e3334956825d09261a9c82b8fb320b241547f48617262e4da260ecc1d22b61ae48ae4ccfa25a1b248954c1d8d7e1b248af498da6f61c3a40ed3551039252e1aa8d2904751b3e36787770ef62612367c9470eea254227bc4f7183905ce0b9872d243514fe29f91570d92455229fc6cf0daa456a129c98d12fe1de44a5421580fa14fc110853f00fa0a8c10a85cb1a06141c17882270cc2129c12983970e65094e6f882528c530184406453f80fa14fc3148287042a172c330804b094d18a603e853f042a172ca3991730c521b842858ccf1682359e1168372999f0adc16180df221a454a314c4a3009718a402582f10f6514fe03e82150546359c37082f102fe14fc6678cbd1681359e15185cb1a0712941788660996317a46144bc59a8e0aec6b342579cea095a095cbc502550dce0f68372995f157c3fa4c83a2a241441658e9c959735ac67680eb1a0502ce05990528653457417f8ea08507320c6b842719cea09c210accb100fa088410a4271a29a095e22a8d68842b32c403e82830dc21ad4117822d05e205fc12b91550012455c829912900a61834317863f11021bcc10a834706961ccc8fb92f484af0bc4116822f0dc209c432e825700222b2a138c17f0bd230a43fc8271065239d461043298652453c1948cae85830b0474d4e75889e11446b64cb1850632c403e4e6b90ee025a658c2a305e23f9a449cab3112645548048f7520a52ace6cc8e6b1d42379472f48939cea32c44498dd91f6634c4075802d1565224e7ba9057112637a27bacde50c5e322c6764ea39d463d4273ad15b2016224c7154cb18c1a184c8064c9382f20d52163c00519260af465842c1858239ac15d8e7485830b1c160902c9d373a6c82782bd21253c5e7e28fb3057a397a783d15d21320b147504493892637a2141c28300fa08bc110822d05e20bd43728f070cc217a49ac8719129d3c1e6d8873316824a8415b82c3221a06b22ffc5a10bfd38b615b8c4985864434624479d8652455c3ce8e2c995f12247164b35966a32ba138d14f1c4e09c484a4ef1856e2d021b9c71d235e1ccc2f4863d06e5)) (q (ReplayFast.packedGroup 6 0x50c2df9294936f26f470549b58bae1d7474c40bb892602ec176499593be26e44db8995137e23cc4da43d38fc60fcc1e98ab3056241546f4841b20a5075e0f883e903ad047e08f8216808708dc39c83550086161469449eba0aa3a8484c8b2705d5098e8868632808b1f8c022826291432ebc5e2482d9bd236649848b42901b45546b5845322951fa67ca86d71ed505be0b78bfb1a9d1f8e3f186db0daa433a3f1d0cd0dae45523a9cc1b184519e66a382691a61176e6f48e2b19da0794713415f82be1da21f1c2a7055e424a175d00b03f6453216ecdd903f6389a165cde9055e3892022c9bd05da049c3f88abb03f63ecc80580451cbd028605087e305950ae616e8e0a84c7382c6f48bf31c55017602e846684af42641318e2a82df40dc70590cf07c6353a0afc07d011a1b7436f816f057219ec33e934f168212a40af825703da0a3c81a823110ee1ce498c812b0b020fcc4449051054e425212bc16f00fa023415c815f00ae19f425484c3269e19ec12e86dd0dbe1ad4328829b27ba028c81a8257010e024c96c8b492a6a04ac29183d311121604139935505d618221e9ce2720a2401c6f2914c84af015c2548b41269e01f440693130c1209cc01d83f326b60b5c7ea926282bf19f42548b410dba1b7c3288215025608e411e828f0ff20e1c0af83f326b6045412b81cb07dd095e92683d304ae0aa484b42b982de01f404686df1a7e0ae45768314892737a41538dfa8573023403e86dd0ca20ae431186890e321d4c2e5940287e738b470543d3a2823894244913e859335a48a6845522950ae603e808d0dbe08e20b7c07d011a1b7c0b782b9051e3b0a0b7c07d011a1b740fb86df0d6a08dc11c838707162d043ce81f10572097433d867d206a2acc25484930c6a0b24049812b2a6a10344448e9126f60fbc0b783d30fb90b261f982c8892712a45a0807d011a1b7436f86510d6618241398b3500761034208812b0b0a22ca206d0cb056241421f9c59b0bb2078c35342c980fa19f435180a90bee0fa4164851d0b9245d2164c2df0ab61614a6e941b03c606b215cc07d011a1b7c5a0882d0f3909d63b5895084e71604385873083ef102c20690d48143176c6cc408d814201f4164807d014246fc046827500fa028416187d5105a0ae4249825d05b9023604680a1099e01f405086b504ea195c375823907e6142c2868109010e0394924827304ba07da139c17f04e61a221f9c27500fa02840f88657011a47a411c86eb07e619ec33e91ab0ec2311c6b143f38cae05fc0b580a704e608e437586890a0e02cc682938885973a0407590cc84eb028403e828b197a0232139d2f90586182c30f82731bae09d481b90d31d020154165427584ea0fca307c0e905b9176e70580f11c5102363b4807d01420234164c28f015f188c450816a811b01f4050808d0cfa02bc375850b0a0e08e411b823b871605ac059c01924f902be17a807d0dc609bc0509321059e023433e86790cae07c45a0816b1afe02cc00c8011242a02bc1198e6a815f08ec449838713ce054c7b38bb11be204947ac85db1411023635a807d19061bac11c80af04ba0234072850d02120404a9a81f7a3b640dc7eb90d31d021fa4865408d80fa02bc33d80a104ba320c11b8377047201a437584d10d6a195c0f88387071612a49a79035188e18242908d6703c6183c16e89eb01d22acc05187b9011a1404a9a8b41059241640fb8fb2811b08e428892f7011a16149aa49eb93ce38bc2de8a088c1f382c4f58b4085bb40dc7eb8de5219d02be64182390dd61ad403e80a10cae05fc34486210c3e02bc286810125f209cc6eb84a902564b9444480fba19609d480340af80fa028432b86890c3e18840bf8c83046e0ddc11c80690dd6134435a92f904e63f3c90984a925ca2cd42e08e2f015e382c6f482dd0c1e32d407d92269c5f279c0a98bb10286179c5044dd79c1637a43078d989acf3a8c7ca4c8380fa028432b86e305164c84344862109522d0424980b30912320a623c63d08c220c25f9c0451b3126f67eb8e2d1d02432c01b81fb256253023f1c0f701d23a7a3d9c6570d111b162e5946c86e70dcc36290cd188e35aa362c0f501ee353a1b9ce0b188e33b2161c6c51bad028603e80a10c460b0c1b98769046245221b9c0a105861ecc3f191d904620dca3f1d1af0b62010c118921706e6465c6948bf28f6702841618d6700fa3b0c3d981010dd51ece9a780430c4607b411887b3206a21dc90a8d288f67010c3d942c39ace01f4050862303da0b0c72a87690eae1c748d7936b0b4216c42da8653137a1f8c36289830f3e378c2ac930b271210f43988105072e12824dec07d01420b0c3118769235e16d438e936b1ace38bc72a823d07161ee49c442c39ace08f41c3838b05861dbc8d785a10b6a06cc47b87b90f3a0a841b242c39ace3b0c37582c3020a26f2161cd6705863b0c11e838b0f723bc2161c2c316813bc66b389bd937a2d02761c79d168138be16187d49adf35bc0d64e2da19612248664d6780fa028471682950c46175ca8d91af0b4216d456386e304de359a716ce2d1681375e86986bf219d1f8e81b906f21a6353c86786bf0fc51b1636286d722b90bfe7178dfb05fe36620afc15f1a9e382c07a90cc8bff46ac2ff87609b1731246a74cb9898e400c220925a8143028418a49bd926a) (q (ReplayFast.packedGroup 6 0x284027826d0d6a039402181ef00fa097433d86750cfa02bc11280932a6a1bac084829d017617fc0afc67d095240d488486848177389c803914d0176432a057c04f00fa028433e825d0d6a0394087850d047e1fe41478cc9015e100c093d12f1c424c7c84440af8d6a039418a810f0a1a1fe466482ed0fe21fb4442879b0fee0bfc14180af018e1844229933b29423a92063d151263e4252057c32921310286027804300fa1b74050822b021d014601987f105d23a046a78051195500ce55d91d315860bac018900700661072050c07d009e1b7402180c7014208fc049812702fe0e0405741278bae01f436e80430c6e09b435a81ef04ba19ec33e8e7b1ac654d429080e5062a04444db92a70d62069c04c94ed024e0bb42018e9322523884895841b224d049e3f887ef15761e8c05882dc814301f4021804f0dba0282081cea105564262063c07d009e1b7402186370ca209b435a80e503de46f43998e9b0bd2227405089b10e162c14095823f08ee54d434484a904ba22244db8e27200e45348938403017700dc96340afa54a0286112810e809f010c3b4804f014208ac086876f06be23da050c04f0ed201f474d9148811b3a6c6f1404f8ed2175c072804300fa194431b808d044608ac38e838b070e144c35687d5043e2274007801b009e019c03292550fba1a1c9e98681249248a412e83830c3e3b2465580a125ba0ff45bd40a18dae0b648a6927916b5023631b86511d3644dc356805789fe11dc2f484c8808b155c2b4930e808701140af808d00ae1a9403e86df0206010c18a8e6900fa023402b86df00860c543288255011a01f402b86df00860c5436e80a103e2040c022815f1d9a1a8435a865104ba19ec33e8e7b018e46ac1b2842704e60ae4559803b0bb602ec206404382be07b402b807d011a1b747668623015e011432891ab02061b7c1188042820f13642778bfe815f01f404680570dbe1b7405080ae8207015c03e808d0dbe08e403e808d00ae1b7c36e8373008a057c76686a503da188c3938103265a2b3459383648207023402b807d0dba1b7c1b980af808a040c1b280af0f39040e147879d06c902ee20d8de8808b023402b807d0dbe0114165804501ca01f40818093010e03fc11893d1011a01f402b86230dbe19f498c828f04ba0a740af81ed19f61b74766865123561ad4908873304e6156c6a68371020e26fc05d846507e62e2205dc493017612247c8410780fa023402b86df053a1b740838b1f28a62c92083d0532252440c14e834b1621040e03e808d02be015c02286510dba1a8436f81ed1d9a01f43118727022a072c11e8d6323564b32022c0e500ae01f404686dd0dbe1944087809302060c5412a807d011a015c36f831503e2057c36e8ecd0d421ad4328825d0cf619f473d91ab2a6a01144db812700ae1ad403e808d0dbe1b74063815f0d4a1a341398107084e0f4c2278c20820f2cb43bc8b2e8207023402b807d0dbe1b740878231011a057c02b86a103da01f436e8ecd0c46358c32891ab0c121b7c908873304e6156c6a683711d2250ea063d0cd1d3e455487c905280af057c38e825300fa0234328816f018e4c843ea810702060bdc188829504c608cc02b91971d360d544a588ad0d02005c362410380fa4c8432882ef020605fc34186231b89041e3288107097e1dc43568517093218d48cb8585046611b2063c16f02be1c7403e808d018e079c1888893045e08cc39981cd04ba0a2c3ea885f2a023c5c24386d51bca20b20f3c65105de1a1c34185eb261e09dc2ab8416818f05bc0af807d011a19440f38cc309320bdc3ea825d05160a544168f1713d6184c98d87d910c608ec35680c70a2d08ee046815f02de01f40f38cc30936094c3ea82f705160b0416384950bae1d742db83110cfe1c7435484bd233a020c11d8273114e08cc1aa941b03590c464fb8d3d069e374a11dc1c503c6162494183e683cf194417789bc82df057c38e808d02de079c3f1823b13ee0dcc021823105974cb418a423b82de023411d8315047234fc07f825d072508ee0f387e300fa02340af87d50ca2188c47886830d02080411d86ad15d60e1c1188513022a077417083db07ce43241f1904e84771c7412986a9010611dc44e827320fd079e0b7815f00fa023432884bf004e1ab42f58f2f0d06126c24c8aeb03ce145c9968aed0629079e38e82530bae04140808239040216740d68c0d036505be0af871d00fa0234328816f03ce1a0c2f58623261e0c542ab866110fd079e12e816f00fa1f543ce828f0fc6109c15c8ab30bb63ecc6f48eff006e079a0b7c15f00fa0234328816f05961a0c378862306223a6c417823b06290b2e0b7807d02be330c24c849b09061c74046865104ba19fc3ea879d084e0a3c3f487f30a2e1ab42c28caf05be26d42928c1d05961b5c4fb860f15651fce12986a901051fa62908745136a1d8a0b7c07d011a19444de808d02de04243f487d5199a1e723f4c16f0212097403e808d0ca21a0431183928bb71b5c1588ab2884f433c82a82b11d410e4e3f48d6682df0974072807d011a194411c831111e21a043ce84830932176c05b879d0f4247cc3f98393268205ba1c9d05521320e4c7504263884e098c4504b279ea23dac1538f6095db465c2c2823129ad26fe6b090cc90bf217c82949bd8d0e1a0c27f940a9373) (ReplayFast.packedGroup 6 0x1dba043c0a103f239d2041c7690e3a175c03080430066013c03e82270e723a6c2a9936b0906020c0ac91af221a16842da8ac704ba0bbc188863309323cec7ca8d23262a3e42041c07d0086013c1138e9b00661ccc3b4871d03de194431b931d039a1ab4177808306221d14319910d0ec501860218221009f01f40218033009e08948df8314809f021c02180bb04460e1c0278060818f01dc2544061808600cc8fe86eb00c2087c31c863b0bf217ac35a81ef00fa0c54267862904fa21d499384fd0a02097425480c70b0e12743ee81c725b5031e09583150146049c444851d0b0220749d9804c809f01f40218033010e02ec111838723fa1bac030821f0bf217d42f586b503de142c28681050d120c5412e84cf0952013c4438586809f04ac02781268177010c019806100fa08fc09a815f0c2e02ec063810301f5057ea938c328207031c05d823f008600cc030886d0f72340c14e8db113cd03ee3e9804300660184436876f168204ac69d8c4920f2279c0378cb4818f02ec11f8033008601f498e91fd06e632c4a9381e70c2e09c440640bb80fa010c0198087047e04d474d86b500c207bc07280bb0dd64764285850d020a4c6414e80c701f6040c34485810bea549c10f4135851e21d2081ce9b01f61a242fa808d0d0a12a207dce9b2292057a05dc0e5047e010c01980610e6601f498e91fd022a549c2c086171a9a493c0e580bb1136342407140bb810e1ad4019804300fa4c7411f91fd2a4e185c05d8581196218dc32887331d360184344870f0c06069c35280e3013203ec201912b1c4244a4978912681f7194498e868906e6097405d82ed0fe21fbc44287a301f6333c0588e291c5609c432240fb9ada33b46b592f11ad102ee6a790cf0206432a043c043006601f409a8225010e1da40b791af255a0c52043c07d008604d41158e9b0e66089401981ef01ca03ec0808093010e03fc32b88750fc60a7412e894d17d635fc7ca87390b022b9c60480bb082a104c2278799219904d6021803300c204d41c3821f0bea17ac111807d0d0646fc14d4135847e010c019813500c21ccc436876906222bac38e821f0e7216046a6924f0f72340a09ac23f0ed21c7439c861715d61c7403e8e9b26d6010c0f781350586260c04641358ca23392081c3f3001503ee1128314818f031c86540338086040c11481030086089418a807d008600cc081813523d2016c115886d03de195c07d822e826b01f40218103044a08ac3288033026908be059825a82df08ac1128651026b263c8fc95290166096c18a4103826a010c081822700fa3a6c8a4816e83cf27b44ec877913e105be0218103044e17a40b7807d0dc625ac5a082f102fe04d48f482211126079c32b8c511e0e07e622a8dfe83cf00cc4f382f100fa010c1138e9b044207bc6bf921502a605fc0198f6706fe09547fb416f8086040c11385e9026a00cc3b49197235e1dbc2e3851711260c4209ac07d0ca2010c31b81030dbe1aac13b8227006607bc74d85e90e3a44dc39c835508ee0c4404184c9114e1d1424d81e3032a46c2081c10323d20a84019804303de01f40b791af0b62194c3a2831106ca1bac63d8cbd04b619ec33e81351cf600640088ad10c76471c4a78511065620bc29a93f282df00cc150935a82070a84019804300fa194418883650d6a079c081817f07024a9431187190d12120c0b74103854200cc18881e70e3a01f436e81f7008618dc32881ef0cf639ec393827302060c5411f838f070e355c44b872f00ce11bc55f410380fa00cc188867d03ee0d9402181ef04460a3c75d80fb02064e040fc89f913da1de44ec41e780fa1b740fb80430c6e194401982150256069c4d98d4f24d6433a0d3c12b008607bc03e867d206a39ec25482731112161c164416f9596040c00593808207040c86741598ede1da209ac67b0cea07bc10d91f481f73a6c6bf8876815f04b456d4077911204aa02bc999140901460878bf4806700cc177817f05ea010c11482270442039403e80570faa014405780770a1232c2057c6571d361a0a03bc48318a23fdc93a8e750d7e002c0578499092e37fc2658455184a1ccc03b84ad072e3922057ce9d058a425202bc03305ea010c113807d0ca218dc356805700a1028633c8cec80a300cc17782f50d0e01f2027c887111100ce019817f009e028402180af0dd61434285822300fa4a9432b80510c421a22028c07d0086088c0bf92a50cae0144344861f197a12a409592e51111014607d8e268067013c03e867b014202bc375850d0a1600cc21880110086088c18a807d0cea096a019c043015e08ac086807d009e19ec050826d03de00cc8d781dd043500ce02786b50142010c057822304560974093807d04da07bc81a838707160434375850d0a160394254812b00662ec40ee8889082209cc9bd80511cf604d41e1863b043a05641f78cd70fb9049e8a89007229a31e46b4403380fa04ac02181ef206a088c12e822b0d6a02ec342841104e600cc73d93670c7617640e487dc806702ec01980510fe20b341768d8b1e25043e4dd84e709aa2f92057c0af02fe0284027804300fa043c11292a50dd6195c2858e9b0d11043e03e804f014202bc0bf86b501ca043c93f850d047e1fe431187b3199231ec12b80c7024e100c13d86110c8a18fc229862d1ae1031e0638e26815f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b4c8138972893f1ca40f781f307ca05541ba445f91aa24cc226c37f073e09ea205c3ad130910261bc891f06fe117c468431383e207b49ee831287c31dd4137c26f16e90f2e2f592e684df52645af426d802e07c493d41f7873a22345bb40278ef62dda00fd51516e61344286850b0a0a499c5b38b6b16de219c2088d7d0e1201a4a2340178c7609bc01381f7003e005c401826d017a3b2c91984cb1292237449e83e1124a139c96793ba84df007c00b8ecb12b1009e00f80171d96256400f894903ee007c013801710063b2c91985050baa102426588e926ea4bf41f7891d127a4dbc273916307b623720fbc0171d963ff447f895a803f005c7658ffd003e24644ad401f804e005c4018ecb24663ff42ea8409003e07dc46c88e726ea132c0f092fd07920fbc9b68f9c83ef007c40183cb0ee61744013801723b21a3476592330a0a175420488d311c24dd497e84cb03ee248431083ef12ee258c0a287590a3610442ba88bf22c61544226808f1ae9007e850801e83ef1cfc4c3401f802e200c13680bd1d9648cc4c588e709960f249dd89691a9224942739466802f009c00b840b003e17d431d86610ce6025c267854712b6252403785f124ca13f40fb849f131609bc40186df0bf117c62a38661099e252431d867312b615f403785f5002e007c04b80270baa10243018607081617c44b1866b0bfe262c38e8cfb23d21dbc49780bd0f72349c208897712261f741bf81cf15fa2382335c4cf130d17fe267876d129117e616b83cb1a3a1ee46a84547918e133e2a385ff0b7e17d400f863b0ce6198430186070bf217c47668cfb09a247a43b780bd099e0ee43dc88c32482219c4398d490f624eec3bc88dd127253e4a358803043e24d22ffc8cb0c7619ac33c86610af619cc2fa86030c0e17c44c989550d26259c2ff8cfb1b0647a443980bd0f62509c4014679804e102c93289928ce7009c2048fd48cd71dcc4aa46618bea235c2fa8e15119d195e2278d788ca704b490f463b9d4e260a31cc3a1006518ce20080328c533f4c7f283271d8d18864908715131507de0138ed709fa07da307d07120720af474145ff930e13bc4b345f58b12102497e85f10716052a2edcbb9176610445da43cd8bb629b458d83cd1629176e2ed83c926a5176e54683cb150d1676384939481a307740684599824a2bca040c1e1036e02022cbc5c90d32461a2c9c14324e1034617280d08b070bec1bd880510261c2445d8353072a152c15f84b70b2a164a183c4250f120c1a2b4c891110d060e16781830a01151659c89de8a472eec9f88a968a1304e49cb45039cf239bc4d68eae8337066c87290ed0d7643ba0cdc19b0d961b04879419b8336439a280c6bd0d8e1b4c8bd41838d861b648bc405183060142240c5f5241212021f9c3f31d710cb609681911aee0cb49cc44ff8b3e50ca27dca5f17ba2eb462f88f316f113de5b488ab06d113ae52980c91439132e2048d09004d13060748cf8871f0e3c4f489ed134628121c7cc1f071e30bc2758c42897b172ca3944ad814a036224bc7330e020ff21a5c34b299d124e3ca825a82971e5c39c407f80fe052a1ecc58507b1124638f887684bf16f42dd8368840717b4101825e890f0c2c959821688df1d0c38a8ab688cb24b44978726858b41c486d82c51d0510c65ed8b3f079e2eaa213c5770a59107680283232201105e79b83191e711056501939488271a3495e440d96de51945b343fda9fa468c62743f386623ac21a4d2150692484a1f8c5972a190bce179941283bf143c08a4183a8f652020a3c1df028e060a027c4f9009d0f8e2718c0083371adc8744147829217640cd88bd03a20c3406a85f70df6051a1ecc71f246d0f5e28e87e0819f14141eb856b029e033a1ebc0d5111e426a1e9c71507ba54221e3c4d518050f063b58b9484eb09d44ab43b589aa316212fc67b270505d62c181748413097c10443658abe0d921c9d3e3049908ee269823a871f039427b402d805a4772139c71b04e50e0e1c48ae087031c6c1da4243879e090a180c3f106010dce2de8f48828f148c0a343658aa61fd21a7c56509210d2e38f8a0086930e2c50c43298ac6130217fc2f3197502d615680b485ef4a940b5854485db13ec91142eb89ce276216ec4db17e10b3634b88f485970a345c942c9828206f2044c2f301110b1e2718bf082bf0f040af40898a1a0222050c1dd29be02840ea42c3961e301a160c3d114490ae62e5836d11290a862798bec853b2e5c5d0912517350a6e28d85c30f1d0a3e0618e44850708cc39c427d86922c6213dc3bf0cd508ee20885c1047509de0c887e484e3331c6794263a4621cca12bc2db164506262be8189288509563aa920d115508ee21c889882eb05d4609422f82862ae2114c19114f902ee1e380ba84430b6c34a88f483f30df40a183bb2389079e118822506e107362398598834f0104946416f96c25294523415f87b20f5c53741599e123dfc19d8f36826b3db46e380f31a4902ee05d9343172902ee9ab80ba824f377c081cdb70646386a07dc323222d032e281867281774a7453f40a182aa0fa2043cd331a2e0c8c065408387760f0c58c407d81e203dc670406181ea364a027c4ed13b5010e08585168067010c0278229009e020c178817f0086089c03e86e30dbe018401993211962021c0958dc5221a) (ReplayFast.packedGroup 6 0xbcc0bf4089811205fa33fc6e902fd19ce339817e8cd719ac0bf416b84ba05aa17fc2ff02fd0a6612e82988c4318840bf467b95fe05fa33bc25d291919d6a63817e8bff51140bf447988f205fa2fad3ef02fd15f6a00817e8a874d740bf43b784ba4f421c2c67702fd0a5614a817e840308040bf4293852605fa145c28b02fd0a26144817e84a309440bf42ef8cea05fa14fc25d0d0d0a1e33f817e832719ec0bf414782aa5042036ca6100de30d200ecfa305de08c414f400d98ca303c13783ad1a96319c2eb897f0e3a2f643a0800d140a01b452d837f003a31cc55683bf032211346388ad30f8e316c40a851d0b021cd41cd8b3d0bfe0a9c15683872a523e341c08f831e9e17cc1b3401d981e09bc0368a5b06fe0edc0bf800d140a31941d68bd912fe2e440a186bb11e60bec62d8839155a06540ee8017260a2cf409280230616073c00e8fa30afa024c617406d801a28140f0806d0b120e12036c589001a2814607826f17b2352c633897f172201b41f392df07162422036c5f5028d00366a58c670e3a003490a8a5a801b1af455680e518ca0edc607826f075a2f643a0897d13020dfc59e8f5d077a10144118825104e201440987fd10361efc3608b9102860bec8c9839506a60e642a187170e26091c122820b0b22064c0b4800d00da1c0c3be833f050e1d52360cd4b18ce303c2ff94f88d7b03946328c0f04de2f6441c8b9123f2296c7ae844c8d77303c1e18b3c8d6f0e8c01946ab861a532c41443b7981e2f641d0825d076e00ca354c3bf0f9a203a2ffcbd912fe0e7c01981a1035217fc7ae81dd05c231943b48ad3266a1ca41c38c5b15d6192439a85f10cf117fe1cf8b3d077a0dfc4bf844d080a2ab441285d902aa191c63287690e3a22ac568835b18b619643a287dd0e6a18d414043d78b360f5a0a3c5ff028d1a668758ef706763f7234bc3272169178e19791e3082d12c62588fc11fa20c6c7e140d18de6178a00bc01701a1020600b80808b2f005c2cb4569802e15a20a3c017028d032e00b80ca811b005c0464695802e1e7a349c01719711a2600b881c83af005c0eb421b802e086a2acc0170ab11a1600b92ec8d07005c9aa4681802e4d4233ec017267919e600b8de288fb005c23e4673802e40d2335c0171cfd198600b8f548c97005c6ab4643802e35fa1a7c017069d18ee00b87268c43005c73d4609802e4b62303c0171591181600b89b08c07005c395415d802e0572300c017239917fe00b92008303005c0c045fd802e53922fdc017247917e600b93b28beb005c8f245f3802e492a099c017026517c600b86988ba3005c8d5459b802e358a2bac0170f4d122e00b91a4850b005c4454281802e1822014c017005109fe245827f05020a146ef44dd82be50e454e43f3a8aa2fa45ff84dd181d0cce00b856f26aa071c8d0432f87e615d419783328aeb3e3c19d8f38882f15d448b84168aeb3adc75c83171d610fce1f98ec48aa3187ca5b4547a8f22e1c4f044d9a0fa3f0c1918ee4896312c48488317210d12c6198832520f9127e00b949f1cf5117e4cf8a13149a299c52a440b802e50dc34186010ca2378a204c979149d09fe810827f1c790fee2fe898c85e30e3c4ce42d1871e3c3a121c59b0b5206ba0f8c5b72362157c39c4057848607c402b84d909c6310a02bc057048727ec12184e109ca27d2121c9fb13e613e461c41f198a626642778c3a82cf1c7439083e88047005c448888f276500767d1806902ce1eec40288131b6a090a00ac01d002a10240f8890b12a216fc01188cd0af60b4446d94f104a609d424f892912360e9c479837b028600cc4a183b70b021724a4b870105e2192c0d742f1919a246c0a181ed03de07740d288c1252a24dc2bf893b05e213bc9e0823885a307c401188cd121605044a882d10fb6250c2c089291072549c48d42d183de07cc1bb837b12364f2ca93402384a6008c1c581f10b12254448584090c0a00542f982d1074e00cc13a83b723de1c74a63870f10ee4ea2168c1f11251008e129838b03e216244a884090c0a17cc01187c102721c3c3b591ef12ad008e0f8893f071630dc300802303de17ec0f982d1242e0bd44ab884d11fa4fac05f86b30d2e20fa168c1ed03de0b420b9c1730a5d0b461c5823683e3094c204840b0ef2181430085fb0be607c40bf82d1120907c6205840108060fec20487730ef2181430085fb0be626440f888c905ae24120f8c2cf03e207b40f7829f0cfa259422f82390dd6024c34686a51665117e30286010bf617cc286850512ba25b42bc919109622412205c4090ef2181430085fb0be62414205854708121de448a88e3073e117c0c88f1b0c85151e20487791265102e2048779081624ca267c5bb06f208ba205c4090ef22454267849f081610243bc82fb1245133e20484cb8ef2529a205c4090ef224cc20584090ef607b40f984cb073e00cc12983b704ba151a265d50f0811102e2048779122a10243bc87730816264424f8922881710243bd837907860d4c40288232a9224c40f981ef20660de41e18353100a208c20283ab158110264c489471222102420584cb11be127c496891f05f60eec01986cf04a60edc48084cf0aa20d4c40292028aa309740f681f30a8f0bc485b8fd31bca381a267c1f103de07cc16b88c503ba4a3a265c92d130a20e448f879111a2)) (q (ReplayFast.packedGroup 6 0x63c5b48507282d063e3a0808901aa29e45ae839d0b8a15243aa89c70cc6504a062c15b011204c436280d514f22d741ce8b5118e21f243df871d287616c42d087cb109609ec16786b5028246144e392e30d0e2db45b491252432031445141318112035453c8b5d06e62ddc5a8952d18e206443a087c70c8e022406a8a790ba654a4a938fcf16ca15c42c0870116e2313c2e1829b16d214a423985cb215a48d206ac08902622db45ae8b7d144e03544e3826d0d8a2d2c0a1839d16120b5c1e18405104e1efc8c28b6516ee0ffc0c782cd90ae16c4885426d81121b2c0448b5d16ee04c45b6818f03f31a94568413181122ddc0448b5d0262063e3bb826e826302245ae80d5138e04c416b8b08826302245a884ab059a0ffc5bb87412a5a2d2c5ae83bb16fa289c0a186c5026202f406a89c7073a07e42028b651046209441387090c8e206c3df882f0e022b041368b710aee170c0b485290eaa01a4207866308d6241c37384d1086e063a136c0d50262534c2c2871d002a147439a842504e6219431d826d19f6072c375867f01550b36390808916ba2df451380d5138e0e1c21d8b0916f20b5c1669522826302245be81310d8a0dcc06a837708761b2a098c08902622d2c0aa94dd07ca1b2a098c08916a20dcc5ae80d5138e0eeca9683ff02621d943528b0916da0b5c0618ac11d0504c6a96808916a22d741dd8b7d144e050c1a383730d6a03544e385d9073a2c2416b81f9080a2d944118f0b16da173c0618585105e1c74a658ac11ca23a2473e8c8f191a06940e4864506060c042b78e451b26220c7338437006a1ed41a8885b0aee04c20c4d0bd16b903560448b5d04f202245be80d529be055436281dd027e289c0b580a9019e2da45b88b6d193214345b28411031201a417a810c81ab02245ae8b7d144e0dcc0548b710aee05ac5b4819503ba0ffc3488b4b02862c241e186c501aa2db405e839d07e2101441188270e121efc892816916ca01a4286952d0a3e04521f8c089059e2ddc38e840d16ca134c11d83f10d1a04949d287608477486411d88470e964b2a206c50d28410ffe04486ca86e702245ae8279a17a09ba0cec4e309ea1032044c19d16c22d8c0ce8089242e288a044c19d160e022413c93c51a92219c0ce8b612a5a16fc3ba924104de13441b98b590d4a1b941f0c2970dd50dce27184db09aa27145aa84bd16ad0226a96837307fe06740ee8b6107c202a4067851f02d6059c5ad8b5916ae2d8c3378b5505e60224a2892aa8cdf136c1f88125274a494c3b043f188ea1a3c33183f087c30674a4a437384f20674a968b6107c206745b087410b7e2df451189c5073a2c1c1b98b552a7e20bc3808ac125ae2d6427180c32482219c434870910361d5433186e70dda1a3428392bd16ad0dce0ce8b7d138a0dcc0ce8b6107fe0e1c5b1843b95a202441ad87df0d4a19c21b9c19d16c216fc43888670e1213d45118b4702864a541bb8ac1160e54fc35e91490d1a1a949348b5884f32d3c0cec77904f22c340ce83ff14562d4c0c8952d02820e7465b877b04de10ec35482cf05ae272c9718b6f06e614e45b58b67097b42b44b7443b8ef609bc65b871d002a0ddc43b8ac115d62d9c29c8b6f0d4a02343734279a42e32da0fbc7791619067621d8cb7033a1dec137877916fa54545a68b0d16e628aca9683c302860df40fb89cb03ba09e40b5851f16de2dac00f84d5278204520fbc77b04de1de416b81f709de138c25e8b6a887732dc0ce877b04de1de41ce83e518e6272c568835b161a2dcc5a986a505ae0ef48ca8b6f1aba138c3ef83771119067628e8cb70bb2005438e8581293602a439a952d0c76525c3858cfb0cf22b0437386eb042242b405581c90ade0f6441840ab8e3a1cd400a8cfb0cf218ec05485810a3a06542ec92db0276008c337931107b21442011c13b0a3a17e434080630d05007696d813b0b021c742e4851d032a176400a8891002e008c2fc856b039e54b421d8677033a02ac89085b1003a1d84a4f88948cef4b6c00a8017112217e4011856b039e10eca9685810e3a0844144810d1d221cc429a897b0126143a21dc5c90a3a176406b93a30b8e3a621ebc5811a321c3438e851d0d0610ec22083d7289512f685684bd16dd19be0aa815d039e0fa40558cfb0cdd059e2b68167231910a609d842887ff29dc1ff8a7a8c07270c6ce80e71c21081e31182068a77489c5214501a1ae40f415d9074833b07740ce8680833707740d741838336060c3668500876f190c3ee419d833a52120ebc0cd0b4502a600a8017032a17240b581dd1122033c2ec81af004617e42ad856d02aa073c29d80a9076e005400b81dd0b9206540d78023039e22442fc80cf02d60b942ad856d02aa14ec05480ab0bb2036428f81d704221d7437340a98b6202a4a968603003a1ce2301d3e907d114ee00a801703ba17240ca81af0046073c17a8e90876f036433b80aa82d706540ee8891002a142c2e5853b02d617e423d941682d7142c17a86ed032a077429d80150c06142c17a811500824a6485683b702d636f2365d53916ed1b1e601870517f91b167018b5c819f077406746c3839e52120bfc00d1996291200ec01d02fd102e9fd817e84bb0974205449f893e05fa17bc25d05ed1b06a57817e8407080c0bf46bd9ce205fa35dd2af02fd1a1e8e7817e85e7) (ReplayFast.packedGroup 6 0x2de1c580b7064636ac7748a651dd61b5c2298de51a2208ac76c40b7a10637dc771841f03f604b43eb817f23e60b6c05b4601870e175c95a85b70dfa27fa2f1c089064a08440d2830b1ebd174e01c91eb0c31173e7d58f8706623d022a4c19703420732069c49b01a514f68bb833b1e4d14e695880b68a571be4a6144fb86763b0227bc0bb07d645ac78f833b202913ae2e482170616004c29e44e582fa04240f144db8e66052c7f891b089b3174410d8760899b34b47e68fc908a604aa25ecfdd216a0c8c77b40b5813a02d225bce3f064a386a255c72f198911a6662876888cb429499c90aa86eb1ca41ba445f88be40641938fea88bf0cec1919112889b3c0c76783251e450ffe1ff833b1dbe36dc6f28f26877f0efc8118fef064e3b4a1ffce3f22ee379483143bf877e446c1918f2a87e33d047bd83251f550f8e12f84a917ae01dc234926686a30d4460843c5a03e1b5c7ee43bf864a0cec782437381120e6c1b98c111862311462e8af914b90e6e50489e086e713ec3b6835181122eec5218b8f11e6301a181c5d9032a005428e84250c0203640ae86f707b21882175cca709de0baa027c303009e151a181c30313c213c4006430389de13b44f1404f86060d34916804f17ed0d3613e83e313c50c0e0068bf5245a09f2167c77915450b060b881e282db173c0b642918a3a1604214868284fb09f45ff84e513c109f627c84e113b909e61f98219805e0d320dfcaa5005e2ffa0c7caa1005e2fd20c3ce430646394a0a2c9a5005e2782098cfcd1dd60c8c84240d5818e420a03ccd0f1a5d00bea96818f01aa09e401786a500f22b043734079a2161d14352876f0e5200540c98621229211041af863c805f0354a948187037e01e40a28191011200bc2268a2114aa14e4526402f81aa3f3c20182cf030e0514a9680d5031e1ca40df8089026216840d481ab0b92172c3b1827d24620e1ca9382d71f0a370c7c4855b005e08dc1b18416805f01cc6a68f8b03ce00bc2298d208263100c1678279030e0514a96818f01aa06fc03c8191077e06e40448015052216043978aeb04fa0b0411e823f043201cc31382010dce1bb42cd848b09a246c42398131035e078c285825f261a21f452a4131837204940d28d770262117a160c5810ab61ca41608d4d03cd0b0639785810aa60b3ca9685d7058217bc37b86f922923a6418181a5034604c4a0d43038112136420b81e301fe0aac7238e5d06463a2a160caeb002a1c3c302829b0bea0084059810903990a6e94c85f48523549c06a427d94422b4c59d4279830e01e43bd80d5031e1ca40df814503220efc044801502fe1ea41bf8ad31aee31840928581230e0e1ca94949f0e6a1c2c61a86790be614e462b418f828a03540df8089031e1c8413c921514c509e6569902718c5063e3b9807881ab01e406a8291037205141f381bf00f206441df80d5002a063ca968b130ede18ec34686a503262e8429c80c1172e0bcc4e8426d834a3cf20e6c5e3011106fe3bc8079828a022403c800d037e11343bb8278837f01e4006818717bd01e60a2826d030e022403c844d14ba06fc8138a56837f061c0448145089a1db452f8a1d03220efc1ce851b0b8606fc2028b03241e208c05e84eb133648ec91c41bf8b86022438285250a3609b40a287410e42061c0c883bf0ba60e741bb887714964a1c2f481bf109e22bc53485290eaa0c6420792a90cc60e642e584a7039a20620dfc5c30a3628740c88d492472495c0df84731336518c2754079830e0514044827d06062b4c2668145030e022413e830315a629743a082cf0322174c50e82d713364b8c52988fb00f21f1c52782c105350c0e167826d030e05140c883bf073a295c62e8c710e822cd43e387cb102a191c4258b3707360b5c15582ad13be4b8ca948c4d1856449421c84b709ee0b0623985cb290d09f62c0952704db061c0a280d5037202245188ad3174a144c13d8bb0830f0e2c2c4921123f2063a0a2c14523f2061c0c7c0d51761061e90b814581aa02240a28a37170605045ed94c5204e2f4a0a2c77901aa06e40448a39170a09f4a938fcf0b021c044288bd481ab063c136814501aa061c1a381b901121de451c871d0af650ec2d085b104f62f542dd8aef025a52ac3de87bf0e02191c435882f0a564904207940909a2128213dc0150e3a1cd4012426d828a20f406a4145830e02240a283c5068e06e41ce82fb032233c43e387c9102a20241cc91930e7a1c44a1d40d581120de40a2839d01aa09b441c86a9140e0b5c59f426d81aa02240c7826d001a09ec41c8a5c84f703540448379073a20e413d827985b22cfa136d52d0a3e03540c8808905f6063c0c383c5068e06e41ce871d28761cf41cc881925c61a2c63884eb299103560448bdb031e28dc1bc81450fb62f4c0c383470372035438e873507ce11920c7d217030f02241bc839d030e11bc3b9876d17b5061e044818717ba20e4634418781120de40a283c5073a1de45f082fb0d5226ac3e387c9102a20241ca8353054e2d120adc5810be2461a098c581035e46c4914929901c6196c17a942481ab1ddc00640c5834a061a044c089018a546451340c581122d7413c952d01122ddc0ad81310d8a2d2c5ae80d514f20e745a88c710e8209ec3e386cb05820b3c40d871d287616842d880c516ca4b5c4178b6d0e02))) (q (q (ReplayFast.packedGroup 6 0x3c3a0ddc02f00721c04856866301120e745388a89155e063c1de87410b8a1d5445c882b0376078413b89a517462a020ddc039005e2abc3318a890e82005450880d315521db438585811562127c1c3827a81971c043318089073a032c54b818f1776304459288390b8a1d045c7875504ee06ec45740cb8e020054044839d06822fe45948bbf153616f41ea819107060fb460c864108de2e4c13b81e3148e21f49cc84e709aa302c5f68c03084a032a1c1c5bd15362efc59480150c760f9c13b81e3148e4b8c1e3887c86831c043318015070609dc0f18341150e2c5451a8bb5028215ec9b292e30c762edc1dc80c9265246421c1c5bf002a0f9c430876b0c76090c54e43418b7e0e743a08755116e21bc4578d49002a078c1a0838314364964064876b147e4b8c5244383832248141dc863b09b90d062df8a91141e15ec92091910ed6139c5498a9d059a2a3a13bd0ff0705090e3808663073a50143aa88af10260f049b2817381120e7413b40f1852e01cc01c90ad03260ca400a867301e21c043318089073a105c0b98a97031e2eec6088b250b8a1d0441c8755171e22bc3d581bb9a9206369e28a4282e70a5c01c86eb0e5e0ddc9d280150ce646043808193215a0bbc331808906824b342548b41031a462459a86b328be0ff465a81730255063634682430ce61c2c9828621031a18d435187dd027e199c06484d525de06ea1a0c701002a0e745438a9b15221dac2df8741153a1d548858cfb116e2a4c385886f09aa499c54a40f1a74a1c043318015011200bc37580f10ef21dcc5518ab5221650ec67d8aa70f561c2c26a8a1329522aaa078c02f0e020054044839d15122abc0c7876d0e8217145588755287633ec45b87ab0e1621145089293155103ae07880eb19d103e6077860280c3367407c8060830f061c7274329811201cc20c803903260ca41c483990b12525c1f4923e86530f1401c8193215a01cc14b8015011205640ee83290c9618ec4179497079a1bac0e585570b8e1442194c3c500e602240ac81dd007200543398297068242b410884a916821cc48e58fcf0b0a2cd41f4837302560ca41fe89fd05520c9c19d8fc0879b192c8d740cd819a18221e2c039032601cc1ccc089083200541cc864b0c76525c1f3835f0ab10e6604483ed0652057e1e684dd02be0ef40178a7483af075c30443418c520d0477683251df90d0619187868653117c2264305832a53742b783291fe2166c31a868485fb13741e642d98112290c60893b5180d0a469a38efe82b305649b88ec484f3160c41142559ffe4c6a105c55323021cc20cdc17f281a265a07fc5890f8102e62748be8811b06540cd403980723a6c03980150ed21c749b583850b962bac046859b05021ab4290836d0346152201cc0b9070e1da4255861f23021c7400a80391d0e1bdc1058f190ec500e614b8073007202e41c3876909560e14397861f23021c742eb87d50422005421482730cd603fc12a848b04720ecc2b5871d002a08e431b876f09b21b0c1484255888a15bc032823881ff1cbc38e85d701fe111456f40ff802a03fc29a817d913617e207fc0150bf6172c38e81af11ca15fc0be8acf033603fc11583e710c21d9c2f98279049f427c1fc85008417175c2fb86f704a902e61c387690e3a1cc42c491cb105e00e41bb8073052e022428980b9032a093c105800d02fe0c1458785bb028604b44798c3513fa4a5423183110b96066a127c30b034a00e4039808907e21da438e91cb105e1cc42b8858905fa43dc18581a50a261f5414b8341001a0b641274341842201cc044877b199620f44d084cf05f6139c3838f5f1b824bec79b42fd8a2602241a892dd161e1dd4136c5bb148e2fb427980b681731da404483e710c24b7c05c4255857219e2127c6d51ee5082e10586990daa3be4878833b1fbd082e36d86d70a7a0f12069c089073a1c142e18254807301cc044803927a61da423484ab19860e1c2ad85850a1e2bd418683e710c202e622f826d089902de9208d810b2500e600a808909060a1c1c284990faa1da432183870a26034c2cd8745016e0bec182803905b21cdc5df4039842201cc14b808900723efc8398325083e41ec2928e868073022417e82fb03d601cc14b824f1fbe3f6c6ea86bf080e00e404e80b91fc61e9431b878504163ec2127c29701120c941a0809d0f064bec3d085e10fee093a1a0ce171c1e3a1c292841e816f126c24a8769002a0a1c1c28643070e034c2d68601090608440398297016e42dc8358e071fa6184c97d40b7802a0a1c3b483850c860e1c069873d0a261f5424a849b09320ddc108866301120e7405b851d11ca14dc3008125034a1c041a087fb0ffe201445a8399062200741f3886106a60a9c8404399873a0b5c16d8c15001a16fc3aa40b7870e144c1c58015070a0a1c32187690faa125424d849909a20ddc03980890bc60f3c06985ad0e8a180405b82ad07323a1c259845f0eba448a259c7010676117c3ae8ff2816f084403980b71f81034e2eb876307ce06541b280d2873302241ce851305f61f5415382a906a6201c3fe834110161e4c437881505560ab439e83990b2216542598605001a49040bf460581120b6c16c83111a121b1a2f1c7d5060a0b645428350816f0e1c3b485d70faa120c1088089000a180405b85e3034a036c3a28e871ed1) (ReplayFast.packedGroup 6 0x16c11f40d5a30201d401c801501aa03ec0338065043a188437a872f0add03ee00780750072064c8568211052e03ec0558103002a0d7c31d4103802a0092055c1a529f2087c2fb86371d0e02ac37540fb80ea040c07d835f07d1040e01c82ef1fe103ee03a80d52302003c00a80fb034a20dc0ea80db02aa029410f85f90bee3a1a07dc00f034a057c7cf40d58bb2175c9b3933f19bd02a68718325216501d603a800f007242b41088297011202a485b8e1320ee0c9487880e121c2187424492fa815301d40078039215a0224054904b1bde0c9483380e1019a4172054c075001e00e40c990ad0d6a084404480a901ee033406a82a705d21fc43f68abb0fee095206ad085064a1192066c0f7091214e40fd40cb8196003a054c00f0422380415380ca80eb003c01c8211052e01d47098def0152032e06580fa80eb00e435a8211052e0334872903f20ee1b7404e90ef057e18c432781e916821fac3ab8074819b003c01c8211019a035405480fb8072064c0398297002a2d0411b83870049035601c81930d6a084400a9061205e1b7404e9065055a193c0038b410fd619e43ab88210c561a6a066c03904220334830902f0dba419415680ca819b00e410880a9019702845a040a9854e0acc85386dd2151028601c80150ce642b41088297034a02842fb86a10dd602ac74382b6814300e40d581a3002a064c339820b0bb242b417786210b3619e42fe827301b64e4495b865515e2004409e400f8072064c35a8073052e005404483292302032c33980a91d0e17dc37b80a10c764fa43b0835b131e003c06a80cd01fe040c0988de501f63c9a098cedf0646412207fcddf1f72407c9798e6503963d02066c0d5007242b40548073002a19cc05083291d0e1bdc3b082972302032c2fb8211032618ec1ad898f001e08e401d86b5011203fc09880cd1bba3744308838d1b1a072c6dd40cd819a3edc9798e6303963cfa066c44f019904c66d3813120363eec6f0809d09120a9c07b825881ff01cc01c90ad0152005433980a106523a1c37b8761052e460406585f706b6263c00782390076369c35a808901fe06349238db8831b184c8bf87d910c618fc322862f089e37b207fc08900721ad405083292302032c00a867301523a1c2fb829700e6084437b876106b6263c00780d5215a08e401d8da70716065445e80f701fe06bc0eb8995031a379477f87d723e602c404e8f4a831b04c41538ee10646412a07fc0d500e600e485680a9002a19cc05083291d0e1bdc3b082972302032c2fb821103260d6c4c7800f047200ec6d3838b032a0bbc2fe85d9011206a40ee85b7132a195404c80b10f4a2aec0fd8eff1e4a0c8c12140d5807242b40548073002a19cc05083291d0e1bdc3b082972302032c2fb81930c760d6c4c7800f047200ec9f486b5011212f412781cb04c603540c68de501fd098e7ed8fdf1baa106c72d424f852e01cc194803901523a1c37b80150ce602849f490ad0ec2460406585f706b6263c0078239007636fa0c6cdad02930c8c70340ff9df20c8c85b40d5a0660c8c76d40cd8c2227ba050c0cb032a0ca401c80a91d0e1bdc00a8673117a17648c08701215a01cc14b8663011212a459a85c101aa03fc43b9287018e04ac2948855108608fc03480a1082e0ff40d485b708e6123c175869f0811028606680a081ab0a5c039821100720bbc85683292302032c00a867301523a1c2fb818d166a2d0425486b501121cbc0078239007603540a48edb1b5a054e6f28ef8829305247708edd1b523bfc208950a82930a9c6d58de50261035659a8b410bb20224191812d01aa49dc35986eb0a1a11842b7814902aa32d40a983e903760b5c8584243a08e42cc153908281ab031c91880d5208e0a9c859418d8bb2090c007818c8487022443b80c704c63b447f683191ff5003e00a872f070e087c007801900ce1a0a0c6cb41046e1cbc1218fbf1f620aec15f82bd1fb23f8c0c68e5a84872d0439780f11f5e0aa415582ad1f6a39647de818d87d20d8443c86b281e32d0415782a71f8e549c1f440a9852e00e417790ad03260ca48c080cb002a1c2c31080f10bb217240ca80a9031a1b7467d86a30c6e3fc49c883e9007242b4108829709522d040dd824f0486183c16b839b0ef21dcc1da4243820e279a0c6c0cb00724b6c9bd85c9052e0bbc85681930652460400a870b0c4203c431585810bb21ad410880730dd60e4c11c83b30392071c31d8b411a7606340ddc1bb048609de5c983c1171d090e1e783dd178106ee1e18bb0831b0b1415a8c8b14d503c62c085d9002a05540a383b7241218d437580a90a21032e01c80f10652064c8568073052e005433981bb0dba032c9d2834127d20bf42688089073a19042548b41031a30445df8a9b183216f443e846f148e09dc5c9418d968213443808663073a50142e28755115e3524409934d031a1dac1218bc10f5621f465a418d977605cc5c787ab031906ee01c80150ce603c4194802f04f62abc0dd93a527d246ea13dc0f109a20ca43bc827a86834e947be427b805e00e400a86730e02022490a8a1329521dcc5558ab50b02549c13d40f1865200e40c990ad00e60a5c00a80890ce603c4065802f03761de45518a8b0682078413b89a707ce2a0c277918a868300bc00a808903c61dcc55a863b25c60f9c55384d5070e)) (q (ReplayFast.packedGroup 6 0x401c8005032645240508001852e01cc001800500b600e400a8003000218dc03986dd05de1acc007800503260a5c10f823f08fa010439c835510ee156c92787e715ea0fb2000c039011201cc0028211000212c407d8003001e0a5c0184001800a000c000800f007201cc14b8089007e3fcc800831b205203ec018c7af0e721bac2988030807f01dc1568b40800b000c0008073000a00fc2ec85d726ce4cfc654400580ee000c000800f00721ad41088073002a1484002826718da31dc31080f30c6e4c7c656403f80ee000c000800f007242b41088073007e0384397822b07160e1c03380b50c6e535c05584cc816b0054310821f04e648a2055cb4102560ab4812901d08a634d2033c003001e00e40c990ad05de084414b8015014204c426c821d015500fe03b8001001e00e40c9821100e6005401f87570c9606947998f431b7602d47a3403f807200543398003001e42b417782970cc63f3c1c58ff523961cc401f8585043e068c0d580670bee18dc3a485b706e61bac23984d107c5028600186370072003c0c980150262192a03bc297000201cc00781a51e69000e0018039002a19cc03b8155070e0dc203bc003070e000c9e5836b24220fb2003c073052e08da001c29700e6003c01c8193002a001c001855b0b1216142c082392836019c03ac64b0ab1019e01c90ad0326003c24e800100e60fa44a2815f0152404a003c29700e6001c3978236800f003c01c8193002a001c31d80a107cd001e1f48001042201cc14b80cb03763ed40788fd8800700e400a86730e6100060398297000e08e4001838b000e000c0008075001e00e435a8089007e184c1c3821f0c56322c31f88830fa24c6c0ea403f83260bbc00a806700ca48a410e862115d2169c1db4007800608ac001800f02f2010401f807500721ad4108808900ee034419280d5000e18bc6f28e1f1bee193c10487c3089234a46ca4007a09a40ac0038de681ab01dc000800f007242b400a86dd01aa379c82480cd0ce6472c9de904681ab01dc1088101020637da068c07500ee003c0008039032642b435a821101a21b7406a81011c0a040e15380ca820301d401c86b51bc9035603b8001001e00e485680151be6418c066867323964ef482f40d181a240c46f99069000f02740038efe81a3184c06881fb263638e4702849d08920822068c62f26d101de00080750c26084414b808900ee0354192907b1c2e43d4068904281ab184c81990bb1c0e41ac068c0d10f9e4c6a01fc03f00ee0352054c039215a00540638673239501de000800f0072064c8568297002a022432584a90ce6472c39893bd0b0a01dc05440d5807e000c00080750c26003c01c8193215a1ad414b80150202143424e80d50fb2218c33991cb07160e1c31f8103245218ac10f410187c200e2058c5d9028d00fe00781a50162000c01c8297007e043408886dd04562504065403f80720054339800100ea472c00780030e6205ec91492990ab6069405881930d6a0a5c044803f022a1b7428280e3020219e43158c8b03ab33dc1928cea82030e1c4a2403f80720054339800100ea472c00780030e62156c85693bd0162064c35a82970112040437584b7070e08ac32583e9128a21840c6803f1c6502c603a80e50002184c0078211006e4c6c3eb91f30162027404481a500573d7c1928f6880071ccc000c0010072003c85680e100ea184c14b800301aa1f64431803905de1ad414b863f0c5618b409881d519a6175435940038002003c01c90ad01c201d430986b50422075c015862b0c6e18fc44088830fee1f4498d917f1bfa000c71b402b83ae000401c80fb00ea003c14b80150c421c2c098802b0dd600c60078039032642b41778073052e48549149299034606ac10f83872a5208fc26d88ad0a0a1952015c13100720054310870b0dee03ec85680e12302184c17782970dba1acc2ea81d5242a220c91487d1034a068c0d5821f263600c48bf93912a5233bc0158111012d04c601c80150c421c2c37b80fb215a175c88592150261001e40f800683af07ec3ec88630002003c03a86130072005435a863f0c5618843228449215a1c2c0ea85d7018d075601c80150c421c2c07d8073052e485491481d71fc2087a000c073052e08dc007807300ea0a5c11c8179042200e485680e10002184c35a838703aa075a000c6131102220c37987d103f64c6c8bf80d51bda37f4000862f0425075e8c08039215a1ad414b80150c7e191431584490c421bdc385941b034a036c09885050222130c37541d58bb2175c1f7933f190237946594131a3023a1c94c86f70caa036a081c6b50c7e1914316862f208240ec36e844f207903560fd931b1c1d01d603a80390d6a084414b808901aa04c40818325215643c4720913d03aa45dc36e917d263e03cc1158d8683ab01d406a808902060c94720829721e20844855800f007242b435a801501ee033498f917122fa4ef431b82730c41040e06a800f0072064c8568211052e005488f8e1d216e421430d8037013a45fc3e787f7000e447436e8103093a19cc6c24131862e0cc488f40d5801e00e48568211052e022407080d502620c5c70e9115216e4214081809d03f61b743e79251223904c686291331c4642340fd809d019a1f3c89a87f70dba001c89d4103a22e387488a80cd216d03ee00a867280b7) (q (ReplayFast.packedGroup 6 0x37020acc159011104ce099858900fd01de03b8903134d0546268805723360e3a07ec0470359007e07e801f01122d740be8a230af6067453b819502f21c740c6886b0f7e07445aa806f02a22d64352910b03f21d9c2d08b47028605a40b18377024a17a40d881cb1cc1054600f817d144603f40e88b5500de2d7427a8179031a21cc3d888670e122d842df8151018635f426f91251066103c1698b5708e6172c85684a683a305e40c688670e12007c0ce8a7702fa288c5ae815101fa0b345ac84e3018607442a68143096a2d1c3468ad083a3007c0ce8a7702f22d745b0808900661d3c0a880fd059a2d6406184e30e3a21dc1bb8585031a21ac3df88691082219c38485bf032a05f4511857b02d20594034812526162d5c23a81471752103c96841c186ee125a0cec01f16ba524c00f817d144605440c688671a924f145a7418d803e2d745b085bf02fa288c07e887124822d5427182cd16b105f690b8179803e54fa07ec01f16c205e453b80fd01120054078813116fa2d740198b5b16ae05f45b14179803e2d7407e801502f22d6428280cb292505e600f8b61031a05e45ab418d803e022401980fd0a16172c5a783a908f105e600f8b5d16c20224019875101fa005426a818d16b60204511817902a1063600f8b5d16c6063407e414789aa48aa07ec9c5003f03f400f951681fb32dc00fc01f16ee007c04486b716a1007e3bc80fd16fa06740e08089003e075407f8365158207440a88377032a00544e58a2b169a051c2bd814303ae5454920929510ce21ac5b387090f7e20bc16692890e1e2dbc09285f701864c2c33c841316d5075e5be8a2b0e3a06542eb8089002a17248e58273003633ec14091af0dce16c433d92e1252a2d9c1ec8b31060607249d641d581121de431c8b5283a3022400a863b006603fc1d783a116a507061c3819d8ef203f400f843b16fa28ac00f89cb028e2d4c5a6837d07760704898819d0dc243040a841c196fa28ac00f89cb02a20b5c0ce868d0d4a1d7c5b788f510ee2d9a0cecb7d145615ec00f89cb028e06746c1926716d62dcc4529148833b007c4e5815105ae2df45158b5307760df40448873105610141d080ff2291007e044801501fa03c400f80fd011204c47cd40cf83ba46b200fc089006618cc3bc80fd03ba033c5a98b6f0742135428f801f1ee106365be8089006605f62e08151002a288c5b0871d02222d6426a817914ee07745a783a90a3e19bc07c8b5482f321f45a74151961207dc5834131832a2bda07ec77914f603f40988b6e828f06742778b6a826300541668b6716a615e408889cb019613f45b58ad71619032e88585b10d4a1b9406584c68223442c2d886a50a0a518c37280cb808a032a07ec08902222dac2e58b0d01fa272c2858b530c7211e207ec3c90192138c16b932b14ce1eb407e8b7316ce01a4089411182222c3208fc50d0dd5044623a84d50792032402d81c115c61534a47401b8e8e006a081c26925f504062f683fa81ff2b0410140fba602098207cc2f5081903de2bb859281e307742b440ebaa5a0002071c6fd250102162e4850880f70784042807b091606ca06ac1f30df20a02068c6af057103360f7821a81971a4c34240b58b0e3aec15240ab802a0654a7b92990d0102a6210817d0afd01de0728a73120631fa030c58d0f1a17fa004c061001201dc0758d00814b342c67c85271a0d018607c8060814322b40da409f9df2344c0058ef480ef01dc4e1800880fb4deca514077938601f2039c6f52429019e25c865a80b7352443387cb109646442a088ec8073190465140318eea2a6a00dc5d7235246ba003c50f0f6d000e35893e08003001c02d803905de000401886f9002a064c001863b0e9218842a88581230242b41088073052e1724a6591e302be006c0108151090248244e480e3192a32fc64d8c811952337c668809f01d200d4148405b800210d4018403f870e31aa01dd33f194100c63998007002a00e40c980030c76057c00090ad0d6a0844039829701120e1c1858bef09d608e401d8da700b60014033803109ee139449a8b40806300fc0184067852e01cc01c86b50006001c00a81930c76057c000838717de001404482110616016c856823909d600ec08f89ff0bee19cc11a82ef0d6653a45a080a9054e416a01fc0f7263e00fa02dcee721460cec7e3403fa2ce033480b40319c6a06346ed40078bb2000c0008039032600540ca800f231a53740d4863b000208d401c90ad05de0a5c00393910b6e029432a84bb0dd5001600290d8801f055408f40078dfa1d22002ce0d1fb2379481c400380e60a5c0008f6f0472000c00a803903260bbc2e880051df61bf49f4835907ce047c18592b50df217dca6d85d7215a1ad404485fd256e06a40e894d3286a024c00383ff01fe1a62003c03900020014a6d82ef1df61bf400185d7215a4adc0d480130df20d642759451002a064c2e893e9061601cc14b80891b7e001c0078369021e139c26a8779184d003ea5f8dc9019a3e9c19d8ebe800f0a5c00180150072064c17785d10002001477d86fd27d242b4a6d80130df20d6427594510bae4adc0d480731b7e0c2c0448007001e52fc6e4812d019a3afa007c369001e3132003c00714a5003e2698c2a800f293c2698a4a800b00047b78006800701cc00083e906b20a5c1b182368003) (ReplayFast.packedGroup 6 0x2c3c60187350be5023604681e1153604ee523887d1651015e003877b0eea2efc129802723be1d142d8871d0ede175c0bd862507ea166c2f9870f0faa18d462b8535084247843ee8bed002e04fc2ef400f8c4a1c3a003c71d000e1cc42c4800e800f009c09d800723be0fd42d8817b040e094c3a285b50b5a168438e876f0bae1cbc31285f30e1e1f5492185350842478409f801704c5003e013813b000e477c1fa820706ee1dbc38e91cb105e1cc42ad800f161608641c38350801f0c4428b84bf29ba086414b82d900de2fa2003c207027654b401391df0e8a1cf438e800f000e472c4178731036a156c41b8b0b29aa0e3c4ff8089077e0a4c02b90eb0d2e3bda02bc29302f20222007c02723f248fc96f851304322eec6088a9705761e2c1e89110800f081c39784630276022412991df0e8a16d42d685a10e3a1dbc2eb800701c218942cd85f30e1e1f5431a9243027e0d740078057002e086429181bf17762b5454b40578e5e0c4428a805705b630a403882330979003e09f80890b42512c3a9850f04c61fe460993a505ca049c04381c70622039c0cd8e6506463a3a003c2070e5e118c09d8253004e477c3a285b50b421c743b785d7001e1cd49bc85f10be6069431a821f0ea6001a131c219037e2eec54b835717d1087ea6b846701261452007c2070e5e04eca9691df0e8a1cf42d685a10e3a1dbc2eb94a305be06d410f8311001e23ac1c3808906a24b7c28980a105c60eec11982fb2161087e0da825303ba02344488c7325924a643048542801f022428c838f043e003c0aa83510a26462c050421f84c615ba103c13b0112009c8ef87450b621cf438e910906aa1ccc39c919729461c3c2ad862502f6118c0da8837161614641c78f290d9238ec246916c836b086414b8c11180e1e2c069413b8066062405880b3182102c61cf80a0808302841cf8260804f081c000803300820a64050839f04c2081c000803300820a64050839f0746009a050c83d1b9501068ef8745040e0a641298001006616d42d080410c460a540da859b098a1f540228aeb053e0e1c0598513177e0f3c17d90b10dae443a020c71d0ede477c3a282070532094c2da85a1000201040d981b505ee0a2c01985b10b5a175c022829f016602c418881e3148e028439a85810276166c31a8332814313147439229105e02840ea806f043d0bde0bb83548163081c8f88041a3be16d42d08207000206d40d98041019e0784058418b958a2c3a058d1df0e8a081c14c800100661c742628045053e02cc6088bbf1536291c0588377189605ba058c57b032204940c583d5165101063b7820700020c5499691df0b6a16840da81b30e8a0a6412980330b5a1c742eb83110082330c143866b0be618d43ea85170922161426282c10162144c022829f023702cc6088bbf18ae0bec1e780c31d1902ce1d38736808b2ef460a83a704c101063b7932d23be1d1414c82530b6201148cf8040808b132402285f280830a6412991df0b6a16c438e8239192601040f194dd0cfa156c08d80b3285a331214cc20723be1d143b7801505ed081ea9680330412477ca96876f0cb2081c14c42f78d4218820f4c1e9169e0ea45b0429f96c21dd45ae42998e3a097498785890ede477c32c85a10e6a0a7c2da85b1271206d414c929905ee042ca9d4327864e35d422a9164864f114432b42b9857228f2192c70b15e50c765f3812d14750c5e75e8f8306323de2029c86107ce3e7c7b68f631ea63e840298d2486073cc47a683251eb50bf67a18f451e62393c30686cd07190bae0448417065e048498240e3846a038a174c02f15510b9e7d68dcd1e8a37947ab42d39f5613ec7a0415189a2128c0a8416382c603d468f8d1b064a34aa166cd891b460c9c6ca4107820e2fd20cdce4d01ce36da0bcc16902f21c14796812d143e066a162c201121d0aee3bf808885730da44558bf884fb0d3413e800c856f160431a859685672ffc13e84b4855f0b9c12d40b989da02e2156cdc11a3e039c72941e5854e079201cc0bb07d600e2154c16301110a5e521802f14210a4651b8a43077a28720efd3f503bd09ee0d481cc84df02240af83ed1e7901e603c8d0f1abe0cec68a426787ca099a134d1c303f9099e0aa837484c72d24a6e417b8b96129a023c04723961cc40bd813c84c3007c13742598b923a6212bc5bb0ae602dc5234255825a0632082c1050f71093e2d59475230251da0bec9e7005e05f2121c5890716527a11bc14315b108a686483212161087e10f8d311a6e0c84697421f843e357c19b8d5a843f0c741928d7281c7038c2db421b93a6273410d818d13ca23cc1d389df0b02279c38e88c1062200cc39a94972a5a00043858ac1043b33ec373421ba42e279a109c8f313bd08460448c071156290a105c089073a0dfc096833c8413007c101c3ab03d107ee5ed877317c103162b680c515c907e66058bbf04522a6a0fbccf50e1d07ce36486bf0ab907be5dc8bbf24e62dfa0f4c3b10749075e116873883630eb40d841d583aa2fb41d38bb283ab0eb41cf8bc283a31ab433c41b1873e28e207dc0fb0cba1944130417d82fa26a20cec17d141906364cf8c05132d008e2c08167004505f60be8773138105f63ab89e680a70a9c029929e82f3277c2a28257181105a6a1489e529ea305204ec09d0ba5058e6e78dbb064a))))) (q (q (q (ReplayFast.packedGroup 6 0xab40388f311e863ccc6dd862f260501c61918d0d1d6a09ac759402787d6009a026d161043501066d48dd10646379a01cc705182100a6909838b009a54b40209221002a022c2458095071616243e0824300520a4c038862723f2052c2b2871d07d64dec2cb93a92972001a014c03900e600a201cc38b0b1201043e08089050647e438e94cb007100a6000804124420054045848b04860e2c2c4807f024600a40fe825105021c348fc834a80ff47e4186404187161624020807f0272324c38d82430716023ca519212811f1c84a67407f871604e40d181ab0b120314141855f0aca1c740a5807f27ca16da03fc139026e031404a838b0e662b9c0d58015034a04cc2c4828302963a6c91785ed0e3a023c03f847f0a2241143728768818b0e2c026c5890083031490a4027817604d40be40078ed2001690b91df0e3a001c02080150c761cd4a9680270ede0014026851f0dda491414d85f5274a00640848239113e08fa064c5dd10ce21a4384864701a60ae448692bb163a032454740d3976e2a4c51f887d164102466018bf9182224345f64083805e1de40df818f153e08ec554406d805e37d414b404daa5a2b048ef871d002a18ec39a952d0b6216b43b785d71c3205ec21586250f1a1ccc637873103fa0a6c2fa855b265a4e9400c8285058100168ef871d000e010400a863b0e6a54b4013876f05e620bc2c286270c4a0014235846d25a21b8421f81fd05364cb49d2804d050a078a002c007008254b4560871d000e477c0208015232e16142eb85ad045601a431d8745105e189c1bb85b12a5a1684360802705e61cd4044876f0d4a1ad437681fd0bea1344230932d061215bca93813f000a01b41a8825f0bce28d450d83cf145901b6036825f0ef2179c0418a3280db10c41488b17276a2e92002d52d011200140368091015e034c16b89cf13aa084c50340d3967e4ed459b40afa3320632048c25f0ef2179c046c18d05ae2882036c08906a2086c12f85e7146a286c51f8a2d0186482a020c76f000e009c0208057158203ea02bc1ed01fe18ea020c0330412001e003800d00ae05e45878041177a3054036828d25be144c13082fb247e1c1488983d1153101b60038041182a2ef4006805702f22c3c0bf873304c20e1c47985128083001c0368219008101b6003806d00830104019406d800e003491f8ccb0ef2015c0bc8b0f0ae616ec01391df0b621dbc044808d025a077418880af016e499c56d878110d6103c04887bf02f6194c95f806908d601b2057c4d109de0fd4231405784a6001c006802723be1d142da85b10e7a16b42d0876f0d1a1c742eb80570e6a160488485f3248609841bb87d5015e02840588779077a00cc62b8219247e005c0aa8ccb062205a428980c304f21012057c13f04c200345de8c15008a30042df80af153206441ea80c10192278c0e1930702da05fc23a887d08c6134425240af801a30542df8c0104a648fc00b815502fe0c4413e8513018649041e7858310cd015e8ef8745000e0034587870f0e02001c006802723be16c4312826100ae02c43bc8033043205ec91f84631996133ca54878109de31cc5054057800e098431291df0e02009c2d8873d0e3a2ef460a8045006605ec23180571532485400685bb0a3605fc45580d32952213c242923880af3054006923f02fe22ac479864724da21a463994e30621001e01391df0b621dbc00387750ef6015c057870101c22a6c91f8a4702362c3c09d8625053e05ec23184ed295104ee58787750e02094c3a285f318ae13840c58ac48237001c3bd877501c22a6c057805700662efc12991df0e8a16b42d0876f0cb21c742eb87350b02005c2f9829f0faa4654188830508e2055428982fb079e046c0e3892681c31dbc8ef874504a6001c3bd8775177e16d42d685a10d1a1c742eb819101c21cd42c085f30faa315c92183d509c2032409f92ef038503860038b0f015e1c0402b877b0eea477c0708bed232e0ddc09d8a4723ae062e09293f28277001c3ba877b161e03845f6838b232d038605780070e3a13cc90a87010ef61dd452394a9053d02be003877b0eea2efc8ef85b50e3a05e45878733105e1cc41bb8bed0b1213cc52380af153606440a081bd07a20e1c5c940af89e6156c2dd81d303b2077405e9267062221ac439929500de20ec3d884590dae51aa02bc0070ef61dd45df802723be16c402b80e108c605ec20783f509a202bc54d813b274a04940bc8adb161d05e638e91ca827702240d28af3161e499c56d8867025a352452389ab059502be01380e108c6477c1fa84d10b6205ec20780570112001c3bd8775247e023452381a515e602bc58740e180ae0224003877b0eea2efc27680e1034a2bcc587813b153648fc5238257025a2e4c4fe952917d904ee93388671a9216f44d58b93051a291c43e87d481c3001c3bd8775177e015c0468a9b23be1d1427685a11af616f4044929b17260a3409d408d8e3a074c398405780ae023407081a5024a001c23184ed0e021dec3ba8253004e1f540c585bd177e477c3a2871d0ede1cd497e85f3148e21f454d80170a2a1eda046c00700ae118c27685bd0e0202243bd8775177e094c8ef87450b421c743b793a5011a0c440bc8a9b247e291ca549241161e219c39a87090be61f5426b8c5682f3094c346871d0faa2b5c1ea85730182) (ReplayFast.packedGroup 6 0xb3201dc1950a32145ca8985cb06da1ee42e340378e6654b401b8ac10075010606891ae807754b401b91f12a5a001c01b8041221a06a401d87690052000400a808903c61ebc1f294cb00aa465c3ae859b0c4a05447d28f0e80ab001c3b480290082078c1f294cb039200ec3d781a903421c742eb8089235e07c42d580d1112a12e4a7482d0808354b401b803b0ed21c740448417039a4e941758121299652dc8d781af29f20f2c2cf85cb0bd21ce48f894d51f52132201dd52d086a06940d181ab0ed2175c01b8015011200ec2f785f70a421bdc1c0867903ee07c406891f10972118c188899d007f13c4277800c807754b421a81a503561da401b8001011200ec3878625232e47c47d2947d05e100ee3b4871d0a621ce201bc00301d6243a01ac08902460dec09940278052290a001c035000e000c0148027077200d412080890a2600dc006817f161e04b401d8c1511e62ef201dc57b01120e7405082fb160250bc1ca4037806a0ee401380290006144c1208089073a00ec87b80a10eee1dec17d803714b900ee01a83b9004e00a40018513048202241ce8351161e1dd45238bbf05f600de1ca88170f7e03da010c513011208641a880210eea01cc0b781f88043086496e40038052009c01a876900424a640014021870e54b401a876907ca086401480270772083c00082890112008420c8ed514521c04368800d05c205fc604946117790086a9680350ed2175c1078235007600dc2d081a9235e1ac401081cc804700540d28022804f00d43b4952d007e1cec2e4851d006a0a2400a89b500820654568849301b20064008825101461d6c57885810e6a007439c859b004e025c115843d0d29010681383e6807f17642eb83ec8077029c15740378e76038c24985b70e8a0c2201ac0290e7654b4107803b0bae001401f875d0d62008405380d9253200d4a93838704f646c201ac03b007e1cec2eb80050eba1ac405380d92a5a0a2400086ed00524a6404c802100324cb435a820f0112085c44b8239006a00dc02089b5035237046d2832305f9010663a8c77064631f201bc0892a5a0a24000820f0d6a1cec01d8005007e4cb435880990bae1d7405380d900524a643768021042e006444b8239006a010406d83e701d226540b581dd026900d64af8055006e00d409b8e5a80ab36b40a48dd4806b00d401b8137194a3f4c7ef8fb1136a07ac08c862f0c1a01542e5863f049a22047ed84070ef904de19190331bca42da01bcedb02a63b1a01ac037006a3b1a020c03b007e1cec2eb80050eba1ac405380d92a5a0a2400086ed041e006444b82390042085c1f3802925324cb435a808901b60ac402080e9026e544c09ac135049a369a09bc029011206a40ee89b513be06340968c96826b0fdc3d28abb05fa0e4417340dbaa5a083c04480db136a06a40c340db990a32441918c88807f54b400082890dcd00eea96801700761cec06d83e9032a1764a96820f00020a247e78387007e197c4d781f10352038206dc03b032a54b45a080010512036c0dd815503b24cb437340db805200ec06d808902462cd4096813481b720dc2b080da826b54b41078001051236cc7908ef31d9e00dc1c887d723e61b9c1fb932d1c95036e0ca85d9027500ee014952d02461cec107828901120fb40af8137166a04b409f817d03c604d401d8c9f1d7a069c06d865f04dd04fe04480292a5a048c09b8b35025a057c1f6873b041e000414482f3243a031c09f842d085e00442fa413f99b63c7466e81a3027706ac94c8492826f54b400b4123996a3e047b240678b7615cc05b4059827a09240248906804f005c00082730e3a1cd4002802d003a009a016c0150439009e00b871d0b02000428e8311004e243c11c92c1235e0f9c18092ad03921c92013c3110b92005c38e87350b021cc413985d7002a147411183e7032a006c14080270be6490c0e481cf0e49009e1888001002a46bc34a85b1087a110428b84a50012118c8dc838f03961eda00ec3e703ba007200bc0010a3a00543b482730b02172400b873115e6159456081a30dda1b9c8d4834f0e92491445280d904d2019a00bc769158200043b480150e1a2d0481381bb29960fa42e480890dce005c396834f0346068418b401780021da400a8273204e0fa45a081bb002e1b9ca6585810a3a1ce401685a9034206640ca81970ade0c1c02c8b49021a009a016c5c90b021da400a802d034a3c0402fc563023500b638685c90052000400a8089260a530c03f87dd0bb2169466a8c9b03c6521c19182f30ff232a200bc0010ed209cc2e4851d0ace2b04373801725023a6200bc76904e6000400a85670ada160439c8029204e2b0437380590dda15ac5a081bb07d2172428e81fd058a088c016805f0916005c8d486890e9212b2016cd3900021bb435a8015005a112409b812302ba4e8c8d0847b0a2104de2e4850b021a0694a254133976209da016c60f056a191444187a3005a0a9c1588e76805b37ac0168e6c8247078c01340178b9216040148001002a005c179850b2546512a02ccac10b921604000851d002a08c44548059091646a43a48259121d046e31a85f081c31b9c0aa91b525d61aca069c261018b0a7c3bd8188812b4eb42fc81ac811f06b499981b2805700ac799408b8112173c1f88387061501fe2b182b680e701b45234071830e)) (q (ReplayFast.packedGroup 6 0x185c2c0807d0a561bdc2db8473097200f459a8005020a021c03c803901161de452b8071166d022e0d28029166a001408280390112296459d8071825201c2043cc0b180e2ff45f385bf082901e659a808906f20dfc03687df145d00f601d86e70dda06a40d0800b002a00ac3998627069e1ce42aa952d28ea069430b807d0dee16dc25c84730a56160443b870100521a3426886b5011201e401e8ac5010e0dfc0368e030fbe048a043cbe918222ffc108843927ed00f60448319025a04bc01e84031476009c47c8a3e807b00ec00190b91c0e42cc01e906a80f300ec37386ed03520684005801500561ccc313834f0e721554a969475034a185c03e86f70b6e12e42fb91a90b0200a435a80890d6600140828039025a04bc0388a2114361de450e4071834a00e401d800300f201c47048df90556365a03cc03b0006422c86182ab1d2901c6014803b00060224038906d1ce6423c84680e9013601540848d4480e300ec0158c9d044a00f46b290c722723a5c0798442807b12348f386150c9a19b201cc03b00063bbc7728f0d1b5e3c4472382ab0409002e014803b0dce1a34376952d005602241bb800b0246005c59a812d0aee00f4038878d025600e4254850b09fa05ec9ad847300de05849da82d90f7616746014039805607d4044839d274e27f401c40718052048c59a8577011204b41bb802b03ea0e742838ebb09524e9c3808c6f010d00f6005952d002e2cd4014812306ee00ec376802b005e30fc038803d0e0231bc03c85071d76021e118890680f354b400b8b35011200ec376803d0e0a04b4373868d09a200ac3c6812b15f201bc254816109fa05ec3dd87bf08e61c2443592672726315201ec577011204b401581f5073a0d149d388010952092c283865300de04aa005c377005200ec373868d0dda13440d481a1034a00ac0fa801501120e742eb86a10d3a1a94002875d02b60ee4111810500161c04118862701aa51d42db8473007a504c28381e31d76099c483843700f2021c04594a9025a15dc9d38b99178e23cc622408b873a025c44687790119021e044853b24ce52a44338a3d142a28fa03cc39d06d2277c0398079234e14ec5208bfd2892538a01ec1a90342175c01d86e7000a1d74005802b0c4e51d42db84730d3a1a8406a872f04621c043768029020a088c1dc8015034a056c3af86a506ee1a3426886b5073a021c241850b03c6099c0e4856f086e00f44ef807300f2469c605853b14822e344dc8be680f300ac0fa8089073a208c41287090ffa12bc19f8b9d05f62f2a01ec02903c6099c015878d034a00ec001808900f2022c3bc8097025a49cc9da809f007a273a04bc03b011206340578a371462287452982fb018639f2045c0890a762b1493394a9063a219c2ce8a3e80f300a40448079148e52a429d4079800a0ee401481a500060224045808d295204b403c8a06811700a401d8089073a027c446812d14b9021e01d86e7000a1a94376851103ba254a005c387001501fe0448369031e16ec064802f059d002e01d86e7000a1d7c398857100561a840d48015034a06842eb815b105e1e34a9686ed0052041411183770d1a134435a81f5000602241ce83e7046249140ee864b1c320be4241800b067a027c400886f049601e40c689df1602499c4e74079807a1304671403d81e601fa005c0290d6a00ec001808900aa00f403c90e31ab2002c878407980f201fc67b407981e603a4685403d8d6a000c03c803d01e603a467f8cfd014a0a9c039403d8d6a000c03f8ce704e233bc326874b007a19a203fc0ed1b1e36446cd81e51b3d01e601d80791c26383c0058ce880f300ec00180791a8602746a9407981ce3a140058e8880e72c8c59d8779166d00ee015952d052500ae001952d0002243c015952d007501c60ee935a80ab09544ef403b95821da201bc90d17f900aea968003000207f4015952d158100aea96803700561cbc00080050e3a175c00a8233044e0e1c8f883e7032a015428e870d0e16172400d828100e2016403981a5072e00ea039c71d006e1cbc0ca85c90a3a006c00a870d0e160a042eb800500e201641888811000200a4001808925b61ee40e487dd00e601fc231838f024e021c05680e70a0501c628e83d929ae072429a92da80b3147400180150a32145c214931108821a0a02ac037000a0e1c1f381950bae015402c85190a2e172c23b824f28fa16dc312925e80b3065401b800506221cbc38e85d700b2535c47585cb049e14fc0204059806e2044397802900060224312845d06ca15bc0a781c9039e0164038896080ab00dc0028387135e0f9c397801500aa30a42358835087a18940e84055832a00dc002831110221cbc014808900aa06940d487b9039201cc231838f2462049c03c808680e71c742eb922307ea093c92191ae80ab00ec1cb9513246100ee2518463071e1eda015c037000a1c740018089007606941198227070e47c4398882f1fea0c2c1f383110faa058c8da82a9060600ac15f808b002a14641b784830ab2182c0818f468077000401b80050e3a00a400a808915e608cc113838723e231bc398882f07ce0c442a981950076015418694db0bde17dc37e8013086615640688463071e021c039910d05a501ce0cd807300f3039c756848d1d5501ce6ef833b1c7d01560448079077e056407a80ef0f72) (q (ReplayFast.packedGroup 6 0x43194085800209fa041c0011add0206000808080ff0004189407d800203c203cc00109fd01ce000808480e30004243406d800203fa035c0010d75019600086a680b300041324055800219ea029c001054900f600093f2807700042be403980024e2201bc001062900d60008f76806700042ba403180020a8a017c001035900b623d93fc80570004015841d1e2900ae0158ecf063e3faa015c335257100a6222856f00ca18f2013c00122a5008e0009471261500863a28722803b1b74a5d851080372eeca158bb4802f043c5f182dd17e9002e000801f040600ca001c0330003002c3b4800b005200141dc80030432005c54b8c1117761d0400e80010042144c15d8173286200d2000d52d001600143ea80030432005c5dd8c110e822a5c0c88029052e050400683b9000200ac00a9245070e54a45758be904c619e4035801a803b002ca9680030432005c5dd8c110e822a5c0c88029052e0504006800507720004015801501120ddc1bd8513248a54a45758be90cf21f54035826300370c4416a85f3070206d200bc00b2a5a000c10c800507721c7401485d7005600541ce8027005a005c00d8cd90a261f1c6a4864710ce1f5400e8377248a0804a948aeb0cf2008c55e858f0e8249041508c1480470ddc575800b002a022417c831b0632055c948848b161e17242f88648803b00141dc8003002e002c10c802d0052009c00d85130322022453e9027161d006e014800b0432009c00b802d01120d1c1bd82fb004200d493087fa802f002c10c803105c1000e00280290056002c0fa8089073a0f94289800300362c3c00e8027005a04b41bd82fb002e0cf200ec573001600ac0fa80890142332c17d812d10f6082a00dc003001600141f28513032a1c7401480890a3a172400e801b005e0284665837905f6008c4008034805f00a4044802700462004016837b05f600d2016c00b17a1009e0058c168047092c437800b0622172439a8581032a00a400a80890af6538c58088ef08c6049403481af064a15fc01c80590501000e00580050faa0f94289819507721c74014802b00060054044839d001a00b42c085c9003a4ba418882db005e009c5dd82bb06f600d43fd880510261c2445d8353072a152c15f82bd05664c4401183d6806b00ac0fa8089073a0cfc19e87010b3100be0058029005607d4044839d0142380c17d8405104a1ff490391ca805b002c0068513005607d40448351014243dc3bb82fb14ba082c00bc12d0aee20041258b008003002c01580010c460972005c0eb001654b401d802b00061bb43739245002e00dc016815f07da00bc38087331f9e08c41118052805f022459a8029024604b401787fb10023524422842711564a442c89205155d00be0448b350052048c096802b03ea0e741a1834505f20ddc01a924f029500b634684d1005200ac04480050e3a1a943ae83e7070e3f3ca9395290e0235342ad857106e2079c01680bd0a9e47448e082ff0b7200f402a80c9005e020c555405585d2301a01ec07f011200f40df829725762174949403d811252a403680c8805b134401d810d0e4a00f44ef8ac50289005ea96803b002e09cc0164037832a00aca96820100761b9c014800b0006005402a80050d3a1a943ae8071035e00dc2d18680806f0654015952d001600a4100803b0dce015434e86a5000a1d7403881af0b72544ca7c8167248a1bb42688015011202f401b82170c961c04039836900f201f43bc8a3d171223cc5da407d81122f1c52788f3173101e60448a51188a2e6c2678bf880e71a9434680290d6a01e403992bb108e1c243fe886700fa021c52c924118b901f601581f501120e745c68bb914820dec03e4087805607d4044839d0ef22f4c0438ba480f300a40448079011602343bc8a53173e23cc5e6408d947e2edc4798b8a811700a401581f501120e7411d92bb108e1ff43239293011628ec51a8a2d10ee0bec1bb833e811700ac0fa8089073a1de451b8a31010f380c03ec2fb067d01e601581f501120e7403c92bb108e1ff43239293258a28cc5238379067d01e60448c0314aa31542678ba0806f02f40ca802b2a5a002c014820100761b9c02a869d0d4a00143ae8071035e16e4a898ebb248a00b437794f907721a3437684d10d6a07d4044839d022e22f4a6982f91a9a1aaca0987330ae20ddc03c8037067a1fec4008709108a4aec03993a725161c1461340738bca31343bc8bfc806f1a3403e8073010e00dc2f2890d18b900de0458779006d022e01581f501120e745e98a57189a25d44b88ba5025248642c1884710921fec40a8809067e0e541a98703048a091c106408781120c746168779185501f6044812d00fa38c418e407d80fa29544868a5c80fb104404487051f4d01e60448369184201e40968f9680f300ac0fa8089073a0cf494287fb0e0a1c248c78c3c80e317640d5813d01564adc17f94d280ab06542ec952d005649141b2820100761b9c014800b00aa06ac09e80ab23524b2497583e90d660e1c5754055811200a40918b35025a2d04005802b2a263aec254805507d206ec9ce8f1c80ab002c01d83871f9e2bac08080e0807b00a401d808900aa47443924039805600ec07287b90011002e01d86e70d1a1bb426881a903420694a96802b0d6a0054044802900161ccc3139475069e1ce443b85550ae2) (ReplayFast.packedGroup 6 0xc59a812b0802031c19380230e9a45a2013d1f100fe04cc002802700fa0f9a013d1f1000e04cc97180050e3a485c001812500fe009c1f381dd013a027c03c80f90b4216e40369287235e1a7467d80d306164a6412d86ff0cc21c0405e852d109e1c2414e83a7075a2dfa013c027171900a61d68002804f2e9c1d18b80801f0eb41cf8bd5025a06c2003c007001b000c10180d2800f1da438e8007077200fc001800f001a3504399873106ee162404c819501a602c404281f9148d00360078769001a011c399400d824a003c3b4803f00520ddc0bb882f00e200b429b82c3250e00340138c151822291c5f686d524ce2b6c435845323f500b63b4800f105e00cc38e802c8067003c637402da39601240cf803f001e1da438e80070f1a10cc39885eb050e154c029910d00820fd42e380428053003c3994027800e0ee401f82c3001a30546088a4717da13cc562926710d620ec3df8add00de0c4404e8023815e2efa006c03f00061d443a6852d109e216438485330046078c68483f3158a00345f48a9717fe31043ea40238ed2001c01f809d07ca0c442a38513158a2fa411b8a42801f1da401f800f070a0a1c01191af0b6a00e403880850ed246bc01e81250b62094c33c871d2a361c042eb8007177e009c0168585232e0f6421e817100520d84951402d9536304460a8125007e172c38087690bae001c1dc8bed072e13cc2508ac5161e160409c8a4703c635dc68492ff02160ddc0b783670479009e6088c1504a61da433c951b0bae001c01f809d03b60724188804f0faa291c1ec8ac517da2c3c11083b70882315a011c0030192008c0428c108047008c3b480070eba00fc00782870b961c0438e85d70eea1dec0168a9b004e02740ca81c90622026427c812528ea2b141b68b0f0b02490a016c0230ef61dd43b48007007e003c14383b904a6000c0dc8bbf005a315c2f983e70e16034c161832d23f2015a016c77b0eea06e43b480070eba1a341dc80c1062200b452380b50fa900b601f85cb04a616240f0807b071601e40c040238006008c0648c14804700343bc80aa801f00fc2e587690e3a175c0038253001e46bc01180330a3a160445284290e1614d401685f302f616cc2f8811b2486527c341836107cd008e2e58099004616bc74c803100b2185c0eb4033801e46bc2e5803302f611dc1e581f680670e5c312870f05da33d2007c7450a7e00f429a800e8033028c86e4011802a00640089299006500fe2318045007e0c4402f80710156227405c405f81a6000c058804508c602ac9df9440808b01c400383b908c602b40428c11148e16f45df80450f8a2a6a022c0d3010a118c60885bd015a291c3b480450bae001c12983e5032a144c059805f293e029a02fc0b30ed2001c1f28513032a034c2318085182216f40568a47008a175c129805f00ca07749ec80a68167034c0428bbf0ed2001c1f2851305f602b40b78c110156011466291af0b621d1418680b300be019408281dd198102ce87d86b921f902be5238c111536064416440a7a48221ac3df857b016e2c0458781250b2d021605580af000501c6064800280cb1da40228cc50e3a000c03291af0e8a1ce4a9389ff0a26034c05880ab030602cc0eb8bbf014e0bec88b40658ed20114662871d08c601942f580d30e721cc4a93838b0e1a189c28980c5236603441418835010a47c41888071001a02ac4d0817f15f22c3a038c003016201c2062c065008a1da438e87310c4e331401840658ed2011466280cf006202b43b48045198a118c062802f00ca172494b87b6818b1da4003875d01a20114662808523e21c7414185d70006078c0e286b10e76004406c832b08d60314064c0b101a503163b48045198a118c05582c3018a4a1c064916e81a31da40228cc500a5033e3b48045198a1c740eb805906ca1da402280070eba175c12980cf0be609cc3b48045198a1c740eb84631d7603448b790e7010e02ac45980c481a3118c06890df091a3842068c0870da202aa067c65d03fe46cc2e482de8193001c1dc86c90cca30445df8a4717da499c433886b1a9220ec66c845b153601bc0ee8310818b4b0c3ba8fca808b118c06985810b0a000c058804501660754161808d182101c6161928700e102be05980c4815b485c3b440ab808a000a046c3fd067227f202fc0470e5e02b4587838b000602bc05880150156172438682730a3a023404a808f0be6017c62b408f8e3a175c014867880bf30542e4808f0a3a1c7400383b90faa02d40ca805f0d0502d62bd8a9b02825172057c3ad0eea0112056c38b008e16ec3808377011e149400383b9000608bc28994f90162011405981f8811f05fc3ba80579996291a023c0470e3a1cc42c491cb105e015a038c2c300e21dd49398a4280e309b46084057800e034c01a8359000602c402294db061a01c418582c30166004c2f785cb190e52fc6088a4728b20cdca544047845a1c740178047032e1cc42c491cb023a20bc001803900ae14641c780d31ef60c847d540578136023c2d091af0462077a000c00100ad02560008094811f000404740ab800206da053c00103e5029600080fa81470004114406180020182050c0010169027e00080ce813b0004098409b800203f203dc00100f50266000930a812f0004205408d80024eb2045c00108f102260008da0810f)))) (q (q (ReplayFast.packedGroup 5 0x549c90b8005002a175c00f800b00da18ec1b28cfb07ce1c2c001800f0036005c0048010802f073c0e5856f00c6037494c802e801300dc02c82310dba0022007c00300021c7439880150032002c0368cfb0e16549c31d83e70d42166c1b286a50d3a1c0490b80050bae007ca688e9904b6172c94c80890022003c00b853b004a52a451a83a7148d003e00783ad073e021c5e7828f1631004610d8011073e013200dc0010e3a1cc4a938021012d0066000871d0e62549c90b8005002a175c3b791af2a361b9c37583e70e8a1d1c9878e870502023c005807d0b62168402a80950f7207241ec801c802f041c27782c6800b007c5608203000500060028001003e000c008c3ad2831001600085850b02155c00f801124ca0012008c017000216142c0801f000a00042c0801f00220eac001400580060eb41cf800517a9005e00b80010b02007c00183ad073e2f5200bc0010b0a16242c0801f002e000c1d683ab00c2078c06f8077010e2b0472840178002161400f8003000b07541d6839f011a2f22000c00103d2000a000c001003200142e5808a800b00540008019019616140288004800316042c2801502220184000819305de006c36e80170009006e00a8557235e1a542d0809f019900062c2851f0b02018401d805300020ee437380150222007c2c085890b0a156c346932d29be024400181d5004a0e9c00d8022803300b43978031004e1b848d78745003100c60c986dd229100b600a85850b12155c38e801f0e662b040138193215a4fa436e82ef0c76166c34a85b1003a088c7b787b90069009e2c286e71c32029430b817b0e76016200cc58100da1c3a002c0050b022b0401840058b0a160428f80a1002a032c2c485710ab61c7400f8003000a075401283b900460f940ee809f29be022401381150b7201ac0928069248a00641188afb0e02198c01684110bb62fe44798a3c8047008c1d38bbb011a2ed2018c01f0aae15c42c48585000a00cc00a80cb00a200c41f280bf01be078c72b40318b0a007c2ab85710b12001401980150196000c375868d01220e9c0f78a34802306542c485530bae172c856808b0022124c02c80310dc2012c29f91ae80670ee400181d5075a0e7c0d8800f17aa2f6c2dd89fd179249940308bcf13ae4cac2718a8b016e0f945c2402d800600b41bc8087218500b6012852d10aa216442185330896290c51f8147147900965dc83a71815008600a836505ea4b8c38e9217004201f40124021802a1c3c2fb802103ba224401780f90136111c94c868280330c2c90a873323961cc4754823104461e3403a8ea900c23fd4185801f05ea251405d83eb0032) (ReplayFast.packedGroup 4 0xd24091400d801e139c27a84a9001a0042007c5790892005c5a08007001e048c00c800100e6004c0408011003604cc00a8a1714ce12a40058666803717241c4814d23aa547c1ef81748033003c0918b350b122d0490992152a4e1c042b68133158a04940c2892b00224f340ed8013987e4462007c5790892005c0018007001e0064037801100262cd400d800d0951006e046801e8027001c2c085c900fa549c00f800122320fbc0998015160204949bb9187001a512c3fc8013061e00aa007c579002e17345a080070f761efc6a4885310d6177400792670b22163c2c585bf09522cd428e8581114a549c2148001026630640a188b107ba1c541e9911910b61d6433385d900fa10dc34684fd0c0e035c3449182803315e4000801b166a16ec93388690c8e007400c812502c23fe4296401d966a499c43584490952031c0e084568037001c2c09527003e23bc0994019968216ec00c911910fa108a00cc1950131005e2658274802b0f6c9ab8b2a801b00342858006801b00348f8801500b2172c39d84a4802b003485680068003001c00080070006007c1cf83ad03f5004600b8011002a00a44e34015802a005e00489e68017002c33a40158ef20046004819c801f15e42de8d54801300040034005800e04ac000c0190d4a000438e87390e62)) (q (ReplayFast.packedGroup 2 0x12a42de84ef001e0dec9124013801a001433380132a5204ca009c011000e007c00680050b0a005c00a8b350b92004c091837b0286006425481130a0e108402e80a8803300442bd94e310d61efc0b281250105004e5a080c3001a0014039941d002612a402d925c802b00442718007003e00340028067001f) (q (ReplayFast.packedGroup 1 0x1c00f800118220e9c5dd4005800e0034002800b05ea504c08f850d0ca2024c10a400b80020044003800d000a161400f80130a5e01a4a9481330016) (ReplayFast.packedGroup 0 0x480050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32975 : (runProg 6 (evenMask 217) (s32975,get4 s32975 0) p32975).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [40] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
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
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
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
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h16 h64 h70 h78 h84 h87 h90 h93 h96 h112 h116 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32975 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3569,Z7450,(R u1 Z3 1)⟩,⟨(R u84 Z921 84),(R Z4889 u112 112),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u64 Z1640 64),(R Z5770 u96 96),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2517 113),(R (R Z6966 u70 70) u116 116),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z176,Z3793,Z7580,Z176⟩,⟨Z1113,(R Z5253 u112 112),Z1113,Z1113⟩,⟨Z1939,(R Z6072 u70 70),Z1939,Z1939⟩,⟨(R Z2781 u126 126),Z7109,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z386,(R (R Z4402 u87 87) u112 112),Z7697,Z386⟩,⟨Z1261,(R Z5502 u112 112),Z1261,Z1261⟩,⟨Z2081,Z6736,Z2081,Z2081⟩,⟨Z2946,Z7239,Z2946,Z2946⟩⟩,⟨⟨Z612,(R Z4695 u112 112),Z612,Z612⟩,⟨(R Z1434 u20 20),(R Z5657 u93 93),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6870,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3319,(R Z7353 u16 16),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3613,Z7475,(R u65 Z28 65)⟩,⟨(R u84 Z1016 84),(R (R Z4977 u87 87) u126 126),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1768,(R Z5794 u126 126),Z1768,Z1768⟩,⟨(R u113 Z2554 113),(R Z6992 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3843,(R Z7607 u116 116),(R u65 Z231 65)⟩,⟨(R Z1145 u70 70),(R Z5287 u112 112),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R Z1991 u70 70),(R Z6264 u16 16),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2818,(R Z7140 u116 116),Z2818,Z2818⟩⟩,⟨⟨(R u65 Z449 65),(R Z4496 u112 112),Z7727,(R u65 Z449 65)⟩,⟨Z1314,(R (R Z5544 u87 87) u96 96),Z1314,Z1314⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6769 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7268,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u78 Z700 78),Z4750,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1521,(R Z5691 u126 126),Z1521,Z1521⟩,⟨(R u109 Z2316 109),(R Z6898 u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3372,(R Z7373 u16 16),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3672,Z7509,(R u65 Z63 65)⟩,⟨Z1042,(R Z5015 u96 96),Z1042,Z1042⟩,⟨(R u107 Z1827 107),(R Z5826 u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2651 u20 20),(R (R Z7029 u70 70) u116 116),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z309,(R Z4010 u96 96),Z7644,Z309⟩,⟨Z1162,(R Z5430 u87 87),Z1162,Z1162⟩,⟨Z2035,Z6422,Z2035,Z2035⟩,⟨Z2846,(R Z7182 u16 16),Z2846,Z2846⟩⟩,⟨⟨(R u43 Z519 43),(R Z4564 u96 96),Z7770,(R u43 Z519 43)⟩,⟨Z1330,(R (R Z5580 u87 87) u112 112),Z1330,Z1330⟩,⟨(R u43 Z2212 43),Z6800,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u45 Z3115 45),(R Z7301 u16 16),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4825 u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1576,(R (R Z5716 u93 93) u96 96),Z1576,Z1576⟩,⟨(R u45 Z2334 45),(R (R Z6921 u16 16) u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3437,Z7412,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3735,(R Z7552 u116 116),(R u65 Z126 65)⟩,⟨Z1097,(R Z5052 u126 126),Z1097,Z1097⟩,⟨Z1870,(R Z5858 u126 126),Z1870,Z1870⟩,⟨(R u113 Z2726 113),Z7074,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4236 u112 112),(R Z7668 u116 116),(R Z351 u87 87)⟩,⟨Z1217,(R Z5467 u96 96),Z1217,Z1217⟩,⟨Z2057,(R Z6713 u70 70),Z2057,Z2057⟩,⟨Z2876,(R Z7210 u116 116),Z2876,Z2876⟩⟩,⟨⟨(R Z586 u16 16),Z4620,Z7792,(R Z586 u16 16)⟩,⟨Z1392,(R (R (R Z5615 u90 90) u96 96) u126 126),Z1392,Z1392⟩,⟨(R u107 Z2234 107),Z6839,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3258 u128 128),(R Z7323 u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u78 Z814 78),(R (R Z4863 u96 96) u112 112),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1592,(R (R Z5752 u93 93) u126 126),Z1592,Z1592⟩,⟨(R u49 Z2491 49),(R (R Z6941 u70 70) u116 116),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3505,Z7430,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3575,Z7455,(R u1 Z11 1)⟩,⟨Z936,(R Z4897 u112 112),Z936,Z936⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5775 u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2521 113),(R Z6972 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z180,Z3799,Z7588,Z180⟩,⟨Z1123,(R (R Z5263 u93 93) u112 112),Z1123,Z1123⟩,⟨Z1956,Z6110,Z1956,Z1956⟩,⟨(R Z2785 u126 126),(R Z7113 u116 116),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z397,(R Z4422 u90 90),Z7702,Z397⟩,⟨Z1278,(R (R (R Z5516 u87 87) u90 90) u112 112),Z1278,Z1278⟩,⟨Z2088,Z6742,Z2088,Z2088⟩,⟨(R Z2972 u60 60),Z7246,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z616,(R Z4706 u112 112),Z616,Z616⟩,⟨(R u124 Z1449 124),(R Z5664 u96 96),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6884 u70 70),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3324,(R (R Z7357 u16 16) u116 116),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3618,Z7486,(R u65 Z34 65)⟩,⟨(R u84 Z1021 84),(R Z4987 u90 90),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1775,Z5801,Z1775,Z1775⟩,⟨(R u113 Z2558 113),(R Z7003 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3861,(R Z7624 u116 116),(R u65 Z239 65)⟩,⟨Z1150,(R Z5298 u112 112),Z1150,Z1150⟩,⟨(R Z1995 u70 70),Z6320,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2830,(R Z7147 u116 116),Z2830,Z2830⟩⟩,⟨⟨Z473,(R (R Z4514 u93 93) u96 96),Z7735,Z473⟩,⟨Z1318,(R (R (R Z5549 u87 87) u96 96) u126 126),Z1318,Z1318⟩,⟨Z2176,(R Z6773 u16 16),Z2176,Z2176⟩,⟨(R u107 Z3044 107),Z7279,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u78 Z713 78),Z4783,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1528,(R Z5698 u112 112),Z1528,Z1528⟩,⟨(R u109 Z2321 109),(R Z6903 u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3380,(R Z7384 u16 16),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3683,Z7516,(R u65 Z70 65)⟩,⟨Z1063,(R Z5020 u96 96),Z1063,Z1063⟩,⟨Z1837,(R Z5833 u126 126),Z1837,Z1837⟩,⟨Z2681,Z7044,Z2681,Z2681⟩⟩,⟨⟨Z320,(R Z4042 u126 126),Z7652,Z320⟩,⟨Z1166,(R (R Z5438 u90 90) u112 112),Z1166,Z1166⟩,⟨Z2044,Z6438,Z2044,Z2044⟩,⟨(R u64 Z2851 64),Z7191,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4572 u96 96) u112 112),Z7774,(R u107 Z545 107)⟩,⟨Z1361,(R Z5590 u90 90),Z1361,Z1361⟩,⟨(R u43 Z2218 43),Z6810,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R (R Z3153 u93 93) u126 126),(R Z7305 u16 16),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨Z756,(R Z4834 u90 90),Z756,Z756⟩,⟨Z1580,(R (R Z5730 u93 93) u126 126),Z1580,Z1580⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z6925 u16 16) u70 70),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3463,Z7416,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z141,Z3759,Z7564,Z141⟩,⟨Z1101,(R Z5220 u126 126),Z1101,Z1101⟩,⟨Z1885,(R (R Z5868 u112 112) u126 126),Z1885,Z1885⟩,⟨Z2755,Z7085,Z2755,Z2755⟩⟩,⟨⟨Z356,(R Z4329 u96 96),Z7675,Z356⟩,⟨(R Z1224 u20 20),(R Z5472 u96 96),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2061,(R Z6719 u70 70),Z2061,Z2061⟩,⟨(R Z2889 u116 116),Z7220,(R Z2889 u116 116),(R Z2889 u116 116)⟩⟩,⟨⟨(R Z590 u16 16),Z4648,Z7801,(R Z590 u16 16)⟩,⟨Z1404,(R (R Z5627 u90 90) u112 112),Z1404,Z1404⟩,⟨(R u107 Z2238 107),Z6849,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u64 Z3266 64),(R Z7330 u16 16),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4868,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R Z5756 u96 96) u112 112),(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R (R Z1620 u87 87) u93 93) u96 96)⟩,⟨(R u49 Z2505 49),(R Z6950 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3521,Z7435,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3585,Z7459,(R u65 Z20 65)⟩,⟨(R Z958 u20 20),(R Z4932 u112 112),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1742,(R (R (R Z5781 u96 96) u112 112) u126 126),Z1742,Z1742⟩,⟨(R u49 Z2525 49),(R Z6976 u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z185,Z3813,Z7595,Z185⟩,⟨Z1130,(R Z5269 u96 96),Z1130,Z1130⟩,⟨Z1965,Z6126,Z1965,Z1965⟩,⟨Z2793,Z7125,Z2793,Z2793⟩⟩,⟨⟨(R Z403 u70 70),(R (R Z4450 u90 90) u112 112),Z7708,(R Z403 u70 70)⟩,⟨(R (R Z1305 u90 90) u93 93),(R (R Z5522 u87 87) u96 96),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R Z2097 u112 112),Z6751,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2999,Z7253,Z2999,Z2999⟩⟩,⟨⟨(R u45 Z634 45),(R Z4730 u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1471,(R Z5668 u96 96),Z1471,Z1471⟩,⟨(R u45 Z2301 45),(R Z6888 u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3328,(R Z7363 u16 16),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,Z7499,(R u1 Z38 1)⟩,⟨(R u84 Z1029 84),(R Z4997 u112 112),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1780,(R (R Z5809 u112 112) u126 126),Z1780,Z1780⟩,⟨(R u49 Z2588 49),(R Z7007 u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z268 u14 14),Z3874,Z7635,(R Z268 u14 14)⟩,⟨Z1154,(R Z5306 u112 112),Z1154,Z1154⟩,⟨Z2018,Z6366,Z2018,Z2018⟩,⟨(R Z2838 u87 87),(R Z7173 u16 16),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R Z484 u14 14),(R Z4538 u93 93),Z7742,(R Z484 u14 14)⟩,⟨Z1322,(R (R Z5561 u87 87) u112 112),Z1322,Z1322⟩,⟨Z2197,Z6784,Z2197,Z2197⟩,⟨(R (R u124 (R Z3099 u116 116) 124) u128 128),(R Z7293 u16 16),(R (R u124 (R Z3099 u116 116) 124) u128 128),(R (R u124 (R Z3099 u116 116) 124) u128 128)⟩⟩,⟨⟨(R u78 Z720 78),(R Z4811 u126 126),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1537,(R Z5707 u126 126),Z1537,Z1537⟩,⟨(R u109 Z2325 109),(R Z6908 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3399,Z7399,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3708,Z7532,(R u1 Z89 1)⟩,⟨Z1078,(R Z5034 u126 126),Z1078,Z1078⟩,⟨Z1850,Z5842,Z1850,Z1850⟩,⟨(R u113 Z2708 113),(R Z7056 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z331,(R Z4102 u112 112),Z7656,Z331⟩,⟨Z1203,(R Z5449 u112 112),Z1203,Z1203⟩,⟨Z2049,Z6464,Z2049,Z2049⟩,⟨(R u64 Z2855 64),Z7195,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4582 u96 96) u126 126),Z7779,(R u107 Z554 107)⟩,⟨Z1375,(R (R (R Z5603 u90 90) u93 93) u112 112),Z1375,Z1375⟩,⟨(R u43 Z2225 43),Z6821,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u64 Z3174 64),(R Z7311 u16 16),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z772,(R Z4847 u126 126),Z772,Z772⟩,⟨Z1584,(R Z5737 u93 93),Z1584,Z1584⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6932 u70 70),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3489,Z7421,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3763,Z7570,(R Z162 u20 20)⟩,⟨Z1105,(R (R Z5230 u87 87) u112 112),Z1105,Z1105⟩,⟨(R Z1889 u116 116),Z6006,(R Z1889 u116 116),(R Z1889 u116 116)⟩,⟨Z2760,Z7092,Z2760,Z2760⟩⟩,⟨⟨Z363,Z4338,(R Z7680 u116 116),Z363⟩,⟨(R u84 Z1240 84),(R Z5479 u126 126),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2065,(R Z6725 u70 70),Z2065,Z2065⟩,⟨(R u49 Z2895 49),Z7229,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z597,(R Z4673 u112 112),(R Z7825 u116 116),Z597⟩,⟨Z1410,(R (R Z5638 u90 90) u112 112),Z1410,Z1410⟩,⟨Z2242,Z6853,Z2242,Z2242⟩,⟨(R u64 Z3273 64),(R Z7337 u16 16),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4874 u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1624 u87 87) u93 93),(R Z5761 u96 96),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u113 Z2509 113),(R Z6956 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3547,Z7440,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3595,Z7466,(R u65 Z24 65)⟩,⟨(R u84 Z970 84),(R Z4964 u126 126),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1749,(R (R Z5788 u96 96) u126 126),Z1749,Z1749⟩,⟨(R u49 Z2530 49),(R Z6983 u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z194,Z3823,(R Z7600 u116 116),Z194⟩,⟨Z1139,(R Z5273 u96 96),Z1139,Z1139⟩,⟨Z1981,Z6182,Z1981,Z1981⟩,⟨Z2808,Z7134,Z2808,Z2808⟩⟩,⟨⟨(R u1 Z414 1),(R Z4468 u90 90),Z7719,(R u1 Z414 1)⟩,⟨Z1310,(R (R (R Z5540 u87 87) u93 93) u126 126),Z1310,Z1310⟩,⟨(R Z2101 u112 112),Z6762,(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R Z3021 u60 60),Z7261,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4742,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1489,(R Z5682 u112 112),Z1489,Z1489⟩,⟨(R u45 Z2312 45),(R Z6892 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3352,(R Z7367 u16 16),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3653,Z7504,(R u1 Z42 1)⟩,⟨(R (R u84 Z1038 84) u116 116),(R (R Z5010 u93 93) u126 126),(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨(R u43 Z1789 43),(R Z5818 u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2616 113),(R Z7020 u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3879,Z7639,(R Z272 u14 14)⟩,⟨Z1158,(R (R Z5421 u87 87) u96 96),Z1158,Z1158⟩,⟨Z2025,Z6410,Z2025,Z2025⟩,⟨(R u64 Z2842 64),(R Z7178 u16 16),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u78 Z498 78),(R Z4556 u96 96),(R Z7759 u116 116),(R u78 Z498 78)⟩,⟨Z1326,(R Z5573 u87 87),Z1326,Z1326⟩,⟨Z2203,Z6793,Z2203,Z2203⟩,⟨(R (R u124 (R Z3103 u116 116) 124) u128 128),(R Z7297 u16 16),(R (R u124 (R Z3103 u116 116) 124) u128 128),(R (R u124 (R Z3103 u116 116) 124) u128 128)⟩⟩,⟨⟨Z724,(R (R Z4815 u87 87) u93 93),Z724,Z724⟩,⟨Z1572,(R (R Z5711 u93 93) u96 96),Z1572,Z1572⟩,⟨Z2329,(R (R Z6912 u70 70) u116 116),Z2329,Z2329⟩,⟨Z3418,Z7405,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3715,Z7536,(R u65 Z116 65)⟩,⟨(R Z1093 u93 93),(R Z5045 u126 126),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1862,(R Z5852 u126 126),Z1862,Z1862⟩,⟨(R u113 Z2718 113),Z7068,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z347 u87 87),Z4120,(R Z7662 u116 116),(R Z347 u87 87)⟩,⟨Z1210,(R (R Z5462 u93 93) u126 126),Z1210,Z1210⟩,⟨Z2053,Z6588,Z2053,Z2053⟩,⟨Z2859,Z7202,Z2859,Z2859⟩⟩,⟨⟨Z559,(R Z4588 u96 96),Z7784,Z559⟩,⟨Z1387,(R (R Z5610 u90 90) u96 96),Z1387,Z1387⟩,⟨(R u107 Z2229 107),Z6827,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3237,(R Z7317 u16 16),Z3237,Z3237⟩⟩,⟨⟨Z776,(R Z4859 u96 96),Z776,Z776⟩,⟨Z1588,(R (R Z5743 u93 93) u112 112),Z1588,Z1588⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6937 u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3496,Z7426,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3769,Z7574,(R Z167 u20 20)⟩,⟨Z1109,(R (R Z5242 u90 90) u112 112),Z1109,Z1109⟩,⟨(R u109 Z1924 109),(R Z6044 u70 70),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2772,Z7101,Z2772,Z2772⟩⟩,⟨⟨Z372,(R Z4364 u126 126),Z7691,Z372⟩,⟨Z1254,(R Z5494 u112 112),Z1254,Z1254⟩,⟨Z2069,Z6731,Z2069,Z2069⟩,⟨(R u113 Z2928 113),(R Z7233 u116 116),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z605,(R Z4688 u126 126),Z7837,Z605⟩,⟨Z1414,(R (R Z5646 u90 90) u112 112),Z1414,Z1414⟩,⟨(R u43 Z2247 43),(R Z6858 u116 116),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u64 Z3280 64),(R Z7345 u16 16),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R Z905 u20 20),(R Z4881 u126 126),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u64 Z1632 64),(R (R Z5766 u96 96) u126 126),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2513 113),(R Z6961 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3557,Z7445,Z3557,Z3557⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3570,Z7451,(R u1 Z4 1)⟩,⟨(R u84 Z922 84),(R Z4892 u126 126),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u64 Z1643 64),(R (R Z5772 u96 96) u126 126),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2518 113),(R Z6967 u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3794,Z7581,(R u84 Z177 84)⟩,⟨Z1114,(R Z5256 u126 126),Z1114,Z1114⟩,⟨Z1943,(R Z6088 u70 70),Z1943,Z1943⟩,⟨(R Z2782 u126 126),Z7110,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z387,(R (R Z4404 u87 87) u112 112),Z7699,Z387⟩,⟨Z1266,(R Z5504 u126 126),Z1266,Z1266⟩,⟨Z2082,Z6739,Z2082,Z2082⟩,⟨Z2964,Z7240,Z2964,Z2964⟩⟩,⟨⟨Z613,(R Z4696 u112 112),Z613,Z613⟩,⟨(R (R Z1435 u20 20) u60 60),(R (R Z5658 u93 93) u112 112),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u107 Z2272 107),Z6871,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3320,(R Z7354 u16 16),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3614,Z7477,(R u65 Z29 65)⟩,⟨(R u84 Z1017 84),(R (R Z4981 u90 90) u96 96),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1769,(R Z5797 u112 112),Z1769,Z1769⟩,⟨(R u113 Z2555 113),(R (R Z6996 u70 70) u116 116),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3845,Z7610,(R u65 Z232 65)⟩,⟨(R Z1146 u70 70),(R Z5290 u126 126),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R Z1992 u70 70),Z6298,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2819,Z7141,Z2819,Z2819⟩⟩,⟨⟨Z455,(R Z4506 u126 126),Z7730,Z455⟩,⟨Z1315,(R (R Z5545 u87 87) u96 96),Z1315,Z1315⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6770 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3037 107),Z7270,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4774 u96 96),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1523,Z5692,Z1523,Z1523⟩,⟨(R u109 Z2317 109),(R Z6899 u70 70),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3373,(R Z7375 u16 16),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3675,Z7510,(R u65 Z64 65)⟩,⟨Z1044,(R (R Z5016 u96 96) u112 112),Z1044,Z1044⟩,⟨(R u107 Z1828 107),(R Z5828 u112 112),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z7037 u16 16),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z310,(R Z4012 u96 96),Z7645,Z310⟩,⟨Z1163,(R (R Z5432 u90 90) u93 93),Z1163,Z1163⟩,⟨Z2038,Z6426,Z2038,Z2038⟩,⟨Z2847,(R Z7184 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R u43 Z522 43),(R Z4566 u96 96),(R Z7771 u116 116),(R u43 Z522 43)⟩,⟨Z1332,(R (R Z5582 u87 87) u126 126),Z1332,Z1332⟩,⟨(R u43 Z2213 43),Z6806,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u45 Z3121 45),(R (R Z7302 u16 16) u116 116),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z750,(R Z4826 u90 90),Z750,Z750⟩,⟨Z1577,(R (R Z5723 u93 93) u126 126),Z1577,Z1577⟩,⟨(R u45 Z2335 45),(R (R Z6922 u16 16) u70 70),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3439,Z7413,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3739,Z7555,(R u65 Z127 65)⟩,⟨Z1098,(R Z5056 u126 126),Z1098,Z1098⟩,⟨Z1874,(R Z5862 u126 126),Z1874,Z1874⟩,⟨Z2734,Z7075,Z2734,Z2734⟩⟩,⟨⟨(R Z352 u87 87),(R Z4246 u126 126),Z7671,(R Z352 u87 87)⟩,⟨Z1221,(R (R Z5468 u96 96) u112 112),Z1221,Z1221⟩,⟨Z2058,(R Z6714 u70 70),Z2058,Z2058⟩,⟨Z2882,Z7216,Z2882,Z2882⟩⟩,⟨⟨(R Z587 u16 16),(R Z4632 u112 112),Z7797,(R Z587 u16 16)⟩,⟨Z1397,(R (R Z5616 u90 90) u96 96),Z1397,Z1397⟩,⟨(R u107 Z2235 107),Z6842,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3260 u128 128),(R Z7324 u16 16),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R Z828 u96 96) u112 112),(R Z4864 u96 96),(R (R Z828 u96 96) u112 112),(R (R Z828 u96 96) u112 112)⟩,⟨Z1594,(R Z5753 u96 96),Z1594,Z1594⟩,⟨(R u49 Z2495 49),(R Z6942 u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3506,Z7431,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3578,(R Z7456 u116 116),(R u1 Z12 1)⟩,⟨Z953,(R Z4899 u126 126),Z953,Z953⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5777 u96 96) u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2522,(R Z6973 u70 70),Z2522,Z2522⟩⟩,⟨⟨(R u84 Z181 84),Z3800,Z7590,(R u84 Z181 84)⟩,⟨Z1125,(R (R Z5266 u93 93) u126 126),Z1125,Z1125⟩,⟨Z1959,Z6118,Z1959,Z1959⟩,⟨(R Z2786 u126 126),Z7118,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z399,(R (R Z4430 u90 90) u96 96),Z7703,Z399⟩,⟨(R (R Z1301 u90 90) u93 93),(R (R Z5517 u87 87) u90 90),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨Z2091,Z6746,Z2091,Z2091⟩,⟨(R u124 Z2975 124),Z7249,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z617,(R Z4708 u112 112),Z617,Z617⟩,⟨(R u124 (R u84 Z1459 84) 124),(R Z5665 u96 96),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u45 Z2298 45),(R (R Z6885 u16 16) u70 70),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3325,(R Z7358 u16 16),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z35,Z3619,Z7490,Z35⟩,⟨(R u84 Z1023 84),(R (R Z4989 u90 90) u126 126),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1776,(R Z5802 u112 112),Z1776,Z1776⟩,⟨Z2575,(R (R Z7004 u70 70) u116 116),Z2575,Z2575⟩⟩,⟨⟨(R Z244 u70 70),Z3866,(R Z7625 u116 116),(R Z244 u70 70)⟩,⟨Z1151,(R Z5301 u126 126),Z1151,Z1151⟩,⟨Z1996,Z6336,Z1996,Z1996⟩,⟨(R Z2835 u87 87),Z7152,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z474,(R (R Z4516 u93 93) u96 96),(R Z7736 u116 116),Z474⟩,⟨Z1319,(R (R Z5550 u87 87) u96 96),Z1319,Z1319⟩,⟨Z2177,(R Z6777 u16 16),Z2177,Z2177⟩,⟨(R u107 Z3045 107),Z7281,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u78 Z716 78),(R Z4803 u96 96),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1530,(R (R Z5700 u112 112) u126 126),Z1530,Z1530⟩,⟨(R u109 Z2322 109),(R Z6904 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3382,(R Z7386 u16 16),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3684,(R Z7517 u116 116),(R u65 Z71 65)⟩,⟨Z1064,(R Z5024 u112 112),Z1064,Z1064⟩,⟨Z1841,(R Z5837 u126 126),Z1841,Z1841⟩,⟨(R u49 Z2682 49),Z7045,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z326,(R Z4044 u126 126),Z7653,Z326⟩,⟨Z1167,(R Z5439 u90 90),Z1167,Z1167⟩,⟨Z2046,Z6442,Z2046,Z2046⟩,⟨Z2852,Z7192,Z2852,Z2852⟩⟩,⟨⟨(R u107 Z547 107),(R Z4574 u96 96),Z7776,(R u107 Z547 107)⟩,⟨Z1362,(R (R Z5593 u90 90) u112 112),Z1362,Z1362⟩,⟨(R u43 Z2222 43),Z6812,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u64 Z3169 64),(R Z7307 u16 16),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z758,(R (R Z4836 u90 90) u126 126),Z758,Z758⟩,⟨Z1581,(R Z5732 u93 93),Z1581,Z1581⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z6926 u16 16) u70 70),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3464,Z7417,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z146,Z3760,Z7567,Z146⟩,⟨Z1102,(R Z5223 u87 87),Z1102,Z1102⟩,⟨(R Z1886 u116 116),(R Z5871 u126 126),(R Z1886 u116 116),(R Z1886 u116 116)⟩,⟨Z2756,Z7086,Z2756,Z2756⟩⟩,⟨⟨Z357,(R Z4330 u96 96),Z7676,Z357⟩,⟨(R Z1226 u20 20),Z5473,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2062,(R Z6720 u70 70),Z2062,Z2062⟩,⟨(R (R Z2891 u116 116) u128 128),(R Z7222 u116 116),(R (R Z2891 u116 116) u128 128),(R (R Z2891 u116 116) u128 128)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4656 u112 112),Z7806,(R Z591 u16 16)⟩,⟨Z1407,(R (R Z5630 u90 90) u126 126),Z1407,Z1407⟩,⟨(R u107 Z2239 107),Z6850,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u64 Z3267 64),(R Z7334 u16 16),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4869,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1621 u93 93) u96 96),(R Z5757 u96 96),(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨(R u113 Z2506 113),(R Z6951 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3525,Z7436,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,Z7461,(R u65 Z21 65)⟩,⟨(R Z959 u20 20),(R Z4935 u126 126),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1745,(R (R Z5782 u96 96) u112 112),Z1745,Z1745⟩,⟨(R u49 Z2526 49),(R (R Z6977 u70 70) u116 116),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3816,Z7597,(R u84 Z186 84)⟩,⟨Z1132,(R Z5270 u96 96),Z1132,Z1132⟩,⟨Z1970,Z6134,Z1970,Z1970⟩,⟨Z2795,Z7128,Z2795,Z2795⟩⟩,⟨⟨Z404,(R (R Z4452 u90 90) u112 112),Z7710,Z404⟩,⟨(R Z1306 u93 93),(R (R Z5530 u87 87) u126 126),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2098,Z6752,Z2098,Z2098⟩,⟨(R u43 Z3015 43),Z7255,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u45 Z637 45),(R Z4732 u126 126),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1477,(R (R Z5670 u96 96) u126 126),Z1477,Z1477⟩,⟨(R u45 Z2309 45),(R Z6889 u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3337,(R Z7364 u16 16),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,Z7501,(R u1 Z39 1)⟩,⟨(R u84 Z1032 84),(R Z5000 u126 126),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1781,(R Z5810 u112 112),Z1781,Z1781⟩,⟨(R u113 Z2612 113),(R Z7009 u70 70),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3875,Z7636,(R Z269 u14 14)⟩,⟨Z1155,(R Z5308 u126 126),Z1155,Z1155⟩,⟨Z2020,Z6372,Z2020,Z2020⟩,⟨(R Z2839 u87 87),(R Z7174 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4546 u93 93) u126 126),(R Z7749 u116 116),(R u78 Z486 78)⟩,⟨Z1323,(R (R Z5564 u87 87) u126 126),Z1323,Z1323⟩,⟨Z2198,Z6787,Z2198,Z2198⟩,⟨(R (R u124 (R Z3100 u116 116) 124) u128 128),(R Z7294 u16 16),(R (R u124 (R Z3100 u116 116) 124) u128 128),(R (R u124 (R Z3100 u116 116) 124) u128 128)⟩⟩,⟨⟨(R u78 (R Z721 u70 70) 78),Z4812,(R u78 (R Z721 u70 70) 78),(R u78 (R Z721 u70 70) 78)⟩,⟨(R Z1540 u14 14),(R (R Z5708 u93 93) u96 96),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u109 Z2326 109),(R Z6909 u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3412,Z7402,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3710,Z7533,(R u1 Z91 1)⟩,⟨(R (R Z1089 u87 87) u93 93),(R Z5037 u112 112),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1853,(R Z5843 u112 112),Z1853,Z1853⟩,⟨(R u113 Z2712 113),(R Z7057 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z333,(R Z4104 u112 112),Z7657,Z333⟩,⟨Z1204,(R Z5452 u126 126),Z1204,Z1204⟩,⟨Z2050,Z6484,Z2050,Z2050⟩,⟨Z2856,Z7196,Z2856,Z2856⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4583 u96 96) u126 126),Z7780,(R u107 Z556 107)⟩,⟨Z1381,(R (R (R Z5606 u90 90) u93 93) u126 126),Z1381,Z1381⟩,⟨(R u107 Z2226 107),Z6822,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3176,(R Z7312 u16 16),Z3176,Z3176⟩⟩,⟨⟨Z773,(R (R Z4849 u93 93) u96 96),Z773,Z773⟩,⟨Z1585,(R (R Z5738 u93 93) u112 112),Z1585,Z1585⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6933 u70 70),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3491,Z7423,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3764,Z7571,(R Z164 u20 20)⟩,⟨Z1106,(R (R Z5233 u87 87) u126 126),Z1106,Z1106⟩,⟨Z1890,Z6008,Z1890,Z1890⟩,⟨Z2763,Z7097,Z2763,Z2763⟩⟩,⟨⟨Z365,(R Z4350 u112 112),Z7682,Z365⟩,⟨Z1243,(R Z5486 u126 126),Z1243,Z1243⟩,⟨Z2066,(R Z6727 u70 70),Z2066,Z2066⟩,⟨(R u49 Z2902 49),Z7230,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z599,(R Z4674 u112 112),(R Z7833 u116 116),Z599⟩,⟨Z1411,(R (R Z5641 u90 90) u126 126),Z1411,Z1411⟩,⟨(R u43 Z2243 43),Z6854,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u64 Z3274 64),(R (R Z7338 u16 16) u116 116),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4876,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1626,(R Z5762 u96 96),Z1626,Z1626⟩,⟨(R u113 Z2510 113),(R Z6957 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3550,Z7441,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3598,(R Z7469 u116 116),(R u65 Z25 65)⟩,⟨(R u84 Z971 84),(R (R Z4969 u87 87) u96 96),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1754,Z5789,Z1754,Z1754⟩,⟨(R u49 Z2531 49),(R Z6986 u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3825,Z7601,(R u1 Z195 1)⟩,⟨(R Z1142 u70 70),(R (R Z5275 u96 96) u126 126),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1983,Z6204,Z1983,Z1983⟩,⟨Z2809,Z7137,Z2809,Z2809⟩⟩,⟨⟨(R u65 Z434 65),(R Z4474 u96 96),Z7721,(R u65 Z434 65)⟩,⟨Z1311,(R (R Z5541 u87 87) u93 93),Z1311,Z1311⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6764 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7263,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4746 u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1490,(R Z5685 u126 126),Z1490,Z1490⟩,⟨(R u109 Z2313 109),(R Z6894 u70 70),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3353,(R Z7368 u16 16),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3654,Z7505,(R u1 Z43 1)⟩,⟨(R (R u84 Z1039 84) u116 116),(R Z5012 u96 96),(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨(R u107 Z1815 107),Z5819,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2617 113),(R (R Z7022 u70 70) u116 116),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z273 u14 14),Z3880,Z7640,(R Z273 u14 14)⟩,⟨Z1159,(R Z5423 u87 87),Z1159,Z1159⟩,⟨Z2026,Z6414,Z2026,Z2026⟩,⟨Z2843,(R Z7179 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R u78 Z503 78),(R Z4558 u96 96),(R Z7760 u116 116),(R u78 Z503 78)⟩,⟨Z1327,(R (R Z5575 u87 87) u126 126),Z1327,Z1327⟩,⟨Z2204,Z6794,Z2204,Z2204⟩,⟨(R (R u124 (R Z3104 u116 116) 124) u128 128),(R Z7298 u16 16),(R (R u124 (R Z3104 u116 116) 124) u128 128),(R (R u124 (R Z3104 u116 116) 124) u128 128)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4816 u87 87) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1573,(R (R (R Z5712 u93 93) u96 96) u112 112),Z1573,Z1573⟩,⟨(R u45 Z2330 45),(R (R Z6917 u16 16) u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3432,(R Z7406 u116 116),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3716,Z7539,(R u65 Z117 65)⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z5047 u112 112),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1863,(R Z5853 u112 112),Z1863,Z1863⟩,⟨(R u113 Z2719 113),Z7070,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z348,(R Z4214 u96 96),Z7664,Z348⟩,⟨Z1211,(R Z5464 u96 96),Z1211,Z1211⟩,⟨Z2054,Z6602,Z2054,Z2054⟩,⟨(R u64 Z2860 64),Z7203,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z565,(R Z4604 u112 112),(R Z7787 u116 116),Z565⟩,⟨Z1388,(R (R Z5611 u90 90) u96 96),Z1388,Z1388⟩,⟨(R u107 Z2230 107),Z6830,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3250,(R Z7318 u16 16),Z3250,Z3250⟩⟩,⟨⟨(R u78 Z804 78),(R Z4860 u96 96),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1589,(R (R (R Z5745 u93 93) u112 112) u126 126),Z1589,Z1589⟩,⟨(R u64 Z2452 64),(R Z6938 u70 70),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3498,Z7427,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z172,Z3771,Z7576,Z172⟩,⟨Z1110,(R (R Z5245 u90 90) u126 126),Z1110,Z1110⟩,⟨(R u109 Z1925 109),(R Z6050 u70 70),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2773,(R Z7102 u116 116),Z2773,Z2773⟩⟩,⟨⟨(R Z375 u16 16),(R Z4376 u87 87),Z7693,(R Z375 u16 16)⟩,⟨Z1255,(R Z5497 u126 126),Z1255,Z1255⟩,⟨Z2076,(R Z6732 u16 16),Z2076,Z2076⟩,⟨(R u113 Z2934 113),Z7234,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z607,Z4692,(R Z7843 u116 116),Z607⟩,⟨Z1416,(R (R Z5648 u90 90) u126 126),Z1416,Z1416⟩,⟨(R u43 Z2249 43),Z6860,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u64 Z3284 64),(R Z7347 u16 16),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R Z906 u20 20),(R Z4884 u112 112),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u64 Z1634 64),(R Z5767 u96 96),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2514 113),(R Z6962 u70 70),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3563,Z7446,Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3572,Z7453,(R u1 Z8 1)⟩,⟨(R u84 Z925 84),(R Z4894 u112 112),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1646 u16 16),(R Z5773 u96 96),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2519 113),(R Z6969 u70 70),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z178,Z3795,(R Z7583 u116 116),Z178⟩,⟨Z1115,Z5257,Z1115,Z1115⟩,⟨Z1946,Z6102,Z1946,Z1946⟩,⟨Z2783,Z7111,Z2783,Z2783⟩⟩,⟨⟨Z388,(R (R Z4414 u87 87) u126 126),(R Z7700 u116 116),Z388⟩,⟨Z1275,(R Z5508 u126 126),Z1275,Z1275⟩,⟨Z2085,Z6740,Z2085,Z2085⟩,⟨Z2965,Z7242,Z2965,Z2965⟩⟩,⟨⟨Z614,(R (R Z4702 u112 112) u126 126),Z614,Z614⟩,⟨(R u84 Z1447 84),(R (R Z5661 u93 93) u126 126),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6872,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3321,(R Z7355 u16 16),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3615,(R Z7480 u116 116),(R u65 Z30 65)⟩,⟨(R u84 Z1018 84),(R Z4982 u90 90),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1772,Z5798,Z1772,Z1772⟩,⟨(R u113 Z2556 113),(R Z7001 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3854,(R Z7613 u116 116),(R u65 Z233 65)⟩,⟨(R Z1147 u70 70),(R Z5293 u112 112),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R Z1993 u70 70),Z6302,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2821,Z7142,Z2821,Z2821⟩⟩,⟨⟨Z459,(R Z4508 u126 126),Z7733,Z459⟩,⟨Z1316,(R (R (R Z5546 u87 87) u96 96) u112 112),Z1316,Z1316⟩,⟨Z2155,(R Z6771 u16 16),Z2155,Z2155⟩,⟨(R u107 Z3041 107),(R Z7273 u116 116),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u78 Z709 78),(R Z4779 u112 112),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1524,(R Z5693 u112 112),Z1524,Z1524⟩,⟨(R u109 Z2319 109),(R (R Z6901 u16 16) u70 70),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3375,(R Z7377 u16 16),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3680,Z7513,(R u65 Z65 65)⟩,⟨Z1056,(R Z5017 u96 96),Z1056,Z1056⟩,⟨(R u107 Z1830 107),(R (R Z5830 u112 112) u126 126),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R (R Z2653 u20 20) u60 60),Z7041,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z315,(R Z4030 u112 112),(R Z7647 u116 116),Z315⟩,⟨Z1164,(R (R Z5433 u90 90) u96 96),Z1164,Z1164⟩,⟨Z2041,(R Z6430 u116 116),Z2041,Z2041⟩,⟨(R u64 Z2849 64),(R Z7186 u16 16),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4568 u96 96),Z7772,(R u43 Z531 43)⟩,⟨Z1333,(R (R Z5586 u87 87) u126 126),Z1333,Z1333⟩,⟨(R u43 Z2214 43),Z6808,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u109 Z3143 109),(R Z7303 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z753,(R (R Z4828 u90 90) u96 96),Z753,Z753⟩,⟨Z1578,(R Z5724 u93 93),Z1578,Z1578⟩,⟨(R u45 Z2337 45),(R (R Z6923 u16 16) u70 70),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3460,Z7414,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,(R Z7558 u116 116),(R u65 Z128 65)⟩,⟨Z1099,(R Z5212 u96 96),Z1099,Z1099⟩,⟨Z1876,(R (R Z5864 u112 112) u126 126),Z1876,Z1876⟩,⟨Z2748,Z7076,Z2748,Z2748⟩⟩,⟨⟨Z353,(R Z4248 u126 126),(R Z7673 u116 116),Z353⟩,⟨(R Z1222 u20 20),(R Z5469 u96 96),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2059,(R (R Z6715 u16 16) u70 70),Z2059,Z2059⟩,⟨(R (R Z2887 u116 116) u128 128),Z7217,(R (R Z2887 u116 116) u128 128),(R (R Z2887 u116 116) u128 128)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4642 u126 126),(R Z7798 u116 116),(R Z588 u16 16)⟩,⟨Z1398,(R (R Z5620 u90 90) u112 112),Z1398,Z1398⟩,⟨(R u107 Z2236 107),Z6844,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3261 u128 128),(R Z7325 u16 16),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4866 u96 96) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1617,(R Z5754 u96 96),Z1617,Z1617⟩,⟨(R u49 Z2496 49),(R Z6944 u70 70),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3517,Z7432,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3581,Z7457,(R u1 Z18 1)⟩,⟨Z954,(R Z4903 u126 126),Z954,Z954⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5778 u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2523 49),(R Z6974 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3810,(R Z7592 u116 116),(R u84 Z183 84)⟩,⟨Z1126,(R Z5267 u93 93),Z1126,Z1126⟩,⟨Z1962,Z6121,Z1962,Z1962⟩,⟨Z2787,Z7120,Z2787,Z2787⟩⟩,⟨⟨(R Z400 u70 70),(R (R Z4432 u90 90) u96 96),Z7706,(R Z400 u70 70)⟩,⟨(R (R Z1302 u90 90) u93 93),(R (R (R Z5519 u87 87) u90 90) u126 126),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨Z2094,(R Z6748 u16 16),Z2094,Z2094⟩,⟨(R u124 Z2986 124),Z7250,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z618,(R Z4714 u126 126),Z618,Z618⟩,⟨Z1467,(R Z5666 u96 96),Z1467,Z1467⟩,⟨(R u45 Z2299 45),(R Z6886 u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3326,(R Z7359 u16 16),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,Z7492,(R u1 Z36 1)⟩,⟨(R u84 Z1026 84),(R Z4992 u96 96),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1778,(R Z5805 u126 126),Z1778,Z1778⟩,⟨(R u49 Z2576 49),(R Z7005 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z251,Z3868,Z7633,Z251⟩,⟨Z1152,(R Z5303 u112 112),Z1152,Z1152⟩,⟨Z2006,Z6338,Z2006,Z2006⟩,⟨(R Z2836 u87 87),Z7159,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z475,(R (R Z4534 u93 93) u112 112),Z7737,Z475⟩,⟨Z1320,(R (R Z5554 u87 87) u112 112),Z1320,Z1320⟩,⟨Z2178,Z6780,Z2178,Z2178⟩,⟨(R u124 Z3082 124),(R Z7285 u116 116),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u78 (R Z718 u70 70) 78),Z4805,(R u78 (R Z718 u70 70) 78),(R u78 (R Z718 u70 70) 78)⟩,⟨Z1532,(R Z5701 u112 112),Z1532,Z1532⟩,⟨(R u109 Z2323 109),(R Z6905 u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3392,(R (R Z7388 u16 16) u116 116),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3686,Z7519,(R Z87 u70 70)⟩,⟨Z1065,(R Z5027 u126 126),Z1065,Z1065⟩,⟨Z1844,(R Z5838 u112 112),Z1844,Z1844⟩,⟨(R u49 Z2688 49),Z7047,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z328,(R Z4082 u96 96),Z7654,Z328⟩,⟨Z1168,(R (R Z5441 u90 90) u126 126),Z1168,Z1168⟩,⟨Z2047,Z6458,Z2047,Z2047⟩,⟨Z2853,Z7193,Z2853,Z2853⟩⟩,⟨⟨(R u107 Z548 107),(R Z4576 u96 96),(R Z7777 u116 116),(R u107 Z548 107)⟩,⟨Z1365,(R (R Z5596 u90 90) u126 126),Z1365,Z1365⟩,⟨(R u43 Z2223 43),Z6815,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u64 Z3171 64),(R Z7309 u16 16),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z764,(R Z4839 u96 96),Z764,Z764⟩,⟨Z1582,(R (R Z5733 u93 93) u112 112),Z1582,Z1582⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6928 u16 16) u70 70),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3465,(R Z7418 u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z152,Z3761,Z7568,Z152⟩,⟨Z1103,(R (R Z5224 u87 87) u93 93),Z1103,Z1103⟩,⟨(R Z1887 u116 116),Z5970,(R Z1887 u116 116),(R Z1887 u116 116)⟩,⟨Z2757,Z7087,Z2757,Z2757⟩⟩,⟨⟨Z359,(R Z4331 u96 96),(R Z7678 u116 116),Z359⟩,⟨(R Z1227 u20 20),Z5475,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2063,(R Z6722 u70 70),Z2063,Z2063⟩,⟨(R (R Z2892 u116 116) u128 128),Z7227,(R (R Z2892 u116 116) u128 128),(R (R Z2892 u116 116) u128 128)⟩⟩,⟨⟨Z592,(R Z4666 u126 126),(R Z7818 u116 116),Z592⟩,⟨Z1408,(R (R Z5633 u90 90) u112 112),Z1408,Z1408⟩,⟨(R u107 Z2240 107),(R Z6851 u116 116),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u64 Z3268 64),(R Z7335 u16 16),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4871 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R Z5759 u96 96) u126 126),(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R (R Z1622 u87 87) u93 93) u96 96)⟩,⟨(R u113 Z2507 113),(R Z6952 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3545,Z7437,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,Z7462,(R u65 Z22 65)⟩,⟨(R Z960 u20 20),(R Z4956 u96 96),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1746,(R (R Z5784 u96 96) u126 126),Z1746,Z1746⟩,⟨(R u49 Z2528 49),(R Z6978 u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3817,Z7598,(R u84 Z187 84)⟩,⟨Z1134,(R Z5271 u96 96),Z1134,Z1134⟩,⟨Z1972,Z6140,Z1972,Z1972⟩,⟨Z2797,Z7130,Z2797,Z2797⟩⟩,⟨⟨(R Z405 u70 70),(R (R Z4462 u90 90) u126 126),(R Z7713 u116 116),(R Z405 u70 70)⟩,⟨Z1308,(R (R (R Z5532 u87 87) u93 93) u96 96),Z1308,Z1308⟩,⟨(R Z2099 u112 112),Z6753,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R u43 Z3018 43),Z7257,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4737 u87 87),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1487,(R Z5671 u96 96),Z1487,Z1487⟩,⟨(R u45 Z2310 45),(R Z6890 u70 70),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3339,(R (R Z7365 u16 16) u116 116),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3639,Z7502,(R u1 Z40 1)⟩,⟨(R u84 Z1036 84),(R (R Z5002 u93 93) u96 96),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1782,(R Z5812 u126 126),Z1782,Z1782⟩,⟨(R u113 Z2613 113),(R (R Z7011 u70 70) u116 116),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z270,Z3876,Z7637,Z270⟩,⟨Z1156,(R Z5312 u126 126),Z1156,Z1156⟩,⟨Z2021,Z6402,Z2021,Z2021⟩,⟨Z2840,(R Z7175 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4548 u93 93) u126 126),(R Z7754 u116 116),(R u78 Z492 78)⟩,⟨Z1324,(R (R Z5570 u87 87) u126 126),Z1324,Z1324⟩,⟨Z2201,Z6790,Z2201,Z2201⟩,⟨(R (R u124 Z3101 124) u128 128),(R Z7295 u16 16),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (R Z4813 u87 87) u90 90),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨(R Z1545 u14 14),(R (R Z5709 u93 93) u96 96),(R Z1545 u14 14),(R Z1545 u14 14)⟩,⟨(R u109 Z2327 109),(R Z6910 u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3413,Z7403,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3712,(R Z7534 u116 116),(R u1 Z100 1)⟩,⟨(R (R Z1090 u87 87) u93 93),(R Z5040 u126 126),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1856,(R (R Z5845 u112 112) u126 126),Z1856,Z1856⟩,⟨(R u113 Z2713 113),(R Z7059 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z335,(R Z4114 u126 126),Z7658,Z335⟩,⟨Z1205,(R (R Z5454 u93 93) u96 96),Z1205,Z1205⟩,⟨Z2051,Z6504,Z2051,Z2051⟩,⟨(R u64 Z2857 64),Z7198,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4584 u96 96) u126 126),(R Z7782 u116 116),(R u107 Z557 107)⟩,⟨Z1382,(R (R Z5608 u90 90) u96 96),Z1382,Z1382⟩,⟨(R u107 Z2227 107),Z6823,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3183,(R Z7313 u16 16),Z3183,Z3183⟩⟩,⟨⟨Z774,(R (R Z4854 u93 93) u112 112),Z774,Z774⟩,⟨Z1586,(R (R Z5741 u93 93) u126 126),Z1586,Z1586⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6934 u70 70),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3493,Z7424,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3765,Z7572,(R Z165 u20 20)⟩,⟨Z1107,(R Z5234 u87 87),Z1107,Z1107⟩,⟨(R u45 Z1892 45),(R Z6034 u70 70),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2764,Z7098,Z2764,Z2764⟩⟩,⟨⟨Z366,(R Z4352 u112 112),Z7685,Z366⟩,⟨(R u84 Z1246 84),(R Z5489 u112 112),(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z2067,(R Z6728 u70 70),Z2067,Z2067⟩,⟨(R u113 Z2921 113),Z7231,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z602,(R Z4675 u112 112),(R Z7834 u116 116),Z602⟩,⟨Z1412,(R (R Z5643 u90 90) u112 112),Z1412,Z1412⟩,⟨(R u43 Z2244 43),Z6856,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u64 Z3278 64),(R Z7343 u16 16),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z883,(R Z4878 u112 112),Z883,Z883⟩,⟨Z1627,(R (R Z5763 u96 96) u112 112),Z1627,Z1627⟩,⟨(R u113 Z2511 113),(R Z6959 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3553,Z7442,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3601,Z7471,(R u65 Z26 65)⟩,⟨(R u84 Z972 84),(R (R Z4974 u87 87) u112 112),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1755,(R Z5791 u112 112),Z1755,Z1755⟩,⟨(R u49 Z2532 49),(R (R Z6987 u70 70) u116 116),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3830,Z7602,(R u1 Z200 1)⟩,⟨Z1143,(R Z5276 u96 96),Z1143,Z1143⟩,⟨Z1986,(R Z6242 u16 16),Z1986,Z1986⟩,⟨Z2815,Z7138,Z2815,Z2815⟩⟩,⟨⟨(R u65 Z440 65),(R Z4476 u96 96),(R Z7724 u116 116),(R u65 Z440 65)⟩,⟨Z1312,(R (R Z5542 u87 87) u96 96),Z1312,Z1312⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6767 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7265,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u109 Z659 109),Z4747,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1519,Z5687,Z1519,Z1519⟩,⟨(R u109 Z2314 109),(R Z6895 u70 70),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3357,(R Z7370 u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3660,Z7506,(R u1 Z44 1)⟩,⟨(R (R u84 Z1040 84) u116 116),(R Z5013 u96 96),(R (R u84 Z1040 84) u116 116),(R (R u84 Z1040 84) u116 116)⟩,⟨(R u107 Z1818 107),(R Z5821 u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2626 u116 116),(R Z7023 u70 70),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z300,Z3881,Z7641,Z300⟩,⟨Z1160,(R (R Z5426 u87 87) u112 112),Z1160,Z1160⟩,⟨Z2028,Z6418,Z2028,Z2028⟩,⟨Z2844,(R Z7180 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R Z509 u90 90),(R Z4560 u96 96),(R Z7761 u116 116),(R Z509 u90 90)⟩,⟨Z1328,(R (R Z5577 u87 87) u112 112),Z1328,Z1328⟩,⟨Z2206,Z6797,Z2206,Z2206⟩,⟨Z3105,(R Z7299 u16 16),Z3105,Z3105⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4821 u87 87) u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1574,(R (R Z5713 u93 93) u96 96),Z1574,Z1574⟩,⟨(R u45 Z2331 45),(R (R Z6919 u16 16) u70 70),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3433,Z7408,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3722,(R Z7547 u116 116),(R u65 Z118 65)⟩,⟨Z1095,(R (R Z5049 u112 112) u126 126),Z1095,Z1095⟩,⟨Z1864,(R (R Z5855 u112 112) u126 126),Z1864,Z1864⟩,⟨(R u113 Z2720 113),Z7072,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4216 u96 96),Z7665,(R Z349 u87 87)⟩,⟨Z1215,(R Z5465 u96 96),Z1215,Z1215⟩,⟨Z2055,Z6604,Z2055,Z2055⟩,⟨Z2869,Z7208,Z2869,Z2869⟩⟩,⟨⟨Z567,(R Z4614 u126 126),(R Z7788 u116 116),Z567⟩,⟨Z1389,(R (R (R Z5612 u90 90) u96 96) u112 112),Z1389,Z1389⟩,⟨(R u107 Z2232 107),Z6833,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3252,(R Z7320 u16 16),Z3252,Z3252⟩⟩,⟨⟨(R u78 Z805 78),(R Z4861 u96 96),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1590,(R (R Z5746 u93 93) u112 112),Z1590,Z1590⟩,⟨(R Z2457 u16 16),(R Z6939 u70 70),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3500,Z7428,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3773,Z7578,(R u84 Z173 84)⟩,⟨Z1111,(R Z5247 u93 93),Z1111,Z1111⟩,⟨(R u109 Z1930 109),(R Z6058 u70 70),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2776,Z7107,Z2776,Z2776⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4382 u87 87) u96 96),Z7694,(R Z378 u16 16)⟩,⟨Z1257,(R Z5499 u112 112),Z1257,Z1257⟩,⟨Z2078,Z6734,Z2078,Z2078⟩,⟨(R u113 Z2937 113),Z7236,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z608,(R Z4693 u112 112),(R Z7846 u116 116),Z608⟩,⟨Z1419,(R (R Z5652 u90 90) u126 126),Z1419,Z1419⟩,⟨(R u43 Z2251 43),Z6863,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3317,(R Z7349 u16 16),Z3317,Z3317⟩⟩,⟨⟨(R Z907 u20 20),Z4885,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1636,(R Z5768 u96 96),Z1636,Z1636⟩,⟨(R u113 Z2515 113),(R Z6964 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3564,Z7447,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3574,Z7454,(R u1 Z9 1)⟩,⟨(R Z934 u90 90),(R (R Z4896 u112 112) u126 126),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5774 u96 96) u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2520 113),(R Z6971 u70 70),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3797,Z7586,(R u84 Z179 84)⟩,⟨Z1122,(R (R Z5258 u93 93) u96 96),Z1122,Z1122⟩,⟨Z1955,(R Z6108 u16 16),Z1955,Z1955⟩,⟨(R Z2784 u126 126),Z7112,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z389,(R (R Z4416 u87 87) u126 126),Z7701,Z389⟩,⟨Z1276,(R (R (R Z5511 u87 87) u90 90) u96 96),Z1276,Z1276⟩,⟨Z2087,Z6741,Z2087,Z2087⟩,⟨Z2966,Z7244,Z2966,Z2966⟩⟩,⟨⟨Z615,(R (R Z4704 u112 112) u126 126),Z615,Z615⟩,⟨(R u124 (R u84 Z1448 84) 124),(R Z5662 u93 93),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u107 Z2277 107),(R Z6876 u116 116),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3322,(R Z7356 u16 16),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3616,Z7483,(R u65 Z32 65)⟩,⟨(R u84 Z1020 84),(R (R Z4986 u90 90) u112 112),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1774,(R Z5800 u126 126),Z1774,Z1774⟩,⟨(R u113 Z2557 113),(R Z7002 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3855,(R Z7618 u116 116),(R u65 Z237 65)⟩,⟨Z1149,(R Z5296 u126 126),Z1149,Z1149⟩,⟨(R Z1994 u70 70),Z6316,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2827,Z7146,Z2827,Z2827⟩⟩,⟨⟨Z463,Z4512,Z7734,Z463⟩,⟨Z1317,(R (R Z5547 u87 87) u96 96),Z1317,Z1317⟩,⟨Z2175,(R Z6772 u16 16),Z2175,Z2175⟩,⟨(R u107 Z3042 107),(R Z7278 u116 116),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u78 Z710 78),(R Z4782 u126 126),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1526,(R Z5696 u126 126),Z1526,Z1526⟩,⟨(R u109 Z2320 109),(R Z6902 u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3378,(R Z7381 u16 16),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3682,Z7515,(R u65 Z69 65)⟩,⟨Z1057,(R (R Z5019 u96 96) u126 126),Z1057,Z1057⟩,⟨Z1833,(R Z5831 u112 112),Z1833,Z1833⟩,⟨(R (R Z2654 u20 20) u60 60),Z7043,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z318,(R Z4032 u112 112),Z7648,Z318⟩,⟨Z1165,(R Z5435 u90 90),Z1165,Z1165⟩,⟨Z2043,Z6434,Z2043,Z2043⟩,⟨Z2850,Z7190,Z2850,Z2850⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4570 u96 96) u112 112),Z7773,(R u107 Z542 107)⟩,⟨Z1360,(R (R Z5588 u90 90) u96 96),Z1360,Z1360⟩,⟨(R u43 Z2216 43),Z6809,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u109 Z3145 109),(R Z7304 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z755,(R (R Z4833 u90 90) u112 112),Z755,Z755⟩,⟨Z1579,(R (R Z5727 u93 93) u112 112),Z1579,Z1579⟩,⟨(R u109 Z2360 109),(R (R Z6924 u16 16) u70 70),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3462,Z7415,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,(R Z7559 u116 116),(R u65 Z130 65)⟩,⟨Z1100,(R Z5217 u112 112),Z1100,Z1100⟩,⟨(R Z1884 u116 116),(R Z5865 u112 112),(R Z1884 u116 116),(R Z1884 u116 116)⟩,⟨Z2754,Z7083,Z2754,Z2754⟩⟩,⟨⟨Z354,Z4252,Z7674,Z354⟩,⟨(R Z1223 u20 20),(R (R Z5471 u96 96) u126 126),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2060,(R Z6718 u70 70),Z2060,Z2060⟩,⟨(R (R Z2888 u116 116) u128 128),Z7219,(R (R Z2888 u116 116) u128 128),(R (R Z2888 u116 116) u128 128)⟩⟩,⟨⟨Z589,(R Z4644 u126 126),Z7800,Z589⟩,⟨Z1403,(R (R Z5623 u90 90) u126 126),Z1403,Z1403⟩,⟨(R u107 Z2237 107),Z6848,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3262 u128 128),(R Z7329 u16 16),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4867 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1619 u87 87) u93 93) u96 96),(R Z5755 u96 96),(R (R (R Z1619 u87 87) u93 93) u96 96),(R (R (R Z1619 u87 87) u93 93) u96 96)⟩,⟨(R u49 Z2499 49),(R Z6948 u70 70),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3519,Z7434,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3582,Z7458,(R u65 Z19 65)⟩,⟨(R Z957 u20 20),(R Z4927 u96 96),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1731,(R (R Z5779 u96 96) u112 112),Z1731,Z1731⟩,⟨(R u49 Z2524 49),(R Z6975 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3811,Z7593,(R u84 Z184 84)⟩,⟨Z1128,(R Z5268 u96 96),Z1128,Z1128⟩,⟨Z1964,Z6122,Z1964,Z1964⟩,⟨Z2790,Z7122,Z2790,Z2790⟩⟩,⟨⟨(R Z402 u70 70),(R Z4440 u90 90),(R Z7707 u116 116),(R Z402 u70 70)⟩,⟨(R Z1304 u90 90),(R (R Z5521 u87 87) u93 93),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R Z2096 u112 112),Z6749,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7251,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4716 u126 126),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1468,(R (R Z5667 u96 96) u112 112),Z1468,Z1468⟩,⟨(R u45 Z2300 45),(R Z6887 u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3327,(R Z7360 u16 16),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3632,(R Z7496 u116 116),(R u1 Z37 1)⟩,⟨(R u84 Z1027 84),Z4996,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1779,(R Z5807 u112 112),Z1779,Z1779⟩,⟨(R u49 Z2579 49),(R Z7006 u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z263,Z3873,Z7634,Z263⟩,⟨Z1153,(R (R Z5305 u112 112) u126 126),Z1153,Z1153⟩,⟨Z2017,Z6350,Z2017,Z2017⟩,⟨(R Z2837 u87 87),Z7160,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z479,(R (R Z4536 u93 93) u112 112),Z7738,Z479⟩,⟨Z1321,(R (R Z5557 u87 87) u126 126),Z1321,Z1321⟩,⟨Z2195,Z6782,Z2195,Z2195⟩,⟨(R u124 Z3094 124),Z7288,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),(R Z4808 u112 112),(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨Z1534,(R Z5703 u126 126),Z1534,Z1534⟩,⟨(R u109 Z2324 109),(R Z6907 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3395,Z7398,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z88,Z3707,Z7531,Z88⟩,⟨Z1067,(R Z5031 u112 112),Z1067,Z1067⟩,⟨Z1849,(R Z5841 u126 126),Z1849,Z1849⟩,⟨(R u49 Z2694 49),(R Z7053 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z330,(R Z4084 u96 96),(R Z7655 u116 116),Z330⟩,⟨Z1201,(R Z5444 u96 96),Z1201,Z1201⟩,⟨Z2048,Z6460,Z2048,Z2048⟩,⟨(R u64 Z2854 64),Z7194,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4581 u96 96) u126 126),Z7778,(R u107 Z551 107)⟩,⟨Z1367,(R (R (R Z5598 u90 90) u93 93) u96 96),Z1367,Z1367⟩,⟨(R u43 Z2224 43),Z6820,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u64 Z3173 64),(R Z7310 u16 16),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨Z767,(R Z4844 u112 112),Z767,Z767⟩,⟨Z1583,(R (R Z5736 u93 93) u126 126),Z1583,Z1583⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6930 u16 16) u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3488,Z7419,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z159,Z3762,Z7569,Z159⟩,⟨Z1104,(R (R Z5225 u87 87) u96 96),Z1104,Z1104⟩,⟨(R Z1888 u116 116),Z5978,(R Z1888 u116 116),(R Z1888 u116 116)⟩,⟨Z2759,Z7089,Z2759,Z2759⟩⟩,⟨⟨Z360,(R Z4332 u96 96),(R Z7679 u116 116),Z360⟩,⟨(R u84 Z1239 84),(R Z5476 u112 112),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2064,(R Z6724 u70 70),Z2064,Z2064⟩,⟨Z2893,Z7228,Z2893,Z2893⟩⟩,⟨⟨Z593,(R Z4668 u126 126),Z7819,Z593⟩,⟨Z1409,(R (R Z5636 u90 90) u126 126),Z1409,Z1409⟩,⟨(R u107 Z2241 107),Z6852,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u64 Z3272 64),(R Z7336 u16 16),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4872,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1623 u87 87) u96 96),(R Z5760 u96 96),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u113 Z2508 113),(R (R Z6954 u70 70) u116 116),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3546,Z7438,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3593,Z7465,(R u65 Z23 65)⟩,⟨Z962,(R Z4961 u112 112),Z962,Z962⟩,⟨Z1748,(R Z5785 u96 96),Z1748,Z1748⟩,⟨(R u49 Z2529 49),(R Z6980 u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z189,Z3818,Z7599,Z189⟩,⟨Z1136,(R (R Z5272 u96 96) u112 112),Z1136,Z1136⟩,⟨Z1975,Z6178,Z1975,Z1975⟩,⟨Z2807,Z7133,Z2807,Z2807⟩⟩,⟨⟨Z406,(R (R Z4464 u90 90) u126 126),(R Z7718 u116 116),Z406⟩,⟨Z1309,(R (R (R Z5537 u87 87) u93 93) u112 112),Z1309,Z1309⟩,⟨(R Z2100 u112 112),Z6758,(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R u43 Z3019 43),Z7258,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4741 u96 96),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1488,(R Z5678 u126 126),Z1488,Z1488⟩,⟨(R u45 Z2311 45),(R Z6891 u70 70),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3351,(R Z7366 u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3641,Z7503,(R u1 Z41 1)⟩,⟨(R (R u84 Z1037 84) u116 116),(R (R Z5007 u93 93) u112 112),(R (R u84 Z1037 84) u116 116),(R (R u84 Z1037 84) u116 116)⟩,⟨Z1784,(R Z5816 u126 126),Z1784,Z1784⟩,⟨(R u113 Z2614 113),(R Z7019 u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z271 u14 14),Z3878,(R Z7638 u116 116),(R Z271 u14 14)⟩,⟨Z1157,(R (R Z5418 u87 87) u90 90),Z1157,Z1157⟩,⟨Z2022,Z6406,Z2022,Z2022⟩,⟨Z2841,(R Z7177 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R u78 Z496 78),(R Z4554 u96 96),Z7755,(R u78 Z496 78)⟩,⟨Z1325,(R (R Z5572 u87 87) u112 112),Z1325,Z1325⟩,⟨Z2202,Z6791,Z2202,Z2202⟩,⟨(R u124 (R Z3102 u116 116) 124),(R Z7296 u16 16),(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨(R u78 (R Z723 u70 70) 78),(R Z4814 u87 87),(R u78 (R Z723 u70 70) 78),(R u78 (R Z723 u70 70) 78)⟩,⟨(R (R (R (R Z1567 u90 90) u93 93) u96 96) u126 126),(R (R Z5710 u93 93) u96 96),(R (R (R (R Z1567 u90 90) u93 93) u96 96) u126 126),(R (R (R (R Z1567 u90 90) u93 93) u96 96) u126 126)⟩,⟨(R u109 Z2328 109),(R Z6911 u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3417,Z7404,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3713,Z7535,(R u65 Z115 65)⟩,⟨(R Z1091 u87 87),(R Z5042 u112 112),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1859,(R Z5848 u126 126),Z1859,Z1859⟩,⟨(R u113 Z2714 113),(R Z7062 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z341,(R Z4116 u126 126),Z7661,Z341⟩,⟨Z1209,(R (R Z5459 u93 93) u112 112),Z1209,Z1209⟩,⟨Z2052,Z6572,Z2052,Z2052⟩,⟨(R u64 Z2858 64),Z7200,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4586 u96 96),Z7783,(R u107 Z558 107)⟩,⟨Z1383,(R (R Z5609 u90 90) u96 96),Z1383,Z1383⟩,⟨(R u107 Z2228 107),Z6826,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3211,(R Z7316 u16 16),Z3211,Z3211⟩⟩,⟨⟨Z775,(R (R Z4857 u93 93) u126 126),Z775,Z775⟩,⟨Z1587,(R Z5742 u93 93),Z1587,Z1587⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6935 u70 70),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3495,Z7425,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3767,(R Z7573 u116 116),(R Z166 u20 20)⟩,⟨Z1108,(R (R Z5237 u90 90) u96 96),Z1108,Z1108⟩,⟨(R u109 Z1918 109),(R Z6042 u70 70),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2770,Z7099,Z2770,Z2770⟩⟩,⟨⟨Z369,(R Z4362 u126 126),Z7689,Z369⟩,⟨(R (R Z1251 u87 87) u96 96),(R Z5492 u126 126),(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,⟨Z2068,(R Z6729 u70 70),Z2068,Z2068⟩,⟨(R u113 Z2924 113),Z7232,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z603,(R Z4676 u112 112),(R Z7835 u116 116),Z603⟩,⟨Z1413,(R (R (R Z5645 u90 90) u112 112) u126 126),Z1413,Z1413⟩,⟨(R u43 Z2246 43),Z6857,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u64 Z3279 64),(R Z7344 u16 16),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R Z904 u20 20),Z4879,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1630,(R Z5764 u96 96),Z1630,Z1630⟩,⟨(R u113 Z2512 113),(R Z6960 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3555,Z7444,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3608,(R Z7474 u116 116),(R u65 Z27 65)⟩,⟨(R Z988 u87 87),(R Z4975 u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1756,Z5792,Z1756,Z1756⟩,⟨(R u113 Z2553 113),(R Z6989 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3842,Z7606,(R u1 Z206 1)⟩,⟨(R Z1144 u70 70),(R Z5280 u112 112),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1990,(R Z6262 u16 16),Z1990,Z1990⟩,⟨Z2816,Z7139,Z2816,Z2816⟩⟩,⟨⟨(R u65 Z446 65),(R Z4494 u112 112),(R Z7725 u116 116),(R u65 Z446 65)⟩,⟨Z1313,(R (R Z5543 u87 87) u96 96),Z1313,Z1313⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6768 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7266,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4749 u126 126),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1520,(R Z5688 u112 112),Z1520,Z1520⟩,⟨(R u109 Z2315 109),(R (R Z6896 u70 70) u116 116),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3359,(R (R Z7372 u16 16) u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3671,(R Z7507 u116 116),(R u1 Z45 1)⟩,⟨(R (R u84 Z1041 84) u116 116),(R Z5014 u96 96),(R (R u84 Z1041 84) u116 116),(R (R u84 Z1041 84) u116 116)⟩,⟨(R u107 Z1819 107),(R Z5823 u112 112),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R (R Z2650 u20 20) u60 60),(R Z7025 u70 70),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z308,Z3885,Z7643,Z308⟩,⟨Z1161,(R (R Z5429 u87 87) u126 126),Z1161,Z1161⟩,⟨Z2032,Z6420,Z2032,Z2032⟩,⟨(R u64 Z2845 64),(R Z7181 u16 16),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z512,(R Z4562 u96 96),Z7769,Z512⟩,⟨Z1329,(R (R (R Z5579 u87 87) u112 112) u126 126),Z1329,Z1329⟩,⟨(R u43 Z2210 43),Z6798,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u45 Z3108 45),(R Z7300 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4824 u87 87) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1575,(R (R (R Z5715 u93 93) u96 96) u126 126),Z1575,Z1575⟩,⟨(R u45 Z2332 45),(R (R Z6920 u16 16) u70 70),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3434,Z7411,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3733,Z7550,(R u65 Z125 65)⟩,⟨Z1096,(R Z5050 u112 112),Z1096,Z1096⟩,⟨Z1867,(R Z5856 u112 112),Z1867,Z1867⟩,⟨(R u113 Z2725 113),Z7073,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4234 u112 112),Z7667,(R Z350 u87 87)⟩,⟨Z1216,(R Z5466 u96 96),Z1216,Z1216⟩,⟨Z2056,(R Z6612 u116 116),Z2056,Z2056⟩,⟨Z2870,Z7209,Z2870,Z2870⟩⟩,⟨⟨Z579,(R Z4616 u126 126),Z7791,Z579⟩,⟨Z1391,(R (R Z5613 u90 90) u96 96),Z1391,Z1391⟩,⟨(R u107 Z2233 107),Z6837,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3255,(R Z7321 u16 16),Z3255,Z3255⟩⟩,⟨⟨Z808,(R Z4862 u96 96),Z808,Z808⟩,⟨Z1591,(R (R Z5748 u93 93) u126 126),Z1591,Z1591⟩,⟨(R u49 Z2490 49),(R Z6940 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3501,(R Z7429 u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3774,Z7579,(R u84 Z175 84)⟩,⟨Z1112,(R Z5248 u96 96),Z1112,Z1112⟩,⟨(R u109 Z1931 109),(R Z6068 u70 70),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2779,Z7108,Z2779,Z2779⟩⟩,⟨⟨Z384,(R (R Z4384 u87 87) u96 96),Z7695,Z384⟩,⟨Z1258,(R (R Z5501 u112 112) u126 126),Z1258,Z1258⟩,⟨Z2079,Z6735,Z2079,Z2079⟩,⟨Z2942,Z7238,Z2942,Z2942⟩⟩,⟨⟨Z610,(R Z4694 u112 112),Z610,Z610⟩,⟨Z1425,(R (R Z5653 u93 93) u96 96),Z1425,Z1425⟩,⟨(R u107 Z2270 107),(R Z6869 u116 116),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3318,(R Z7351 u16 16),Z3318,Z3318⟩⟩,⟨⟨Z908,(R Z4887 u126 126),Z908,Z908⟩,⟨(R u64 Z1638 64),(R (R Z5769 u96 96) u112 112),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2516 113),(R Z6965 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3566,Z7449,Z3566,Z3566⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32975 ok32975)
