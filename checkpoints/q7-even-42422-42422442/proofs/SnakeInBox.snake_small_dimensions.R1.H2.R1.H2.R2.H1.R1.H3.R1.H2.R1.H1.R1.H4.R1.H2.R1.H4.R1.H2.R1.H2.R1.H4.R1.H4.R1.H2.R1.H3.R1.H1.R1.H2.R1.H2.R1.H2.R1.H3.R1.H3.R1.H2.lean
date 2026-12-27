import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s32136 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 57349) (lf 57349)) (node (lf 61026184060971) (lf 109962437656616) (lf 61026184060971) (lf 61026184060971)) (node (lf 128106595131529) (lf 9150593983432754987092) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150666052579048063144) (lf 9003074047650059616292) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1663115) (lf 1008913530189774888) (lf 1663115) (lf 1663115)) (node (lf 7852154901) (lf 1008906378532012078) (lf 7852154901) (lf 7852154901)) (node (lf 53331750395977) (lf 14966718512) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946281) (lf 7674728336952530599984) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10551960982613777399822) (lf 1117009268907638868) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1116998273120780456) (lf 9371810780636921724982) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 729173) (lf 8560081958509419560968) (lf 729173) (lf 729173)) (node (lf 2039929) (lf 8781695128555888640080) (lf 2039929) (lf 2039929))) (node (node (lf 101716168335525) (lf 9150449838557864919070) (lf 101716168335525) (lf 101716168335525)) (node (lf 11806208975238779568176) (lf 7822347334334842257472) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876069) (lf 91263491948564) (lf 1876069) (lf 1876069)) (lf 3359007))) (node (node (node (lf 1597587) (lf 3342697) (lf 1597587) (lf 1597587)) (node (lf 91277957943850287122169870) (lf 136350717116456) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15772262603) (lf 139654083887216) (lf 15772262603) (lf 15772262603)) (node (lf 16846250155) (lf 8560118003799113007142) (lf 16846250155) (lf 16846250155))) (node (node (lf 43433863667727) (lf 131954482479150) (lf 43433863667727) (lf 43433863667727)) (node (lf 34638307581975) (lf 927847081589604398) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709085556937) (lf 14966980688) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192074449) (lf 101167015591986) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1368227) (lf 16644595832) (lf 1368227) (lf 1368227)) (node (lf 104466155454634) (lf 136351656640566) (lf 104466155454634) (lf 104466155454634)) (node (lf 680011) (lf 104462731952136) (lf 680011) (lf 680011)) (lf 9187586568371679461560)) (node (node (lf 128105521225897) (lf 8265069173412979130398) (lf 128105521225897) (lf 128105521225897)) (node (lf 97926681079912863791333380) (lf 7600977402648716738632) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 13959299092) (lf 16443547845) (lf 16443547845)) (lf 3162411))) (node (node (node (lf 4764803079) (lf 3375481) (lf 4764803079) (lf 4764803079)) (node (lf 7583703085) (lf 8264979109117012951084) (lf 7583703085) (lf 7583703085)) (node (lf 1062963875027697860) (lf 129756532932628) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507057627309) (lf 101166478721066) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 149538950479886) (lf 878307492936286266) (lf 149538950479886) (lf 149538950479886)) (node (lf 105015642841239) (lf 1008919572671741998) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762974726248130400632900) (lf 9002650693891923230728) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880243) (lf 114361557975096) (lf 16577880243) (lf 16577880243))) (node (node (lf 88859811084653856798556166) (lf 837756396002197534) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 35738356211743) (lf 112162668904506) (lf 35738356211743) (lf 35738356211743)) (node (lf 794719) (lf 765690006005432334) (lf 794719) (lf 794719)) (lf 14093884496544365527102)) (node (node (lf 129205167038635) (lf 774711497971826728) (lf 129205167038635) (lf 129205167038635)) (node (lf 5302198343) (lf 9371954905720602493000) (lf 5302198343) (lf 5302198343)) (node (lf 16577847527) (lf 93469494558756) (lf 16577847527) (lf 16577847527)) (lf 3244349))) (node (node (node (lf 73733) (lf 878296495940796446) (lf 73733) (lf 73733)) (node (lf 102816619585683) (lf 8855392013067104190508) (lf 102816619585683) (lf 102816619585683)) (node (lf 131405532684431) (lf 116009885728810) (lf 131405532684431) (lf 131405532684431)) (node (lf 110621361578709332567834670) (lf 8781713122063677227050) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10671546503) (lf 13087801408) (lf 10671546503) (lf 10671546503)) (node (lf 66524816023607) (lf 1144050653250650158) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827033) (lf 7010510420318724866056) (lf 1827033) (lf 1827033)) (node (lf 8523817079) (lf 1099008059235991612) (lf 8523817079) (lf 8523817079))) (node (node (lf 26940786663433) (lf 7822239229252087496734) (lf 26940786663433) (lf 26940786663433)) (node (lf 140200686117051) (lf 9372062984415078187066) (lf 140200686117051) (lf 140200686117051)) (node (lf 876647) (lf 107761669537806) (lf 876647) (lf 876647)) (lf 3326211)) (node (node (lf 59927477755949) (lf 7600896320263237877800) (lf 59927477755949) (lf 59927477755949)) (node (lf 57729259970569) (lf 123158993305676) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803303) (lf 855774093315112996) (lf 136905372803303) (lf 136905372803303)) (lf 3424585)))) (node (node (node (node (lf 1106053) (lf 3473761) (lf 1106053) (lf 1106053)) (node (lf 34637904994319) (lf 9150503887250951602216) (lf 34637904994319) (lf 34637904994319)) (node (lf 128107668906121) (lf 131955623329876) (lf 128107668906121) (lf 128107668906121)) (node (lf 9150666052578913616040) (lf 6494019617145101828134) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1417355) (lf 878301994438541356) (lf 1417355) (lf 1417355)) (node (lf 3825508373) (lf 1144014369366392878) (lf 3825508373) (lf 3825508373)) (node (lf 6510223437) (lf 14161477688) (lf 6510223437) (lf 6510223437)) (node (lf 62129856913457) (lf 8707800048277673082928) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12819095703) (lf 14228676692) (lf 12819095703) (lf 12819095703)) (node (lf 136352328261800) (lf 8265060179407863906358) (lf 136352328261800) (lf 136352328261800)) (node (lf 8120901705) (lf 97865662087176) (lf 8120901705) (lf 8120901705)) (node (lf 13872496543863466033208) (lf 130855843250256) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 97318121824393) (lf 7600959365160463040542) (lf 97318121824393) (lf 97318121824393)) (node (lf 1441187618913452080) (lf 113262583201856) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7047258149) (lf 1071954575231434772) (lf 7047258149) (lf 7047258149)) (lf 3490079))) (node (node (node (lf 2483200005) (lf 3309933) (lf 2483200005) (lf 2483200005)) (node (lf 3288719405) (lf 864785690750468140) (lf 3288719405) (lf 3288719405)) (node (lf 1679437) (lf 1062965519663857672) (lf 1679437) (lf 1679437)) (node (lf 62129722712141) (lf 104464745218086) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 86871016292486) (lf 139648916504622) (lf 86871016292486) (lf 86871016292486)) (node (lf 93696104703966975552176150) (lf 12885426222) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1008921229322191048) (lf 15839518828) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 132507057856689) (lf 11945869362) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 95119098552453) (lf 8264898036627138740254) (lf 95119098552453) (lf 95119098552453)) (node (lf 1126004372998078634) (lf 9150449853951027707962) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 614427) (lf 114358336749576) (lf 614427) (lf 614427)) (lf 8523833459)) (node (node (lf 8560118009301034123428) (lf 8265096195010743402526) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 125907840344261) (lf 112163608428616) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 16375513108) (lf 1892455) (lf 1892455)) (lf 3326251))) (node (node (node (lf 9597689991) (lf 3473785) (lf 9597689991) (lf 9597689991)) (node (lf 7583834161) (lf 105564659515436) (lf 7583834161) (lf 7583834161)) (node (lf 100949364644900102929465414) (lf 1004399484933111844) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8855504637150434525356) (lf 1062942977796046890) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 115460667523219) (lf 12483584058) (lf 115460667523219) (lf 115460667523219)) (node (lf 135802505322663) (lf 1008922871206674478) (lf 135802505322663) (lf 135802505322663)) (node (lf 118761551708356) (lf 74770817384456) (lf 118761551708356) (lf 118761551708356)) (node (lf 8121131123) (lf 1098982770468175932) (lf 8121131123) (lf 8121131123))) (node (node (lf 127005875298439) (lf 927828389891784734) (lf 127005875298439) (lf 127005875298439)) (node (lf 69823350956063) (lf 8855364999165921312826) (lf 69823350956063) (lf 69823350956063)) (node (lf 1843423) (lf 792711603769704462) (lf 1843423) (lf 1843423)) (lf 140204578824383)) (node (node (lf 1053936882281627786) (lf 900812289283047464) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15503794375) (lf 136352864600136) (lf 15503794375) (lf 15503794375)) (node (lf 15503777959) (lf 8707655926492527198244) (lf 15503777959) (lf 15503777959)) (lf 3473729))) (node (node (node (lf 4899282953) (lf 900827138461597726) (lf 4899282953) (lf 4899282953)) (node (lf 1089971177395601554) (lf 9371954890327439704108) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8781650092566125265038) (lf 116010288382000) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735783) (lf 8560118009296671146032) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3825377289) (lf 13423108168) (lf 3825377289) (lf 3825377289)) (node (lf 8120705081) (lf 7600896327959819272246) (lf 8120705081) (lf 8120705081)) (node (lf 1728711) (lf 765686707470549000) (lf 1728711) (lf 1728711)) (node (lf 8523800679) (lf 7674728344649111994430) (lf 8523800679) (lf 8523800679))) (node (node (lf 57727112241161) (lf 7084387480700872769566) (lf 57727112241161) (lf 57727112241161)) (node (lf 140200551866551) (lf 7822320312737077985344) (lf 140200551866551) (lf 140200551866551)) (node (lf 1990885) (lf 130851414065166) (lf 1990885) (lf 1990885)) (lf 3293455)) (node (node (lf 130304007577771) (lf 7527136365566029725736) (lf 130304007577771) (lf 130304007577771)) (node (lf 99135754527527676485877768) (lf 136353133035596) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 128108608430249) (lf 1071946878650122276) (lf 128108608430249) (lf 128108608430249)) (lf 3359055)))) (node (node (node (node (lf 1597573) (lf 3162467) (lf 1597573) (lf 1597573)) (node (lf 25841409253391) (lf 9150512894450206359592) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560262138234951729288) (lf 9150666047623862812768) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7181262891) (lf 6789194543922755797030) (lf 7181262891) (lf 7181262891))) (node (node (lf 1679533) (lf 1144021519279570988) (lf 1679533) (lf 1679533)) (node (lf 7852236837) (lf 954865381221548078) (lf 7852236837) (lf 7852236837)) (node (lf 7583965257) (lf 129757338239036) (lf 7583965257) (lf 7583965257)) (node (lf 62129722499121) (lf 8781695110963702595632) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1843359) (lf 15033172035) (lf 1843359) (lf 1843359)) (node (lf 33539064487979) (lf 113261912113206) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564368585) (lf 936823494652952584) (lf 14564368585) (lf 14564368585)) (node (lf 136905775554745) (lf 130857453863016) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 128104447402121) (lf 109961766567966) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115624272048) (lf 9150593972437638709312) (lf 106115624272048) (lf 106115624272048)) (node (lf 6778560549) (lf 1098979471933243412) (lf 6778560549) (lf 6778560549)) (lf 3227941))) (node (node (node (lf 11074084997) (lf 3309935) (lf 11074084997) (lf 11074084997)) (node (lf 62125695688745) (lf 1008900880973807660) (lf 62125695688745) (lf 62125695688745)) (node (lf 114912724082885) (lf 950360685974847502) (lf 114912724082885) (lf 114912724082885)) (node (lf 110016382146554406048989228) (lf 7674638261661448142890) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 113260302033030) (lf 900827140072210486) (lf 113260302033030) (lf 113260302033030)) (node (lf 101717107957911) (lf 1080973869248479278) (lf 101717107957911) (lf 101717107957911)) (node (lf 1080987069898653896) (lf 6051171642093026263048) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1085498367919587504) (lf 134152364916786) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 8412490009117514285188) (lf 7379472335485979164702) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362575917) (lf 7600959380553625829434) (lf 4362575917) (lf 4362575917)) (node (lf 2056415) (lf 130851011411976) (lf 2056415) (lf 2056415)) (lf 17114816747)) (node (node (lf 8560118009301034107016) (lf 8855446048566051340318) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 125908377247941) (lf 9150512912042392404040) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927751) (lf 6567806592340562624548) (lf 7449927751) (lf 7449927751)) (lf 3326257))) (node (node (node (lf 10134610055) (lf 3416479) (lf 10134610055) (lf 10134610055)) (node (lf 132504104607917) (lf 9150485875051465343020) (lf 132504104607917) (lf 132504104607917)) (node (lf 100949364644899552838074382) (lf 122606552842276) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1957999) (lf 104465013653546) (lf 1957999) (lf 1957999))) (node (node (lf 696341) (lf 900827140743299136) (lf 696341) (lf 696341)) (node (lf 9076626847213796245654) (lf 1080987063388209198) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 974937) (lf 738665109706276872) (lf 974937) (lf 974937)) (node (lf 136905641205973) (lf 13153894460) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 8486322021408760414342) (lf 1116979577059917854) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 34638576082975) (lf 116560715481146) (lf 34638576082975) (lf 34638576082975)) (node (lf 1843297) (lf 101164599672846) (lf 1843297) (lf 1843297)) (lf 1148555359906676926)) (node (node (lf 26941055131685) (lf 1080956277062221864) (lf 26941055131685) (lf 26941055131685)) (node (lf 8486430125394151096454) (lf 8855365009061525962828) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642341) (lf 7231925407792333471780) (lf 66528037642341) (lf 66528037642341)) (lf 3178821))) (node (node (node (lf 109960357789828) (lf 10603487262) (lf 109960357789828) (lf 109960357789828)) (node (lf 3825623077) (lf 9372062976718496792620) (lf 3825623077) (lf 3825623077)) (node (lf 53331750412365) (lf 950367285326413872) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773452495) (lf 1062946276330930224) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1261056277933637640) (lf 1117004870861127756) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 66524816023593) (lf 9150422830154240180278) (lf 66524816023593) (lf 66524816023593)) (node (lf 2023647) (lf 8560054936911655288840) (lf 2023647) (lf 2023647)) (node (lf 16712130791) (lf 127556100358206) (lf 16712130791) (lf 16712130791))) (node (node (lf 31338833158153) (lf 9150422816960100646942) (lf 31338833158153) (lf 31338833158153)) (node (lf 1144019871287689398) (lf 109964048269376) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1990887) (lf 828752495148040212) (lf 1990887) (lf 1990887)) (lf 3490065)) (node (node (lf 11879686309) (lf 105564391079976) (lf 11879686309) (lf 11879686309)) (node (lf 110514274869385) (lf 8855446074954330406990) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835899593) (lf 104464611000356) (lf 136904835899593) (lf 136904835899593)) (lf 3539279)))) (node (node (node (node (lf 1597575) (lf 3178857) (lf 1597575) (lf 1597575)) (node (lf 34637770711055) (lf 8855446054063609479208) (lf 34637770711055) (lf 34637770711055)) (node (lf 5302231115) (lf 9372063005305799114848) (lf 5302231115) (lf 5302231115)) (node (lf 15906726059) (lf 8560081975002093977638) (lf 15906726059) (lf 15906726059))) (node (node (lf 2080497671) (lf 105564055535662) (lf 2080497671) (lf 2080497671)) (node (lf 31339772796967) (lf 12482723886) (lf 31339772796967) (lf 31339772796967)) (node (lf 132505178595533) (lf 778300) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577312604388730732592) (lf 130853695766576) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 319523) (lf 16107462768) (lf 319523) (lf 319523)) (node (lf 105015911276715) (lf 9150593966940080570422) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711885001) (lf 9127297032) (lf 16711885001) (lf 16711885001)) (lf 136904835801273)) (node (node (lf 101716168319113) (lf 9150503881753393463326) (lf 101716168319113) (lf 101716168319113)) (node (lf 1630403) (lf 131954281152576) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 134148203708436) (lf 15638241445) (lf 15638241445)) (lf 3211559))) (node (node (node (lf 13221798021) (lf 3482023) (lf 13221798021) (lf 13221798021)) (node (lf 35737416605737) (lf 7379517379178834346028) (lf 35737416605737) (lf 35737416605737)) (node (lf 130306155323589) (lf 122606552645652) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057873069) (lf 801734196187250730) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5436219407) (lf 1080971125167358006) (lf 5436219407) (lf 5436219407)) (node (lf 135802505339063) (lf 927853678659469358) (lf 135802505339063) (lf 135802505339063)) (node (lf 1990867) (lf 6789041405042750504968) (lf 1990867) (lf 1990867)) (node (lf 1085497268139327664) (lf 12348522552) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 30239724216359) (lf 8855211861385427648542) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738356244527) (lf 109963645616186) (lf 35738356244527) (lf 35738356244527)) (node (lf 137453853360330) (lf 6567779558648170446862) (lf 137453853360330) (lf 137453853360330)) (lf 1144052310303654074)) (node (node (lf 90068884532267570048622626) (lf 131951999451166) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8412634141899923931268) (lf 116561655005256) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040927463) (lf 7674611236765148987428) (lf 16040927463) (lf 16040927463)) (lf 3506487))) (node (node (node (lf 13356032135) (lf 3441023) (lf 13356032135) (lf 13356032135)) (node (lf 131954281685164) (lf 112161729380396) (lf 131954281685164) (lf 131954281685164)) (node (lf 131405666967751) (lf 14966620196) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826438324303) (lf 8560226092389193351210) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3691241495) (lf 1080971125838446656) (lf 3691241495) (lf 3691241495)) (node (lf 4362543159) (lf 1117024657037197358) (lf 4362543159) (lf 4362543159)) (node (lf 581655) (lf 6272640657369000624136) (lf 581655) (lf 581655)) (node (lf 1117027414004498644) (lf 13959299132) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 31338833174565) (lf 7084369466302363254814) (lf 31338833174565) (lf 31338833174565)) (node (lf 69823216672815) (lf 123157785346106) (lf 69823216672815) (lf 69823216672815)) (node (lf 1585320401457315920) (lf 9529950222) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3195139)) (node (node (lf 59926403964965) (lf 8264961092519480180776) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259986953) (lf 8265096220299510841420) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751488355205487820872) (lf 828752495416639524) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3342661))) (node (node (node (lf 109962438189188) (lf 1144021518340046878) (lf 109962438189188) (lf 109962438189188)) (node (lf 4094058517) (lf 900819985864507438) (lf 4094058517) (lf 4094058517)) (node (lf 5436465225) (lf 1044957720908464176) (lf 5436465225) (lf 5436465225)) (node (lf 1144046262788374734) (lf 7674701315354766327856) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 3959676955) (lf 13825761358) (lf 3959676955) (lf 3959676955)) (node (lf 136902151184567) (lf 7600923349557583544374) (lf 136902151184567) (lf 136902151184567)) (node (lf 9076798002143725928598) (lf 792708305234821128) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114783975) (lf 114362363281476) (lf 17114783975) (lf 17114783975))) (node (node (lf 57727649128457) (lf 7527136360068471586846) (lf 57727649128457) (lf 57727649128457)) (node (lf 1581121) (lf 8855355995265201438784) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 1071946878649925652) (lf 1925283) (lf 1925283)) (lf 3424537)) (node (node (lf 1062946280693907620) (lf 7822320299542938452008) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119311039013061) (lf 131955220676686) (lf 119311039013061) (lf 119311039013061)) (node (lf 136905372803241) (lf 8707800041680603316260) (lf 136905372803241) (lf 136905372803241)) (lf 3424599))))) (node (node (node (node (node (lf 90117) (lf 3375457) (lf 90117) (lf 90117)) (node (lf 34637904994343) (lf 9371846801737359360040) (lf 34637904994343) (lf 34637904994343)) (node (lf 128107668971721) (lf 123159530176596) (lf 128107668971721) (lf 128107668971721)) (node (lf 8855486620552901755048) (lf 129753378816036) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11476787339) (lf 13087604776) (lf 11476787339) (lf 11476787339)) (node (lf 4094107685) (lf 1080963973643681838) (lf 4094107685) (lf 4094107685)) (node (lf 62127843418185) (lf 116010825252920) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946257) (lf 8560172052492199690288) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10551960982613777367054) (lf 14227767331) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 136352328261814) (lf 9150485880549023481910) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510288969) (lf 8707655911099364409352) (lf 6510288969) (lf 6510288969)) (node (lf 66528306077753) (lf 127557308317776) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 92919941079177) (lf 105563719991326) (lf 92919941079177) (lf 92919941079177)) (node (lf 1441187619047702584) (lf 8265069192104676802624) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315726437) (lf 93462515236884) (lf 7315726437) (lf 7315726437)) (lf 3408159))) (node (node (node (lf 7158066364012550996100) (lf 3178861) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 91277957943850287122137102) (lf 139649252048936) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15772278987) (lf 139654620758136) (lf 15772278987) (lf 15772278987)) (node (lf 15772246187) (lf 1062940778772791334) (lf 15772246187) (lf 15772246187))) (node (node (lf 81605370723245044522893318) (lf 136352529055790) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 93694038668630720082395158) (lf 1008911876090232878) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 132505178579145) (lf 15570985064) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192074417) (lf 855781789896507442) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1400995) (lf 17047249022) (lf 1400995) (lf 1400995)) (node (lf 137451705688242) (lf 139650191573046) (lf 137451705688242) (lf 137451705688242)) (node (lf 1007699) (lf 7674728314962298044424) (lf 1007699) (lf 1007699)) (lf 1121531562716496056)) (node (node (lf 128104984289417) (lf 9150512888952648220702) (lf 128104984289417) (lf 128104984289417)) (node (lf 97926681115941660810297348) (lf 8265060189303468556360) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 15570108436) (lf 16443547813) (lf 16443547813)) (lf 3195179))) (node (node (node (lf 2617368583) (lf 3408249) (lf 2617368583) (lf 2617368583)) (node (lf 4362477609) (lf 8855274919476792344620) (lf 4362477609) (lf 4362477609)) (node (lf 1695823) (lf 1728532) (lf 1695823) (lf 1695823)) (node (lf 130307497500845) (lf 855777391849996330) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1225023082331226120) (lf 900827140340645946) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 135802505322675) (lf 1117005965339246638) (lf 135802505322675) (lf 135802505322675)) (node (lf 102762089264516544363790356) (lf 78074452492296) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16846315699) (lf 129754720993336) (lf 16846315699) (lf 16846315699))) (node (node (lf 88859811120682653817520134) (lf 864777994169073694) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823350956087) (lf 9371864826031473524794) (lf 69823350956087) (lf 69823350956087)) (node (lf 778319) (lf 7010528438015769264142) (lf 778319) (lf 778319)) (lf 14093884494345342271550)) (node (node (lf 129204227498123) (lf 94569274638376) (lf 129204227498123) (lf 129204227498123)) (node (lf 5302181895) (lf 9150666034429723279432) (lf 5302181895) (lf 5302181895)) (node (lf 16040911047) (lf 792723698397610020) (lf 16040911047) (lf 16040911047)) (lf 3350935))) (node (node (node (lf 335881) (lf 107212987285534) (lf 335881) (lf 335881)) (node (lf 133603213631667) (lf 116559775957036) (lf 133603213631667) (lf 133603213631667)) (node (lf 8781650092566125297862) (lf 122606955495466) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110620845065368920025317422) (lf 129753781469226) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12282224791) (lf 1144021520621748288) (lf 12282224791) (lf 12282224791)) (node (lf 3825655849) (lf 17046683694) (lf 3825655849) (lf 3825655849)) (node (lf 1777863) (lf 8560036922513145774088) (lf 1777863) (lf 1777863)) (node (lf 8121147447) (lf 15838576700) (lf 8121147447) (lf 8121147447))) (node (node (lf 57727649128487) (lf 8264961087021922041886) (lf 57727649128487) (lf 57727649128487)) (node (lf 140200686117047) (lf 139650460008506) (lf 140200686117047) (lf 140200686117047)) (node (lf 106994141370981130044981282) (lf 114358739402766) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3350935)) (node (node (lf 59927477723173) (lf 8264979106917989695528) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729796874249) (lf 9371954907919625748556) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789404841) (lf 936838887815741476) (lf 132506789404841) (lf 132506789404841)) (lf 3457353)))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 1138821) (lf 1138821)) (node (lf 61027123601455) (lf 112161460944936) (lf 61027123601455) (lf 61027123601455)) (node (lf 8560262142083443769540) (lf 9372026969911710318676) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449976939) (lf 765703200144965670) (lf 7449976939) (lf 7449976939))) (node (node (lf 1679499) (lf 1116999921515298860) (lf 1679499) (lf 1679499)) (node (lf 7852204069) (lf 864793387331960878) (lf 7852204069) (lf 7852204069)) (node (lf 7583965261) (lf 116011630624828) (lf 7583965261) (lf 7583965261)) (node (lf 62129856716849) (lf 8781587024572645507120) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12819095695) (lf 1080987068958376032) (lf 12819095695) (lf 12819095695)) (node (lf 1531963) (lf 9150503894947532996662) (lf 1531963) (lf 1531963)) (node (lf 729161) (lf 8560117987306438590472) (lf 729161) (lf 729161)) (node (lf 13872496543862660726840) (lf 134154378182736) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 128104984289447) (lf 8265042151815214858270) (lf 128104984289447) (lf 128104984289447)) (node (lf 12953575609) (lf 9371873836529263165504) (lf 12953575609) (lf 12953575609)) (node (lf 7315693637) (lf 11945787412) (lf 7315693637) (lf 7315693637)) (lf 3522847))) (node (node (node (lf 4630683653) (lf 3342701) (lf 4630683653) (lf 4630683653)) (node (lf 62125695688749) (lf 900814488306303020) (lf 62125695688749) (lf 62125695688749)) (node (lf 59928820162629) (lf 14161084424) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722662989) (lf 114360350015526) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 927828394254614662) (lf 139651063988270) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 93696104730989123407757334) (lf 1144019866924613678) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1080978823360118984) (lf 15973638254) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507057660081) (lf 104465550524466) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 125905692598437) (lf 92369580261406) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362575931) (lf 105565599039546) (lf 4362575931) (lf 4362575931)) (node (lf 1007643) (lf 8707908112678497615880) (lf 1007643) (lf 1007643)) (lf 8523833451)) (node (node (lf 8560081976655523119240) (lf 9150539910550412492830) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 112713432342661) (lf 9371864833728054919240) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449944167) (lf 6272640672762163413028) (lf 7449944167) (lf 7449944167)) (lf 3359023))) (node (node (node (lf 10134560903) (lf 3506553) (lf 10134560903) (lf 10134560903)) (node (lf 91882494649641645491191848) (lf 7527172396562072010796) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 100948774286038799349235726) (lf 950360687451242532) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1080994218401956012) (lf 1071950177185005610) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 172051) (lf 13087752250) (lf 172051) (lf 172051)) (node (lf 7010591510958326464662) (lf 1117009263874179118) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134154915848402) (lf 6272631650169745866760) (lf 134154915848402) (lf 134154915848402)) (node (lf 8121131109) (lf 12751192124) (lf 8121131109) (lf 8121131109))) (node (node (lf 819747502366670982) (lf 954849988058660894) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 34638576148527) (lf 113262180548666) (lf 34638576148527) (lf 34638576148527)) (node (lf 1827023) (lf 7010555459613533536270) (lf 1827023) (lf 1827023)) (lf 140204310388927)) (node (node (lf 8633913990596238000266) (lf 918826688060964904) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13490512007) (lf 9372062992111659581512) (lf 13490512007) (lf 13490512007)) (node (lf 9076870068535266164902) (lf 96768029491236) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506497))) (node (node (node (lf 110512261111943) (lf 1008913529518686238) (lf 110512261111943) (lf 110512261111943)) (node (lf 1089973376418857106) (lf 131952938975276) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8781650092016033906830) (lf 122607358148656) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192058063) (lf 101166881374256) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1261038683465875464) (lf 13423370312) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 466985) (lf 7822257256844736544822) (lf 466985) (lf 466985)) (node (lf 2023635) (lf 7010528434717234380808) (lf 2023635) (lf 2023635)) (node (lf 8523800631) (lf 8560172060188781084734) (lf 8523800631) (lf 8523800631))) (node (node (lf 31339370061861) (lf 7379535385880762466334) (lf 31339370061861) (lf 31339370061861)) (node (lf 140200551866527) (lf 8265042170506912530496) (lf 140200551866527) (lf 140200551866527)) (node (lf 1876163) (lf 747687700647411732) (lf 1876163) (lf 1876163)) (lf 3375377)) (node (node (lf 11611234469) (lf 8265006128515753967656) (lf 11611234469) (lf 11611234469)) (node (lf 99135754527527676485861384) (lf 139651667968076) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136905372803301) (lf 1098968476816998436) (lf 136905372803301) (lf 136905372803301)) (lf 3440975)))) (node (node (node (node (lf 1138823) (lf 3195235) (lf 1138823) (lf 1138823)) (node (lf 61026049810471) (lf 113260972589096) (lf 61026049810471) (lf 61026049810471)) (node (lf 8560262142083443769480) (lf 131956428636256) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040960235) (lf 792724797909237798) (lf 16040960235) (lf 16040960235))) (node (node (lf 112161729888388) (lf 100066497314862) (lf 112161729888388) (lf 112161729888388)) (node (lf 7852236821) (lf 1008908577555300398) (lf 7852236821) (lf 7852236821)) (node (lf 7584096337) (lf 134154579509308) (lf 7584096337) (lf 7584096337)) (node (lf 62129454063665) (lf 127555160834096) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1843393) (lf 15033983072) (lf 1843393) (lf 1843393)) (node (lf 34638576115755) (lf 9371873831031705026614) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711885013) (lf 1044909887320457224) (lf 16711885013) (lf 16711885013)) (node (lf 136905775456441) (lf 134155988795496) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 101716705222821) (lf 9371846796239801221150) (lf 101716705222821) (lf 101716705222821)) (node (lf 565315) (lf 123158187999296) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 12348489748) (lf 15906709733) (lf 15906709733)) (lf 3309861))) (node (node (node (lf 13221568645) (lf 3342703) (lf 13221568645) (lf 13221568645)) (node (lf 4362477615) (lf 11543101484) (lf 4362477615) (lf 4362477615)) (node (lf 14027432139) (lf 1004403881503293454) (lf 14027432139) (lf 14027432139)) (node (lf 13429720636300764741676) (lf 8560081977201117233194) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 927828394254614662) (lf 918841538581725238) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 135802102669491) (lf 1117002666804314158) (lf 135802102669491) (lf 135802102669491)) (node (lf 696403) (lf 6124958618387998687240) (lf 696403) (lf 696403)) (node (lf 8892402629997261095088) (lf 1062950674377441336) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1026913085091496068) (lf 7600833264370896437278) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1423172670715281452) (lf 8265042167208377647162) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1728715) (lf 134149546344456) (lf 1728715) (lf 1728715)) (lf 17114816699)) (node (node (lf 1400875) (lf 9150593953745941037086) (lf 1400875) (lf 1400875)) (node (lf 125908377182341) (lf 113263120072776) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449927719) (lf 6789167521225479897124) (lf 7449927719) (lf 7449927719)) (lf 3359031))) (node (node (node (lf 11208351879) (lf 3359103) (lf 11208351879) (lf 11208351879)) (node (lf 132504104607913) (lf 109962706092076) (lf 132504104607913) (lf 132504104607913)) (node (lf 114912858300615) (lf 1062965521542905892) (lf 114912858300615) (lf 114912858300615)) (node (lf 69826572574799) (lf 7674728333653995716650) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1237015) (lf 918841539252813888) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 1117015860944044078) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 729111) (lf 7231862342004387381256) (lf 729111) (lf 729111)) (node (lf 1117027414004498644) (lf 1044949469739221052) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1035927981061849222) (lf 10603577374) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 69823216705583) (lf 9371900854828492554298) (lf 69823216705583) (lf 69823216705583)) (node (lf 12986944728738600517712) (lf 855761998687207438) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1148553160883421374)) (node (node (lf 33538393350187) (lf 11274666024) (lf 33538393350187) (lf 33538393350187)) (node (lf 1646665) (lf 9150512914241415659596) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 8560090981101837107236) (lf 66528037642313) (lf 66528037642313)) (lf 3195205))) (node (node (node (lf 900812293645844612) (lf 10940039198) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3825623061) (lf 139649520484396) (lf 3825623061) (lf 3825623061)) (node (lf 62127843434573) (lf 950373882396278832) (lf 62127843434573) (lf 62127843434573)) (node (lf 9372026984762366017742) (lf 1071953475719888944) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1261056277933621256) (lf 13691543628) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 8120705081) (lf 102266795671606) (lf 8120705081) (lf 8120705081)) (node (lf 2023623) (lf 8707628889501600137224) (lf 2023623) (lf 2023623)) (node (lf 16712130743) (lf 129755123646526) (lf 16712130743) (lf 16712130743))) (node (node (lf 57727112224777) (lf 102265185058846) (lf 57727112224777) (lf 57727112224777)) (node (lf 1144019871287689374) (lf 9371846814931498893376) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1892547) (lf 90163980304404) (lf 1892547) (lf 1892547)) (lf 3522833)) (node (node (lf 130304007577765) (lf 9371810772940340330536) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107132035271) (lf 9150593980134220103758) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835899561) (lf 7674728330355460833316) (lf 136904835899561) (lf 136904835899561)) (lf 3391829)))) (node (node (node (node (lf 1204363) (lf 3211625) (lf 1204363) (lf 1204363)) (node (lf 61027123585063) (lf 123156577386536) (lf 61027123585063) (lf 61027123585063)) (node (lf 7181279307) (lf 139653010145376) (lf 7181279307) (lf 7181279307)) (node (lf 16846282987) (lf 96768163708966) (lf 16846282987) (lf 16846282987))) (node (node (lf 3154370575) (lf 107215269134382) (lf 3154370575) (lf 3154370575)) (node (lf 34638441930791) (lf 1144016568389681198) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709085573321) (lf 1826876) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192107241) (lf 134152230699056) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 352291) (lf 16107724912) (lf 352291) (lf 352291)) (node (lf 138001528610995) (lf 123157516910646) (lf 138001528610995) (lf 138001528610995)) (node (lf 761931) (lf 7231979435594699227144) (lf 761931) (lf 761931)) (lf 1121531563521933528)) (node (node (lf 128105521160357) (lf 112160789856286) (lf 128105521160357) (lf 128105521160357)) (node (lf 1663171) (lf 136352327729216) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 491540) (lf 16443613413) (lf 16443613413)) (lf 3227943))) (node (node (node (lf 1105927) (lf 3506545) (lf 1105927) (lf 1105927)) (node (lf 3288703017) (lf 8264961094718503436332) (lf 3288703017) (lf 3288703017)) (node (lf 14027432133) (lf 122607894986772) (lf 14027432133) (lf 14027432133)) (node (lf 130307900154029) (lf 97867943788586) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5436219401) (lf 13087719478) (lf 5436219401) (lf 5436219401)) (node (lf 101717107859607) (lf 1008918473160097838) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728659) (lf 639585917903945736) (lf 1728659) (lf 1728659)) (node (lf 16577896691) (lf 9002866893062316474424) (lf 16577896691) (lf 16577896691))) (node (node (lf 30239724199943) (lf 94568603549726) (lf 30239724199943) (lf 30239724199943)) (node (lf 35738356244511) (lf 9371846811632964010042) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510321749) (lf 738668408241160206) (lf 6510321749) (lf 6510321749)) (lf 2089087)) (node (node (lf 90068884478223274941366282) (lf 136350046027806) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8412670170696942895236) (lf 9371900862525073948744) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577798375) (lf 8560054952304818077732) (lf 16577798375) (lf 16577798375)) (lf 3359035))) (node (node (node (lf 7305658333200028598407) (lf 3473791) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131954281685160) (lf 8265069181109560524844) (lf 131954281685160) (lf 131954281685160)) (node (lf 114912858267791) (lf 950356289538883622) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826438324271) (lf 8707800044979138199594) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 3691175943) (lf 12885426211) (lf 3691175943) (lf 3691175943)) (node (lf 466999) (lf 16107044910) (lf 466999) (lf 466999)) (node (lf 974871) (lf 6494001586253917896712) (lf 974871) (lf 974871)) (node (lf 134706416615636) (lf 1099005860212703292) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 22542605918217) (lf 7379517371482252951582) (lf 22542605918217) (lf 22542605918217)) (node (lf 69823216672799) (lf 9371954898024021098554) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101272273) (lf 8781505941087655018510) (lf 15101272273) (lf 15101272273)) (lf 3227907)) (node (node (lf 59927477723179) (lf 9150404808059149271080) (lf 59927477723179) (lf 59927477723179)) (node (lf 57729796874309) (lf 116561923440716) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751488355205487820840) (lf 8707691955289546227748) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3293511))) (node (node (node (lf 2885804043) (lf 878301994170105896) (lf 2885804043) (lf 2885804043)) (node (lf 7852236851) (lf 918834384642424878) (lf 7852236851) (lf 7852236851)) (node (lf 62128917192783) (lf 1062965522348212272) (lf 62128917192783) (lf 62128917192783)) (node (lf 1144046262788341966) (lf 8707718983484380266544) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1302559) (lf 13826023502) (lf 1302559) (lf 1302559)) (node (lf 136901614297257) (lf 8265006136212335362102) (lf 136901614297257) (lf 136901614297257)) (node (lf 1777753) (lf 7010555456314998652936) (lf 1777753) (lf 1777753)) (node (lf 17114783927) (lf 8707908145663846449220) (lf 17114783927) (lf 17114783927))) (node (node (lf 57728185999369) (lf 7600923336363444011038) (lf 57728185999369) (lf 57728185999369)) (node (lf 35738356228145) (lf 9150503900445091135552) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990851) (lf 1098968476816801812) (lf 1990851) (lf 1990851)) (lf 3473689)) (node (node (lf 26941189349415) (lf 8265042157312772997160) (lf 26941189349415) (lf 26941189349415)) (node (lf 128107132035269) (lf 9372026966613175435342) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789159081) (lf 114360215797796) (lf 132506789159081) (lf 132506789159081)) (lf 3490135))))) (node (node (node (node (node (lf 90119) (lf 3408225) (lf 90119) (lf 90119)) (node (lf 26941189316623) (lf 7600977385056530694184) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311039013001) (lf 9371954912317672259668) (lf 119311039013001) (lf 119311039013001)) (node (lf 9150634525732254580904) (lf 130852890460196) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 13624270987) (lf 1144021519011135528) (lf 13624270987) (lf 13624270987)) (node (lf 4094107669) (lf 1116992771199516718) (lf 4094107669) (lf 4094107669)) (node (lf 5436448841) (lf 1062965522885083192) (lf 5436448841) (lf 5436448841)) (node (lf 62129856946225) (lf 107763951239216) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 86441664369572064459407374) (lf 14228414548) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 136351858475176) (lf 109963377180726) (lf 136351858475176) (lf 136351858475176)) (node (lf 8120967257) (lf 96766150443016) (lf 8120967257) (lf 8120967257)) (node (lf 13872496543863466164312) (lf 8781713142954398154832) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 128104447402149) (lf 9371810767442782191646) (lf 128104447402149) (lf 128104447402149)) (node (lf 1441187619047702576) (lf 8855365002464456196160) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852597349) (lf 11408850964) (lf 7852597349) (lf 7852597349)) (lf 3440927))) (node (node (node (lf 2483101701) (lf 3195245) (lf 2483101701) (lf 2483101701)) (node (lf 1450033) (lf 819749693805674540) (lf 1450033) (lf 1450033)) (node (lf 13893197963) (lf 116007604027400) (lf 13893197963) (lf 13893197963)) (node (lf 9224444023324234301610) (lf 1071947978161750054) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 113810124955787) (lf 1335342) (lf 113810124955787) (lf 113810124955787)) (node (lf 93696104730989123407855654) (lf 1080969471201902638) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 132506252353741) (lf 1099008065611399276) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507191877809) (lf 1071954575231516722) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1466531) (lf 7379454321087469649950) (lf 1466531) (lf 1466531)) (node (lf 137451705688234) (lf 7527136375461634375738) (lf 137451705688234) (lf 137451705688234)) (node (lf 679963) (lf 107761266884616) (lf 679963) (lf 679963)) (lf 1121530463204868280)) (node (node (lf 128105521160329) (lf 113260301500446) (lf 128105521160329) (lf 128105521160329)) (node (lf 97926681115943859833552900) (lf 8855355999663247949896) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369543845) (lf 15838576660) (lf 15369543845) (lf 15369543845)) (lf 3244331))) (node (node (node (lf 2617434119) (lf 3424633) (lf 2617434119) (lf 2617434119)) (node (lf 62126769446953) (lf 102266124582956) (lf 62126769446953) (lf 62126769446953)) (node (lf 61028331806735) (lf 1004396186398179364) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080994218402152652) (lf 936842186350624810) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 149538950479880) (lf 918841538850160698) (lf 149538950479880) (lf 149538950479880)) (node (lf 135801968418983) (lf 13825065006) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762974726248130400632852) (lf 738665108095533064) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9224480056519836713138) (lf 134152767569976) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 100616656707719) (lf 900806791724908574) (lf 100616656707719) (lf 100616656707719)) (node (lf 35738356146207) (lf 7822347331036307374138) (lf 35738356146207) (lf 35738356146207)) (node (lf 1040479) (lf 8707628892800135020558) (lf 1040479) (lf 1040479)) (lf 115457101795695841518534718)) (node (node (lf 837764100167843978) (lf 837761893560336424) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 98531217785703672605851654) (lf 131954818023496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911015) (lf 7674638258362913259556) (lf 16040911015) (lf 16040911015)) (lf 3375425))) (node (node (node (lf 598025) (lf 819744752982736926) (lf 598025) (lf 598025)) (node (lf 837769598262853778) (lf 8855446056262632734764) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8191291231262545068174) (lf 14161362986) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735787) (lf 801737494722134064) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12282159239) (lf 918844288233209928) (lf 12282159239) (lf 12282159239)) (node (lf 8120639543) (lf 7084387493895012302902) (lf 8120639543) (lf 8120639543)) (node (lf 2023641) (lf 91268592222216) (lf 2023641) (lf 2023641)) (node (lf 8523800691) (lf 15972810812) (lf 8523800691) (lf 8523800691))) (node (node (lf 31338833174537) (lf 100066161770526) (lf 31338833174537) (lf 31338833174537)) (node (lf 140200686117023) (lf 7527172407557188288576) (lf 140200686117023) (lf 140200686117023)) (node (lf 1892581) (lf 127552879132686) (lf 1892581) (lf 1892581)) (lf 3514795)) (node (node (lf 97318390292645) (lf 102265856147496) (lf 97318390292645) (lf 97318390292645)) (node (lf 99135754527527676485877828) (lf 131955086458956) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136904835915977) (lf 1044925280483246116) (lf 136904835915977) (lf 136904835915977)) (lf 3539273)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 61026184060943) (lf 9371864816135868874792) (lf 61026184060943) (lf 61026184060943)) (node (lf 7969930299079227113608) (lf 136353669906516) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315742763) (lf 93469628776486) (lf 7315742763) (lf 7315742763))) (node (node (lf 1417349) (lf 11544059948) (lf 1417349) (lf 1417349)) (node (lf 7852204053) (lf 900822184887795758) (lf 7852204053) (lf 7852204053)) (node (lf 62128917192777) (lf 116012436029500) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722695761) (lf 114361021104176) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 999903581552427150) (lf 1117015865977405536) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 34638710399027) (lf 112162400469046) (lf 34638710399027) (lf 34638710399027)) (node (lf 991321) (lf 101164197019656) (lf 991321) (lf 991321)) (node (lf 13872496542763149099064) (lf 8781713156148537688168) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 101716168335497) (lf 8855337962174994251806) (lf 101716168335497) (lf 101716168335497)) (node (lf 12953575601) (lf 116561118134336) (lf 12953575601) (lf 12953575601)) (node (lf 7315693605) (lf 101159096746004) (lf 7315693605) (lf 7315693605)) (lf 3178789))) (node (node (node (lf 4630814725) (lf 3162479) (lf 4630814725) (lf 4630814725)) (node (lf 35737416622121) (lf 927836086473179180) (lf 35737416622121) (lf 35737416622121)) (node (lf 12249052440094493458500) (lf 950349690858405902) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 62129722466349) (lf 792726996932493354) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 113259295359110) (lf 837769597188259894) (lf 113259295359110) (lf 113259295359110)) (node (lf 105015777091763) (lf 927851479636181038) (lf 105015777091763) (lf 105015777091763)) (node (lf 1080987069898670284) (lf 15973736558) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132506789224625) (lf 114361155321906) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 774711505958748292) (lf 774706000413687838) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 35738222026797) (lf 9371810782835944980538) (lf 35738222026797) (lf 35738222026797)) (node (lf 104576584825608356753915930) (lf 127552476479496) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 8523833403)) (node (node (lf 8560118005452542083208) (lf 116558836432926) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 125908377215173) (lf 8265069196502723313736) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047274567) (lf 6567788577942053109796) (lf 7047274567) (lf 7047274567)) (lf 3457327))) (node (node (node (lf 11208302727) (lf 3187075) (lf 11208302727) (lf 11208302727)) (node (lf 106114751766697) (lf 7600959372857044434988) (lf 106114751766697) (lf 106114751766697)) (node (lf 100949364644900102929465358) (lf 1004403882979688484) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1067481769849749676) (lf 11408998442) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5704425491) (lf 1144016570873266234) (lf 5704425491) (lf 5704425491)) (node (lf 9076653869361651925158) (lf 14227767342) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134154714497220) (lf 6493992579054663139336) (lf 134154714497220) (lf 134154714497220)) (node (lf 8121131093) (lf 936856480001851452) (lf 8121131093) (lf 8121131093))) (node (node (lf 1035927981128999074) (lf 1008893184392413214) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 34638576148511) (lf 8265096210403906191418) (lf 34638576148511) (lf 34638576148511)) (node (lf 2089183) (lf 96766553096206) (lf 2089183) (lf 2089183)) (lf 1148555360443678942)) (node (node (lf 1053944578863022218) (lf 927833887449923624) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15503843527) (lf 139651399532616) (lf 15503843527) (lf 15503843527)) (node (lf 1908841) (lf 6789203550022498926628) (lf 1908841) (lf 1908841)) (lf 3522881))) (node (node (node (lf 110512261111941) (lf 1080971123556745246) (lf 110512261111941) (lf 110512261111941)) (node (lf 8929061901273685835922) (lf 9372026947921477763116) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1712209) (lf 950363986791481392) (lf 1712209) (lf 1712209)) (node (lf 140203907735759) (lf 936845484885508144) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1261056275651919880) (lf 1144024269602144328) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 991289) (lf 8264979114614571089974) (lf 991289) (lf 991289)) (node (lf 1728663) (lf 7231889363602151653384) (lf 1728663) (lf 1728663)) (node (lf 16712130803) (lf 8560226103384309628990) (lf 16712130803) (lf 16712130803))) (node (node (lf 26940786647049) (lf 7527109338470707314718) (lf 26940786647049) (lf 26940786647049)) (node (lf 140200551833759) (lf 8855337980866691924032) (lf 140200551833759) (lf 140200551833759)) (node (lf 1876131) (lf 765702099425329172) (lf 1876131) (lf 1876131)) (lf 3440913)) (node (node (lf 130303739125925) (lf 8855301938875533361192) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455614661) (lf 8265096221399022469198) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789388489) (lf 11006345252) (lf 132506789388489) (lf 132506789388489)) (lf 3457359)))) (node (node (node (node (lf 1204359) (lf 3228003) (lf 1204359) (lf 1204359)) (node (lf 34637770743823) (lf 9371873823335123632168) (lf 34637770743823) (lf 34637770743823)) (node (lf 8560262142083443753096) (lf 9372026976508780085344) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846266603) (lf 7010555472807673069606) (lf 16846266603) (lf 16846266603))) (node (node (lf 1171471) (lf 107214597963822) (lf 1171471) (lf 1171471)) (node (lf 7852040213) (lf 1080966172666970158) (lf 7852040213) (lf 7852040213)) (node (lf 114912858317001) (lf 679996) (lf 114912858317001) (lf 114912858317001)) (node (lf 13577312605488510795824) (lf 8781713125362212110384) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 15033958558) (lf 1144037463741677664) (lf 15033958558) (lf 15033958558)) (node (lf 94905178124558541550665754) (lf 116560447045686) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101272265) (lf 1062924286098374664) (lf 15101272265) (lf 15101272265)) (node (lf 136905641238713) (lf 130857722298476) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 97318121808009) (lf 7600977379558972555294) (lf 97318121808009) (lf 97318121808009)) (node (lf 581699) (lf 9371954901322555981888) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 127550328635412) (lf 16443580645) (lf 16443580645)) (lf 3326245))) (node (node (node (lf 1351813) (lf 3375473) (lf 1351813) (lf 1351813)) (node (lf 62126769446959) (lf 1144008871808188460) (lf 62126769446959) (lf 62126769446959)) (node (lf 13758980293) (lf 116008006680590) (lf 13758980293) (lf 13758980293)) (node (lf 13429734148748914294828) (lf 8707655929791062081578) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 3288457225) (lf 1008913531129298998) (lf 3288457225) (lf 3288457225)) (node (lf 105015777091751) (lf 13422362670) (lf 105015777091751) (lf 105015777091751)) (node (lf 1745107) (lf 6272532570977943535624) (lf 1745107) (lf 1745107)) (node (lf 1085498367919390896) (lf 1071957873766400056) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1026915284114751620) (lf 7822194193255813709854) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1564735) (lf 8855337977568157040698) (lf 1564735) (lf 1564735)) (node (lf 2056403) (lf 78069352267790) (lf 2056403) (lf 2056403)) (lf 16846315707)) (node (node (lf 32438747504683) (lf 123155906297886) (lf 32438747504683) (lf 32438747504683)) (node (lf 8412670172896167502018) (lf 9371873840927309676616) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986798631) (lf 765702100633337892) (lf 7986798631) (lf 7986798631)) (lf 3408183))) (node (node (node (lf 13355835527) (lf 3383707) (lf 13355835527) (lf 13355835527)) (node (lf 105564995944616) (lf 9371846803936382615596) (lf 105564995944616) (lf 105564995944616)) (node (lf 131405666967755) (lf 1062972118612672548) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826572574767) (lf 8560172049193664806954) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 253975) (lf 954870336271843392) (lf 253975) (lf 253975)) (node (lf 9076653868811560468630) (lf 15033172014) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778263) (lf 8560027915313891016712) (lf 778263) (lf 778263)) (node (lf 136355885498596) (lf 1062963868517138492) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1384489) (lf 1144001175226794014) (lf 1384489) (lf 1384489)) (node (lf 69823216705567) (lf 8855446063959214129210) (lf 69823216705567) (lf 69823216705567)) (node (lf 12986944728738600517712) (lf 936826793187835918) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 9408965512754617893054)) (node (node (lf 59926672416811) (lf 6863008542915004121128) (lf 59926672416811) (lf 59926672416811)) (node (lf 57729259987013) (lf 113263388508236) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642281) (lf 9002812838871671652388) (lf 66528037642281) (lf 66528037642281)) (lf 3227973))) (node (node (node (lf 900812293645844612) (lf 10603749406) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7852204083) (lf 837769590141796398) (lf 7852204083) (lf 7852204083)) (node (lf 5436465229) (lf 1004417077924724784) (lf 5436465229) (lf 5436465229)) (node (lf 1144046262788374758) (lf 1098975073886765104) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 2080595987) (lf 13691805772) (lf 2080595987) (lf 2080595987)) (node (lf 8120639529) (lf 9371783759039157452854) (lf 8120639529) (lf 8120639529)) (node (lf 1630359) (lf 93467615510536) (lf 1630359) (lf 1630359)) (node (lf 17114783987) (lf 130854635290686) (lf 17114783987) (lf 17114783987))) (node (node (lf 31339370061833) (lf 9371783745845017919518) (lf 31339370061833) (lf 31339370061833)) (node (lf 1144019871287656606) (lf 7600977398250670227520) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1990891) (lf 1044925280483049492) (lf 1990891) (lf 1990891)) (lf 3375385)) (node (node (lf 15906250925) (lf 7527172394363048755240) (lf 15906250925) (lf 15906250925)) (node (lf 114912455614601) (lf 123159127523406) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108474212521) (lf 8560172045895129923620) (lf 128108474212521) (lf 128108474212521)) (lf 3539285)))) (node (node (node (node (lf 1335435) (lf 3228009) (lf 1335435) (lf 1335435)) (node (lf 61026049777679) (lf 9371954888128416448552) (lf 61026049777679) (lf 61026049777679)) (node (lf 5167996939) (lf 136355548954736) (lf 5167996939) (lf 5167996939)) (node (lf 16040943819) (lf 801731997163995174) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301854223) (lf 123156241842222) (lf 5301854223) (lf 5301854223)) (node (lf 34638307680295) (lf 900825483422728238) (lf 34638307680295) (lf 34638307680295)) (node (lf 132505178595529) (lf 1062965523690389572) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192107217) (lf 828760191998033970) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 417827) (lf 1144046259834699888) (lf 417827) (lf 417827)) (node (lf 138001528610987) (lf 9371954895824997842998) (lf 138001528610987) (lf 138001528610987)) (node (lf 1007709) (lf 7674701293364533772296) (lf 1007709) (lf 1007709)) (lf 1121531563521933496)) (node (node (lf 128104447385737) (lf 9371864810638310735902) (lf 128104447385737) (lf 128104447385737)) (node (lf 1613893) (lf 9372062987713613070400) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 1098982770468175892) (lf 15906676933) (lf 15906676933)) (lf 3326247))) (node (node (node (lf 1006706695) (lf 3539313) (lf 1006706695) (lf 1006706695)) (node (lf 4362477613) (lf 100067101294636) (lf 4362477613) (lf 4362477613)) (node (lf 15906513101) (lf 14160461844) (lf 15906513101) (lf 15906513101)) (node (lf 132507057823949) (lf 828755793951522858) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 149536802717704) (lf 1144014371850010678) (lf 149536802717704) (lf 149536802717704)) (node (lf 135802102669479) (lf 1117004865827602478) (lf 135802102669479) (lf 135802102669479)) (node (lf 1744981) (lf 7010402333927667777544) (lf 1744981) (lf 1744981)) (node (lf 16846332147) (lf 104465953177656) (lf 16846332147) (lf 16846332147))) (node (node (lf 88858040197222780681601030) (lf 9371720695450234617886) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823350956091) (lf 8265060181606887161914) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510321741) (lf 8707601871202370748430) (lf 6510321741) (lf 6510321741)) (lf 14093884496544902529118)) (node (node (lf 90068884532266470469812234) (lf 9372062969021915398174) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8412670172895966150788) (lf 8855446071655795523656) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257863) (lf 8707628904894762926116) (lf 15638257863) (lf 15638257863)) (lf 3391803))) (node (node (node (lf 1122313) (lf 3506559) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 113261241024556) (lf 1466419) (lf 1466419)) (node (lf 131405666967695) (lf 116009617293350) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826438291503) (lf 114360618450986) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10671546515) (lf 12886237248) (lf 10671546515) (lf 10671546515)) (node (lf 8120639543) (lf 1144046255204073518) (lf 8120639543) (lf 8120639543)) (node (lf 103367511432038938879508502) (lf 6789149491433807593480) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 136355885383892) (lf 15570108476) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 57727112241189) (lf 7527091324072197799966) (lf 57727112241189) (lf 57727112241189)) (node (lf 69823216607263) (lf 131953878499386) (lf 69823216607263) (lf 69823216607263)) (node (lf 123709958062288) (lf 104463134605326) (lf 123709958062288) (lf 123709958062288)) (lf 3252619)) (node (node (lf 33538393350181) (lf 100066832859176) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535120437257) (lf 8855446073854818779212) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807456308923179341512744) (lf 9002839860469435924516) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3342663))) (node (node (node (lf 1171595) (lf 878304193193394216) (lf 1171595) (lf 1171595)) (node (lf 3422855189) (lf 927841584031383598) (lf 3422855189) (lf 3422855189)) (node (lf 6510223439) (lf 1062972119417978928) (lf 6510223439) (lf 6510223439)) (node (lf 1144045712696983758) (lf 8781505959779352690736) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10551960965571011592206) (lf 1008922877850550356) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 136902151184553) (lf 9150449851752004452406) (lf 136902151184553) (lf 136902151184553)) (node (lf 6510288981) (lf 7231916385199915925512) (lf 6510288981) (lf 6510288981)) (node (lf 16577781943) (lf 129755526299716) (lf 16577781943) (lf 16577781943))) (node (node (lf 89462576903014139050622984) (lf 8265006123018195828766) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 35738222010417) (lf 112163071557696) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990819) (lf 11006148628) (lf 1990819) (lf 1990819)) (lf 3490073)) (node (node (lf 34637904994347) (lf 8855337967672552390696) (lf 34637904994347) (lf 34637904994347)) (node (lf 114912455598217) (lf 136353267253326) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835670185) (lf 127554355527716) (lf 136904835670185) (lf 136904835670185)) (lf 3391835))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 61026184060967) (lf 8855355982071061905448) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107132035209) (lf 9150666041026793046100) (lf 128107132035209) (lf 128107132035209)) (node (lf 9150666052579047833768) (lf 134151425392676) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 13624500363) (lf 107213926809644) (lf 13624500363) (lf 13624500363)) (node (lf 7852236857) (lf 12214255662) (lf 7852236857) (lf 7852236857)) (node (lf 62128917192781) (lf 1062972119954849848) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913489) (lf 8560226095687728234544) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10671546511) (lf 14227767363) (lf 10671546511) (lf 10671546511)) (node (lf 1116998273120780456) (lf 9371846809433940754486) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 794713) (lf 801715504489578504) (lf 794713) (lf 794713)) (node (lf 13872496543863466164280) (lf 129756331606096) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 101716705222823) (lf 7527172388865490616350) (lf 101716705222823) (lf 101716705222823)) (node (lf 1441187619047669808) (lf 9150512907644345892928) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7047258181) (lf 97860561813524) (lf 7047258181) (lf 7047258181)) (lf 3473695))) (node (node (node (lf 4630585349) (lf 3244397) (lf 4630585349) (lf 4630585349)) (node (lf 35737416622125) (lf 837764092583591980) (lf 35737416622125) (lf 35737416622125)) (node (lf 8634004080183119200394) (lf 950373879711924232) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1941613) (lf 11140562982) (lf 1941613) (lf 1941613))) (node (node (lf 113810124955783) (lf 1597486) (lf 113810124955783) (lf 113810124955783)) (node (lf 93696104730989123407855638) (lf 1116998268757737518) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132506252353737) (lf 15839420524) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057856721) (lf 1098976173398392882) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 88255274378863047984037892) (lf 7600815249972386922526) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 137451504287914) (lf 8265006138411358617658) (lf 137451504287914) (lf 137451504287914)) (node (lf 1007691) (lf 8560226073697495678984) (lf 1007691) (lf 1007691)) (lf 2056315)) (node (node (lf 6789194545579406164104) (lf 9371873817837565493278) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 117111747322053) (lf 9150503904843137646664) (lf 117111747322053) (lf 117111747322053)) (node (lf 9003074085041038983332) (lf 15972810772) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3309867))) (node (node (node (lf 4765048839) (lf 3449251) (lf 4765048839) (lf 4765048839)) (node (lf 7583703081) (lf 9371783753541599313964) (lf 7583703081) (lf 7583703081)) (node (lf 61028197523471) (lf 950356289404665892) (lf 61028197523471) (lf 61028197523471)) (node (lf 1080994218402152620) (lf 1044928579018129450) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 12013723795) (lf 1080971125435793466) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 1144027563506122798) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098997070630109380) (lf 801715503818244104) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2007157) (lf 1062953972912341052) (lf 2007157) (lf 2007157))) (node (node (lf 127005875314855) (lf 918821190502826014) (lf 127005875314855) (lf 127005875314855)) (node (lf 69823350956079) (lf 8265069188806141919290) (lf 69823350956079) (lf 69823350956079)) (node (lf 778271) (lf 93468018163726) (lf 778271) (lf 778271)) (lf 140204578889919)) (node (node (lf 1053944578930204834) (lf 864783491727212584) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 13893181639) (lf 9372026963314640552008) (lf 13893181639) (lf 13893181639)) (node (lf 16577781927) (lf 8560081973902582349860) (lf 16577781927) (lf 16577781927)) (lf 3440961))) (node (node (node (lf 4899282953) (lf 878301993499017246) (lf 4899282953) (lf 4899282953)) (node (lf 1089973376620322978) (lf 123156845821996) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8781650092566125297806) (lf 14966669354) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192090831) (lf 828759092486406192) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 819742003734659206) (lf 1008916280780783688) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 532537) (lf 7379535399074901999670) (lf 532537) (lf 532537)) (node (lf 1777815) (lf 6494019600652427411464) (lf 1777815) (lf 1777815)) (node (lf 7986896951) (lf 16375513148) (lf 7986896951) (lf 7986896951))) (node (node (lf 57728185999399) (lf 9371765731446508404766) (lf 57728185999399) (lf 57728185999399)) (node (lf 105015911309471) (lf 7600959383852160712768) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925349) (lf 129751902421006) (lf 1925349) (lf 1925349)) (lf 3547567)) (node (node (lf 11879686315) (lf 7379562412976084877352) (lf 11879686315) (lf 11879686315)) (node (lf 99135164195684672269221896) (lf 9372026965513663807564) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136904835915945) (lf 1062939679261163556) (lf 136904835915945) (lf 136904835915945)) (lf 3391821)))) (node (node (node (node (lf 1335429) (lf 3539297) (lf 1335429) (lf 1335429)) (node (lf 34637770743847) (lf 8265069178910537269288) (lf 34637770743847) (lf 34637770743847)) (node (lf 8560226109437932765320) (lf 139652204838996) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449960491) (lf 6567833615037838524454) (lf 7449960491) (lf 7449960491))) (node (node (lf 1679493) (lf 13087637548) (lf 1679493) (lf 1679493)) (node (lf 4093943829) (lf 927843783054671918) (lf 4093943829) (lf 4093943829)) (node (lf 6510223433) (lf 129756532932668) (lf 6510223433) (lf 6510223433)) (node (lf 62129722695729) (lf 8707908134668730171440) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1581215) (lf 15033720928) (lf 1581215) (lf 1581215)) (node (lf 34638710399019) (lf 8265069186607118663734) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101272277) (lf 882780298319200264) (lf 15101272277) (lf 15101272277)) (node (lf 136905775554793) (lf 129757942218856) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 128105521160359) (lf 9150485867354883948574) (lf 128105521160359) (lf 128105521160359)) (node (lf 12953526449) (lf 8855446067257749012544) (lf 12953526449) (lf 12953526449)) (node (lf 7852564549) (lf 855785088431357972) (lf 7852564549) (lf 7852564549)) (lf 3195173))) (node (node (node (lf 1122437) (lf 3244399) (lf 1122437) (lf 1122437)) (node (lf 3288719401) (lf 954857684640055340) (lf 3288719401) (lf 3288719401)) (node (lf 12249124504285802504266) (lf 950357387439915022) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 13429734148749317144620) (lf 7010555475006696325162) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 113260302033034) (lf 878304194132918326) (lf 113260302033034) (lf 113260302033034)) (node (lf 101717107957927) (lf 1008916274136809518) (lf 101717107957927) (lf 101717107957927)) (node (lf 1080987069898670280) (lf 16376291444) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1085498367919587536) (lf 127555295051826) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1026915284316102818) (lf 6715389548831227346974) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 4094124077) (lf 7527172404258653405242) (lf 4094124077) (lf 4094124077)) (node (lf 1827019) (lf 129751499767816) (lf 1827019) (lf 1827019)) (lf 17114816755)) (node (node (lf 8560118009301034123400) (lf 9371900839435329765406) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 117111478853765) (lf 8855365006862502707272) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274535) (lf 6494019616045590200356) (lf 7047274535) (lf 7047274535)) (lf 3178801))) (node (node (node (lf 13355786375) (lf 3219847) (lf 13355786375) (lf 13355786375)) (node (lf 132503030833321) (lf 8855337969871575646252) (lf 132503030833321) (lf 132503030833321)) (node (lf 100949364644900102929432590) (lf 116009483075620) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1080994217999302828) (lf 8707718980185845383210) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 172037) (lf 1144021520219095098) (lf 172037) (lf 172037)) (node (lf 9076653869361651925142) (lf 1144030862041055278) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 729159) (lf 6567779555349635563528) (lf 729159) (lf 729159)) (node (lf 136905641320661) (lf 1044942872669356092) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1035920284480454790) (lf 1080950779504082974) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 69823216705591) (lf 8855392020763685584954) (lf 69823216705591) (lf 69823216705591)) (node (lf 1826975) (lf 801718803024461838) (lf 1826975) (lf 1826975)) (lf 1148555360443547838)) (node (node (lf 1417261) (lf 1008898681950552104) (lf 1417261) (lf 1417261)) (node (lf 13893165191) (lf 8265069198701746569292) (lf 13893165191) (lf 13893165191)) (node (lf 66528037642343) (lf 801730897652367396) (lf 66528037642343) (lf 66528037642343)) (lf 3547567))) (node (node (node (lf 92368171745412) (lf 1116999920575774750) (lf 92368171745412) (lf 92368171745412)) (node (lf 4094107699) (lf 136350985551916) (lf 4094107699) (lf 4094107699)) (node (lf 44535523156041) (lf 1004407182319927344) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203773485263) (lf 1044931877553012784) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1261056277933637652) (lf 1080976073842098252) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 4362543145) (lf 8855274924974350483510) (lf 4362543145) (lf 4362543145)) (node (lf 1827015) (lf 7674611221371986198536) (lf 1827015) (lf 1827015)) (node (lf 17114800375) (lf 114361960628286) (lf 17114800375) (lf 17114800375))) (node (node (lf 57727649128485) (lf 8264979101420431556638) (lf 57727649128485) (lf 57727649128485)) (node (lf 864796144299327646) (lf 9150485886046581620800) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1925351) (lf 801730896981164052) (lf 1925351) (lf 1925351)) (lf 3457297)) (node (node (lf 15906218155) (lf 9150449844055423057960) (lf 15906218155) (lf 15906218155)) (node (lf 128106595147973) (lf 116562057658446) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789388457) (lf 8707718976887310499876) (lf 132506789388457) (lf 132506789388457)) (lf 3490127)))) (node (node (node (node (lf 1335431) (lf 3309923) (lf 1335431) (lf 1335431)) (node (lf 61026049810447) (lf 116559507521576) (lf 61026049810447) (lf 61026049810447)) (node (lf 1663051) (lf 136354475212896) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 7674638259462424887334) (lf 15906726091) (lf 15906726091))) (node (node (lf 5301723147) (lf 107214866432046) (lf 5301723147) (lf 5301723147)) (node (lf 1499191) (lf 1116994970222805038) (lf 1499191) (lf 1499191)) (node (lf 123709085573325) (lf 1728572) (lf 123709085573325) (lf 123709085573325)) (node (lf 13577312605488242360368) (lf 129754184122416) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 303139) (lf 1117024662070427760) (lf 303139) (lf 303139)) (node (lf 94905178124558541550600218) (lf 9371900852629469298742) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16711950553) (lf 1098953083654209544) (lf 16711950553) (lf 16711950553)) (lf 136905641107641)) (node (node (lf 128104984289445) (lf 8265060166213724373022) (lf 128104984289445) (lf 128104984289445)) (node (lf 1614019) (lf 9150666030031676768320) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 130849266171924) (lf 15638241477) (lf 15638241477)) (lf 3162407))) (node (node (node (lf 1613957) (lf 3457393) (lf 1613957) (lf 1613957)) (node (lf 7583703087) (lf 6863008545114027376684) (lf 7583703087) (lf 7583703087)) (node (lf 15906480331) (lf 116009482878996) (lf 15906480331) (lf 15906480331)) (node (lf 132507057873101) (lf 96768432144426) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5435940873) (lf 1080963977066709046) (lf 5435940873) (lf 5435940873)) (node (lf 105015777091735) (lf 1144024264971190318) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728707) (lf 6567680476157833232392) (lf 1728707) (lf 1728707)) (node (lf 1085498367650955440) (lf 1098979471933276216) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1368103) (lf 8264916051025648255006) (lf 1368103) (lf 1368103)) (node (lf 35738356244535) (lf 9150485882748046737466) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056395) (lf 6272631653468280750094) (lf 2056395) (lf 2056395)) (lf 16846250171)) (node (node (lf 90067113590792198824411146) (lf 9371954882630858309662) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7822338331541218279556) (lf 9150539933640156676168) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6912794663) (lf 7010528450110397169700) (lf 6912794663) (lf 6912794663)) (lf 3424567))) (node (node (node (lf 11208417415) (lf 3408255) (lf 11208417415) (lf 11208417415)) (node (lf 131953275011240) (lf 8855355984270085161004) (lf 131953275011240) (lf 131953275011240)) (node (lf 114912858300559) (lf 14161313828) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856700463) (lf 107763548586026) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 450583) (lf 1008913531800387648) (lf 450583) (lf 450583)) (node (lf 1515577) (lf 1144037459110920238) (lf 1515577) (lf 1515577)) (node (lf 974919) (lf 8707601867903835865096) (lf 974919) (lf 974919)) (node (lf 136355885498580) (lf 1071971067906097212) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 26940786663461) (lf 6863008537417445982238) (lf 26940786663461) (lf 26940786663461)) (node (lf 34638307647519) (lf 9150593969139103825978) (lf 34638307647519) (lf 34638307647519)) (node (lf 1585320401457348696) (lf 1062927584633257998) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3162371)) (node (node (lf 33538124898341) (lf 7084369471799921393704) (lf 33538124898341) (lf 33538124898341)) (node (lf 57729796874311) (lf 9371873843126332932172) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500509225) (lf 97867541135396) (lf 66527500509225) (lf 66527500509225)) (lf 3293509))) (node (node (node (lf 109962438189190) (lf 13087522846) (lf 109962438189190) (lf 109962438189190)) (node (lf 4094058533) (lf 864791188308672558) (lf 4094058533) (lf 4094058533)) (node (lf 53331750412361) (lf 1044951123838697520) (lf 53331750412361) (lf 53331750412361)) (node (lf 1080995317913796814) (lf 11811651632) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 2080595979) (lf 1144026468625399884) (lf 2080595979) (lf 2080595979)) (node (lf 106115288719529) (lf 7527136373262611120182) (lf 106115288719529) (lf 106115288719529)) (node (lf 2023575) (lf 6789194527430081380360) (lf 2023575) (lf 2023575)) (node (lf 16577880247) (lf 134153170223166) (lf 16577880247) (lf 16577880247))) (node (node (lf 57728186064937) (lf 7379562407478526738462) (lf 57728186064937) (lf 57728186064937)) (node (lf 1144019321196298398) (lf 8265060184905422045248) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1925315) (lf 1062939679260966932) (lf 1925315) (lf 1925315)) (lf 3408153)) (node (node (lf 15906218149) (lf 7600959370658021179432) (lf 15906218149) (lf 15906218149)) (node (lf 128106595147913) (lf 9371954909019137376334) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803273) (lf 8560226089090658467876) (lf 136905372803273) (lf 136905372803273)) (lf 3359063)))) (node (node (node (node (lf 1597579) (lf 3309929) (lf 1597579) (lf 1597579)) (node (lf 61027123585039) (lf 131952670539816) (lf 61027123585039) (lf 61027123585039)) (node (lf 13893214411) (lf 9372063014101892137072) (lf 13893214411) (lf 13893214411)) (node (lf 16040943787) (lf 828753594928267302) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301985295) (lf 123158389325870) (lf 5301985295) (lf 5301985295)) (node (lf 30239992635415) (lf 918839882200645678) (lf 30239992635415) (lf 30239992635415)) (node (lf 132506252353743) (lf 14161576004) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192107185) (lf 9002839868166017318962) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1351843) (lf 16644333688) (lf 1351843) (lf 1351843)) (node (lf 138001260109995) (lf 131953610063926) (lf 138001260109995) (lf 138001260109995)) (node (lf 761883) (lf 8560145008904202862600) (lf 761883) (lf 761883)) (lf 1121531563521802424)) (node (node (lf 101716705222793) (lf 7822347315643144585246) (lf 101716705222793) (lf 101716705222793)) (node (lf 46734412161093) (lf 139650862661696) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 12751192084) (lf 15906676901) (lf 15906676901)) (lf 3424553))) (node (node (node (lf 2617319431) (lf 3252619) (lf 2617319431) (lf 2617319431)) (node (lf 62126769446957) (lf 7379535393577343860780) (lf 62126769446957) (lf 62126769446957)) (node (lf 15906480325) (lf 14965768212) (lf 15906480325) (lf 15906480325)) (node (lf 132507057823917) (lf 8707691958588081111082) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 149538950201352) (lf 1144021519950659638) (lf 149538950201352) (lf 149538950201352)) (node (lf 105015642841255) (lf 13690830894) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327135043605) (lf 7674485120582419595272) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662515) (lf 9002947957855609290808) (lf 16443662515) (lf 16443662515))) (node (node (lf 88859811120685952419553314) (lf 819741997224280094) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 35738356211759) (lf 8855355991966666555450) (lf 35738356211759) (lf 35738356211759)) (node (lf 6241820749) (lf 7010510423617259749390) (lf 6241820749) (lf 6241820749)) (lf 14093884496544902398014)) (node (node (lf 102815948431499) (lf 139648580960286) (lf 102815948431499) (lf 102815948431499)) (node (lf 1630279) (lf 123158724870216) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 8781415881189735350308) (lf 15638257831) (lf 15638257831)) (lf 3506491))) (node (node (node (lf 73735) (lf 3539327) (lf 73735) (lf 73735)) (node (lf 3959873587) (lf 8265096202707324796972) (lf 3959873587) (lf 3959873587)) (node (lf 131405532717199) (lf 1004399485335765034) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826438094895) (lf 8707908131370195288106) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12282159251) (lf 12885450816) (lf 12282159251) (lf 12282159251)) (node (lf 4362543159) (lf 16643981358) (lf 4362543159) (lf 4362543159)) (node (lf 1777875) (lf 747672308961034248) (lf 1777875) (lf 1777875)) (node (lf 2023543) (lf 1071986461069115452) (lf 2023543) (lf 2023543))) (node (node (lf 31339370061863) (lf 7600878300367170224158) (lf 31339370061863) (lf 31339370061863)) (node (lf 106115691405495) (lf 136351925076026) (lf 106115691405495) (lf 106115691405495)) (node (lf 843877) (lf 7674728318260832927758) (lf 843877) (lf 843877)) (lf 3293443)) (node (node (lf 59926672416805) (lf 7379535391378320605224) (lf 59926672416805) (lf 59926672416805)) (node (lf 57730333745221) (lf 9150593979034708475980) (lf 57730333745221) (lf 57730333745221)) (node (lf 108807751456828358694338600) (lf 101166076067876) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3375433))) (node (node (node (lf 1400971) (lf 900827139132686376) (lf 1400971) (lf 1400971)) (node (lf 7852154917) (lf 954863182198259758) (lf 7852154917) (lf 7852154917)) (node (lf 7583965263) (lf 14161412144) (lf 7583965263) (lf 7583965263)) (node (lf 1974385) (lf 104465416306736) (lf 1974385) (lf 1974385))) (node (node (lf 10551960982613777399830) (lf 1080980471888609364) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 105565532897448) (lf 105565330604086) (lf 105565532897448) (lf 105565532897448)) (node (lf 5973385289) (lf 7674638242969750470664) (lf 5973385289) (lf 5973385289)) (node (lf 9372063017957968363702) (lf 8707908152260916215888) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 97318121824421) (lf 8855301933377975222302) (lf 97318121824421) (lf 97318121824421)) (node (lf 11806208975238779568176) (lf 9371864829330008408128) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8929278100447367282850) (lf 801731996492808212) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522841)) (node (node (lf 26941189349391) (lf 9150485872852442087464) (lf 26941189349391) (lf 26941189349391)) (node (lf 128107668906181) (lf 139651802185806) (lf 128107668906181) (lf 128107668906181)) (node (lf 9150666052579048063176) (lf 8781713118765142343716) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3539291))))))
set_option maxRecDepth 524288 in
private def p32136 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x421626b83e8a1071bcc38f5081894a157283fc06501d9413e3e287cb10aa20343c0880b209e03fa83ed02701aa203c07f878b8f9e1e2a83dc2911bad41e63c282a70f6f211c3db5077900e41d64238778a0e71bc4838c6ed0afd402680480fea0df1f143e58855101a1e0440580ff0a3e155a811c343204640b2802d00510a541b63368462a07b150407c85551006215406a8351207940fe81f8780a0d71cc4397857ea0d312e439786c4a06f1e2481b8384a0cf1534399836b0ea9132e25a84ca898f0e9c26350658a82409a831c7cb201e0402830c5930c8d417e25a84c6a0bb2034405505b9e7a03ba82cc0d5203d415e0709055879613e203ccd0500ef01dc0048078a0a7123c2a950158bd64052828c2df070d3ef62dc85931f79413e2698556a09b173416b8722a097206c2ef5049846a0e1a823c7230b2a1b6a751c25f1d45411633286690afd410e32a8740a0830b6c153501b8a8a406a81fc855100540f63c080fea037155c40188550f02214c80d47f38a0212cc3f9503b9e420e0c81cc80b206f20343e550358a3217dc3915033900640c642a8852a05f1b1c80e502d8a8a1bac1a1873ea05703c414280eca0531514375835b0e7d409e2838556a04b1cfc811c85310aa1f141c15021878e104a80ec501096614ec80e501f8a8e0cec07c80fea03b03442628f591e411fce26280ef0eef1fcc4288776a03703fc26d873ea0331ccc377854d06c21d3a80bc5b90e994056377854d0bc215fc39886650e99404e04e80c2a02312d4368861b0afd403e4068788a01b1c24805c80b101a212a804c383200f1e04802c8550f89400e289871e824f00b409350018a2213227ffc3a709913ff6179850d01e1172603f8f768b8f17242e384f89ff7187c33a4ff98e663fde37d874e8e4b04842e487249feb15e42b7804d029d3fce425877d901a1df27f8c5930c013f7e14d85b31fbd3ee62df8fb89fdf146427c4f898b8a187c7c481529fdb18547e94feb8aea191a7f4c60f042e01ec0dd4fe78b7e062c7d24fe580a213e2517c4e309ca28ba7f1c07b042206ea7f0c5190bfa1c827efc11702b2086c09f4fdd810607227edc1250d7e09a27ecc1250d8609a23ebc8010fad3f5e3cb878c9fab04942b482689fa710dc29c4fd183ce01fc0e24fcf8c1a18ca7e6c1e703953f1e3408fc6836f07fc03d81b69f9704942b7857502a600541364fc9824a004c00d81530ae209b27e3c60b0c5d06de08b81d1036d3f1633f86449f8719fc3004fc18a2213e27dfc5950c053ef634d86028e4b01640a8471d8e3a1394392481d907e20727ddc6130c8d3ee602981529f6f1d2433a4fb590aa21027d9c7a50eba3dd23abc757000d1d663ac80069f63188429c4faf907e209a1dec397087e0ef22c7c3930b1e12fc1d2477f81e21d9e3b3877e8267047c2cc81329f5b047c0994fab872e0ef27d4c05909f13e9e2dc86029f4b014c0a74fa382960534009856f039920ae2d1812f823e04ba3b1c76310551e5e42687968f37047c01c85a502651d763ae879a9f430e6402a84610b860f427cfc60d03713e763228f9b8c2a185c29c47af8f2e21343d741498afe008c0a4857f00461bf47ccc0e505a504d608f85a30d7e04d400682689f2f1afc36a47a38f32213c3d14f8b82fe047c7cb81310aca159c7c54f978012002c0a7856f03913e5630c81c89f27047c00581349453047c09a49c19452094c4e04f91872e00e42d283b89f1f0e5c01c85a507753e3608f8599025d1e8642687a09f17053c7c4c01303913e1e27382d29f0b14442654f83907e1f527c0c6bf04d504b608f812c9eff047c01c85a502613df64138791907e1e427bdc623010e072a40ac75d102a158a7bcc0831eef187c0e4464f8f422134411464b8c96159c3274f758236010c10881409ee71dac6cac8550f0102c626e8785108e1fe2057c0af002602c25d0cd9517422e9423a8bae9743122c23f8ba09b2b1244242847917a133ae6758d7505263792675c291052a3652670c03f0b5e050266dc2e716dd336666d8cd919ce080c6754cdb9ee633840fe8cda9ee7083c0fd8cfa9ee3021c29c4f6f8d7e16543694f6d89c2137c04285389ed70e1c42288470f8d28be2a4855b0e9a14dc23147e381a228ba304c8390fc5181e30485650c0d3da62a484b50a1e13e27b3c549092e107c2324f4b8a963d2a6d5c119022e046c6d54f658c3e19da7b1c62103913d8630d86729ebf0c9c20ac7370e6a15fa207c41509c6103a7aec11f0b4a04d230dc61d0c3614e27adc4230a72186c2354f59900a3d5e42887f29eab10642164f53884a11aa3f7c11f024206b23a3c54d09f21d1c29c47658eca1fba7a8c5151e9f152424d855c89ab136c26a873e9e9b152c1e3841f092a11927a5c3c708d13d2639987509e8f1524250855c9e8b107c2204f4399b633dc0b38d008cf7187c0e646798cf615bc33c4f418a8e143406a82f302063cfe0788f3d8f0221543ba4f3b8df60dca79cc73f1e6f1e24406885c9e6b07243108f338c4614e2798c60d0c5d3cbe2d5860f0cc53cb606e810c9e5716542ff4f2985d20cac1c14f2784be0a9a792c50d1e470b943844f218a8213f429d855695fb0b9c16d8afc9e3f036407f4f1d8a7a12242164f1b8a82124c28385589e3314f42a084890aa7141c2a94081810214e278bc117024d) (ReplayFast.packedGroup 6 0x374064475f8ebe1fea887c6fb0e9d44362cb83b89f3305147cc510985da03c21f2c7e707ca44241ce86c70999442e0789075220d44262e9870ca20f201c2ac510581fa43d66ca90b5900615621f2c7e10fce174c1f284d70e15420620c8448a0df1b34262506d89e61c8282bc65506b21d0a829c5970769413e3798720a07b0f1c205501185c643ca7f1c0e51f9b013c27c4fc78762417a7d1c59b0b3a1c6c279840a9f3f037c0114f898d9e40427aec54321e93d6e2a0906e9e6b15048274ce182463cd242ac6eb21692146283903c909f152c7ad484d806a3d72423c2932101211624e906c907f150482941278b22049a41cc54f20ad20ce0918fa2905b160c7e3482582463f32410c1191fc5205e0918f88902705a4670480d82363e7a080c547020104f608c813c8ab315042ac41418232050209fc119027d06ee08d81ba837b046c0de41b9823606e21d0c39307410e8e1c983a2874b0e4c1d2444b8a86112a262c4b30989130625984c08e7f151439f41058a8e041207ec54701f9040e2a381028e8315143a0473d8a8a1cf23a2c5450e8911462a18450889f150c22744498a861122226c54308991f6e40687da8ee320343b8475b907e1d6a3fcc84f0ff11d6642787588fa7213c3e9478f909e1e3a408c84f10491dbe41c876e89bb211c26e479f908e1e7a3f3c84710891f7642887dc8f8721443f347bb90aa1eea3d5c8550f551d863e1876090031f0c41947ff8f8620823ecc7c30fb10f1640083c48ed320043b44563909a158a3abc84d0ead1ff6426882c8ac720442b147fb902e158a3fcc8130ac514b63ff852c8fbb1ff429644dd8ff213723edc7fb09b90f163ed83c48ec31f741e240078ec2001a3adc75b000d440e37090a78e5a03e485351018b5e050e08c8142a1ff036407fc54701fd43f628385558a82155280bc6bf018e0ac413444c78a22131a3a1c5450e853c963718f24a003153480b458f896a4002015c02b0b1d3ee60908fb89fd3046c7f44fdd82463f727d2c1211f49172609185c89f0304947c04f6382463d8a7a4c54d1e913d4e2a58f528cf7048c33d43b5872e0ed21ddc39707751b1625c86c4819312ec0644131823e04c20a8c12102a1054e0908152838b048c0e2455d8a9215720a7c121029d0536090814c829704840a544cd896a1332264c4b50991109e1cd8426876f0e5c1db43b9872e0ee2232c54b08c90f461cc83d0839b048c0e641c78246071a0e5c1230395072609181c888cf152c23344638a96118a234c54b08d111ae2a5846a8eab15343aa474d8a9a1d323a8c54d0ea109ae092826a84db04941364269824a09a2132c12504c9099e09282668e9f15343a747538a9a1d4a87dc367216541a637a90689fcf04847f34f7b82463dea7c5c1e51f153d1e28a8f469e5b153c79650f9801602aa086c54f021943de1e484f8a1eb03f4294844aa1e7035c2a9c5070a8203c483b8552a1e3141c79090ef8efe203a876c5f70e3543ae03180eaa1d300bc03750178df2405a868c0d121a1433e2a583c709f1420614682951bb1409e1fb84f89f5f091c34b47d59f5e1f52405c54921011de609c8e268baf1504813880b100e2034423884b0ef2143417a80690bae433a2abc5410aad439e2a380d501fd433623b90cca1cb123434b50e3a0ea03c2870d005070d437e3e283848fc3211c3f050dda0ee03aa86dc779108e1f1c1c150cfa19e03c2858c5450e5a42c2429c8550a8a214c39f50d9a0161c2a86bc72d0a8a0d3c375873ea037406c26984d11e71435625d84f8a1a71b8c3854ff78a9e0db47fb44c38966130a868c6cd0fe528b604e8a2ca15f151c85750cf89b61c2a866c3c107d1432e3f4876aa1931bbc38f475f800e20043af507d8a8e41f27bbc1231eed431e06a80eea18b018c0784f1f8a8e0d6c78f506d878e41b23e7c6090ef51dce3e78772a187018c6824f95a0ea1db23f4c8550fd120d62a286e1106903ce0918f9481d703cc26980eaa16b0d6485a48358caa1a5c3a190311069430638d9069202942fe3d987c4a17b03bc85dd0750f8d131e25a84c69fff12d47ff50b9901e1f341c44837907220da833c6f10bc21c6a7bcc6fb1ef2419a85bc22d068e0e1a7a1c7c5070d386670c817b1e8542d609c82aaa03f12747a547ad90721eb2804c5472011401e19d80d50706401c80f50638a8e08cc04d906307093de639983691ef242ca853c3551e73151479c42cd8a1a0b32812d0a70e111e262a290248f0315041ae809b0f02040c42a8789100620342ab885d0a3a1cfa859c54f01c604327fcc54d1ff1427e20f8538a12f427c38450858a0a425a3c0c78110a603fc295873e859b03bc7f9870885970b2c27b82cc8e0b42143824f399e7203fa7fcc3691ff142c6370833d204942be07f90ada00e0e1a855c45d015d42a68028384a14f3d5c4214f85896a3e123dac2a7062a1ed43dec8510f79429601780929f6b3ed415347b390aa1eca7dacfb50f65428e1e087f790aa1fdc26e50a18dea1be42bf509f852603ba84ed039070d426e2959028a133152425385150ab91f363e787cca12f3c84405880d10961b34384509584660e1a849c85b0fdb20e43f6509180ca03c2793c6e305ba3c9a7bccf790649423e28485d30e15423606880eca08715141ae9042a1170a340765089897214e2843c5bf0c05)) (q (ReplayFast.packedGroup 6 0x299c524853b14a6123c032883f125e200c4078d950ee603545248935127247cc1c84939844a47c4061493581aa480c519443592622924087906d086a0be4379903514c2299449c86f305f214ec49a903514da406c52149358de60be428c835f0e4640d41c885fd04ad24ce1ae9200886b2924087893b14c6297c533851920da292429d8a6b0bee24cc2368435242e40d438e84f30d8e102c1ce9124886b17dc28c8935206a1c7427584f109e61bc42058413072e16840198fab087e10d435c853904a6270420a49358bee14641c5838f05fa1adc35c86131f46193449a871b20ce13cc376840b08260e5c1d5857f1383005c03749358db61af435f8322926717dc524853b0a3224bc90f90350e3a200c40284f30d8e36547ab84c1073a1044205805d093a28f406a8a492022480c4e08391066a28b408149319492043c52f906d0dde28941b187530ca228dc51c8937126a24c449c853b091e20fc3368803126624b43f483c1013e113a51cca630dde1d4c5338a4d091e11f451c4a4da416487a51dd209100d28e6527866d149928de37783630e9e1cbc28c9046944b29240878a5f20da486449d8a63149240649108a3b147228dc29d848f14494886524901901aa29148d58785241341d4904521f8a76155290ec66d08c5485e90b8a3ca4331bbc0878a5f14c6486449b89390a7640d4497838b08fa1d4c3368932a43719b43a95219947a035428c90190dde485c81a8723148617f48d589c30f0a018c17190e2a42f035416b82fd1386018c0788775242b36548d58a44a0db2924089906ca2130194884506da0da299a823c2f90df6411c8645213846e026c0614a2590a22892906c5b920d5454603285d322a141b68368a5f2419484617c920f8e9e1d4c86487230e621cbc2dc85950afd48365318a49021e483449d516f86a645ba906cf212417201c83a80d524130344076920780ca294a902c72f0db5480e1ab92018136040a8ffd06b0e9924be16b82fd125e270a8fec34d01f2200c6ca90fea3f7188c04381c8a3f30bb476251f78f721edc8078f1f90b23c7a80dc0f906aa1cb480d51f5806a28a23b0c6e10e1117d64288a348bd317a42fa857e800f1d8400351f3866a040c8f8c09b144947be2cd86130afd43c68058f24a0db298c5248a5f21e2299c29d8f21021e2014403893b1eae41d406a849301a241bc26280ef01da29bc36382eb20da270a8f6ca4510a228ca8f5c5f50752102a8f4c7330645479e03191e705ea212c3be80f0a3cf0bd42ea870ca34b02748d2844ca3cb17f4391492f80c6154c80880d5021e24ba8d0c09d017d41b602e80e9234241b28cac36320d61d3a8aec0f923293fb62108fed0881297e280850714bd43c653190f1071e1c0436b86cd1d36091c4e182f723ca28ec37180d722b94796249906ea1e329bc17e89c305f20b5c5318a3d14ce035c03190f0a3c7018c80847d98fb21e528f0c5f90e39477e338866f0afd47762ce83b8a22f036488b51db813a44da40ac4dd10b11f0640a87c0a3b3165479591d78ae21b528eac5a10769474e04d8d4ca3a341742ab51cf8d7a1b528e6c7330ea9472e2798412a3930f1c23151c7a0ba43f28e2c66d0e99470e01b83b6a383027408051bf8782420241dc53b09fa12041cf883aa247448c26251bd80a6054a8bcc3c122f13d1624c8f44a3771bbc39151b9a07e15528dbc6ef0e9946d613186c4a36717cc2bf51b18b4a3eaa8d7c6e3210946b63f68808a3570d3407c90fea353194c8d3c44f089a13648d2c52901f9468e1e384aca3430e74261519f869a3c9a8cec6130c91466e02681a8a3330e7421651978b7219da812d025098946561aa90e6a32700dc1dc5155a2aa216a8a5d0752295464603e8092a27b127489e518f878202748a587e107d14636871914aa3170e7426447038a161b1c266839d07d61c0c1f3518989b203c28c3c1470dfa172a8c2c6f30e45460e0198070a3031bec1b68754a2ff0254086511781f2445a8bec04900e145ee06a9179813a3d728bbc36b22eb1ccc3a751218e6644828b9c74f0e9a0cd43288103089a45c63f68786a0ab014482a47f381a21fca837c50701a241ba8b7c6550e8145b62e683e8a2d70bb4077916989b61c228b3c5cd082145963bb80eaa2c7149c39e51618a561cfa8afc0810125426e6ca90311e3f426c78f515d85da1b3406882cca2b715fc8acc4230cce118a8abc60b0b0617743188811103545563f6844ca26744cc77c51538dc21cf28a8d1391fe6434a8a7c50f0ab945360418f76a2971e143f58f5ca2933fcc792508d8a024232896c35b225a40a2381c4d90e0603c28a3d0a10e9945160178093002601c28a1c6e10e7d450636384caa27f186c22f8426a1a70b94869513d878e119289dc0d705b603c289cc0d705ca03c289bc3c1089544d62ed87f9103544ce01983b68e0b174c38251318b36191a897c4210a713e7e0728f9ea25b2174895d00f020544a628b855ca24f36544018556a24b3c847accf590981448e7ab88050aad41be29d906ea2431d3422a8538a23f113c84987409077130c7ab88050aa91d963b2883aa23b0374011511b8a0e1562836c5190bfa41b420851198b420ee236ec41f08c51b5e36e85690dad445e396834d1e71445620c844aa22714a4225506f8aaa20147ab906ea22315547ac84c48ff7) (ReplayFast.packedGroup 6 0x6ea974c03f02854b9e30781baa5cb1a24971c5ab0bb94b86021821d25bf16cc0a052dd8cfe4af231dc63b0afd4b5e30f92d6a5b7020c33d521f89fa487a96cc47d0ab14b5e2e2867ca5ab1774969c7ff0f394b4633f8678a59f17147d252cd86a203e496242a5850a0a246f542a3854a136c15152cb804a3c5a964c05900a61192963c3fd1f21157e2af85610c614b1604e847d21ea0402961c65f0e814b061e0847708954afe32b847b08994af63098644a57736846fd82891d814ae633583cd08c54ade20f84990c7a0ec422051a188ea468295ac5930b361c6a959c5030ab145be396916e90b7133c26c8555207e03fa224c85b10ba1fb482e8449099e1552958c07f0399391e019859708020ee26f2c8371011371e1e985fe9b7736ec7238de503a239ba6ddcdc703a607746dd4dc79b8e075c71952af8cda12a435c52ad841e06e27f8c69b1fe14aae1888e50a22313f488852a9818a4a9e3b9880ea54b09f46c152a3892e1572950c4c506094a7e30f81c6a53b14142ea90d90aad4a6e0ca812ca533167c09751bd8b8a46f294bc5050aad4a5622692938a361552948c7510ea61be4835528f8a7a1552946c53d090e1552945c0a7014a008a944c507091e01942ac907722714a1e4038f188b5b0e542d683c5250b207c2ee528389524a0635c845d0d6149fe2b985770ced49f62b38676a4f70cd43288f48a4f30364371850506b648969128a319462155a93ac7e724e90aa608c811d05511f3e28685d300ca03c43e783eaa4ef143407751518a1a454293ad1411e4949ce2938448a4e31afc937c59b0da948ae13386c3245549b636a85a1099149ae2e38152a4d310940114fff8a223ffa933c617084d49960648022a4c700dc264523fa1421d4a91bc035246d48be03e80aca3d7123c91f5149893a19b435b4d538ad2099a421c7ff0f291fd639690828ecf14dc22044c5a45e45242868d530d9a14ec06884c51eae210c3fa876722d53bde2ba86d89aa70e2c17e86d7022648bc286914905ee0b5c0878d53235e3bda6a9cb15135a49645a889051212153439991e91e921d3c192861f09ca13ac27986f5214209a400a801b001a47ac9318acd01520d5c04d8d52a3d714f429c8bdb0866107c8f58bef00e22ee423e80651a51498e06b86e3212f155c40387e720ea425a917c2fd245e3032891c53b224548be17e91490a7613f417b82d701a22c8406b922ea293044c17e9149182d49863ec83a0a33f0d3406c919f01f21ee48078104a293044c8a4810f1369452608982f718060b5c58d80d101aa1b34286914901dd497e22e84aca4bb11c492dc419089949668cf924f2355495e29b8750a23b038488e525580ca03aa929c28f1c0d428e2a190a2a33f03648cf5251884e14e2927d00f0f71291e5238104a0b7036482d90fea49b1cc43aa524b8dc61b84591524983a2077c0ee8e489ce3075c0ec8e70a48f168c5145245a48a0d741a98956a48b24fc1aa8a74a487490c1a7835b1281490e1ab834b06b225d2920c0d520b6439a91fc0650aa548f628e855687e7100c1f984f88b7716f42dd84f8a477141c600523982360744093507b83ae077471b4eb19d6248e483d8ea8a47309ec13f8dec9d63381c7588ee6a107420c2aa52378b3e07dc51452358a9e15341bb4f2781ae3c9a919c0d701dd46be58a91af135948c61ad8b1aa35f0d6c6074ef79d963bdc366827b235e2c5c58a8c0f01ae47dc153522f81de41dc2ab50258d9a14fc812522d873e130a53fc35b06ba29fa58bc6e10dc62c5a805c70920161552915c6c10e9d46be4d68965235e26d2914c3231ec60c82913c1ef01e5489628f851d1e713ac613b8eb0a44707042bf5221878e12742095219892643f290bd0f10aad482e1d7858ea413138c2ae483f907e102a8f9c7630c6147c6057892f813624ba8f6c0af06ae026c6ae512585f21bcc81a508390a6200a836c35f0fc5411e28c85f7081540461d4863d08813e8e79e91aa94db098c36d4a6585f2420a530c6550e85297e11b86550d2d296e041802294ab0d7c1c84a4f846e030a526c5fd096110d652481130869292e355855c948f45c42274a4385da4212520c72d06a61cfa51fc0ed205603c413983149477034451cc2db01dd28de17a90c4946b01fc0e44a31a136200a516c2a714571ecc3ba4a258932119a49bc04d21d124d6244848f149524c629e848910a120fe0198faa8beb0e6c29c443594be10d42fa8a671492043c49d80d514e629bc3708781146517d621a8a4920da17d437d8a4906c6043c41f8a65126e3fe43a98a410cda296c51880af013a24be1a88d5c907f298c087893b0a761bec1b18a6b1ff21d4c3368a5d08fa47b23f1c2f704a60e422fac10f1276299c2fa8a6301aa14ec5298a3d14de123c03282e50aa517d652f8a6714c6153453585f5148a28f48d58d951006487c244847d14b2297420f88448beb0d843998f490e9e0c9419186650dea072400d8268886b2924087893b14c629248368a5f126210d44978a6701aa14ec53587e30bea24d451d883e926b406c51f45f58a762954523848f0be91f8e06a82f906be0e441128253138601dc0318a25126a123c41f8807101e41d43b980ed0186026c3f14935926a28aa512ca55146a123c41f809b1383203c49cc773018524d61ae8d20925f2924087893b14c6))) (q (q (ReplayFast.packedGroup 6 0x1b842e692210daa15f45ff848922f515f637b857d0ae24652548c35f27251f8e78c880720ea200c8188d9515d23c743f186e122ba4e141ae8a4315211f8e06a853d091228dc17690d1159e0d8c3f18a169e3b035478e8f19100640c4370938506ba290c5664f1d9ff20bb48688c0e95d34ebc2888f850b1e0e741d686c70a7a14142ab88050f86200c6ca8f1d15d24c7c1a88a869e3b1c0436a91cf0d7e3c72574c0d50a7a14142ab880720ea1f9c40187e91b2a0bb424480f10e121c1c02e84d70b9a48848bd8ae89e3b0c8c19a90e70a523c729d7cb15275b122483752af86c60e428cdc6390afd20c68cd807088374abc35840998a7a155c4019031270a0d7406a88050f8636542a084891e3a3d5429485270a42106c07e873d0fee02642d583c51062198a567cb5310a22b3a9d5c35d15314ea606a9200a71b0d841c8516ba71a043c5cc48b98a0a155c40387e720ea45aa45bc8b71172008a8d1c4112346103a9c6d38d1731105e20b842ca74f1b8c79153a5873e3be27acc481073e3d642aa53a3a4062a529d0c5a30da94e7e3aa853708ce11ac1e384b0a57b4af49268644a73b12d42a68ce0a73715343998f7106494e661ce84cca72f01944fe537f85da4dfa9c8c36122e94e364dc8c130a0a1c0406a8f191006201c6ca87b320ea4e3458f82ed26fe03c4604939106be01945e293958a22163c26583ad2727473c36a826306454e465ae938fa63e0d4456d538d81aa1b8c1729279235630845ae836123d20974153835715b54e2e7c884cca7131224947538781d202fa9c2cc490e7d4e0e83b9064a70314ac08050b1865642c299cc0d5214d2bd61a0833b15e94bde97b933912e91d9632b937b0eca1a529bfd02509b643429bec2350dc219541a3932aa6f7195c92d53798012002c05450218a2a126c81050ad81360d148568102a6ef090c11e89c2a6eb106404e80fd22e2112a11fc245047e270a85fc387217e0a9a81ec32b200d1fe606a86e1069240f46ca90310ff14dce198823d071140261a490090a561e22814c0d701de416c3ba852b206240a29b8c0f9067642ba81ec2f30f8a40f41c150d18a7e434281ec2f30a1a21043ba8709052640f2429c6e106920e1c85787c50a56214a3fcc3490c57450c29590e68c5318ac31487f89ffb0cf487092729e7b0cec06a931f1e7a3ff29b7c50d05e61c2a71ac5e30bde41aa6abcdc91ce238d26a2c6cd171934f66ab8d3d03ae35129b6c399096e13e2928c01b097649429b5c62d0d294da62b3856f0c094d9e092812105a14d9627584b904d60b4299cc33b26714d8e209840d0b2e3eaa9b0c0491d5b00bc0394c339cba3ab41888ed8986330cc61884f88fbb12cc29f87dc8e1b496c3b286968e0f1c1c268870c90cf1d0c849925a90cb21944338022a6bf21cc43b80229def159c77b50258a1a0344812535d8a8a40c43fb8523228548b629f922ca6730cdc19e8966946f143451b512d81b244b2831c34520c54c0e17e9338a5eb0d0c97a524586ba4c0a82bc6eb20ad444629d9110854b0a341524e7183a239c291dc50d2475480e06c9202a487491439d9242a1a7143486951398a1a44e21e2c395078924de0c489369fe316e47f8529b80624a6a9adc08303894d6628b90c8908b15344224127822e049a7e8c1231fa14d0628784c8a4e71cb419e91429ed33da48a7845b1f42170c253867690af194c93987408f7f0c543df87bd201e215c9a0526988d2119c1e79268a6af1be437a906b208a1d427e0c4b51f814d5625a93538a7244fe042913e949f01945275349872e15ec2b59348a583106496053518dde13e244ac339066e22529a7ce5b1d12074c76a534d8d9a24229a5c50f20bd4d2636a905e9e031ce429c490189fe14244804eff9dfe3a1c3428f00a68f19d42355345832a04c29a1c6570ca622aa9a0c0f9267f0d5499ec73f2677136c07f533984a617e40d7533780c6154a907d2b103f147061aa91c0a3670e6c1cc921ca08f0e5c1cc9046a0fb065c7c64c3f8a26132261dc0e305a530e661c8c3f050630ea115c22b1c69234e469839f11a9209603f8824a07b0bcc93b4a438dc2290a648d2bd0c8a18543a64c6b893a40f2631c5e72365317e28b86ef241d314687a810298931474295907c988b31246288c6303ba3112628c1d318a131266358c4903ae317a63ec0090026024a62acc9118aa07740f18c7c98ab31240f08c54877b00dc2ce83bc98cf319c0eb8c9aa66b017406248a5914a229c2bf533394e6197c52e5331813e2692997cca91936078c62c4c8783c6321a996c12502460c9a913c07f244d1b16362857e90270464409532b870e40143a153298246072c2bb802298a307446284c91992231ac0ef8c50a64f01fc0e253258b7e0532991c37506454c862df82b502994c7e07c90e6a63b16640ce803102614c4e0c89312a6371ff440c5319867a25b298bc40700e54bc69788984a62b0d5457253138b7e01340a853118c1a06ea987caa9173e197c5c4464f8c9e3fa2986c65315894c2e2e2814ca613014c0a54b2d86ba2cb2983c09d15414c163058630a6070d241ad8a76a603111479752ff809a053a97ec04d02954bee02692f98b7e053a88bc6eb222d4bde1a48343067a255a97ac35b069e25a2979c03f25bd4bc61a68b2ca5df0624976c04d0b8a053a975c21500f6) (ReplayFast.packedGroup 6 0x4f6aa00c0891f3d4ffe245862d085d4ff6336849f27f728bc2ae534b848203128a0c6fb0e993fce1a88aaa8f9f03542868b2b01f20bb49bf8b8d0a1e1c1c5b890991732122c7a78b89013a4dd407e84d70f0a1f9c8a087088e0f03542868065090a03c43838775173236543f49179229e127c5c447078f9e1c1c1ce86c726951c1e28680650ba603c47f98706a7f317ec35953bb83a237b27b8cf7119c149de37182e10e11091693b8ad1048a273a93bc22d046a286287fd17124b541e637c8754945b0d0406a93f7145a0e0a7dac2ed20f128b637180d51f6a0a4c13d8a2d24ed3ed637180d51e4a3ed49dd5079a0f2035456a90ad846642b2315cd95206218aa83cc3b31725416e06a905b21fe09e483c53f78dc614343e287c70f661f9c83a82a71e4a0a0407753f588e60284082917126f54fce9ce8538a7e300d42a051d78aca475a567cacf084d4fbe0a983cd0b8a11aa9e0c56527813c062bd857707363c027dcc56b0ae617fa0d3c1a71f7206c29a3c573073215dc1cd93469d5f09e475753ed80fa02a49f5c00901254fa603e93e496670e7c5994fb584f23ed29f3c1f125354f9602480a88767044c1d953e387fa0fec0d891b1807246c29f0c3b7076a3e44019859703614f7e34e874ca7bb18b434c51f7a3ee0d6c15353db8e1221046ca903122c2439a7cccf9900e108ae0da862d04550ece1d993d9a6fe300a75fc07d01510ece08983b299d7159c2b4873887670de407d80991d7e10a436384cd1f0a33ac1d99192a7af13347c2938b232533ae36384cd1f0a49b41dc8bbf0b2e174c6754ebf82263afa41ac5d310694f560a5814d00ae171a9e9c50f099644649a053cf829e015c167539d810e07329c2c1dd1c05494e30c81ca9bbb09dc6ee4ebf9d7e0de407d8099096a494c1b0873327360c9428680d505da122c8f3939d143609340f58ad5013608dc060876b0eda36543f3907524061c1c0788b1b0b9a017417b81b0a4a73afc1bc80fb0132494c9c24149824a09840a453859836143406a86e105da1c248f387e714363c7c58d82f706be4f549e7839103e2299a929c67f08521c0491b938524a53afe75f837901f602645ac850d01aa49648f38b1b05ee286a791cf2306aa0d3458e4f2396b60d6c5764ebf9e460de407d809927a61c04489890f16b2143406a82ed24b2479c75f8b1b14364ee41b186fb27aa299c9eb812902561b5404486bf1f3e0b3a9ebc24d241d4f563168ec2a7a719fc2148701270a0bb475fcf851d7d4f4613c8ea0a79f364c75c93cd851e377a41ac23710694f0e9e1859d0a721cdc322510d87f644329e5c50d01aa479a9e4c09b278f08dc06053c588ae14e29e1c59d0c2e191275fc67f085212c42458ebea78315bc32253bf8d7a1ce29dec3cb00d610429ddc0d505994ee62b385750da94ede04e844aa70b4e1493753b5809201ba9d9ceb7051e37729d8c2cb05a6037c13553af83ce47b2161c5a1006e3eaa160c2c3058213e29d6c6fb0ea54e860fa864a89c3138429c53998d7e4e829c5c59b0b3a13329c2c5690aea1912929cda924a63b9a224c41908e2197c2248742a50b11c494752018b3e28a2814c35b205147b603f8092a2d7365490045418b463eb2216c42d06aa0d74549442d885a2d6a04cc099136a150404c916b23da4092936cf85271547b6936836122f619b48f68ad4a4db0b9428680d90dc6306c1ad902923ee3c7c15387e705023c9278fc7851e3d17b633685eca42f393471b81dd1b813e8e7d18a1aa3e31e148a4d075146d3e8e7d18a36a04b49645ac4541813215044da500da53637b22a0c09922d62c6c2a083630df63fe43a98b590cda47c456a45419e460bb460d86e1204a03542868701180615045df848500ca03c43bd876f017e026c56a4f2398362d64548c6e1267125862a583c71f81257e93684ca8a833e142c783ad152110b61a88ad68133026421685411e32201c3f38f25201a26422a0c50512c23e14363895e885b10b404c45218dc61414791442da292141478c880720ea44e43f390d30dc6036440188050f86365429e8541242e12041ec83e10fee14842165217a4062ad28a4cf19100e1f9c79286c7052e1c047c292a122910f161e29284a29314141728f19100e41d486387e71e4a451e1498eb88bdb21148a48537084617b48a3517b86c23d224afc53d242d15f651b89e4813302648b5857d0a0a14f417689910902155440387e720ea257c384900d8a0a14f42408555100e41d43f0900c92bf14144af500d92c23d56032870295d30a3c6fd495f89b64242418c83103611c2e5e6915d167102668b5895f0afa0bb45748f551e32201c83a80d50a0a03c40328f19100e1f9c2828bcd0dc21c2438586c7273202627aacf19100e41d406a850501e2200c6ca8ff900ca2ce455a8f1d86a24c7a574cf19100e41d406a850505da03c49bf80651771257e2be80d50a7a122417685530fc70194582457d8fc6257c38089611f0a163c1cb83ad0afa1b1c1768505137e3c64370900c8afb15f436a4961a75a26b24afc2ed0a0a14f42448f1920de201440389610f861f9c83a85111f0a163c363839d0e121c1c26d85cd01e201749108f5512bd2b3e7cf90ce8fc72ba43f185111f0a163c1cb83ad0d8e141438080d51e32200c4038d950fd21f9c83a82ed01e21c24383805d09ae)) (q (ReplayFast.packedGroup 6 0x2f4606a8f1b100e41d440787731006365424984290a0a1b1c7fc82ed01e2019459f9203117250ea59fc091147a090406080c5012a02743f18f4d1621017e17a929c800f001c07c8bd12212154406a805f23563c7498f80fd066a0254a4984931e36201c4049075106e2a1c51b86fb273e19444e98abf05ee0e54519857d849a0e421cac24126d5017e6ca88031e323c6c5f240078aa2442402f849317a2141478d8803100a201c6ca87c30fce1f84003870505523c9406a854d01fa147c29488cb11922d045798b3927fe1bec1e38a4521a22d4490594011f81001e00382a981362a62003d10917a2154402f86c716823c6c403907501aa15f44018d95088614142a380fd0a4a03dc07a800715e60bdc17690d1218e2d44936884680bf0de407d8b3e800f201c83a87e710061ecc28292890dc6434c17291390fee173c154805f00c20e540034bd1a2120de4282855101f64a4c07c93c701322f4423e809d01aa44129e3c505092615644018d951e3a03e406a938fa8b203f2949c3790aa203ec9c78b3f81322cfa884d293278e141424985591006365478e80f9100e41d406a80fd012a02745628f4d22122ad2382c0650e0952b604d8657234d4f1e28284930ab2203c3b9938f278e2a649d18b38a70f4e1c0764ae7951a480c57353c78a0a124c2ac880f0ee63d3404a93c715314e3e06a85050926156440187e91b2a4e3a9d1c09b149d4e3e5a58a990cae4692949d38f08fa123c9498b351ffe22e45a7529397f203549498d9510063c845e28fff18114a4e07c80fd1e3a0254949538f96ba14142ac88031b2a4e3a577c41f092a4722541ca8327462bba541d31f23560d4454154ab80ca030a949cf4d1561112e3c38d950fda200c949844aa953152c95c9088a35b1d343a78651066a4044080851f0a5215548d6844ca94f4adca0c54a58932107c95c854b078e4564844863d07523d12844c57f082a422293dc47d013a49ec808880301fa528e28f8554a4f702746ca87e9020649ec8d252578df60d8c3a9521b8df6486c56248458cda17b4422838d24ad5286247949f9ffe2f32a4ed0112365526e3f49499900643f28d9c0f92859465690e84f323664712808c7871b2a1fb4401929491f30d8c37d87530cda19a43a7853708da11f447d88f9091e46548088bb2a92f03445a851b3893214dc3368467243a4ae442291b30ea601541c680a90d6a1adc00e863d1c6a1812a4ad2591695487620f84992439434617690d0a9270de407d809917c9032613080c8889314f42245357a6ae1d3a45cc53b01a21b3445c54918b3a3eaaa47c05d035d52360a2805aa9171f2c82e92b2a91312342ac5383a482431c28f9382a90f20043ce50e58ba64392a42c4c92232132a8e8d1d10f955176282945ca90740e4790545d8f8a1f2c818905d28b95206092812105a9514e1a09452a8ff08b41c34af586922bd2a3ecde50d2d51ee0b092f2a8f304940918320a8ef0d148245475878211bc1f354738b3a166c82f54718fe21e2c07e546f96560d44554546d96e60d7454e519988324662a35c56f0c8d51a62bc8646a8cf035479f80fc9fcb01547f25465964a440c5bf546386a22a7aa30c0490045517e1198a32a8bb48f48a1540b8466502a11fc34101b242ba11cc23f143e08e4535545b9ee6030aa2cc09d1589515e11980c2a8ab123c0625453868a29d2a28c4e50995513e1d884cca89b1f341c2544b84920e12a24c23d0709511e0408426a88b014c054544381a60b4a81bd03701fd46fe23791bea873200ca1c8f38a8830cac5ac543f89d214e2a1ec75d25bd401e1799006a8772ad455f84c7159950e628f8556a86f1b5c29b91cf0762166c220543590021e52805c505201550ce1a28341150d50c63f491a4a2d3134c8b4542f86760d1454c542d81aa03f2a15c243070d44562389114a62b0d6c98a5429a73614e2a13cad10cda2b02534c23d14d150961248ad08f9f027420c87cea84707ac8f654218466090c4e7541f839e457a1b4c6fb06d247321dac59d0769507602981aa9b3f3aac6cf827d1be13ed63668c0287670ecc3838fb4a1630ba485847cf820645c43e74f6b9ed61c229cdc73327360c94a0dc623084d506620a8538a3b71f9c516c2e90e111f3e23a844a8eab121420c91da8e0f1c1c3aa87cf05e603548568a868f9f0bcc51647558f9e3fe43aa541781aa42b456d54158ba6434aa02c2b109f147e628784ca9e9f14541e3849b08191d5638387f90eaa1c1a567c09d17fd1d5617980d528091c1e38387cf159e1c0436b8d451ff20c0c8fc47078f9e1c1c56784290eaa145457f92750f0a480c55447558e66152425a85390a2a1bec1b48f4f0eaa4e6c192861f084d504e3b580c28ecb122c11b8764a6470d5c5554acf959e4dfc5c64acf8e0e1f3c07d8701159e4d047c283ad239e1b5435f9322959f1c0421485152692482c25a854926823e141d693b9239e1b5499680810a721aec567470785da1c1c3e794130e021b5c6a28ff906063b12383c70716e1504e17680d50a1a2dc4a098b9ea7a7143c93193d2a827019407887750c560d7455454118dc2402241fc49b078e145441f9020a80f026c3b78a4e8f9f1f3ca0382f3281f0354a06d0ad1531502e1248adaa81309245e2540785e640f2a02d0ad15c5500e3e38386a7b70bcc28686e10692) (q (ReplayFast.packedGroup 6 0xa246f643b18122023c1d8512b86ba2b7a845d247289e28a21d8d08b0d8e0a1c14584cd076235ca845cd9b0506422c2668d7b07630ec4514508ba48e35f2624d1cf1fa52ede0328a0294ff0a1445ec2831af9052613181489127422c07848458aa203ec08a808f0122026453f8bb70a0e03ec624849928a622f44228f2101a2200c4038d9520ea224c86348bd86be0be4a3c9292908b123c07d8499083e4b1404c8a7f0a0e44ac9cf88bd1b2a200c4229225162a3ffc58248bd81f6126420f92c50a0e035445e512b866a46bca3c8ec2989303ec0578bff158a514404d835d06be35725dbc50701aa03ec22180af013a11f42ac8d6310064dac2518d9500ca2f344998ab494ff141c06a8adf123e308c490893306ba3654624880322563c842ac8bfd091e2eda45ec89301e2141c06a910b016e040c19a94791d86529453f8bba9127035407d82d705b64a4c44989331179514e6d08ed915d20a4c9238f0aa8a32ffc9128b10a893308c9128b20a87f077c6f6543b80ca27faa1cc4bb097209a2574cae91db1215e3a184d710ad432637790c90e3617e417f512ba5862174050912aa73f1dd483a8d95100e4e7a260c39d0981215632f847d25290b8e1718854a7ff404408151cd86c202448e64c0d8a7630329b8c06326e14f761ae865518921d0442e93c7a0ba403c9cfd0650a3e439a912c50701aa0d6c37592249e731bac79c53958a26132a9c3c5f7081d471e8e3885ca6e30b8c078536b81aa203c3b9880720ea4e1c07852938a96107c24c92b925264b1484485eb0c7a1c742d08440a60f141c06a880f0ee6201c83a8063270e4cda5dbd4a51d862eda949c7370cce4a4a962c019003e0e640548464a2271fa46ca809d0206040426c9112a53b035408152938a96107c24c943f0db949ee2499279a0721562315cc4901aa1414370862b2871486e01a9422a4170a041534ae586a22b928e6c7330a9a0c947b885c909d64732178c2f128fd449e29e91271e39476e1a282330136352a8d4c09b260d451e11780c2a13f0b841a08386844f0cb41134f5d849208cc54a45f5896e17d25e8c0d505e64dc2113c22707092a763368a24920f08f406049059e4215642498c0892073c8460748f989262f123afc2e90f111c2623e8b668d97026c54e46c9865e2caa32cc4930ab116c62a88114898314ec260448d8676514a1e1c2591d3503d68ed8806819f0cb4a244099800e154407d8114800f001c24680cf0aa20de407d867f0132035437085050f022afa067c48d019e03d207bc5fb081503d606a86e10a0a482a067c007091a427c1af947901aa1b8428287810e76033c07b80f51d863ffc176910b176611f42ac88070fce4a7207bc5050e024d2428882ed221623aa07ac0d50a0a3b0c176910b1ffe431c47c8bb2819f1234003909f117203543708505120a241c481890905da442c5dc94a517de11f404e85591006201c6ca87e90fce41d45e880fd1eba1c2486385b10cb203dc07a83c30d961b24067875e944b107c512509f81aa1b84282878122062a62761c4b50a96107c24c92b9294d2f9e2a5909e925f3ae476181db1c811236246855106f203ec003867f01322fac24680d50a0a0bb445c910b293e303a422cf210ab25284607448d891a001c2a8837901f619fc04c884501aa1414176910b125e1ccc1b0939122f647a419286f50ca219b4332826924f6006c5ea8091039124be5a08b3911723ffc5a8484581f20c2c282870101f621148ca892f069a4b14a4a492f96224b3454348458a0a2c34944884491f341d423e9106908b03e447a88f3161a2ea41a68845258a2f52246c0070aa20de407d867f013214147fc86fb06c61d4c328866d015e123454c809b125e156447c8b40925f035440188071b2a1fa483a8bd1146e278417682f71aa1123607d83630df61d4c33680af125e141455f83630df61d4c328921b11f20274a4e4007891a001c06a86e10a0a1e0456d400781aa15441bc80fb091a0264003850517ce0bb445c8c0b22163ffc5e3510b891e01948854b17813a46a2382c23701360d7432a8220891b03540038505091a2c5c2498f1b100e1f9c3f090750e0a0bb48a386e124f21e0438486c71f0a29e28a3cf1b100e41d428284930fce1f84382880f0ee64f245e6851124ea2a2258bc48d000e141438092a11e36201c3f3907505da22e48638b17228e1c22246c0070a0a1544949848d09263c6c403880f0fce1f8483a87730e0a0bb486393c9253a4dac37087090d8e0a541498f8524da12c46f1536b86be2adc3809394a53b0bb47ff8091011e2adc37087090d8e0a5414984cd076210ec5148de28e0b01943818704891b141478d8803100e36543f3929d0dc20bb41f2848d0e114a7678d88031b2a44168828b62891b1b1c7c2870a87cb1414a44848d07ca201a949c00701aa141445c8c0f0dc21e04566520ba4f21e0454351a5a4062b8a884c43d086e118a882d15d1e3a2b8a792c7d310352f4623e91a4967f02748d340078aa22cfca4984931e36201c40787e70ee62f440038f2527922a1a003cbd10aa2001c59f94931e36201c83a83610e66141438086c705da431c8a392a128a21d3a868c24127b92cfe0038b3f17a22c7c9448bc51ffe302479088031b2a480c56d4bd19ff2001a59fc4931e36201c40787e70ee62f447928ff9167d) (ReplayFast.packedGroup 6 0xe2c38d86b90e9e166c9024a89966229965a580d5013a03f4081851f066a43f43a988030ca250c2512c50701aa03b407d8551022a289407c8a6515123ffc7a69195012a03f4482cd9510062412544c099144a2a246ca880314ca141c54a855508fa2ff254acfff18192a2607c80d51511299651280ed01f6154408a8099152a46545328a970f0e1dbc5e48c1d27462b7a54bcf1d15bd2a5607c80d515122ff428383a917912a2656180fc94cb124c2478bc2944b0ec404c8b5e92070bac99b485b879a11aa225c35501f2027423e91c110b6112a1f5cd9510060fac24783a9243e2fba1f5cbb307d62ee2454c6cf27290fae23e921e8753123c04e924481db0ea407683eb115203e406a8fff12063c6c4018d9501fa027404a8f4d1e3a2b1a481cc0b1e42200c6ca80fd012a02747a68bfa91531cb41aa9065100646bc9e38f1b10ba1d043288aef17f10fae1d480ed07d622a4249848f178d22a62838559100636541d8910487d7419440191cd1e362f12076c3a9152e0ec407683eb16c51c2e35f86da87d73ffc1d883eb09262d3c790880307562a521f5c5070762156440183ab07d6200c6ca80d51e9a025407e851f092a0f1c283851926d64c1c02e84130bfa27121f5c3b107d51306249847d16910fae2838559100636543f483ab152a2c5c54743ab86ba307a076c50701aa0eac1d883a907d6446c403907516720194a4b80ec87570ec41d48a9716c60ec41f5911b1006426c6ca80fb0aa2045406a893307562bca1f5c493091e2cd21d5c6f305f2141c40387e10a260ec439185cd151a01941f5839d187d0ea654b80fb0aa204541d48803075613047ff91251e422c5488b890289830eac1d48803239a3c843ba80fb0aa2045454b8bb9239a144c99f9117160a035428382f90de61c8c2fc8a0105d643121d5c3a910063c8454b80fb0aa204541d883ab1ffe44945a9922515d50eae8e68b3887532a5c07d8551022a365445483a920ca3c748d583ab224a2a221d5c3ab1e4247345dd43aba3563c7407c88070fc203542838b3b01fa107c24c809508ca2adc54484e309e60efc247806505f245b439143a991522a5c07d8551022a0ec438584a30bee411c28c84c1083e4ae47a68aef18d6488433383a907564ed49f282fd003a41c481a44c189823c845a2850725b1130625180fb0aa2130408a49d5815e358a260cd9501aa130484d920315351306283880720ea20147ab84c105ae0bf417c80f100c62752260c5190bee40d438e84f30de61b1c20584c115d522a66ca80fb0aa2045454b8fff0e1603e48328f1d235645e44548095285922a695b841f09324ae42898a250cce4b144548a890afe1b3c532533fa39a2f328bccd9520ca2cee07c80d5159e03f2385c3b10e16126459d848f22f2473259dcd95167603544998a8ca2f33b64403907501aa141c99f917916754cfe06a8ed9100e41d46ca8933151a45e6032902a8e170ec45988b4b01aa1fa46ca91790e152cc623e848f1661419607c90311b2a1cb499f4a9781322a5c606938120c92a5e04c8a971ffe4e0440191cd1e362f0a9c0c099076236545af8f1d22ba2b8254bc3b101322a5c606938120cb200c83253819b2a2d7c78e901b15c12a5e04c8fff152e365440191cd17912a5e7ff83b101324e042478a96a7032f2c8ae8b36952f2a5c24c8091011e514a54bc3b101322ff423e911b100636548d98b6120462a5a8d9c09d23652b0e04e809b15853fee2e28ffa9e73036479c4c1f9b2a4e0460f51af813a11f48d785590a3e146c267810122e24eda9c5c4d326454e0604d9380a677147c87e5323813a51c42264a8586820d1454252b38492474a891c4fd050a0a1c89152a9a89a203a949c18b04b549161e0844a89ab0404081852b09a9473624792b2a35f11f487e9113100544ae23e9112a22349149918b00a18f034488850238a0e03541ae9022a1170b9c16d8afea047197c05093fe9f33098c6314ee18bf21c8a1d8c3b101f615448e681148763154407d83b106f2045276dcd9520621d043a1852b267539d62d186da9c030d243e287cb1eb640c482e923d09a9345e16c9022983f40c46ca835d09aa24ca528d05d243127e63788722917b02740578d58908b01944fc43b18762211406a80990aa203ec08a8091011e22f45284c0781a2303a538c2891b35294661089030926203c3b993c915c522f62838fff117a30fc6108bcd0876124c8858bcd00ca0b5c16d82eb1646288c1af86f31f3234a245ec50714e22f2c60f848f00ca522412092a88763211428380d501220ec421a88bd14a2034448288031b2a24cc5664a518a0e431c83a8807120922f604780910132301c45e80d1050a03a414682891bda04b492392371452345c77085f325363b6c73a868f181122f652888bd1b3531262cd86da94a3023c0488a50980f312406880e9180e124c12092a91e3531265288d9b050e0a0c36b8d7a94a3491c6cd82871b510ec607d8551022a023c04880d51ffe0ec45288c3f0876514c283910b11f12946048808f21163ffc06a8099225631245288e011d720e3ca1f8e769c030a3c0f08ddf071e372a528c50722162942624ce011892133421f8ee2989312d47718c9b18913806149828f235e133421f8e00a35f12d47018c5918934e2c624512b8a0e44ac9c143b18122023c84583b1050a))))) (q (q (q (ReplayFast.packedGroup 6 0xc747b84dcf9ff2303494f874c8c03180c30086f31fdd370e6e192491ce238b26e1cdc31bce07546da41599d7237b40ac8e2696771a8c79a48479676211c9d94dcd8522373213dc27b1ba909d674e82750516373a74ecdd904fe3a72523c3c108f2027452354318d423cd2a03c10b015d4ffe01292e91fae3c5a9e7c2070cc5455632f809f22aa1cf2840c7e92062420426b873ca78f0be437982ce8f7f1cb407c83550f7d4ede8e88384966b141c2ab880f0f9a2cd29cec33d0705114626b84509db73b6c3e2512fa25e15fa9c7c059029d45860c88072a06f035481b4f35a02a1cbc8db4e018f8a380479a903109a245823afc6e10ebd4e2e7718ded03b2393293cc2e70a0e49e41c1538186923b6c86f537b8c7a15fa9b5c5930e393ece7d98820a6971bbc3a9533f8b7e3e92422c06310894cee2cb83baa5d71834975532b88560f741d0472589ce0aec39241bd8c1a06f2983c0091f594bde20490268e4b1c940a8805709f1479e20091e6a5b311ac2554ea78026002c0394d879d4e361c13f8d989d4f0a54147827d1d4d4ade009800b00dd4a9e3429304a5431a0c9825245857a4c4a919c40900ed48b638c84030c0d48463ce87a9000b050400281baa40b0b7c91951f78cda42848ff51e78b2e18128e3c5150ab942462859090a383200c818916ea2cb01249174a89a2ca2a2281bc0f9206d46e61a483ab04663d0a8dac6eb23ed3f3e0ec8fcea35f46bc144827d1d4146be6c982711b1546b68d691af1afa09e46eb51af851e09dc6c551ad9bda366c13e8ea8a34f34641f08ed0a32b007c0088092a2f316848c9516d8a32145c25851638b2a1c3c36a512b884611aa890c243048e2a9288bc015003602b278ac6890d1e3c525ecc9a907662f62882c79b1f5a166420850f59e32425e95380c09be339fc714816302c2055c7788d211b1a37c2849d0931d261a1c74650938d161a2478150718d7e099a81ec5830b5e0f8c34685dca023161c4098eb787423a7e3e987989bd7020c0e64ddd8e661534a1444d989a613641f441cb8c42072a6eacddd1baa3a9c1418e9e9bbb37746f582711d6d37761378ddca01f153c2fa4fdd9f9640cc9394fcb8a0a15627e4c7e920621132516c50d14593f1e1b186fb0a2648427c3c6190c2a0c927abc46308ce0f3c0544d918db630fc36a4d8d806204ca6b8c043040a050260fc6eb0555303631081c6981712d425c86da94c30d1c5304a4f8922293a5fdc48f29552fe619f9048977712248dc9202889b113c22684d722c52ebe7fc86fb039a18843a64a25944a1cfc42c885d09ba403c2928104944b14ac29180b10209232632f834704664caa3a2c47d120a200c99d88c88a53040c08084d909b614a4295845121261d1247cc47d225623e44018a2496a71ccc3a64b4f87c20e825a4c3190cf52d160f69200967f471c82b4b3b9b1a36441488d70966b0b9c1c14b318c323f7258bc2cb0ae21bdc9e74ae7811602449144a8381f20cec08044d586921352513c5f10bca41aa26ad0311b2a1352512c1030202134ca5149058fd2365459f48f98f0e40443f684cf089d232687e85590a364e2a260c09d1b2a1fa488983350ea619448d343eb88fa444c40191ae8753005c00e80a881ff03b42a880fb022a289437780d50a0e0ea41f580ff1e9a3ffc28c809509821d3c19a8905020513062a6853520aa022c05440ff81f6154408a80ed144a0ea41f580ff091e23e207fc50701fe130419a8b168983141c2ac80ed0752289437787530ce21d3c07f80d50a0e200c4038d9520ea3c7426088c9156a2b340328893218d23263688b3089831cc439788a481ff03ec2a8811501da28941d483eb0a0e0ec4260833506c603fc2aa8803101e36543b98ae7150601949d180912696289a07fc0d50a3e03fc54c8b5d1672501c3c344c181f6154408a80ed144a0ea4377854d07621d3c3a98671098214ec46488cb16a23e248358b318a263f1a58bd0f5263d2bd6950830295d70b9c81e4a9d88e64dea54bcaf525ed2a5637b91b4951313fc91646238c464e7253ec2bf06323f247e581cc94cb141c84b49198a1a479a474c54b2241130687e80d50762130440787731672019406282250721130616b82fd23d64cdc4ef43eb8dde487454e866d238a138c1cc83cf0ea61cbc054838b003a405439143a981da289437780fb0aa2045428380d507d613043c2907507521464474891906c60e2c39185fd14264dc458849198a321bbc3a9874f0e5e1cc433b85650bca1c6c7ff86da91d31464377809d08fa40448d686510e5e1cc43a9838b0e4617c42f288a50cae246448d906a875313043c3876f07d6141c1d48a7d17f22ecc9d18ac48753027423e83a920222f1432b8ab489830fac0768a250dde03ec2a8811501aa0ec447486ef09822992474c0f91e3a46ac98f80fd066a02743a9874f0e6223a253ec493091e2eba474ca7d0cee0be42dc85c51f0e1c8a1f5c0ed01f6154408a8a25152a0fac23e848f17650fae1d8850701f6154408a80ed144a2a545448a9701f23654401878520ea1e0c3de80d50aaa14741f58513115223a45628bb306a2019451f48e98dde02741d4901111d223ac32890150ea60e2c8dd4a9796960ea459c4a8981f6154408a80ed144a2a5437780d507622a2407c8f1d271d2a563778519206a128c7ff85f7071e) (ReplayFast.packedGroup 6 0x298c7fc8a7294c70d1ca5a4a5994de28cc21a8a49067203ec17985071e5228f411983871ffa1f243e58e390ede4174a4e8f211e32296221ac551021e24ec21a8a45273a29bc80c8a732706200c78c8f21239a296652c8a631ffe294a21ad085086a29ca446c3630df60be4a7d874e886b3ca451e810f12760de4447888d013210d47e38a6ea10b043c49d80f901aa141c80d906522ba1cb41aa853d0a761dd43c18a5914c61ef47ff9207147d3ca6794893b2a16299c08a8099244a03fc5378a7314b2406490a8f189e533ca40888a669e53520c16d8f2914e61bac1a19279092629ac3f98f2914e60d0c16d8a6f27ee517c1c34f2985b6153ca8a950d2a2629bc84293f714c63ca425a8a4529121ccc7b855158dc629bca89c7f314d60b6c5198bf90f96417478d551184ba1b8c153550f8f6e410606b825f2081543619f8a32a907043c52444498dd611229ceca672667026449d49618eea42423f9c3792a16299c17389610dde4ccc8b5893b22ee28cc522832b1d963ae41b687f305fd4cce19a9175148a0ce4519496192c228ca93cc0d70a0e156493c8803100e1ecc83a82a704f248124b0ca7305ce215451e83430dd6035ca858a670a0e08cc88588c9070e294c52e87c70a3217dc910907500ba44ea42aca3314e6542c533834710aa45ac49d485594e60d1c379950b14ce141c0719333148a43ec04a8233070e1f143e487cb0fd21dbc82e885517f63c8452e8a5312c2298a999ca73068e141ca41832b0e5a4e7453187890f8a136c8188741266625848858a52aa17044449d80d502262924519950985ce42b27a1c34321360b7c7a14ee18a2e3b829c1c3ab1465437e83290de889b11fc2264857a0621fa4329847f10ad45ae283938301a2298c06a939f2122294c7ff8a591e32200c8b58a329ef322347bc550785ce0e22226c3490ca6113404e8528aa0b0d1c51950a9a1521d027ebcfd725952a261738a88a0ff142c83f550387821f3a8a5c36d2759293e04e8479078203548a59090820b035404d8a4f020954062858065231d3cce20384b086533ccc19452fb80fa3d5a8f7c19125f5178637885e10e451ed637886ed0d7247bc35b42e381ae0b8a167c2db0f6909ae13582ce949f3dcc5275215a42a200a5ddc53d17752d3e0138b4ea9ff006401080e726d953f61b182d2a197144c391444f80ca0f0404f84790186432c22754fb8dde14645138722a41b1bbc9a5920d0e9d53e62a6930b27aa14d48db43119c12384c1888e0ea9ef035c8484a8981a22a223dac35b0dd6035c396825f0f6953d609b8c1ea9e7141ca78c0d726e1493e06b82e3249e24caa33c5950da64a562b88604a3d712248f14905813a2414a0950c980c603e4a334ea38a0e018c117847d013e030c3b5876f0fd2202494a4e65866e3a8a3dac0f90f6938e6539836d12751fce17e8a4905f628f406b888d111e0b5c1b58a450656097c73290c90d8e38e43f98a629ccb035c28c851314a6298c29d91ea9c730bec36886cf208a099c8db8ea5181a38e410982011c3a061c732505b894e453a3f9c53b0fe51ed682d87b4a9df164c34d8646a9db184c34f8648a9d73d5c057510d88764432a74c59723251d5e2d78756a9cf16ac2ee88190f2e084c40952d38b5e05a43abc5dd25a63dd208dc11b00f600f43ab54e58ffa198a96ac1690b5e0f84013858b2022204c31692d4a9c700d4a70c1cf0259537e0e7884ca9bb16648fa54db839e00c409654d9839e4a6aa6bc04b00dd421e0c59086a9ab00dc1dc8f851f5551ae2d7946aa68b00c49a251dd80664772a69c71b0de61bb413454d18aea1b6aa67d3b90c9953360c9871ca99715d432654c987a601c2a63c19f00ed531603282f30922174c1c387c70fc241d426cc4d921214fde06b93f6a4830cec07c9240889b1e2c42f87870fda0274329844ca987146437982fb23c90e8e2c883a30fb31f6409354c189a203c2a5fc053015952f688e84f8a9770eac3b59212a9730f0423c844ea23f197c88f45278e5a1d02228c52708a1430637790c0a96f08cc1c254b5a8ba0e1aa45c2e129160e1a874c04921d14a5e3708a60a1e343c494b54b38dde45d2a58c2f31d7152be38d871f18c60bfaa55d0bb01d5529e3779176a92717f4a4954a58486030aa51c6510e8152862dd8602a93f425c87e4449868e1122a4ed10b17f645fe069917ea8ab0194a2a5483a9064e76195939ca4830b9c429c0d12481187606a82f310a5109e30e8426a80741d4a0147718ee21f2aa4bc5650b721b6c38d54958a32433aa49c51908250b2e092812105952d3e2c38b4ea9131ccc1b58324800b16cc3078213000951fe3cb87a11eea1584410547189de138c27a84e90b76068c1fb8602a8d7050496985da8f9f0d2406a87ce9ca71b843a14d5f997e0f846af4cef9ca60f846774df387c237ca83cc14d261641e276dc6551db651daa29c099076551462c98644a89f3cd4357544d9dca39341098e26844f0ce411350dda1ba155aa23c32b12e550fe3068fb2a76708dc5544b97972e08dc5534ad984662b629bbc3b3172d08ee9bb8a49047609044f64957a69a2482366c9bb0d9a26b2246c48d2766255c19c893ea7670cdc19f8940a263511c29c4fef8aca51aa77bcef7226135166a28b9a9d3b1b345664e719516250c1a68a769c5b186c22a84269bcf)) (q (ReplayFast.packedGroup 6 0xf961cb839910d6145486983e5227112be124838688ef039c47088fb08ee039c28288e111f611f42ac88031b2a3f74179905901ee246c073850511c223ec23d8559101e1f34257886311c2039c28288fb08f6156440787cd095e527445544af8672412207bc5b111f6238407384af01ee11f47ee949d124516c62d880f781ee033a3b8c0cf0ee2144447e88e101ce1434920886a8ee3238407382f311f61dc448a86fb266604523b8c6e11192227a257c0cf095e03de07b8912895f039c47088fb08ef22ec23e833705c21b8c28285591006201c3d987e720ea49dc06b920b240903de1cb80110732006428a80f7094e12ba1f2c05d22cd039e0738920819f039c490857b0ad611dc07388e1019e0f9448d86d31f7223ac2e989571e250f9648d80e712420bcc48983e511d511de47580cf11c2044407388fb06ca240443b90590f0e1dbc06a80f9067611e4032809d148e3cf48c780c30d12245a067c8e101ce23ec00f8019019e23ac08880ab06ca2404008801900e20e5c3b8886f08ee11e403280d5013a12946af918e8ee30bcc5278503822221da23bc3c111e221bc2378298844f019468c40cf91d61dc406788fb0a064a1440187e92a2e4b02067c8f50ee223ec23b850311c2024443080e70ab2203c3e6822711463f7406788ab06762254431486191f611dc28180e71116221c43d8339259a08cca45888910c121fe7268e7703aa3b8a43dc88b1fba22423b8c0e711f6238423c890d05e6019444f83390466027ca2b8771070d12be037840c8897143417a90c886cb143c9a440f7872e0e6428a84a701ed0a6607c80d526e909fe1b690b281cf2bac07388e081fb027c8a340e78616543422580fd1102039c13f8011003201c447d847d0aee15ec010801f0ae6073414c826d02a64c0c2578c3285330bf4377857b00420d8c135427f8dde15349b68011003201c447d857b0042007c2b5887f015a0a6417c871704da229c7d6809f196232dc13f8cc0853315cc00c814f0aee007c0e6857b004253f413688a7013e32d465c8cb3196e0a641098ea310f5039e0088019110201c422588fb01fa11f437785730ad6139c1b280e70e46235c30186a11a5221fe032806310fd235e22586ef06ca039c27387230aee15cc2fc867681cf006401082f9021e039a440c44b0dde153428c936d11020d96010801924ae1d4c1b280e69103112c377854d0a324db465e927e82a3146444040fd88961bbca868aeb061623ec008857b0042006446b80fd06ca520c13688e70a320544037888185fa47920a8c519116a0e5c1cc8573003210442fe888102a2018c6728d21053a342265ec519072e00441cc90350bee0bf4a6b841091cf54342258aeb11ae23ec07e8365290622d4008801f003201c44738065015a227c04f834b197903f6377854d002215cc00c886b01f2027406a80fd0f0a41d47d7865124ae1d4c45a94ff066a13ec28c889f02a64dc403888e7020a2204981890a9f5f21ac06a80f9013a03f43c388370fda546417c94b911ce146489294c30e46242c44085cd08fe3ebaa8cc86b01aa03e445a94ff069a146452388e69eb313f47ac551580ca23aa225d50d12260c2c2bd88fb15d6248c2bb88e10e72112c29e900f11ea03b4a8a444b8a0e0044010801f0032112c087935eaa2f027c4534dcd9baa545c6e68274aa2f37541438274aa2b0044010801f00324d7aa89c17502ca386aa86caeb02262382a84c33d2a11542e2539046a077145c4054aeba0760c2c2bb857b15d621dc39c900eaa131cb43298740a07740ec5758876a07740eca4e88ba911352744445501872e0e6c2204895912a52761b69483803e0064071939ca0770cdc16f811128ee244c195903aa8ef242428983970991500e39993eb8a9217d29c1c6f327054e76056810ca707152428b936c9b1b06746c6537d8de64cce2a780e326d949e629a853109f1433628190cc9efb182c2c6862f1efa4b2a914d0970aa92d8656b833916b526f61a28339137a43ec5b0521581aa54028cdc63f2335481e2ca8600a2d7145c38d50d78b461c2a85dc10b27c942b60f293448a8306642a04a3981ae28e2847c1f320f942162a0871a9f8f01f49f5922e9ef3018c03289c89eb71ecc8204d539aa63eb2794d229039215d41344e399c4e4c2c77242a384be0a8a544c2df17f129ce11a90a894df435c42c87b7069e1bac8204a6b9bce0c9a52cc0d714b1299e17093f694bb0e1c85d909094b3019428582df14a7500c0784a4581aa426c16f8960947b0bcc425c0d52159212606a95088c1301942e98491211e212442586090efa136249dc065151124e629c843322bd21561cf8e848fe71bcc17d8ee0886b1bcc2fc82fb0e4508e6179937c8447088ca858a668447296421a8a490446270c1778239127645ac1a28a328473088c21a8a490fe608e45358f29147a270c17788550a0e038c249836d0ab204344078063012a24e2111c43514923ca451e8a5914de24ec1118a451ef20b9c42a42238a0e10d45248a590fe629ac537893b092615644078773100640c43d58f29147a038c519823505f61bcc19c916f1c7204341698259012a04dc5fd8c6d0446294c32b8519219e2972537c435149229643f98a6b1466141c06a83451eb6298e173947694b329bc9998435149229bc1798a331e5228f452c8a450466) (ReplayFast.packedGroup 6 0x2bac659830b037232d675a82891b2d06e63058cb519be33a40dc8213287a1e9265ac58d25961e343cb87a1196a001471e80e91b0532d670f82891b0132ce1c68cb095d70e3412d81a302aa0964575830b19630dbc8a0837295d7073c0fa8e491c46345476f87a38c1e084c0dc87a325e506e610981b8952b0e340f3825894cb3cec1b74a47871a096c0cb8dec923b240496d4917827a1e8c406491582160e3408a490d8a963d5c2dc85390c363eda485c6f30dde0dd2480c31d0a7123fe119942491fb0f6c32948fb8136516247cc3491db523de1738a5c91e308cc1d5809b282523be1cf8d2491db001c473c49f2251238e24f914e91af044443648d58032007c44a81110151234e08780a89143043c436489b9142236411b889a9143092411988a091a31aa49d048cf80fa1174a5f48cb8d4a497a463c3491c011c9627b8724918b123473848c3804e4042460c50b2215194e0168652917f020c85d48bb8a7a47aa1d1c02d074522de37d8dce916b162c99548b38b1a3f3a458c09d11f122be29e8f5890df12ec43743a58b220e92281c1d50a0522ae377916a914b184ca7748a3834a48ca44fc18f2641225e35d916290db0e6c4364895a68e001a448c533227d15060188540911f07c483e488b83ee4a62043c087283522261768a64910f187c9f9488588fe52b216ec2dd27ed1c36239870c91031b849ae439589160e5243ec48b21a121ee06c91b48ecb027c3b24879a7c64f82437c4ed26c921b6962800690d70d2498a43a5805a0e92434d23502a6015c7d4486583224bfa430d0cb0db51ebe24490f4847f092411f83870a3e29443e547458e6a2a52329c59124c2049a2d8c371021e0dda296c58d1e2d140e0ff807b2621059e0b385031c3205dc0ba8ce28a07059c66e8e1102f238820b3c1670a0605840b18d0a8a07059c67b81691cd1059e0af816702ca3402260c56729a10d962c692ca81cf092c3d7813e8143183c3a040699e063c1c3408f08800f039c05080690226001c48940e791c2039c48980e7014201a41d980a110ca4fac39980690e020d9426080a100d2223c491823d0c3913069a6809127b623da073c06901320282067c4b71e010286281891310ee043c05040b38dc6035c3fb40a190ee2194059900f0e4e01a438093490a22139c050850511f6007c00c847d015a156487d810d10060cd4818914311da4a2445f40b380d2141447d85770af615cc2b5900f0e4e02cc37088e1121214ec452834708fa420a059c0a1124502ae32f83470e85028605084f722ed02861b5801f00324e72034c0690b6221da034c0e700d2028405580b32806238a055c0b3098223ec034809d003216c400f80ab01ce24841cb80cf2076542c46888d31ac1130607383972681033e39d88fb0aee15cc46c86730ca635a2059c11301cd028603480e7019e044c460406981ce248406788fb01664e0c069852d0e8a233c26088c72076542c3f988c51186225c43e83c108de142c05082ef00d24632260c6f3013a11fc12484c10ed6030c031806510fa530c46147458a5a248407380b311f6218433f8745124521867fc891d2a161fcc476888505de293a296c92101ce23ec296891b2a1640ec47a950311d514b622688fa8167248407380cf11f60044010801f003202cc457852d116e1d1422688be8e8b24842bb85730dde19dc5a9452d8a5a500c45f452da07622cca859503116102ce45380190ae6054c00f85b101660d041bc892101ce145c2a488fb0aee0284296836f039a34fc6a182131ab619f437794fe8a5b23ec050834106f2039ca0180190ae6054c00f85b10166039c47d85770cfa0dd42968d5b1a7e4d0c103821302724fac48e8d4b1a8622141278f6281cf039c48945b181ce16c2224cfc92931039e49080cf11f6039c224865111f61d1443b444988fa15dc2bd85730ad621dc46580f71246408c45240f78dde2d4a073c10f11c22484073886110ca23ec2bb857b0ae615ac49188f501ee22ec22488a490c7161c89a4861a94e219239ec5190821150e11983e5867e4142073c921072e1cf461f83e510ca006400f88eb01ce23ec1e0886507ca150c8e688610a0e043c45d880720ea200c06b909110c60b7c25988d490c7035c16f87f70dd6238a39ec92110ca0f9428c886326fa141c47d847d10c2403c08787270ab2200c818873d163e247481688d88e7b22ec39e892287cb21ac008801900e2219400f80ab11f60ec4434806507ca330a435c86510c2141c47d847d10c60ec443c886d0cb2194c40183e51f911cf632986eb0e79219606788ca90c7128c82348618e6615342fa477180c65292296c65f06b2356a07bc01f0032039e05690fa819f039c067809901ed033e4898113019d11de7228e3103ba36e21f2c09f10c503de43b810f019f11dc07b80e7019e238447d83e510c203ec3b8809d15061e2c42f927301f2150c1cb83990a2a219448e86fb1e7a035402e840d268211b425088ff11de12cc29f84190a5a1c9c8b9486584922f42430c50307ca11dc07b80e711c2242c435824905e63ff4a4e891487cb03dc07388e111f60f944309259163d218604e8a831b2a1f14124909f11750f9623b80110042007c00c83e510ca044445a43e588ee03dc1f2886d0222242a1f2c8e1019e039c23b833705c212bc3e387e720ea0f942d8c1111225))) (q (q (ReplayFast.packedGroup 6 0x45348fd846483531ac440b81a8a01f1ad42dc86b8885b403c216894d06a626da811c5990b3e4a02808c0312401403e216896e8aab14142aa4ffd883e4ae27c9c1c7038a159c7c94273a35e09cc6be4fdd8b4647d27ecc037267504061a881009f9f019449249c18926270478d4fcb8926425c78d4fb9898e181a7a9c049256e02b2052c0a51ea53ede1908fd9064928764e7892906ba2872503c4930912281a080c09b01f2040481f8fca84d709ac8874faf8dde1d3a7d6d01906093ea6375950f0f093dbe29b874908d53db604f911e9eb3200c78c4ae58466231619f90be891b12344628ae506960d5c4b44ae595ca25624edc2ef13b53cf628c86ef21d93cee275861b20e53c4e17e8c630e393c0628587e120ea46241f34edb86d647a273ac04908ba39d275ac68126093a8e34091569ceb020c05649db93b6275c17289ee93b70b7c17989da9ce339c41a38349128939c655b834513252ed65da809d132539a622e84aa9c9316240b98f169c83302c38d46c582462d243624e358a2613e2712c2b709f1388e280923a84d71cbc39986fb2762495c2e2814f002a03941354e218b5e3eca189cecb06263aa26ebc72f0e62411491f431386263932139cddf04e6375a70fc14705a538662e382d49c0335147004dd58a263752708c399000e3174336846a9bab3754368871a9c031b5c7734dd58b2e165482f4dcf97de19b460448698b8e21a26e6c10906dd3666377851726b2365e2ca87229b0f09cc6cd49e393b2097c4f14d8592e20ce44a84d838a1e257a6c0c05324d535ee8de8e269ae71e6c2d18d909abf0d1419c89729ab7084410b8e249a870cfc54c4ca58f761f1209fc207027d32766208ca5097e327266ec16319b934fe0c192fe827f16cc09f4d0b84024b9a684c4b9096a39d267bc031033201ba2afc7d71052207c2af85dc99cb3c942ee4ce3833604ca66fc2db028533762d78d70998316240ae85af0bb932f61e9807699731a8492f4cb78b261a9c3014cb5840e51ea461c3e11185292e26f8a4a8db312e425a85950e2a1b62658c69f0c2619da630c6ad0e453096021821902792e9601784b7097601f4a304915987a03a461244e189be1382486c5b325c2521c331445b8b36302a0dcc48f09262e9200ec10b280e152c1c681b92156115c00e837506de1ccc5a984eb0a71007600e810b1d7d007622d94070a9606e422b891502160e3400e90ab1962127c12c825b0a7213ac276855b00a6012448681f1055a06b2575c4b50a71117e085811488b7501c0dc810b071a116c22f825a88b72bac08f801d021606e4855940708b6461c62e838d196a0dcc630906a996b2bac08f801d021606e4855940708b6461c62e838d082a3186095845f04b1317600c801f01512baea0381b908b600745758c5d14da06b416382c924f1317608581b9071a156c08a4aeb8372042c9bc838d280e012408a849b00e12a565a9836e94db0adc15c927888bf127c08a41b9871a501c08581b908be4fec08a445f871a042c22f8114948f122c2498ba288bf501c0dc874908be152c2ae84df0a710b46279874b08c506e6085886d003a0e34a03837306ea06e408a914f2252157428a84e709ca4d9c27184df26f2152c36b874505a23db429c8be726a6511421183b70b9615fc8af81f503e2169a168c31b05a228be03e94448373042c1c681b902292436048937900fa4ebc054832700aa49e20dcc38d021644a48a781b886031214691427b870e40143a041b986ea0ab436b830903263ac2042c84b15650076085838d03721ab4575810b280e0e340dc86ad0d461aa413d8085003a4de40998eb1108e0ab41804847908e291c152c2a51ae60a2c6cc47a396e20e7c5c64085810a1b5a13dd14f022909d613d82751ba902160dc86ad071a042c575401d90da17e42f185ef0dae02141b78373228214dc71a801d1ead0216436808501523d5c00b84230f45021600e8083010a105431287a3a3ee15fc3a2837487e7005400d80a88513361467a80e91c8109ee13d8dcc83730e3408587a309be14d408a81b906de0fcc1b941b982160e343d184df022a13ac0dc837505122d4a0dcc7a30a6a0e3412c81e7064e096c0d084b50372065c48685f314da291a486c4b515291e8e1c6810b022a0e34085940700fa1e8c2ad8c5d06e628bc22f890c98bb1e8c28785170ab6042c03e81b9071a096c0cb81a104b2501c48681e70a6e0c9c54acf6f148f211c1528283050e35ea3d1c10b00fa02a402880550032005c1c6825b032e0964a03854b09f216ec53281e70f460dd41608f5f0b2a3ac23d1c74708ae15721f9d141051342ac2ae41b98372501c08583f325f61e8c085838d05120c2c1b981b9280e152c437c7490a710fce3d18289061606e41c68259280e152c085845b00fa0244054805107e51e8e1c6810b05120c2c1b7825b03423f9c4374289952a0e3412d81a302aa09640e78fe70512291c62e8c610f463092523c2890ca206e4523838d04b60964a03854b021601f40548f57002e006402a8051012214e41f9831b0e6a1cdc63185e923b2361a659c5b327fd0fce1b783730df61d1c1f9855b09612bae89481148513291c1c6825b021601f40dc81a1280e32d4855890d19060a2461e41b9952a291c1c6825b0342068c0aa8259039e3f9ca03810b0a6e109422f80a90076) (ReplayFast.packedGroup 6 0x3b2c7f590bd13053fae85e8feb173d33ae0328986968733ac5bf833b16853fae1aa8349165533ae1a48355164929360898feb149a4cec73b8c130c96325c64d80891f3a33ac2c985391dba1a243498ee51c5a3b62526ca4d1fd53ec60fc920f0c463ec20acceb91bda05640b892ef1a31440e92f8ee4949b3b8c99d8e77136a304c60d8b5901aa1a44347824722063b6476e8a1b149a305a99dc225269946be60991af17c13fae1b9933a8e7315a47f546218c421ce29b2c1cf04b120c60178830853b0a74540535d8ad2532a9abcb990c5a2df29a6c42d1f014d2611b83571f014d0e9a18eb8a68f273c11b8a18a6870e2c7654f3986b63ce299dc42d1d954cce608823715a54c06032806313cd349e0328d26a44710549114aed86a60d6457648678cbe11d404f8866a26f09441c84e1f813e44da49ec2ab06722bb237ec6fd1c3d24b64968347127949a60a281aa9af73b946bd8d58a2434ccc4b24fb981360274a1342138c1e00fc2d982130282521c33042ab866e0cfc549413b8d8e3ee206dc13b01b60aaa7b5c36f1d952b76124823315b90b8637182e11ed508b61169120a447488c1925007965e401c4c34b9795b22e5a90ac5b3279d456e0ad93fe9c5b14cc716503d9b5e49a275ac5831d69276e1bc89da929f1a1c4a7472589da1c92724c169207922d60128e48804f009c45a510d806e4432448c52f112144e633486650cda001c2bf4ea58112192a512c545144926f61a389bc9d4705a4a734e1d9b5e513a429c50110a537c60aa8df09c3312449d14b618a664e6a059c50d01650a6623a82988c07180c5b04a2d8b36533a4a7c2172601210612494c48fb716ac75143d988f248521e2ce1d1a9e087475242f18492253a055c6fd1c31010681685230dc20d0c3a182f3070e035c2a2850d05e202ac32e8207183e1ee43d9877d0fb6210489c804126de28b41ec8585078942f685e8ae306722d8a70cc4f30dee456a49fd433127d0ca619486fd1c314cce19f8952a657251c04f8994a64308e454c5315909a4d024d1cac312a3254404f89a2a61b0b9c0755137883244da982cbc91ffe2fa2871c3990736438a539cc1114e6306297dc2b729410ca620a83290afd4bce8189057a0ae254a973cd5f12a508fe16f8341047d44de2379136927f24fc1a1833f12a9420e1a19082960f018c0328a030fe62c1a966cde514bd4b1603182ef01e149763528ed8a46b19b48db512f882a44ba802c471293649725fcd057200a2fe285ec34724691e263c4838309b6134485e52c3896a51cc7ce52c188ca001a95fcf9b0c8d4aa61cf8ed0a53319449c04a738e5a29ca94ac31704021d0286fc34921bd4a161a3833d128149fe1d58a86a4ef1bc4376919aa4d70d1ca5b5261847a517a85bc2ef216d31ae2fb851918d5492617d91e08c070d1c3014451868e197c0558451258549062e18f60a1a30b7c868523f892e1b7291dc4f90b8e4e3a91ac33d1531180e19e8a928b2f165c3014fbf8e3e3efc391493f92ce0d1c49f4a738caa0d1c539501f8cda407a321d3d51c2918ee321863aa4670e7c4c74ad984922b621bdcecb06f63ae2572c24f15c930ee37d836d187548661b58f48a42f485c3a95177a2ee0dac90bc4f70219482e6e281f8a3fb4fc40fc4e1187363842007c017001e01c43f751e58ae247928fbd06b236d253e119894ea003400429a85ba87030b641c051eb813e4afa8f2c5750ced474616f90db24092b9631f85ef0d710a06119850d05e60cfc06b86e3070e2b947b587c720ea0a0490251c1868629628dec2e117f11f962ea8a3709b64dba3bfc77f0fc946d62118624a35f18b4111518f84a217b2648c6ef256a3242875c2eb21d528aea788a2b05c53f6638e86ed0db5108680786b51fb2107c210518d8b721c8a8c4d37922f945ae23c8d629fb31ae47ec8440a2cf0e3c75c4dd79bae4d5a7c0ce77071a3b2a652cc0d236d20d62488834851b3ae46cd826f051a3e047734381866e0cac12f8ca5070140e62829038a2c747f432c44d3a0ca200c32c84d309a2429a8abc339296d32966528314a28f117408650b3a166486289fce9d15951086210867ca23f00bc038510f86da375c7fb510b8482527a87ac63726f51c862cc85a30e4143b69138dbca1c711ac00350e189464fe202fca3709b6017a86ec095138143461a18507070642ec68b50cba3823c6a864c507205a0b7c84180d710b2217483a905d01e202ec2ac4f3f9e7e4a7285fced91d820a146d050bb8a3a474281cc659207212ba859c2492551425e12490b8a10740b416f90e0a0fb0bbc52e507b84860bbc03183850f121f1c26d84d121c5417e0438900a0b347648fc5051a0a22ffc32b8ae2a0a3195498647d98fb20e92728d3410876453a714c2691d61371601a813282e734646f681731db9275e17382db13ad370e28390dc9b170bb457e45f5800e152c2fa447788ee362c0eb8dc29b1737146f146ff8d761bfa6c3c569252909be6c5826f1b0d362e75482851b15339e67c81d719cd383627184e50b9537266e48e2903fa38326e4c1fb040639426e2c47703a637126e1ce4503a239b26ded2171b7a4eec73b4dbda0f6074c6e54daf87320e6c23180069aaf370c6ab8daf03a607846de4daf9b92076c6d74d579b8649240f18d56a093066c7c650478c3e19f2822c463207f)) (q (ReplayFast.packedGroup 6 0x2e3c5ee829d11fe39dc12d8259039e120c76c848505c22ef2241c10f04da2e3c052829d11fe39dc12c81cf04b612c41e982e1a986041ca588c10853b2d5460a872d171e345c58f426d853a3b641138483078e043c15480a511fe180c73b8ecb04b6530c1c2810b0f8a35647a584652062108c311826d0cea39342e28a90844f0b841134483814a0186087806085c3120c52342a989162dda14ec4b1014a043c64b806101c60a74379916d219d0a7603084b1078e326c5c988ff0c060e1476587c5206209b414e929705e63ae415c8fc1180a4dfc5f5429d94e62d5a136cad7152649cc569406186e23b2c301806115da2a8a052c10f014a2e3c5ee8b5515a223fc19c8e771d96096c12c836d039e2c7c16c8eb9020e0f4c2428758820f05540d0819f0326061c76e8d191bda389c2c492cb10863302052c10f192e326c05286ef020e3b6413680e306da452c086846109f2122c28c822684db325c1368b771576089c49e85191d960424867426d89163b62083c0a50dde325c258916d219e038c084810704d9029608780a51db20a741b68ecb09162ddc59e833915750a762458b7705522f7a052c0a501c6452c1b69146814b12c408780a51d9609b4053925f0ea61d4437c873102a637aca268aa305562a02136cecb021a485c6ac8f2d09ee0384338874f02a61cbc713826d04320a7475440a5878e042c0848d590fca262c47f82e11dca02948958217039a3932170c335078e325c64d874b219e3f0427d83f9182e2c6c60191d105c212fc768498b95f62e441728b6492933f4472647e595462b4c154c2f316c902862568ed901422f7423a8bf0814312b476c848b055101865ad8b1d06962b5a007c061001e045484c87e5052e262c4a480a1134244a43f9849f00ee34640328063160e27d44fb89ab13bd268608a87e5131625244d080a093574ce426b87ce935303541d982f328222faa4d0c3731d962d0c1a4834507662b82050d09901421fcc21640a1a13203544d58b7b16522dbc0508485093e3b624a4d09916f20dcc76590bd1342127c05789491ab21bcc6c282f31d720af47138219174225524d0d0991ce2121476c498b8fca045484c93fd0df602bc6ac87bf129226243f980771a32026c7bc49898136027456183b3157125264a487f300ee34644a8c0631f9d25260578d59192e326c4a882f31d72252404f8947128a11d40328ed91a32156c7f1911e929325244c4823300ca39dca638d188f7f46a44bd809f128502865bd8b6f01422e1a216c07726023462183c9db060e3ae214ccbe30766306208ecb0907662c62065c3091d7102861e08298812f0ad4713400f801e0184065898b02261c0433f842d1d960ddc89282f91d723e041c68ceb02aa10d42fc85131dba4f84768811d0142025a08ecabb1746026c8d391891ab1028607c85870726265c3df872d023a457499c87830f161b9437487bd10be44d40508316932f30141cf8bc09317044c4cb842d1d960ddc89282f913163ae47c0838d19d6121421a8ed90a2621e44d440cb8226003c21689b5149a03e47c089b1263e306456987830f161cb43de885f2529003e08980610196268433f89e3001e02bc2548d591db23dac2fc82531f721ada7b5c077016e3462007ce110dde19b48e2934b0e5e1cc419a838b071a3e049a18ceb0bf2003c78991bb0836144c6244ceb80ee34640ba89fb80ca27ea4f1c6ef206a44942fb851902a20e2c1c78edd29f248ac73b8e271d52058c4f149a180c2032c4d089970dde1de42fc82fd02a2094c8dd841b1316144c1da89a9a55226a2065c11300c226d45268ceb0196305a675c67f24ae19b40578fb91ab1032e1d980ca9343495c336894d134202bc67547799252018c68c892912c6253497e877899d7027c6ac49ab876651924ccc999246626aa5d0c37312820cf47654b79930a25a41b9894306a63b2a5b2c3031d712d369bb8b7896672a7c1d98aa6952308447134a4d967a0ecc5ab499d933a26bc1cf89929363514c5f18a91167925b646e83b3266523765ee8237157522f64d88237129922360fd81ff040235ea3f2c48d1ed501863f28061022626d23f2c0610fca2932420c64b235e3b8a3f2c1131826243c4898be10766122c60b8ed90dde12c48b6888d02a22b5458d8a1b29f21de23acc4b11db1032e0658b08855312b45e7847f1db1089e2588ba309223b62065c34d05ca4d0a04bcb331699018652688bd055226e497388dd022a3b2c43888750492122ca258e771db21f1c00e855b0fce41d46ac822713760bcc42087e51d72264449581871ea2067c0d08e27134a346476e8043013e025c03088130f321d640658d9a844f092473b8ecb06de1bbc12d82fb29861c8c4c881a3044d23764b688dd0672251a46ec2491cee0454765801d1ab223744cc8841200e3d4499548dd9d96092473b836f022a145c377825b05f6530c3918ceb03463462154c2a916ba03e48318ada855350bc76588dd049239dc00e82a91ab123761249036917b260c08a88bd07662e64a3788dc964b2e842558ed891bb23745b88b2b01f2041455448dd9d9614547a8855d000e11b446e8b9b16562e2437780d501f2106404e917326463564513801d1dba1a2473b48bd964a518c07c8b79022a22f45b28105153d22f67a888bd16e929365268feaa17b4c644ce4feb86e6) (q (ReplayFast.packedGroup 6 0x59664b8c9b0222050c3998539164a05940d3c75122ea1154272855c82cb2c94088814306f2325c065415f8422079c726414386f20dd449f8eca819701b4050d129121623a2036c379034d01860508061001e050c0878b9302be01b408790fb01c6325c06586f30a3220e4867922e81970b9c065415f86ce05947658ff9044e10d492494c30a26475476882e1068e057a113cecb1ff20a5c11382a91cee0a641228eb8855329a411e95048533055433f81a1030e067c0c98edd1c4e34646f685af25d21e743ff880119820f4c1f18ed90d561a942548ee31dca110c10d860b0cc5080e1e984a8828701840878b930142003c0d38143192e326c036851927aa389c58d8ad50272286a0a1c21f0bf23b74380867f044e080c0aa8c971936061c0cf81931c4e34646f685af007e16242ed946b10321e5c0a1833f1d9600746ac82111bce3932113c24f1cee08cc56a4203a4c239da050c061001e043c10190fb1ff202845c78aa3172a0aa432a91031db1028608780a106ce3b2c7fc80e3052e21040e788ff1cee086475c82450de6530c16984b12526062476c8edd1a320f8c1138bbc848b09141a382f315a509161748c188433067c0c981a1030e34646f68edd1c4e16242d7915a8407018442081cf021e0284101870102ca23fc73b8219043f0b9c75c421982aa067c0c981a1030e34646f68edd1c4e22d42c485af0f2a1ffc2ef83d307c61d62101c10f02ca069e1738b6482cb043c5c940a184b6028473b40478b6e011c0a040a599ba389a030c00f014a01820afc99717c5029608a8165034e02947fc835f1d960e4417c829906ba080a052c165034e057c765839104320bf40524219823a0d5c101cabb07662b4a0afc165034e39dc19a838b2686080c05285f902be2234726809b1ab202bc45f9281010606c40f680f2814b01b42fb8519014a35649bc80af276a4882101c2db0239069e73b894d045e24a4836894d1cee069c76582090406082c6bd41a792c60cd416d934282f7356422b8ed882cb04541128253071e3e040368eb902ca05ec7fc9125143a069c1ae8298834f0bd44d9417b8ef20d741ab8b1d203204720b2c2eb139d02ce22e8f6480c3018400740a1848a2e3c12389ea80c3045442080611cee22f44b6901901660bf41c8835f02ca3564050888d1c9a22fc0f581a68143356446e80a1192e326c5688ad71502122c8968ed90e4e4f120b2ce7702ca0814446820d1c4e39347fd8ee482cb0bf475c815f85b62a02059d0191cee22f40368519014a35649bc93b51a3202cc7658391143a0be40b093091c4d02ce19a835f26864c24a898a19139e4d244ec40a5a03239dc0528ecb07220be405940a5992e326c19a835f26864f54713820502be273a030c0a11082326c112824d071e3e040368eb9078e02949bc93b51a32018450e816502f6389c7f38edc814b0e341c78eb9044a3e04420824d1ab202941758a1c816702cc10f82191c7102ce4a6923115ad02967fc873320f2389c10c829b150101869c8917b0e661394855889115d64d8a007c00f0222018204bc1cf012501b603b8d1900c627ea030c06d014a003c04b8e7700c20fd4030810f172a0c1c551406180c2043c0718d59021a0cd4059823328422a4c56b872d016a1d7c68c8ad3005e530c9249119187e0b8476840b39546081405c822f013e02d47138ed913d62e0c68c8145093a447a04bc00f014a01b404b80b307eb180c13640b3844a02cc0878b95060f2c9c1a9826d82163b2a04bc00f014a01b411280b300c2043c071810d060e356404b83f5049e09b4155c0b705550fd67b5826d9db21a9477282171291025e6ac809f044a0cd41c287c5206209b45fb8b4724e61cb45208bf321521b7c81a821d012d0c1e6ac809f170609b45b5842d00ca093c155d1451a3109b66ac913d093a188c76c8e4d016e084468c8107926e389a059c061021e2a4c56b8aa3067a1cb455183850ebe1f143e38ad3206241d4379873f09b61344059903529860b5c86289ce816723dc557406d814a19fc007806d01c6043c1b6827f22963fdc37d8ecb0cda4b6c39794811c9a44e405981071db2232c34e8e7710fe50841198a33025607e2083c10706722cf423a8b46820f2aec23a942681672a8c5bb8b8303fa11d492e8e7680db0294007810f090601b40858ecb055624f4540406d821e120c6ac80b31cee01b411980b515262abc540850b066e035c16f90db01e101b608784830166356480f80071cee08f4a108c97193608cc05c80b5152622745408a331db2346419b82df00d601b420283f501123b2c75c911d19ee1d1c9338fb08167120c11280b31ab2041c49e809f04da2c3c52c8bac84db35643368ee5042e08747268e270c4611ac1e793ee820f2a4c557826d150102ce6ac8483203e0f4c39d867f016624f404f8ecb168e2c3c08482df1d720c1c1278187020e389c0da821d1c9a4a7c7724307961e24f47658c9719360c1c50786ef0a3204e44348e268167089433f8c9519322a4c55d8a8115820cdc23a83851db21f1435586a50d5a3b8c7728edd0c16160c22385ab0166198498d85d889072a8c5938afb06963b2c0858d59013e2e0c336901f1dca2dac216820d043a019473b8e2703123462170cabb155e0e7c564429da34e3b72136c33714b1029600781110142003c08780a504da) (ReplayFast.packedGroup 6 0x346473b81470222069a0a3cc97193605b40b0817502f237b47138eb91dba4c942df859905760af43028517247505160078061007601b40508e77213201dc68c8145016a35640a3817b822202ba0a3d099093e4a048119129201e18120a2cee31cee073c84c80771a3237b41b287930fae426403b8d1902224f4c8e18ed1004e3b6424f80af028702d46ac40a183ea094484c8077014207c468c8ded02e605c43568eb922520c22050c1e703e23b8c726860d039e426403b8d19061637b41b280890f1a1e840de807b1ab2044400e94451d964ab4713406d80da095c73b8113047501b60368e77014239340db814302f601dc68c8c9719363e6ca2893c31dba469c0bc89c9046e27f20a1c14502863d4408880af1ab207fc0a34143828a01dc0a18d18836f02840368e77036e05ec03b8d19037e05e49058edc837f06dc0bd80771a323de411b811313d906de0a28233028f09244e8414586f208b2050c06d1cee02840bd8145028e3b2a0bdc1131ea20444154414780ee346405a80bb1ef2356476c820b1cd23b920a2cc971936417c4808f5100ee346405a80bb02f502860368e77014205140f58dec8143325c64d8f510222417c1788ecb01420d2456e414580ee34640b6814384924e5a036c11304b500ee030800f00da00ea043c07d1ab101b6088814700da021c08982a91492127c2ae84e322b2050c32685ef0b3e1adc2e48dbc828721fc81f86b4810f01b464b8c9b043e01b40a38e7728be21fc91b8dbc80db01b408881130552127c894811321324f4c700406d828e39dc0888c97193601b4765837b036e050c3f980870c7e4e4c77391f90d9a08cc1a48e9d15c1021e7658e7702220c2c64b8c9b1dc608342ad849f015e35641048145000e51e40df80870a721cd418f91ad025204ac7cf8328841b1fcca3c914f10da2b9480786d70e8a488a0dbd3fd014101b60888155061601b431f81ef246e069e7268e77213237b404691931da248e43c687a1036e3564057917d093e34640b2c0bb1db101b673b909902220c2c64b8c9b1dc605940fc8f911b364f4c768806d0fe61b5c77384bf046644fa036ce4d06f239dc446806d028a242c7704165863a06fc0e0905f0bea127c8a791290aba2b9435a900f09ca1b5c3624147a13219fc088830b049e094c10681a702ca3b8c3558f870c9a453c894859b028d05961138e4d02ca4fb46ac420d849e426408881a71d96083477186ab0d3e1aa47c3864d1db23d2476e859d1ce20f6c768420d9d96089c72683250e6639c410681d90431089e64b8c9b043f01fc67042199bda3e44122420d94660d1449641a7849e426433f830b192e326c00e8de71ab239340b28ee30d560aac76c416582ca07646f68195032e05fc7c88d191dba389c8d3858325a5059603d8155146606f410887a51c4e1e440c5817f03123b746f68d190b064b2a0a2ce4d039e189c40681f90f4a06040cd81990eba389c76e88131a31032e713860b12190286399942880770184089803b1cee003c030811101423d440578d590f7e0bc40658ff9298626a456c40cb82223d440578d590f7e0bc464b8c9b02861ccc29c8087064e089c4c440a1807639dc44d800f00c2044464b8c9b164a028406581a728f205940a285170de60bec38f87230b2a179c20a85390646108c7cc41a79ff22c9444d8111192e326c19a81a70a2e44a437982fb0e3e1c8c2ca85e7041a35641d48457283108362ca8c971936083429c89010e6e105472686750242356c44c420d9936108c2128e2d1dca51441068ee30d0a2a920d3cb97028a25dc4a1897f106a2612065cff91cee044456e82f105ce1fe475c82fb172d0286592803b1cee003c0308111192e326c06582990e6614e40d380a1028a05964a1823712fd05165a682371665032e592800f00c2044464b8c9b02861ccc29c80cb034d00ee03081110226087c170821f001e01840898259039e059414b82191ff2044464b8c9b028a3b2ca3c82710a721cd439b803b1ab231749bc917d05163b7414e91a7054b51b44bb429d9d723e4488c82a48517318c82c91d9028f3514773403b964a09640e7829704323fe464b8c9b012a0a7401d828b1f2253a48c193c31bda3b7468c81ad1dc622d40a387950cea1d8c4168ee4851709640e781551da209146f681270f1a1e5c612828a84e3044c12c853703ce0c920a2c11304b2073c14b82191d7204441858c97193600746ac829d028a09c214ec6cb12ed087e030811302ca044c12c81cf052e086410f42718a72240418d8e4d1d520a741388dec853b073c0aa819502fe07cc68c8e271dc600f41088916828b09640e78b25003a00ec6ac82970432325c64d81451f2253a476e91831a3206b41f182c9058e3b642ad845309f1051612c81551da209146f681450517389c9498189053909160ca8197053905160e781270f1a1e5c0a2415f85d2336a0a2c04302be04f201dc29704323ae40aa8009007603940a283cf1c4e016c0d181951dba37b488087990f1e049c768828b22323b9a0b2c00f00c205940888299048a0b867a882a9815e1efc6ac429986ea3b2c888895912860d644c24245964a003c0308111192e326c3998539048a069e39981a6848b02841818d8b1d7105960888c971936050c399853902ca3d445b0905f064e01b4113d1b70bfa22ac213801b1fb5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9e007802701424f9c7718ded0076021c2a88ded014a3b640aa802f275e39340ec858d1c8e3b44016842b01960f4c1d087d7105205d2065ce471da210ac01793af1c9a18340dc93610cfe1a8c6ac86310c9e3b92052c0a5010f3b740ae810680773b8c01793af1c9a07642c68551010e3b640a18edd0d1a032c1e9803b140e1abc9778e270eae046e9da8d588077021c76c802f275e39340ec83d305523b440cf818900763ae47138819103616bc3cb878f0a5a000466f40cb9dba3b64771802f275e393430689350372093c357936125de04cc6ac4087805e4ebc72681d90b1a18340528edd010e0f4c1fe8ed10432049c77287950ffe0af2043c0a51dba00bc9d78e4d09621a9477285ab010e4d840398d59009a3ecc7134087805e4ebc7268189049e389c0498fb3010d02963568f328143009c0078e77023602846c68edd02c605dc7138eb9009a33da050cee31cee15440528ed90d2200bca118e4d10fe183405083d301963b7435c858305c2281c0c18e2681973b6473b8ee31c8e06747688a0708561ad414589ca814315440528ed903721ae4050819d091e27d2052ce77005e3b8c9638ed10b16508c726887f014a0f4c20382f11dba356434785030eae1e94713881d0bba16a469f40a5805e508c7268e771dc612c42548443036e356406585031dba1ac43d2866b0eba34fc05240cb8cfe067498e829d0d4207ac0268ee5289a032a08dce77004e325c64d8ded023605540b5816f02ae3ae476e8e27009a4c4c92282bb25ee3ab214ec02f262d046e7718e771bda077c013800f02360f4c14e8ed90d220aa47688e470d720aac2448a5685573b8c6f68e7703be046c1e98ed905523b4472386b9140e01ac1cb802f03f20224091802305560c1e05c8d58855739dc0ef8ed905523b447238edd192e326c24487db1dca4b6c9a993e9063e1fea154c42b0ca50a761e981df0b1a0ff42038ed11dba049c34787950ec61ffc2ee85610c5d046e7718e771bda077c08d8ed902861ae40dcc4890371050e7238ed10856123c329411ba28a154425884a91dc600bc73b8ded0886046c358866708aa19ac14e8c9b03f2483c0a18ed1076e4464575831f1d61050e6ac8edd1dc639dc6f681df024e1e343cb8cdd1c4e4bfc0c682a8823719fc0ef8e470d423b4477281270c161e343fe92151c4e01348b04027804e00d408d81f1028604b60aa812c82873464771888f1dba07c401a93af0126393403e860d1ab2050c1558e2704224b5417ac84d1da10aae0f880350126004c0bf81310aca053a0a1c9c302fe04ce7108e268237009c01a8d19001e39dc08d815502f204cc76e411b806a046c0e791ed10fd046e73b8d190aa2046c0b28e771a320aac1e9814305e33b8c76e85831cee1a3c01a807d012607ac726860d05c2389c4678ee50d624b942d58201095a206422194e485c307ec2d785dd0ffe4842155ce770556346214ed2830961046e73b8d191dc6059473b8d190286154468c910d1da2162c65c8ee50236182c3428cb50f322044317411b9c4e16fc0c28fa4804f3464771800f1bda16340138e7702da077c1b287950ffe046c1e980b51ab20a7476e868f25ca33047728e27119e059214ec165016a35642a88cb91dca1a140ef816d1ef9046e68c800f004e154408d829d1cee0aae25884a92502050a154ceb914e237b214ecded1dc6046c73b81df02da0d943c68797001e154425886a11dca32d471380b51ab24cfc0c7829994e23ae208dc1651ced009e6f68ee3192e326c01381cf03b2087c72640279bda163468c8551192e326c0138ed905320d9408d878d0f2a443401b87a10ec61ffc76e93af1c9a0a741e983ed057a3b9435288cb095a356422a947f25d6389c76585c5109e14e47b78674853b3b642a884b10cfe3cc214ccded1a32325c64d815502e6056c0b886ad1c4e3ae425684b10b7e48b439283c7053a13e208dced107263b642c68d19004a1544093878d0f2a1ffc14c84b107a60e8c154800b011a270c6cd82ab1dba0af477288cb1eee356408d8e4c857b1a0497142ab834203a475c42a99da23b642a88d190b1a049c3ca87ff053212c41e983a30f1a0e4c01293af1c9a487c4078773044a030408dc11b019b03346cd42998cfe1ab43528edd1dca0f8497140279bda346464b8c9b08da009c7688037053205540b9815b02e253a41ff83ef1c4e3ae49b185bf0e4a3f0414ec2bd27a90a6601b858d1a320d943ca876302eb122424993af02ea18c2013cded0b1a346464b8c9b07ba10ac01386530fae05540b9815b02e220a47138eb9254216fc77287250d464c940a782af00b2481c758428b83fe07ec6ac8e2703064b3a138c031168909162cf81f3268908ee9728d591dca08b634e925e8433232c9778d591c4e0574a3f878d024d08367d28d588417073c90041bfa2fa35620dec3db074106de01880492502067403941a783064bb20bac60d1c99051e0e7864a81433b6477186b9085602820a2c59d23250286a748ed080db192430c8dbc80c334646f6817302b6164c8438e2680770f4c0d1818907fa3b747138ed90d1a3302007c0610076003c036909900ee346405081451cee051c4e18161244e222c6de4161992e326c10f887e828b044c12a40a180c200ec007806d213201dc68c830b014239dc0a381450c7e07bc445909900ee) (ReplayFast.packedGroup 6 0x32a022c0450075011e0368002808b064499f4003808a3b6477180471dba160c73b868f000600ec007842900e6069c71381630b5e04fc05c80a11ab239340f5914c80e701cc7718ee50c1601140238ed91cee3b74347803b0006003c21481331d6a208c3fe81191c4e058c90a84790fb5046601881832769011602380030076003c7718edd085210ec0228119027f073c2e4887e8233160c73b868f0852069c71381630b5e0284726804d83d61722022ced11dc63b7473b8c9519323b940268e27008a01ce0e78160808b081c0b181190b56182c1c985830d1e1f6c75a83df07aa208c41387630f2e1ff42b1881d0f6204fc0a086610dce1ca42ed824b0686011440a9142809b00c4026818300dd011e00180299b1a00ea001cded1cee000c76e816f008e3b8c76c869103be163400784290052389c2d7814301723b946ac80731c9a028630681fb23e64842039c091229900a66f68e7700063b740b780470d723b8c76c803b03be0134014807303f2270c0c680b9014205ac6ac40738b8a187c2e4920f02a63fe433a40299cee3b740b78ed903be163400784291dca4a84013c8270f2214b40148d9a80073b8c73b80471db21a440078ded03be163421480731c4e055c0a18ee5017235640138e4d0c1a07ec3188823104e1e843c89311000614b2013c0272299050e0ab81df0b1a4a841038823104e1e5c3c892df000214b2099c3071db101ce8f7803a808f3b8c73b8ded03be163401d800f085210ec768802d008e3b74347816f0a5a1e543b18634808f37b40168ee31cee077c2c685cd0266389c0ab852d0ca61f643c6879509fe1e5c3b192a71dca011c0398e4c808f11b402e8c95193201fc73a8d59040a010c6b88047027a16d41f487df0fee0a8414f8ecb16923aa2099c04d03220a7201dc03b1a3239dc0368164814b3d3433b406d887a003a01dcee3007639dc03681cf10fe1724772884d0149041e480935a814b3b442c58d19001e10a4a6e8edd02f2021e8d38b4f1e4a0af2036cd191cee0594771803b1a3239dc007842908763b442c5806d1dba1a3c0bc91a70abe2d3a036ce771dc601b4772811f0b321a842dc8086814339dc1bd83911491021e2198c97193602d46ac845d000e14e48358f6080e718342c587950ec618ca036c43b1da2162c21492a71046209c3cb87a11f0632d45a78e271dba16fc0c28f8d03d63934281820c80773464007803b1cee37b40b68429087a10fc76c8ed107ba01b4329403b801e10a473b8ee31bda16340ef8d19004a05b429687950ec64a9c772803b1db21a44318860d1c9a02442e4403b801e10a473b8ee31bda16340ef8d19004a05b429687950ec64a9c772878d0f42009c01d8d590a061724726403b9bda39dc0ef914d119e393471381fb1465009e048800f801e009c01d8073010e09146f6408780e607d401d802f0126028476e807d275e393404380a50d3e4e82052c5891db235647728687088a183c10b8f2f105e20740528155256d02962d5890d0bba389c1e981891d4d02863548ea4810f0284039c03b00e607dc98e8edd1116060c71381551cee00bc2a894230126393403e8ea503f6356433f8cdd0f3a200404380b91db1021e98e8edd0b3e4b1c0438ed11dca161c79787570886080a039c03b014a3b6473b802f00e6024c03e830680e700ec0528ed91bda39dc0e781ef1c9a01cc76e869302de04cc309814307a6041c7688397077a16740bb8e2702ea19120bbc16f03f605da0bacc97193605d418341778b1216bc660881910361e5c3c7814100023c5a0bac1210b8a466c7c286bd26a505ae08593e8828705bc8ee8ed107b6041a099cedd0b1239dc0b78ed91dca1adc0dc83d325ca206440d87a10f1e342c0018f1680e707bc72681cf005e325c64d8e471da201cc772869b03720fdc204814302aa05ac7f88eb90e2604ca0a1c1b907a6391c0838ed080e700bc64b8c9b00e60f4c1fb8409020e05540b581571d72389c9228133a9ae13e2083c4890ca501ce01780cb02aa055c039804d1c4d032e91c878d0f2e1e840028fe91c4e35640c89360814b37b473b802f0aa202948f68e4d01963b9434e864a814b15440528edd02de11b431381cf03de39340658ee50d3a497c2588d5907a60ff40ff807b1da248e41d186530f1a14ec90f87a1100a06ec3e18611085d032e0528edd0b1205bc06583d307fa4b94768881b0f1e48e2065c201014a3b74344816f095247742218ed11e5e50d491c40a58d4e3cca01dc03b03ea029401a888b111e167c0aa817f1dba53b477280cb1db21a1c7728e27006a508c0498e4d289a01f43078d59088a2432065c1f50d563a9404940a59bda032c76e858902e6029476c8d19007607d464b8c9b020e103c01b859d22be1854326410787c615440dc8145148e1a7c7688ee50b56177440d87d309122d3a065c8d10075029601d80a18d564e8201dd2370075021e34e919c8077346473b81651a3239dc6f6855100763b7404383d3014243b445a40a18b1205b43ca87ff016a08ea043cded0b12346473b816d09621a7477281451da2469c972881b0f1e049c036c0b5039e36f45988d58807737b473b85930d4e00ec0e7806c8077443476885910aa21a9c25883d308da05b431392cb0746194c3c6853b243e1e8440280b50f863564217822d083a3b9468592271c99)) (q (ReplayFast.packedGroup 6 0x39140ec8de28267187c8cb4061806a0244030874918be412492388aa825b186c89841278b1e3cac266411b816e352208cc6cf2005045e2b885c1292d041e4808886819b302c6c886bd0a7102962a794bc8143447408640878b72166430240739a76353c13e8d348007000c68880b9197501b641881b080c300d40488938808f0bec8c2404581223e32021d23f09c64a8a01dc4eb0a6a1d32016c23d11b100ae2e591fe804f46c41fd914e804b1c748db86ef0e5e2182007cc93191612fc61e400587a60ee2001c0bb016a3552000c0010006001400781f30d3e167c7dd400f80060004002869f001e325c64d8ded004a05540ac80271a324bbc713815d1dba164ca388fbd1fe2102438984f9005e535a013cded0c261a7c02e815b02e6018471385b91fce0292012c0050006000400780251a3200ec72692ef1c4e37b40fa80271ab200ac76e85af008a3a7c7ba402b8d3e021a013c1f50d3e00b49f440259bda000c0008005001e00ac71380271db200ec72680250d3e10a421f81f51da216441ee83a10fa21e5c05b8d5904b2011c8b3403ba44e0012015cded00060014000800f0b8a32c420f80272592053c0c38298804f01b4002c0030002003c77180051dba009c6f681f100564a6c68c402b804e37b40f884290056389c01d80731db100ee01d8e4d085210ec76888c30422010c6ac40739c92206c3e98b4f05e9010e35290ab005b043c12c402b82fe4b3c6ac80b724ba095a013c03b1c9a183421481d9005634649778e2702ba4bbc71385af007639340ec860d0b063ecc6ac8049245e117476c868d004e18c2015c583085222d43c987950fae1d8c5a786311da21a3421d8ed8800b000c000800f000a389c2dc86a31dc610a44478ded0076393430681d900e605540ad8d1921d23564021807b10421e9401580a11da100ae016802a80e7223c6f6803b1c9a07642c685b90d4601cc6ac947f0f1a0d940938d191da2068c050c4010b2d01ce01d8e4d111e37b4351804d1d7201cc68c81a321d101ce965878d0f2e011a026c1a1071e096a023c03f003a3b2c107829b027900ee30f8028800b000c00086a3001e062c0488256800700040078ee5000600141228d1900763b740238e2702d216ac68c8429087a10fc76c8ed1234e1a1c2c38ce5169d011e0008003000a05fc445403b8002000c847800580063b940078ded000a3b7401d8e27087a10fc0228ed91da21f5c34383db103e3302022c589085210f421f8ed91da200b40de403b9dca001476e85ab1bda16240018001001e10a40238e4d087a10fc76c8ed10d0e00b41ed83a10fa21f5c3fe881f129e17746ac804502e500166f6800500063b94000800f08521aa40268e270076513421e843f1db23b440398d19010f068c12b40738b2200b40ad803f07ba3adc96f404d9fce356421e8ed9016e24dc68c4047a44e000a01dc00100061aa4002861920c100ae7c1811707260e94066875a800b000c0fa8000800700047718003039e00140158e4d03b24032002c003039e3b947718001001e10a468c803b044e393401a888f1dba160c3408047025a0012023c88f1dba3dfc21d817f1db2389c1f18ea2807737b4771800303b23934015c1cf044d001668c80871da1000e7728ee30c160004007842900063b742d586811d6a208c41387a10ffa3e0c002803b1a32011c0158e4d289a3fa43318d5908864592015d0ad0b4616947738ed10056366a023c031032a3e2c7268fe9023500ee0028ee5001e10a475a88271f06207441187970002325c64d8b4f1da200ec71381691c92204c9708ed9289a086c6ac843103ca041c765403b800205fc0f88f7e800b3b9400784291d6a209c3c888230f421e5c0008ded116a346401d8e4d1fd235640228e2702ba0012022c189009248bc57793608077003c2148eb5104e1e446f688b51a32207441187970d0200ec713815d19824b8409383d31ab23b440249182807737b445a8d19000206247fa802983ce28d2001c003111e0002001cee31dca000400780031a32068c6f6858d085200a4726803b1ab23fa43d4876325423b642038076807716340249361053a0f4c2008ed91da24a8401687d5074100a664b8c9b03ce087a001cded0b1a3b94000800f000639340148e27289a00fc0ad85b31fae0502014c4291fce35647f487a90ec622ca001c58d0002325c64d81e70006389c0ad92cb13861e340d087971d724b847ef8d591d9647ec083400380fe00040f3800f0316270c0e2932502e23ae415a82af15cd00060238ed900523b740398045000600ec0078e770d2610a421f888b1da205540c1858707b6389c02685af1c9a1774145881910361e5c3e9814100020e82014c02900e7000c8768ded1cee028476e816f008e3b64001800f085201ca050cded0006011405080cb839e2292050c00f0076000c02280cb1c9a39dc0508e2702ae10a421f802f1da2049c329878d07a651fc0df40cba44e000a050c5b910c90116001803b008a073c80890ec808b011c76c8e771dca1a2c001803b001e01140148edd01423934307843f11163b440aa818307b6161c1708e26814301140018271007501160238ed9000639dc00784291bda011476e816f00e710fc47e8ed0808b37b40238ed91cee0c1c73b8ee5000600ec0078429008a389c0ab843f244e3b44726865307a6) (ReplayFast.packedGroup 6 0x176e2d58b588bb303542d545d594de26fa2e0c97316b248945b1413b9372304c5ae834d273e53ca080c10f022604ec08082f71376305c60e8a2101aa0b5c2d5c50700c643bc78d442d936a0ecc5f0413b8226170408082f705ae10b44da8c1314360ecc06a85d5048e04ec5f0442d813226e44958f1b0b56201c26d9148827710b409d89188b83040417b85c11f6a26d460993cb143517062e088b91359170606a88b9142e302451b90771e3504060808b21022604044dd80790202035c57a82d7182e2d7c8d587851b2a41d440190911e324c12080c1130b82259403c85c1163e2c6c579849302022a1a2e0c1130b8226d42e080792049172e06b8fa316b1170657a85c113720ee678d9151100e0ee44c845c180f249645ae8f1b22a2201c1dc8b38834f069c6a945b79f5246aa2dad2b123f916ce9558eaa8b5714142ea90d90cb1165e8ae80d523e1017e78d907700bd0d3e3ba834f0dd63d6a2c8ce1510664c2c9848e2f1cfa085c6a54421845e091c568436587920f342554079822601e2182c51526c508567a384a50c82108205ed0a122e901e6087838b00f2085450d8079136a0c147fc82f900f208541c78ad5017a0d74031822f013633ec6a592b727c902f606a8c1900c628dc117809b0ef61dbc05e430580f2085450d8215060a40641c78079083a25344db8963145608bc09c835909f631bc1b2441d95aa2c6c9278c1a817f018c05f4079821e164417c859712a626ec7fc89bf0dc2085449582d700c608bc45c841d135a01e44cd853d0912370c149900a80f308547ff838f00f1165e2c882f9042a0b5c1d88ff901aa141c2cb8a2113a6288c37087808b2f03542cb84c7898e2fa22cbc0d5098e28dc5f58abf06ba4e7a2c8c21505ae16444b289dd01aa0ec458684c78a7a131a2c8c2150b2213644a9892b137e0b8c3dc877d29e513661d8850709b2489429e8bea8b2308547d6458987563d62263c489266d10b61c78e92842b044c08782fd085a08544dd82fd182e0bdc17e9448842b16244da84c505ee10b410a8589249625944df80d7098e266c29e88890001131e43b88731d86254c1c580af134a0d6404f8d5c842b0bf410a89bb042a0bf417b842d2892305a10ac4c505ee10b416b8589136a25944dc89bf20ae26e4282885910ba1f9c82e82150ec24a3436384c7133510b626282fd06c30d8421691748b1f1b1c2c6cf851321162e5908adf17762fa22c4c0990b0f0ecc0488be08ac7317444a45619f3e1bf4911455f84c62c5a0a4c149278d0ca637983288ab7489c220452da4b22c8a281cb0d224e2a1a27fc351069a2a1a27bc3ab153113cea3e855689b3155c4018d9509b228c48d244d9a4fe2c8a241c87310ee123c23e89910bda2692240c251255d11c6394872b0f81114e249910a8893091c2244429813e10a2227c48f0e11112611b89c6888f3bbc1878e5c88631a04745442f8de243da216c4e50dea257a215c063048e2702214c47d0cbe1122194c32905a5109e7948fb6884b18fc907431789120c5a20ec38f1ced0b3e23a82ce83770bcc0dd415f86f2057a204c34321910fd627583f4804f009c7c840e581ca5232200c52f1c5904663768118828b10fc0a243ff8c3e1b12020d1bd00810fde38787b487eb137c72043df89e23cea135c36304d50f5629e9004879f0cac732415b82b632ca1dcc51124e90e9634b85cd266a06c21d1cf01100d0e8632f844e86f70d241bd43938b8a1ada103c33d040d0dee3e288c71b2a40c428f851d26790d96636864286a7048c52d810c865312d4289923a82b34a7c0ac43178a7a48a210ac9b912ca50544c842098412085471b4307813e252a17ac19f0e450aa61548b7085e324ec4d642e1891a3572168d053076a1ae2167c09d22261dac48342bd8a161dfca3a42bb81f2214a15cca4f209a0f62122ca9704890aae4c887f917910aa65cd8b89041a260a150c2370cae113a14fc065092234a2027c04f1ecd0a763c187bd147d09c68d98f7304e10a661738a4e85171cb418b427d86924a12138c47f2025092e1768b7a848b09149788b00840f0d54103424590d64bd44ac423b86722552116c49100ca096467f422785ce53da10fc2b91c49086e19b8d4284330bcc2e9806509221362106c2ed149d081e1a98942840b0d147a0420196de12145bd41b9801a38a20b1c163037107fe044926483e715940f941fb8b3e07dc3264187830e2dda0f9c56f0c9907666f48d3b042e36d20c3c187090211c45b341c599a2332413e8d06837f138c27992b4837b07bc0c841bb85ca2bea083c54d0e92041a063c0c704c906e67698d1107c23b320dbc39907364b020d3c00d04c9064603f90a48317118c16883cd23fd061e5b5846f170500ae850802a82ff141c167411b8b364daa02bc1850b32015c9924059829a052c2b293068007000c08d8cf880af16fc97c805900ad05e60e781c88237046c736417787a612c2025c04b1f9905d6389871929ae409c03b406780ce2dc202bc0570c0105ce2cc8fa682e32454641416f9c7a3acc0ec8dd882db37a40ec8e4a82d701944fa416587c24b4a0b1c1631d9e0f8c687416387b60f74689416199a234540ec8ce8827b04f476a415d9c8637840ec8ec682b303dc652415791f6254a0a7cd3b03b235020a1d055245d050625a8e34827f0f241e684a8827b))) (q (q (ReplayFast.packedGroup 6 0x1b9446083e907ce0bac431413781d6043c077805f137626d408789b91e36201c83a8267137e21dc4a990cb12e604dc126892b21d60344048813b135904de08789b91e36202441b8493046e099c4df8655219625cc1af880f0ee6201c83a879f0de621dc43980790122266c29e813712560e940958149278e1bf4131922282fb136c8154137848e05f44818137288503be0778ad501d6099c60d835d05962efc135825105f22d641d580f90e5a3c743ba80d50a16019414e426b81de03ac56a826718360d7404d826a859703bc56a80eb00be305c1338c1b06ba026c892826b98264a743c5885f0f0e1eb48b790430e0a2d6439381b306be0c920a8c08d2909052604694008277144c03c835f05960b3461f84cb0abe1684046808924463e7c2b7814881df017c075850701de054413580ff0e760b6c09d84d320ca14f44018be5239a44945d4434d86aa4eaa135c73b01d60d7c03c913707621bcc06a810f0ac609ac29e8f190912162440390751206274c1a682cd15990d3684690c700ca1b1c7f08ab484d72f949ee8abe82a305445af901b0a7a02445f4415187622fa42c48ade81df0544135834d0a0e03fc077434d924603ac06a807906be0ec489b8beb184214f478c84891206200c4078a231b2a1fa43b9824d15c622149098e1917fe01745e68519078e17f4a4991a3059a21e20a8c05f184603ac0a88c1d1e36203c3b9849327922b7a16dcb410b122a62166c513059630fc2659179075a023404486cf0ac109ae075826780f20d8c1c8824d04d5017e08782cd05da026408788b9135a02444cd8f19100e41d43f087e70912017c4df85050ec21b1c7aa858c80bf03ac048836300f2043c04c81511372266c29e805f0afa24aa0a8c079090104ee2ab880301de406c27b40ef97d62b8c8938b6281d7044c07540ed86b2219a075c10f01d603bc58d896501da2c342c78b2281fb01941f4886307cd03ae087813b136a0b6c09d80ef18360d6c9a180d90dd603f403c8ad5083a480c50d8785049a41d43db9091054e307c5df8279026e17f4a4780ea8277043c09d80ef01fa0b6c03c8151226e0cd44df80d70a0e254c515892b0122266c244853d1e32154c401805d0f6653d49814151937e26e478d92f3100504ee07d80ef00f204ec1bb91370a0e03ec91285c122c6308209dc0ef09b1046605a8e6a81df03bc58d80ef00f203f40879019136a2d6456a809b05b6097c6a88ea107e60992077c0fd021e40640a8807901fa04ec08790190232099c28382db01de3a8412f897315320d5c9cf40ef81ae0b6c75c93d101dd04ee07e810f203204ec0a8c5070a0603fc4b2413b81fa024408e85070aae201c83a94f101ae1bbc16d80ef212203445dc8151142d03f6087813b182e03f409d859681fb04ec60b813b01fa0d8448f8921164226ec5af82db01ae141c1a6916311820fac60e8bc9231e2ff209dc10f07722c6c1dc89b501ae0b9409d83b901fa10b460d8fff213625845df43b9890603f404c9289132214447ff9275250e266a09dc3b916360ee44da83b9076603f406b82e500f2161c128938d07220cd409d878520ea49d4848851101222ea22c3c0fd07720b94371842d18263ffc3048bbe87730ee4241c09912c90ee607e80990a0a0ee494489b913220944288848324ea441a09dd31f0276040a166c587136903f6048810f1c46162c07e8c1701ae3ed437182e5059a03445ec458b821e04742ab88070fce16dc2c589ba8b6f026436693a712c9165ea2489ba8b1f1624543450392ca140c579452d8d1a39ba27fc5e713f113469e88d92898f3f6439144bf995e327c25f8c4288970a146d4442f87320e5c20544258eee41fa17cc07914a905fe28c842e82fb018c17590eb1cce0a3c0be413b9526026c4b7411d8a7a14ec5ed410181a2370a07ec11d12c501e6087810102260bf407e80790122282c4f2892b143624c44e9410181fa01e4080842505ee044c09d89730baa259209dc17f05f204ec60b417f8aa20be42258c2302fe2c82225c0d52496429c2964425944227944958a2306aa18ac21241018202094403c844b098e21dc439834f0716375a263c11305ee01e42638c1702762d62263c10104a201e41c580991242247c1a78dd6889703f44958a21013210960898a1a869f159c095842485f32d8c5ac922515e503f603c82d708960be408980fd098e13444da8965137e0d3ca7944d189a22c6c60d8f230b6d134606a80630a0e03c43ba8d9522ba46ac59144c78bb62bca07ec2d700f2112c17c811301fa035426380f909fe018c873878520ea1edc07884d10a0e410458d44c796b21764579444b85ae044c22589bb182e035407f84c68897044c080867f00f20b5c22589b501fa26fc3708a43135a163c048899a81fb018c08989b5020209440488483133622ec78c8965101e495c3b989530cda03f44d2444b8226055404c8b590b2e112c2e58c1b1f72495c58d458f8a7a12242eb858f201504ee92c8b1a8203043c09d810100f2044c17e82f905ae286c4ee89e51256035c07c834d2356214c3c28d95142e41d440190911e3228047ff8a0a8277043c09d45db92e62d642ecc8bb054703fc5a0413b8202044c17c807905ae0e2c1c7813b163e2c6c2ec896482770b5c09d80d70bb60a8c2d589b485470b5c8d5834d0f0a37c43db81370545) (ReplayFast.packedGroup 6 0x18e4111424f849e088a2ebc641044517560e7864c825704ac11145d38c7e088a2e5c1cf0c8d17060e78ce086c7203c9db87cd06c5074663285c103a6074462745c198d2075c62345b78222091217ec2fd098a073c000832f0b6e4c545ac810f013225ca2dbc32f16bd063e2db818f1d1d16de0e981e11cbd063e0ed8e328293205c0c786b0800f001c0a44597800e4a2a05ec00701790d4e003835283ff001c0ff402b800e00aa0c5c0070315018600380608b1f001c94840a5800e0292050c0070141163600391f68b17001c89740ab800e02aa2c3c00724ed15fe003863a8afb001c87a457b800e443a2bbc00720e515ce0038f1287bf001c1ef43ff800e0ffa2b5c0071bad0fde00383f68ac7001c8cd4561800e53ea2afc0072419154e003911c8a53001c860451b800e2cea281c0071e6913de003943089e7001c51344d9800e422226bc0072951134e0038f9e89a3001c63144b7800e317a258c0070bd1126600391de892b001c7c44483800e4052240c0072141114e003906a882b001c20a4451800e3d7a227c0070afd008e0038022886315b4a34442f80be4a6a216c1d3199510ae17589d68843081c7f98984883b0bb417389ee854b39c415243e980be3e4a1e1c575277230fc36d439b8a72138457584eb1816365c36b4399800e03b4a5743718dde1bcc1b84397a12e19620fcc1b5065a39320e4c8cd115a06de37d8121024a0db407182d482630bec12d40ed823e04948d640938656437a016c1f91aae088a010c6eb01d9007e28383e52176420a00cc56524f9004604a8770800f001c1cb857b0ad636442664007800e007c00880191ea201c42b58573005a00842ff891b026201946968093124104c6003801f1ea223aa016c01f000e127c46b401f803e2384453802d000e0e5c1cd83990262242447a8233039211ac0db913d0d4a215447541c9922600b447a84890466072404a949e8263244c098802d1212246c47a848720dd04c60108920805b229c04882230452001c01684992a0200844ab8130839314ec484402d8042255c010801f0af615ac3698091044600b41e14131804215ec2b586d302623a6a00fc01f1225024e2e988ea803f072402f8011003e024c0038499114107260e4892312120084490805f000e15dc2b586471236124c90f8809106e0fa4a80849511d6174c52f88a6839324240e4891b00be15dc2b586470a7600844908223000e0904249921f101220dc1f49501092a23ac872865121c6025422943e980be46520e4c73b00be004400f81c901250ee619a874f0df61232067c72d29450086067891311da00821b0c45f269507260038399243a248a067c011003200840e48071000e033c24c88eb2a2a123c69440cf872e30fc0678507023a155c4039075004207241dc88e506c22f6a1dcc9090022006401081c900e20e5c1dc806511dd0ee601088eb0393001c1cb8c6a819f033c47040218392107408880070dde0ee4453912908da12dc474839707d23d3c06788e10022008400f80192a2a357c9af809b00f1107646a81c887d70f6c68f43e98a2e001c008801900de01c424d85fd085d0f9e068930c8393246c0e480cf0122226c48994770a021964407877309260314489849328ee140429d83e90ca213cc2e683e7072e017403291a311d50fa648983e7072e36bc87184b1012a2704215805d234617f444143e79236146447585190022006403881c900ca1244048916d1a51096629d850105ce42e42ab41c98aee15ac3238577003e072411180cf04b20b3212bc1e31b9504c6355869f1b5d033e02f8223002215dc010801f0ad600640989329021e033c708864714520b2a067c0070a96033a098c13120320f9c098805f232a095c003839707323d1434f910887cf043c1f5413180be004400f8093026240641f34131800e152c067839b021e006400f80070a9612dc1cc80a902623dbc29c413180320e5c1f4801f0042017c0089329044615ac61f8d570722131409843e980be001c2bb8399003e15ac00c864d0c8e487446983e887cf043c1f343eb84a6158a016c24100590b36166887f1c6e076c74b43e9800e225424c81b687cf001c2b1849910d90ee6453889b00be08a411143b1887a157219dcebb1b3a0a147644315862a250454d834915150c5618a834516590c564ba834712d108ee19d823a84bf0cdc12f83830f8a1f2c3dd905d062a155a1d5c7330a9a29ac8f443a5816a02ec62843a38656455a1bbc80720ea035c51d4363a2460e1a1b0c2e701a249521afc7870f161fb442f845086b70b7c81443158a3e147418a426d84da35621abcf370a510d5623e85071f9242d217cc47d068e10a428e851b1eda135c8aa42db80ca473424783a284cf0894133826a859b21fc0e981e11cc50b2e9c582cb1c06076c6e042cb83ae078c731429d88fe11e45b6428da1263a6478886931e1109be1378e871d1e1a0c748426f84de1a343438e9484df10c4744426b9dfe1a2c3488f0c84cf1a243498f04830f113c0c3425183b634da126d3271aad091e02f825682771bc48c64137851a09bc26840ef89223a32075c421268d01e6a2d929c80bf044c07780eb021e21c443a89b500be26ec03c8267137e141c09b867f224a44dc4c8833506be123c03291cd12e6254c40188070e5a40c43f087410e7e197432d84db09ae)) (q (ReplayFast.packedGroup 6 0x426408880410aa2091416a824305de0d5c4d24245822226948948517022202bc84c82b9044a03541a48245155a41f44e643578692035430e8a5d17610b564938a110766281215cd09900ee06bc509424d8a16035415c83c1013a1b7c512424584660d1c1bc809b237235746a682d71216318210ac99b23722afa0eac49f11ce03ec02087130ab906be12190c282330194691404f99ce3332022cc65008a074c0ed8c7a808b31a40ea8c8e80830444020404384c20c0a020c24d1e8e107c08c903b094a15240278357229e157402184df09c6139427384fb1ece4de41d483f3042a02542f786ed0226011429c835f0cce035420f92b90d3e1a6c2be863d035e1b0c1b982d705aa091494e87851b2a1e2c83a87c510be42440788bc90fc62f345b8804115690d5e126835700ca26421abc4a5009e04648a7855d0086138c7b3937907520fcc10a85ef0dda044c1ab835f9e8a3e3c16543578cce1a7c31e837319b2254a126c157015e12941ab824d158a42646b1847915690d5e08c84a517fe42646b184791799093612681572076044c4c18b9b17121b841ae865f06ae1d0a126d03b023209340ab837f13762b7c5fe80d506be24ca1bfc37f0ab61fe44a9455b8dc20bcc464437f958a28f44d241578e96055a126cae3137e28f46114215894a453c08c8215049e011208cd03b094a4ff484c880b09be046408880910e6a09344a98ab5041a2b12126c74b13aa0934102899108f22692126c2f3047a0de4032899101aa0d1494e87851b2a1edc3e2837f0ab63fe412695110fc51d2e47d93308e6b046484c8111012208f49fe903b134626ec5e48adf17fa0d14032847900f10466252909927fa0464089811112ee25ec39a87bf22d51cd69fe80ae8233044c08c42a980b6008a08cc0fb207642649fe82a8808b02440898255094a046444580450d7104660898255023236f21c9c5bf072518861ed83e319da075c669416f82de18846d981e31c7d18860eb81db1bb50c7e18f86208ab70aa4196897316be2d2c1068b3887770eec6238c5303c2313a1ddc3bb03ba078c63d43bb991e077c63441198a9201fc252860b0ab600dc39a85c109be044405781790ace40ec25a83bb09d213ac27681130ade172491386b321c2479c0228705045a0c2408c8c308e8f2dfc2428b728e732f6c2428b6886032df42428b7080cf2dc45be87a313e2019c18042d185a2020c24f85490e6a024439c88910e8e489c35a47218e422b823a3c49f0a920b44041873503cd1ce62a4849f05a2020c39a81e70e72152424f82d101061cd404888e70222048c913921b1eae187c96d84d70a720c7c8a78f510c924a04a338eb082a3143c0a84739893e137c2ae47358c161704274864285a3127c168860b0e57482423242d185a2138c24f855c85a3127c168855c8e4b0d1c84a472192aa0ecc5f542d1893e44a47b3811127fa1c4c16887250e560d1c390472b8aa22fac1d989be8e4b1c841a28347067e26f44b347218466079c73f47138a1e14543898abd15662b2c0328485073e44cc694471386f2254c3838abe85a34ff424f81111ece11a4894865103ce0cd4287851505a21c84425871304663a141c3899d0f8a40c4729472185e61c4c11991d28e2726641198e848e0b1c4c390870519991c860ef81e119a11c4e6818cd703ba34520b5c95102d60ecca1d470f9406249430e89fe8e13279c24289e88c7b107c31e84d68e0b078c67c43cd879a1bf62f191868c7318e40f646f5a41211a2376c07d00a6008a373cc7718f214e2237d4a7022910760cc94da84bf0cac12f42eb88de3be2116c2eb0839082612083d3092e08b4027d11f0092013a0fec2091a8e07f46a646d381c6031a365c2ff0e3901d61e980748b0f3a141ed8e8c8aff03b42c3857e8d8b2f6c244847517d91ab67b784a88aff1aec93742b78a9a0ab415b9069200215fa1bbc37721f9009607684810e9a00948e74529855a14a2018c0310e42176a350cf9b0b3a175234cc66d22951a262cc861084df167c2e5426b8d3237942ac426784de099c347826a8d0f15dc0a041cfa9be11020e3c1cf038d05260e781488863073c9ae43ab839e10c2126c1cf0755088e0e7824c800f001c11145b58b6a088a0a8c15104450d3e1a78222842b0854111405f80be088a0f9c1cf03e5198e0e7919082b3073c0ac4427839e109a330c1cf1fdd08b60e7822c83ff07fc1114659839e31f20c8c1cf0321194e0e787388c9f073c98a45878b0e088a2bfc57f044519360e792be81e7073c079464ba416088a324cae50445191e0e790488353073c0d44643839e4112320c1cf1fb918fe0e790608c77073c9934639839e494a2b1c563044518d60e78fc68c67073c5984631839e28b2317c1cf268918ae0e7882a8c47073c77b4611839e47d2307c1cf116d072e0e781ca8c1b073c606460b839e47ea304c1cf248d180e0e78f708c03073c8f645ff839e4c722fac1cf1f1917be0e7914c8bdb073c9ad45e9839e45122e4c1cf0b91177e0e78f7a826b073c09a45dd839e3d8a0fbc1f7044504a609482228bb7073c51441eb83d6088a0f8c1f1044507d60fa822283df07bc11140918122088a046c08d044507b60f6822283cb079411141e983d2088a0f3c1e7044507060e082228387070c11140898112088a097c1cf025d09560e782548bb3) (q (ReplayFast.packedGroup 6 0x5400d83d107fe4a8c0b241718c3e184c016416981da22ac0ad85e70be616342af935903360134014851709a219dc83492a306320596648802c82b7013403988ab00521bbc28b815b236e05c47d390191ff2159c2b4839882b7013403988ab00521ccc398815b0a2e157439887330a6a01340399359115603b4014854d0e920e2c0b9816502d105ce1c5854d1922164c3268cb7056e37342dd4171805246dc7d38fbd02e6159c17e416985fa0dbc2cc92fa82cb153408482fd0b7616642c6415ba6963ef40b982fc809b4d644558029009901ce01488ab01da13cc2fe93590be2157c1c5825b0bca163428b8f4719221bbc2a68073005a009c01a804502ea3d3c096407380fe0ffa014d129022201049fe854d01da13dc45580290e6652cc7fc80f7015e19949288fdb064e417c6848157186a30bc13b8c2c805344a407684f71156145c1ad909902260444020835706de0a5c21a82b5055a00a431d807327a60b0c7e881ef069e0bf2039c1ed03ca35cc2ba85b4805301cc89480ed09ee22ac28b909900821bbc9e98029005a4ad4624869d0ae21632039d09900ee04449fe80af225203b427b88ab0226010433f873b0d4a09548db872f1ae64f4c16186db0b0201cc0b2815b04ee35ac6bc8d75198a35b40b4821282b736246638d6f02b635fa0b2c279051e36c46e98dad1ba234e40b28cce80e701dc0e280731ef2356c0ec92a5078900a69f88dc51155003e2c78029085e07c4a6c800f096a07c44478035246e163c11280451f1e047c29984eb09da137c0b8832303b631947c5807f243609442208095003a11b406082d326ca1dbc02087231012388c2ac8c8903763002191d2370b1e321461480e9188105c62c78170801f003c22d84b5008a3e3c25f4029988632240748c2a801f0c8c25a80451f1e07c43068611001e159c0ed802918c90c8e19184b5008a3e3c86b8c9c8c1b19040f84323823e14d401a860d27ce0c9c1918f8b00fe0074128460d8c4a31940f88035096a01147c7860d0c123272306c1f103b61832312c1f1006a047c7c5807f104a17b42b3862f04a118360f88035096a01147c78609001d163e0f88193071e0952258c53500520c9a1e6d40b27662e62022c04529be011425a809123610b961728afe845b163c653417b8112008a022c4e909be011444781f129b21042022c3cd02f6011402f417ba46e00d41e6811f0a6a14cc25c84e909be08b4208840d220a17ec2cc84b1030a18440f586250c1a497c22e817a8c1b0224128422d879a137c6c68045023e00d425d84eb0112008c9de9085061208b46444045a43601121e6c11f0976137c048803529c618442cc93bd0799163e0f08c7e8af7065c39144f198ae316429c442d989a312c29c42b199aa075c67841dd85620e3c278404f809e077421644f1a44e13c22adc489143513c691b8dbd00bd10b62168ccc856348dc423859b00be175430a8147086249bc36d8c0b069e144c9319193206a13c4a0f40c78e3213e415880c6839f082c0e7431b86363f4a1e6c08b004505760ae814f2486133a154c5670c21072e0e5853884a313b427484bb055105761e6815c829f34f40a781e304a104f609e855b03b6078c6dc455b9cb6075c6fc45259996076c66b425184a234f2291ce611dbe075c6ff44dd8c760b2a267cacf134e027c4aa44a58c162404305860d0a71003600d800d012d1076a70812f001a3f521bfc37f1b790f361e681db03ae37ba1e6cdb703c6393a1e1ca950ea50d5632f83548743134c86a802286ff48dc166437d8c2236f21bcc343070e1f143e5903120ba48f4816435f847a51521adc6ef0a2e44a427b872286af1bbc2b5934b0ace4ad42d186a505f906fe16f909c808b074491b8044831748d429b866d1c3a118c0df818a86a752ac1c3426181c60d9c87d8325064601241308352835f03541a48387215e1f143e3852b206241d4a60873e81b303640d7415181220542018c41d00610d3e2b383c2863f093c1a741b9806a06e217ed2b100590bc617e805e85d706dc2bd42d58d860c7a15cc1210dd907fe09286bf089d018608f8060834b02340ff4175834a05d2093cc3f024d062e0c5858e849b0e7c17542158cd60f320eac33d0e5a0b9c068832b0f1105ae0ea816b213204444c880650a16085447387f3134a259437580d705be03c43ba90312146148c816421583aa044484c89910082266c17881d5022226ec8a7849f06fd075684c8111008215440ea821517922fa4032848511e22b7a10ac2f3076608520eac1d502d6426402088e70fe62c4458295031619091659b83b3165d075684c804103aa13ec267855d093e29145d487cf1765075606c86eb05be0d6c43d8279201106be0d785250a463ce20d7c5450dd6137478f416b822205ac4958111213205ac4a881d5048a01dc02081af049a261c23a8d290d4a34c432f8944849b04440b5824303aa09141d0895282d70d240ea8245013a4a746ca87c502d60bbca15416b869207541229099022201042a8816b0a2e0934500416b813a0d240b58f4113fe540c50441d5a13201dc08880410aa2127c473855d09f60ae41a480d503aa05ac68c8d2905aa0df405c8f3e85ab1cec30e870f090a28220eac2ef2372075215cc1112132254424f914f11ce426403b811106f201048e18d2513320bcc1848d0c848b) (ReplayFast.packedGroup 6 0x3a60ef805f01d2094c1c88647246e1ac42e48135064103a60ef805f0546088c0ef805f064204d41c8819500020a24213892f03b603a46d242a3a44e0c9439b826e826b0bdc09a422380fe0aa40bc41df822603fa09ac05f29be04d420e84cd0989050e0ef8ee281ff03fc02f8001021f0cbc5ac40ff8002043c0a180ff03b9050e02f832f021e03ec17882230546017c112850702860c5a178c05f065e00d41f480ed00be176c30494e10ace15a42b982f116be0bb4497410f885e043c4b9442f80be0cbc000442780be000467a81db1a5d04be09781c687ff0b3402f425783c2095a1f5ced31cb2075c6fb43d1887a00b21e7c285050635dc0ed8d6c879b319c278436586ca319214dc2df17f107be187829b03dd0f1687685d687870f0c1e283dd19ea074c68243c59d0a074c72b43c39d1a074c72e4399805a01cc03f8bae838307041cc8eda87630194031899117662ea45008345059e093a1ccc59503fd05167c891b1028a3f021c5c0d7046a23120e8c4b903a2048c30c844e86ef1a7442d84a886cb315c0eb8c9686b737ec76c81d71cb9010e021884686af17241654355859601fc09dc5dd0c1604ec99785388647098c57a41b98e3a17e42fa8846832306447888f0f0d0a3a4a05ec61f017906a627785c30929064678a8e970d021a3c74c415d9b4a369c3408da2829315b42bc864503b1051627291ca82630bec0b2400d8082145c00e8113064604c42ae800d093e1aac12a8635022210d41ba81451f6e05720a2c63b00fe109a098c1910646010408981310aea10c40e38149028a211c3a282fe828b1afc8d64131832206a401b802f02620c8c00e8113028a05240c08704828b06440a284bd0082145c30c8c49037217520c8c145097a0c8c020802d086231241aa414583220d5c1de905b02890d5e020819108620c8c28b8355099231221aac00d0a2e3ac4a6986a722510036020800c83734ad437981b903510646191802d035200dc0c841a9808218020c8c32302924d041aa4149805a010428b85f9086a06a40a4819103550d56016804103221c1409888448647538c3278517003a17e419181930c82419c30885670b3e1ae4358849f0cf90c8e2fc84c70b46478217ac6190b950b8676282931b250aee19a917509190ade0cb94cc856b37cc694429d9e0e3c0c3478e8c84ef1bbc2b58dd5269652cc13b80730d463cf42d38091238509de7d7872f003a047c2b584830b463cf404881f10835081e10384f882870cbc0a1426584ca34a477483e11dd909961328d1b07c63baa132c3dd07d5072e2ef81ca84bf31541dd85c0825f159c09742519c62076c736418f84a2063c0f081db0d1a38c2128c2510d2214b2128ced30d1e39b20e6c1cd0cf64932109c09f06a9083e283825e81eb141407a91cc840f3e8408641ef841e245a0f2c53b09fa0dda0f1c31508420ce4103872083b3047c091802c838b10f40a341bb853a2e142488b6683034c040b5817580c62eda0b9c0350cc50406291810103b6078c6df416182c214940f181d719e505b650684851405059637985170e4504ee64b8c5703c6329a099c3310d9104c62539386820305b42914061891203143b788091e31013629d81008057034487540298ad2257a00ec1130056013407685170a9a44a409d92a30052366425b8c0b003a018422a886e8053145c377802b005204ec09882ff02660134894811102ca0f0a0b4cb8d16560aec4c141658dde19bc855845904b60bec0b28faf06de23a4a1c84b082cb1ccc7b79071091a367a0a1ca99013625ca09dc04d005204ec0a18165028600a400c4165a3ca1b6a0a1c13b02220134377875316a646dc39787310db615940a1836e8277145c01580ed00521bbc6ea813b0b1a05a40b2413b8dde375428b802b009a03b4014854d04b604cc24a856f0276170c3439017235905a6014802b04b60bec08886ef0785059627f825a828700ac076802904b619dc17d8d990b1904ce0c9857a820f068c17a402b82ca013407685170aba05cc015802d00fe04cc0b481170286100408394b300e505a60b8802d0dde15346ea86cf09320bf4a59905f086624020a1c13302ca00ac016851700524a8c7b2413382ca00ac016807f0dde2d4c8db8731039901868db853701da00a437785171b321c8c2b0858d0b7a4b62015c5170aba013407680290dde168c099872300c246dc2c6872f0e621b6c6b9864f030200ac048836480c3013428b85a30aba153403092a3093611547c880cc80c3013428b86ef02661c8c2d181730aba059408980ed0052153403084ab243619049f8815505f606048f286db028605d4088812d092a1ccc3a485a920e212340dd8169079e3d720ddcd4d1c5e3854a1f8e7a82eb153428b86ef02e600a42ae80610956050c28b86ef02661c8c026806127e20bec0b981130a9a044409687bf0e661d24170406182e6145c2ae854d00c104ce02685a302e6145c2ae80ed0052153409985e70bfa1634886817500c212aa0bac455019904ce02685a301da1c5428b816500521bbc6b9862b0c9615c42c68fbf1ea204ca0b9cc7f022600a41e64169963e092457f41658052145c1d88c9082b72dc4063c32b167101ce0b882fc809b4d6445580ed00521bbc28b854d00e601340ad819b0bce17cc17d855f08a616340b884d102d212e48348265018e))))) (q (q (q (ReplayFast.packedGroup 6 0x2144b5827705160a240638f1b101e1f345448a8c855302240468fcb052b0254050428b85160a5413b41bf837e446a14ac289018e0cdc14a832b21650a56144867f2812031c28f851d07010a2e042899084ef04445df423f8656541a063c0c71609021614480c7010a2efc78d88031b2a08fc53c826d868a4ea2042c289018e02141798a3d04da12bc5338a7884db0a240428a3d018e0d0453c4085836a007414480c716060b7c04241f98222264a0f0ca67213d031e06381b5803e2f32063c0c7052a0a24063801d179228f455a40c785122efc06389911e36203c3e68a631569031e5df8f1b101e1f347fb873305122ad41d18b38812711eca8490332235007e144826d003e2ad202ac2ef00c606ba00fc01f0222024c1448bbf03f2015413b401f812607e414480c705ce06d45df801f03c201544ad41b585120b9c0b5884b1319031e14482a911f22642049c289012604445df80c716720cf41c287c50f961eec82e85070aae3c6428f8ba905162ad40da8090818f031c14440939322024c59c42ab81a20b9c1a9409381260a22154c2e7051107e60fc82ab051107e6144811103f22f22151ca3d15610a56088899083bf0b9c0ef428980be2dc213dc09d1266197c87f41f984b22efc85881f9068e2a320fcc2e928ba07e41c34277960a0b64283837904db08cc55a40f18a7609b202acbbf00aa0b9c2838991069203540f0939f01e101565df8055177214ec1368ab480ab03b487d80e30a9e1bcc0a08055272a032403e8c3f0046023c8bc426d868e13f4790823306c509661298bbf179a0bcc55a8257868e08cca5a42539ff22c141408ab481e30e94078417b811a05ea103c05f26c907e61198a8c838f153c8c0935504fd070602f82e4830f1b0c35e8eb0809f11dc6dd83e3009e058a0bfc1ff08a105660ac8d9a81d303a401d4159852a3b9a09fc05f13e104561708287089503de19d82870526363a074c291051e36a201dce071bda0a4c6be4025830e009433686650cd204542fc80ed0a9a00ec18f83f508a60244898403b81d20562012c05f004a1bbc08a85f9008e03a4076801d0a9a03dc9a591b700761ac435b836f0e5e1cc495a844f027e05660ac837e827f017c29b809108be04240bf8376822b017c07480ed004a007408a82ff038207e40e3934b236e1ac435b872f14da024409f8562838f017c01286ef01da045417f81c10e363fe40748665038e4ad402f811505fe0074175815a83f3183c1bf41c780e618ac2da41c18e2a17ac294855e822b03b401291bb0dde1c7c24186bf04e6017c07680252376140c24185750d361bbc38f85e101d20074a71864b0b6a070408a40e981d20094076851b031610d4377871b0a9a038c1b68ff722961a64175827f0a6a081c35285a11ea6103a074c05f004a1bbc076851b0e46007417f824f00020cc436494a70e662d4c5c98983057648d432888b1171102ee02f842b05fe3ae2012c05f0176009400e80e908de5102074c01d0176144c074418780be007423740e9980603446cd40bb80be138c00e80bb246a19b429b934b08be11aa05dc0bb1f5e0cd40c594a7004a146428980e9030e0cc404841878a2600940c580bb236e3ebc19a826d030e19fc6e7809f159903a608e80e9166902ee0c594a7004a146428984fb003a071c08e80e90aae203c25487cd1db21b1406882e72a0e02ec6e141c78e62529c01285130122071c1298b5103f22b32129c025294e02441988731038e0dfc112825881d30cac0748b50831700740adc05f022903a602f815b065603a45a041878a762cd2012c05f003a11bc012416980be2e4a012c05f004a1b2400040258122017c07680250316146400e818704a5009607684f70a32144c271801d02d2130438b802504ee1a949a591b70122095c35640258ba61a74012416980be03b427b85190dde00740b482770ba6175c9ef856b08a614dc22f837684ef146400e8091083505a602f80ed09ee1c7416b85130d56093c13b86cb066a0db40b4425780be00741b0425380be094c28c8513076a3b6477c815b048e0e7c5be42538a320074129841b0e3242fa129c05f0a32093c98080771a51091e02f8b8c845b017c21541e186920dec1c341df84920d1c32a838704f61f2c28e8a5083bb017c17f41b980be4c3a09dc14f027a111408040bda4320dac05e94888227017c1b740ff883247aa074c8af052620ea066d0ed0285017e066838f01d2017c0a1922701d2033402f838f1b790336074805f019a0b2c07480cd00fe04ec02f40cd81d2489c08980cd01fe49c442340ff81fe0c840dc8326828707740ef81431bd9077e12b938483bb39dc12b8e96837303fc074805f063a0e346de416f86ca0f3429c40cd819a05bc0dc805f04a6198407f83ab0236105417a838d064906e6074835500bd05be066824702de033607f839101d2033418c8272819b03a402f802d188a077408d8437087e0334423416f81d2017c0dc816f03ba046c31b86a901da15dc39185130e1609ca0b7c0ff00be06e480c800101d2017c0ef816f0c1601fc2ee839b190e10b20efc05f050a0a0c61c8273079e30dc16a860281d303a40ef4135826a3b8a0efd4e300bd03a691b80e903be017c14481e1094a08b464b41e19902326c0f08ca8851348dc1ff81df871a03a209acedd0d023b92041c08329d5) (ReplayFast.packedGroup 6 0x238c24f8041078e14547a7803726c5019e471805f05a2005c24f8041022201b43058f510d5e1ad4a74824f00cd01c637f94d480bf127c8a7849f0082017c8e18037078e0c1202fcf4f003e003c00b802d27fa127c020811100be058412780671a5205ac2428bea80bf003c00b802d27fa127c0208181049e04f432c80b71d7e053a027c19d032a1ae2007c11f002e4ff424f80410a921544894804f001e017c0f886b30222199c44884611d7e4fa451780512042051400f808309ae04ac131816700e1017e007804102e5010e02f80428267017c099437b80be11220ddc05f0375082602f82088603017c180437980be1d1a033c05f00cd0dde02f873886e3017c1b8437580be10821b9c05f07710c5602f831486df017c3d1420180be0802125c05f04950d8e02f8d8a86c3017c22f435380be4d5a1a4c05f09190cee02f8a64866f017c6a2432f80be422a191c05f0e0d0c8602f88de863b017c46d430980be27aa12ac05f04a9096e02f825a8607017c58042ff80be2bfa17bc05f16fd0bc602f8b7485d3017c4bc42e580be2dea170c05f15ed0b7602f8b7685ab017c5c342d380be2e02167c05f17150afe02f8aa08577017c4bd42a580be2be2151c05f17110a2e02f8b988513017c5cd427580be2df2132c05f13e5098e02f830883eb017c5cf41ed80be0dca0f4c05f1551078e02f8a9e837b017c551419780be29da0b6c05f1301058e02f897c82a3017c4a1413780be260a085c05f1309040e02f837481ef017c5ce40b980be2aaa055c05f1729021e02f8b2a801f013c00b849f001e1ae2038c05f27fa127c02081811a5205b40b58708801f127c038800f0082152401a941f03e101c629b872a809f127c894811f27fa01042a485992132013c05c81030a6614dc21180870bc6113c01a941f02a2044490d807100be04440cb93fd06e602aa043c5990c0a021c2de84688157017c2cc811f27fa127c0cd819d00061b5c07b85b70156001c1694103893e1caa05cc5490082166405c86670cd6127c08883f3023e113c25c91292132021c0cd88910a72136436181368173127c00b888f0d69013e0c28102802f017c24f80170d36013c9fe86f502160dcc473914f0dae0dd43a280b901da164c35481630bc60df42b1416380be127c00b88e7229e1b5c1848dc5108d02e602f80ed0d36164c30c800b063207b422782750bc60c22027c49f002e3d442c9855d09c6456405c80771146178c0ce804e8173489c00b869b093e157427184630a6e0c948948f51003e4ff4032805f022201042a881e31a41013e42381ff04e5005e0278537093e44a40888041002e40848a783b5003e4ff42a880830172489c19240b980be1544020849f27fa005c810801f229e0ed4088912901060dd405c86d70e8902e602785370aa2010424f93fd002e408400f914f076a04448948083265a157426f85490172180c2b181e90cd60e4c70640b980be0dd499684e322b20c9c15f82ad037a007c1da81630ac60cc405c41bd8cd6383205cc05f076a113c2cf81ad00cd01c602f8327064a098c1ba404f893e1574271915909be44a40888041002e40848a783b5003e4ff42a892b908c6119434f83a900e2013c2cf84d70107017c1b981e304c9013e2a4804f0a72061c2b140718bde4b6c2e984d680db020c233401b80be0c0a00bc49f0082453c00d8017107e09dc0fb401b8ba63d4413b400b8c3205e4319800b003640f200bc49f229e010441f81bd04ee17640fa849f0d6e19ac017914f008220fc03b917d00e201b40889129002e113c05c832308a102e602f849f22524ff4020855106e6078c24f8e7f1aba02e47774277808217a212ec0250dad09663a4856a848b537c122425380be2bf2122c43f06a9081625a80451f1d060602f818083f31a24016404f809e06d6207801e82eb3ffc00f415f883e472400f4103a6d2361c2df80c78b32113a042c05f154d007e00f8b39156a0a240da8103010a00940af832b0672017c75c8ecb06da0c0a042c991020602145df81b5004a02645e44085836a00740208551003e091414481b527fa2ecc04e8a830f0e1fb43c180f90082151c5d4841908ea496c32880850e4e1f749e98bb8810b06d400e8bc92282467c582401f82ea021400f8289018e2f1c00e811117860a8c4c640c780be031c00f8289008208145d581f911ce04445d98993054a0b3a0fcc05f0082007c1028bab17961c1c00f81f8840b010406393fd1ff204445d9899105122ea4a1982ce818f031c0bac1030512096400f8bcd004a2f22081c0851789031e0638085003e0a240818bc7131a00745588a3d1785040e063801f0206094c00e912911ce11b455b805f003e00745da899305120d1411980af00f205d412787f306ea476a081c041018e152400f828905e62f344c88ba927fa1ccc7fc80d5176602bc47d8ab528662c14081841908ea0814371878522e60ec43db84eb23b60a9c82f825d064d094e02080c7003e0a245e5898f174e4ff47fc8bb313462acc54284750466444c3b580c0818f007c063836b1799031e00f80c70e662f32063c01f179a0a241298faf1791021655a8289010a2efc28380c724f62a22042c0c7051206d413b8085003a0a2c19a836b128a263c16e91bc851706d400e80c705120b7c13b808523d209740888945131e1b8c1c542778516)) (q (ReplayFast.packedGroup 6 0x4cc01880ad0cfa3f4c0a7813b0d6a04045478189039d0726074821504121fcc5ac81c9010d0826074821500be09041048b591e36203c3b9821b008e51541be421b80be08245ac8f1b101e1dcc12080e928aa0e12104c087047e086c5a0813304b2017c120944b0f8a215c5a58209092e051408886dd253225ca12cc34d04b108fe074823f070a0df40238215842a2bca11fc23f010e1214032850b01d22d649c48807052a0e7c5a8851305ce056214ac08705ce0b6a11fc087043612140328a9911e2096210dc0e9003a2d8a10ac21b047e021a074c087052a08fc0748295010e085451e8a74852b03a4579821b810e086c12cc11112e5095e0468089052a527a10ac0e9010e2bc410d8215022225c210ac08701d208fc57840e996be03a404382f3281e25ca0e4d1cd101e1dcc1af809081d3021c12b827f022202545ac80e903920854122823d16be0bcc12c876f0f9204cc1c44259810e095c5fd819d07d62d2c23e87710186279402e83ad0369085604880e88393095c0888b5904fe0254043805f04923f2a074cb4104ae3fdc12b81b702222d64043850704fe025407493890392017c244880f0ee61dc440187e904b208545a59115077e279437e831f08a5085612b87310e5e14dc13f8095010e1dc40db811116b20854227831f13c9085610a92b9138a0f1c1198bfa84b31944336825907aa0c7c4f041c984ae021c12481c887d7051490e4257810e095c5ac8b6302d6017c9908b5e87d31e6c264425796be2d8c179825715310e8604183790ab90aa637d854d0741072614b873b03920db408882a916b108d611a8655068e1d0485b87290472298434b86950dd2160c314904a87c7107c12f43dd80660eda1edc04100bd0ee62e6837d0bf2123c8e692cd00bd01d602584f900ea0ee21ebc05f07520a2a11dc01d04750f4e1f081cc8503175c02f421b96b20a0406b821b026601b45b1802516be1b8c444853d070302445a0428196b2086c1c083d305022a621e9c02516bd0e065ac90d116c50dae0488004865b009402f42d98f921dbc062428b878e05141e540558486015213dc24f00bd08fe16f80d7281908860a284688437017c2498249043606fa0d9c37d016f0e140a2801e80bf02dc58f827b00be304c145838118420b9c0d98b5d06ce502c56d834704ae39fc75e8c1d05f6096a0d9c28b05ce017c61080b7163e42c4195872d067a307483d8eb905f6287a05bc05f051609ec6098c2100db0d0c37582d90a0e4344204806d2479017e1c080b706da2c7c1b5805f16b902de14581b3047a02dc1038b5d065a39da0d9c27b182606cc244809117c906ce05b8b5d0366502c14541b3851609ec609911b101e1f3411f40e9847a0c5a02fc27b0516017c60940b78e660e047fb8381163e52240d98f490ca20a2c16f80d704f6304c283940b15b60f9419f87c501d2294c3d580b7044109ee088838084bf051423241ef88ea09ea0edc1db03dd03ce079825e879f13bc920400b8246002a1cccff90731063e313818e86e70dcc11d4315806e0c52097c12f03d50ede1e983b6879b0f4c303401f8826007a1e5c40b003d0f26206801e875f0ebc00f43c7893a007a1e1c3fb003d0eee1fe801e874f0e9c00f43b987e2007a1dac3ef003d0ec61f6801e875b17ec00f43a98bee007a1d2c3ad003d0e8e201801e8737101c00f439387f2007a1c8c405003d0e3e288801e871b0f2c00f438b8792007a1c2c519003d0e0614589b905ce505a194c06300f1037e1948d288193037c064437d8bfa007a1bdc4a7003d0de6250801e86ef153437c84f883a70acca0241bb9bbe0a3c6c940458bfe13a40228c65174a119400f8377047a074c0dd8c8c86ef14d46388c7307b61b9a1b7c533040a11021aec3c30001083e207801f06ba0dbc1078cfe86df0f6c1f18cfc86bb103c00f8e871a020f7474142b5887252420ebc00107d6103c00f8cef03ae0ad2194cf0307c23be218ac43b1f550c167878d2f07c23bf2158c001060a0ac41ee8df503ae3952158c2b100010c16310800086030cc4000425184a24d3a168c49b003d0a9e2858425098505668c58f0081d30584609403b807603a40ac427da58a3e543b8427982d243cc17f41d1805a185430b856f0ace0744622853884ef34ac1ee8efa847708ec1ba8314847709f411d8314843b1cf400f4217998635841f08d64841f3a041f08e868403489c1aa41cf843a085c70541cd8822007a0e1c52f039d0676251801e832b3d4400f418184920dea0b9c1730d221a0c73941739cda1a1476b416d98aa00b41dd860280d701ac00f416781c6153c1b3832882c3427488d4145878e007a09ec5ed039a070c6f540b1848a175a042d495003d020e28a801e80ef471c00f406d81ae200c40387b320ea0a9c13c8a3880bf0b7c107400f801e010e84c801e802f010c758400f87a6003c168806d11ce0a22007c05f001e005c0168277049e01da036c1110082154413a8067876604da02fd3fd093e01042a4805f05a2238c033806d11ce04440418085003e14240328d2906ee12141bc83d709660ba40f185450dc20354058893282330c2c17e4085803e080404280f702da019404d835d184e32fc68e88911239020e041806d003e017c168849f00820c04693408380da238c02f82d1093e0104829801f04ea0c041b7811880db) (ReplayFast.packedGroup 6 0x13ac29a8ca719461d3c3408679195500f60888123015e017c054803d0032377405681571ab902b608883730692114c0038376807b00f47a493ad069102a602f867920a201c605781571ad100960128191002e0ec403880a903ba1bcc104814101c6056a054c071004a005c1e18393004e461411681bb017501c600b802503220e94013826304e63e5c42340258322005c1d383a5096a0f0c1d883bb0726009c038802501da006c00380a9049e06ac93482af034902a6256854b03a613e437b86d51d6100960c880ed00e20224013801707260eec1d883c3016a0e941d783a7096a02a4012884f04090096256824f004a00b40d592d7033902a604480a9095a02b4127941c8153022407680510a96050438884ca80a3154c02840718112064400b83a7075e12d405a83c307620eec1c98027035a06c43f781e7049e12b42a58071042215bc427861b00a60ae48da80a902a603740f29278842302240c88017075e0e9425a83b1072608162bb81d680e3005c0c883a70776009c1e181b1049e12b42a581ad01120ebc25a83b1072601c422b8053057214e405480dd0ff649e41628d8080e3005c0c883a70776009c1e181b1049e12b42a587ef035a02241c983b1074a0ebc25a884f02b6154c05080a50b8e0b24240807083fb0b1c0d641f7805a0c6417e4191862a009c0c841e583ca06b416287fa83cb0acc3fd41db82d2091c0f282fe816b02d41de41858c2644aa05ac017016a0f1c21c859d096a152c7ce40b5806e0ad425a801707260ec421c84ad006e0ad404493d70afe03b40eb403d9de23bd43408ef2802f02d401381850122080c0ed803d03ee00dc096856d0ba6168401684cb272a3ac400b815b09ce0c642cb810c83ef076c0c28027025a159c2e982fc83b706141278027007a04b42d08847272a098a0c8c5a10075061605a843b02ed02d605a85a1025b00dc1b540b5a3f200f601b8091076d00e6146805e804f1e6c01c85a5040a047c04891b1000a0e3c0fb81f10112009c1d680430d7206741d883c70412056c09680a524da0f7c8e74027830a009c02f808903e207ac0fb809123621694102811f0322028c256840124be152c01e823703fa38dc6a68e7f0422386c29c85c524da186c20a8749277d028e12c829c807b0614013805f03ee024401e80a3047609649638f0681471a3c3488f031aca4b1c03dc0b51a5900f60c2805f03e207ac0fb80911d2e38dc6a6825900f63a3498892c7095a1e9c68284430ed200f405180fb02b50616013805f03e207dc2d28039012200148d88185003a076c16882428477359c05a8d2e83b70e3c2ae4185812246c42d28039000a0e3c0c292c70ab906162a4802703e207dc04891b10b4a00e4002838f040a047c0c280870476007c0a2812c830b08142d28039012246c400281f703e2017c01382d10a92064409691cf24d900fe76e868f1ced009e2d28039012200143cd8155030a0f0c7238ce3004e017c0f881eb03ee000412c8d291c563a347838e5d1d8200fc0ed80b51dde0d846b142598916124c5f04253994232043458cac848719e40c842098a9e082211fc3c700bd08ee100801f010e114c0a283ce84371144008421586f6017a104c54902b5081e0a29116816f0ea41e380b683970df40e64125839606d2091c125024651e40088313040e0c3c1868e3a840f04940919479002216cc18941ff80363b02028c0510151075e052815a838b0104048417382e63b8a007c00f00bd064e33f825a82f3157414f808282df05dc2568385028a0292020c179020e01048948207001a071432082ca8083041c0bc816f0326010402f82cb028e07141d0849106b501062a482550082211c165819f0342292c35086ab03ad064e0c9825482df041c0bc864102de18c416541f3805e5324009809682df010472886230595041e0bc810703fe081c0f982cb087a10dca1b816e840f095401d81938326061a0ffc10702f209540f982cb274223443558631108e4f5c0cf83bd03ad07ce12a8193006a18240c3c1150001046e0e08252820f05e412a80ed020e046c01a8609056d046e16581f3007646b42cd81ff0c2a185c0b7410784aa05e408d818702f209542f386f1040e0b2c21e8661087e075c34f81891c1a041a103c6110237046c2d182b6823717cc165843d087e046c0cf81d6830f05e410385350a621844165864d030e15f2103c17902b6153c30883651fa60b2a0ebc1d7056206d2100c38b003d073e33f82068397124406f41c986620a8a0bcc07f02f2159c3088200833b0644358805e82c3139c27a83ca829f121424782dc82770e34025801e82670eb402f41018ab6282a074c3690021021e13386b300bd00c61d4805e80230044018806313c90046008803113c90046043824302020bbc09981af16b203a410a804d0de625cc5a8854f0022034c071814108fa05145a5413396b203a4099805f004a2d8a099c507010e0bbc24983970b56034c06a94468203021c12182ef02020e1c074912908da0b62080c0e9022208ea069c50704860bbc88d8161100e203c19a90750ee64b148bf87708023090c177848f239a23040b0880f01a60cd43b98011021900c6018823f070100c611f80e9041200945a08209048a03a410a85f905f61bcc0e48385033a0a2c82783cb011606d427484ef07160e347f681cb277e))) (q (q (ReplayFast.packedGroup 6 0x32c4cd800d05ce03bc10a8065001a032c0b5846d0222036428781590f8e1fac70f91bf0ca2043c19580e9137d043e0b5811107060cd49d6895481b303bc06c80cb001a05ac10a8111127626bc105825d0d9a099c77340ef819604444b2821500ca0034065822705be035c3ba82bd0fd20e741cf8e1f268204444a540d9819600340b582150222007406c828d12ce089c3ba87e91c3e255206cc215022200340b5801d00ca003c65e80af099e330a065c00d05320852006c00b042a0444007800d05d20bc41e0850b149e08341ec82d705ca173400e82f702ca0364170400d842a044400780cb0576035400682d30a7e0e7c06882a6801b003c065855102220aec1d982d50a2e003400b84c88197085408880cb0eaa387c0a840cb842a1fc43b980bd00ca468205ec111026d02c602e80b68123025410f408b801600dc1db80050b4247e2026c00b03e501161058bea807b144c1f44039870a0f5a01ac00b17c100be498813680170244020802f07b600f4005823d02d211f4247804d0545002e122800b006a00e41079165005e09140058035007a0f6c022803917ea11e40b0820f00ba0f6c0b4817502b6300c0868335055500e601a8245001600e4026c0350099011601a803d091e0114026c41f028a190c1bf4045807a123c23e8035048a002c107805d05460b9c026817517dd00f6022803d006a153c639808b0b8202c41284045805e02f201ec229047a07a2017c035001600bc120803d031e3a5a01ec02f006a002c2e48086805f489c6de80350482002c21f820f005e10dc175826f038601147f6400b812200f40058035048a1d9c323816d0342095201ec00b007a0a040918647067500f60488593001600d412082d905ea032c17582cb007a03bc12a8253023e31fc1a940ef8342066c6de403d8b26002c01a803d06b60e82047c2ef00c63432005c08f001604cc07784930122043c00040ef81de223c1b3413381de023c01a83a122520c9c0d1817881df023c0058091006a090408f80ef0741047e12080351cee3a34249810e816348dc23b408f8016023c08f808f006a02c419d828101160c7c2ff835d0266222a08fc03502a602442e482cc811f048c44783490121002e047800b017b0f6c0ad400b811e002c048888f02460d52005c08f017a00d40b9811f03ca02c4140815f001617fc1ae411f817a05cc08f808f006a0d7c2cc820506de2f9a0b9c08f067605cc1ab809082e7023c19d803502a502f60768173017a153c0478035038a02440a980cd03fa10dc44581b1048505ce2cc8595108d02f604781ed017a16640668090817b07b40f285b903b202f482382cd0121023e0488369092211fc01a808f05ea073c0e485c902e5072601a81d10bde0f8c0e441d1806a057c0e4408f811e01040fc408f8082164c17582d9040a0ad421b843f092200d4047821b062a074427081c3063617fc27483c886d300d40488241039e31d4639836908ee094408f859905960b641a942f58b260bd21b4c07f0122090401a81cf18e631d42e04367806a3b6401a8ec1006a0a0c6fd4035806a02421b2c37d071a0732008cddd002105de33f925e82df19fc0b7405f8cfe05da022c67f0089010e021805e816f02dc02f43618cfe12b21afcffd00bd0d6e33f8dc6864f19fc1e640b18162017a145c28b00bd0c2e193801082cf059c008410f8616043a09ec30b02790d4e2c58010809f013c02f417f82fe00421a6c30b2881097612e805e86370c6c00840bd817a00421a4c30b09b90cee1e2805e825f0c2c09742f58cfe0bd2006c00d00bd052633f814880e70c2c03943258cfe0f3a0b5c16b00bd0986130801081930324008431f861618e218cc30b0da509be33f826e862b0c940084313861618ea0a3c67f028d0bf6185837085d719fc1d542dd8616164216dc05f06160c7a16cc67f0cc1015e33f8056824f19fc09342cb8cfe194a075c67f01d502ce33f80b2859319fc1a942c7a492017a162d21900210b06324805e85730bac02f42b786160d2215ac67f0c7d0ace1858d5e85630c2c6f542afa94e004214fc30b25b50a761fb805e852b158c02f41a78616069a146c7f300bd099e185944684b75224008424f8cfe5142121c4d9002108ee33f93c0845b19fc95e42238cfe4e8210fd0fb00210846185883284173fe40084205882a00420fec63700bd07b6351805e83cb1a6c02f41d38cda017a0ddc5f900bd06c62f1805e835b19fc33b41ab8cfe19ca0c8c67f0ce9054e35a805e82471aa402f4113861607b2081c30b0b6103ce1b3801081cb0c2c08940dd8a9a4d4205ac1151dcd012602490f9299100d602080b501ba00d405ac3d100fe02d206ec22304160b3205ac0f307a102b67428d0507c23a4a054d177002100f638c855c8073161c74940198d6e00e200bc017004a0dec02f82d1078602a401e84b5194e328c18a8681003232aa01ec0a9007a0094088801705a20dec2a483c307620eec1c98027015a02d4089833b0732087c27c81fd04b502d60128027002e0e4c1dd83b1078615241bc837b05a2044401e80a9015a007439991310ace15d44af8314815b02bc33c8103033a087c160825b035a1fbc07282c7034902a600b802506f60de42a480a90b3a3e7201ec017004a0b441bd83790a920f0c1d88393007a4b0c1de40a9896a0ef201ec05f007a) (ReplayFast.packedGroup 6 0x14f401882ed22d223041c780290992473c1ce84170a7100c60018288804b000c0068168802b0e3c06c400f800600340b485070006010c2ab800f002a0194403907522760bfa00ac00d02b6003c00a803300ca000c0218025197a00c2019c0650006018411481e8804b003c032800300860094018cd331a320a1c1498dc2804b00ec0078025058e038c094812b0332532415c80a7043e043419a80b5001601940068003029e141c0218557100e41d43f083371126136c38187f501ed0096005800f00ca0034001814f040634a401880251c56060c0c688468063002c032800d0006053c0268d28804b002c006800f0406055400a82970006053c28380430aae201c3f088030fd209ec74680251c3e01f2012c06500060afc07385af21990056005800304e9003e00580030042003c0188025000600cc04a827f032e027c15281d3002900ce28380030086155c012800f101e1dcc019820b0df606dc1b6827f1fee452c15c813d0e6203340438257119e0b6c05f8dc913a500ce00182ff0063009401986ef070a00c438d4033801600cc14b801b108d00ce14b8003001a49b40ed40258006009445c8247071e132a012c025009200e429785330016000c13a81e90512162410983850062413c379813705460a2c17d80e3016e00cc03a40398016000c006803904ea0a2424483850996076a01cc6e10a0e000c0218557100e1f9c40187b303d20bfc0e0821301ae0b8c1ac90f121a6036c44085850b5900960128727007a01bc2a5825f00722bac052c00b000609d4144937f048d00e6005852b0a0e000c02185571006365404a942d0e4e003405b803900ba00cc024872d04ea04dc2448261011f0cbc13c403d847e01ba012c08f0006010c11f802508da141c2ab8803007a0122047c00b000609d42448f0b1db20a4c6d040879db20ac4223406f80de01f600182a280df01240018043085207a2024c00303e900f60dc908105450096005800305ee0bc421481e28043122413a4015847e0882001c0490006008400680ed05ce056c03e803d235a00540ee82ad00090056005800d0006008402482e706560cc403e803d235a30fc01288a902b602340b392bb04d2040400a806f011d01f613181151b264fc49e6404985ce000c01080491d7202ec13182ad007a46b2024c00d02b603b4173800300423ae405d800504c5000e024800d02b603b4180802100fa021c001804fa46e49c48d64003801600841808209009200340ad80ed011a01f413d80872772475c25a80a5025607ac9cc91cf02fe1fec898832b0b2e013c00140a5a35a0b047cb4087801649b401d407d8112023413d84b50a2606ec61f939511520a7436880a5025a0e2c0d48295010d01261808021002e0124036c38f09910126180801708da0b9c0108c3f099a1b1c03682330092230426d80f515bd01b6032800d05ce03143b6876f0fce41d44049091239a45a460b4049801a2b52010c06d0162008403e80d1181e01244d640d1801601b403e80210162141c08e85571006365408f80f104da2b7c571893b09aa03440ab40f180da01f401080b1023e26ec4df89531276084c06889a480fb002c010806d0a0e04742ab88031b2a266c1368abe8043002c0588021013a2f6c03e806c8043002c058806d0a0e04742ab880f0f9a00846078acd05ce1c92010c021023e02c4611806d01e22b7a010c06d0912034c0588021144603c44e94021804201b40dd82fb12760e14817904e8043002c058806d0042047c5908b0d162a2c8c49d80d116220be454340d18016141c08e8557100e41d405b805d07cd02c608f802101620cb459040b1801601b4283811d0aae200c3f4811f065a2fa4244800f01622ff40e9914a816309fc04a925b0ca2452a036c11f001a305c196800d18362b54424811f001a305c0108b1b00da286c17d8c0315aa0d1c4da82e703aa03440798d8e80db00346018ad5068e08cc03182aa80430034099806d180614041968c1b15aa002c1a1800d17c2035c16f802104662fd48e080b114a501b600581330a0e04742ab880720ea0cb4902806d180d04ce005811f001a305c711811d0aae203c3e6854315bd048e157815a823f047c005850d023a155c40787cd024622e458a85431599048e005800f01da0c0408f811d1172048c5ed80f309122b341198256823f002c006811e8247002c195811d11722cd419c8acc823f4f645f040cd8016010406681fb0599043e2748c2b193e0f4c65140ef8112029425d817a80fb03c455f406b870a01ac1c68365004a007a002c00b0de6153c07181410a2612d40868c3f272a01f47f285a1006e0014103802281b3002c0e3872f12bd032e0058abe813b002c5f540498b122b32021c00b0a7a09d2007c15b001b032c06c809d001a0444007804308f2019469480491ac5036600581111336002c0658475001a0444007804300ca453c694804907ba358c12683068197002c0068111001e032c4ca8077090a01948a78d29133e0f749d240cb801a44a40078bfd0016003c2a883b301b20bc2006c0cb0222003c4d2800d019605ac00780ef003a043c1468b1305be212c563410f81de0074006816b0196035410a850b08da003c50a8acf04f903be065855101de0ecc0078bfc81df002c065800d02d604440078bd7132a00745e980d9947a2ae2065c00b0222)) (q (ReplayFast.packedGroup 6 0x498c03f80110a92006c26984f9028a05aa008c0030dae00342ca91d7031a0e3c02a819b24c6013c016807f0db2225c0a48127076a075a006c0030022013c0068641020e050a006c0030dae013c008800d0032028c0cf81250b423e5c8e781930029006602f801700d9005605181e718660c2a008c0030a9203b436b801b1b0612d428784c924c61afc35d86bd0116020404b802509a604ec0d2400d84c6000e00880fb0e2a004400c800309821c5c30680fd0082005400e800d005604d2006c117001900ae0ae828f1bfa381405f8e02800703b438a8717187e1b440208017025a003c10080031942125200cc011033e05b200ac0290249004638a8011028e166c0788019002e166c1a780b680231c5401581430022005c00a40118e2a004400ad1290145004638b87150e2200ac016819d02e2004400a802f00de00740c7402f811a03b438887170e2a00bc016807f033a152c22c804b29920b440eb402f98fe328c05d8ca6802b30fc08b4011811a01fc0ce80ed002a0044059817700a23da408b4011802a043c0ce802f039a00440a2801d02fd00be0568305042e02ec03d402b8c82009c38a85410e2e0674264811721ae0d3c017803f005602b405d8eaf1b4500ae38a819d0e2e00aa017c7151d2e3c3c0498f07005e537c00b402f8e2a15040ce871709920d3c1828117005707340a28074802b083c00a81b5012602bc13b402980be0042012c017006e025a00ac0df036900460c78017028a0872003c011000e034400781bf067e032a008c0350072004400380d11e860272008c0070682034400e81e1005d001e00a8025002200cc01a8507001e156440787cd100e41d4379804500be063c0a2854b05ce4dcc00b80290162001c0a04029870a0f9c015805d039602d2008c025002a00a4019400380d2000a005c00b0021028e00580a3000505de0058177000500fe01f80028327002c12c8002832308d4001416f8006002c0b7405f8016017c00140978016025a0c7c00300160d8207fc0ff000505e60bc8002824b0494001418d86b6000a0c1c29b000504d609a800282bb057400141498006002c0a441818302000a0bfc325000505ee1358002828f002c0a3800282eb09c400141738432000a02bc0570005049e093800282db064c00140eb81d6000a059c0b3000505ae005913082cf000c00582c882cb432c0014161a0a2000a0afcfcb000505664e0800282ab11340014105820a000a0a9d4bb00050546005824f0005053e530800282672cfc0014131872a000a095c87d000504a6001800b0475047e3b28002823b4fd400141158456000a080c003001608b207ec00b058503ee0058223000503de386800281eb2a7400140f18006002c96e40e794be000a06dd2d1000503662e8800281af173c00140d39e36000a068c2490005033e32a8002819b18b400140bf8d02000a05dc68f000502de0058fc5000502d60058a0a8163002c5ed40af8d22000a052c4730005024e34980028123121c001407d8916000a03bc493000501d60d6800280df06ac00140559f86000a026c491000501260058274808b002c47940438cae000a01ec231000500ee11b80028053002c55f802900730444005899a8053000c124800f01f6026c1a2807900ca0b44057802906fa04c2014c00303264aca012c00b17d20094088800300160924014899b0c3a2f4402240298016257451e8a7a804b002c5868003001600bc1798be120722afc11c833900890056005800f004a00a45f5801500662fa4005800302b609fc1b6914b05e614345f0839704160a7c223403380162c3200ac025005e002c0888014805f002c5f44029801600940148be90006092411c861d0222002c4a340298006002c0128029161608e453d40298196002c001800f02b60d1c11c8eef17be432c07940258016009427184fb0a2e0e142898bdb0052002c019802f14f500ce001800b00ca056c124803300720a840188bce8073002c001824915762ae44e08093012100ce0058003001e056c1248033157615644e08803012a40c410f8469067a033a019c00304920d1c15540318006432c04889c08053000c012838500ca145c0ad82490016000c5868beb17c2437413f40258016000c012824900522c344cd8beb04fe044404a8fcb17c100be005800303be2c22014c00b004a003c586899b02222f840698a0b008e0ee455f40258016000c00780fb02b600745f5844d00aa2f54505802111e22afa010c05d00ca06ca00ac99b147a2afa007c0030016124c2458be1000612442368076801b0644001c00d0006056a002c02f03d1000e00580250a0e003c3638003001a00540218557100a1f0c002901d04ea0cbc123848904f2017403280b7187e46641514005802a0cb400181f5004a003c363901d0006091c005801501c603b401086f3065a055401285070006010c2ab88070fc2200c81887010a9e00140a0833501e60efc293872d037209d418e832103d21cfc0a284890cba196c37280fc8043002c0128507000600540218557101e1dcc401903104ea04fc244806323c60bfc19681f503d208bc0618095043e290426d8902802b002c00180250042002c05280250a0e003c36380032236201c3f3802904960b943b091690a420bdc460801505c100a6012911b100e1f9c40287c3014a12d42a7800f0d8e) (q (ReplayFast.packedGroup 6 0x2c0ab80c30ed636543f4803300422692001c00900ba000c00d800f00022b14088815712a6241403c81750ca2058407480048013000c2a88009002a007456f800700250056001800900022b145718029002704444a94009800200240b080db00e2002e08880028013000c0888003003a006c0418551002600040ab8015003e001c4d280430042008c3f885cd0f9a005c00484e9066a00ac0054015800226ec5fe803322e20082001c001031e005400c82250005001601280048033000400a801b031e3a32009c019028e004c771401580ee00545fa4005a2420012019c26d000900c60d78004805f05cc002402da4d60012015c2b3000900a60aa8004804f053c0024025a8660012003c3b3000d008e07b8006804303d4003401f85e6001200dc0d1000900660668006802b0294003401386620012008c2e7000900261c380048003004c168815b000e00140008013002a034416880191cee02340a48009028a004400b84fb0036007c04a8597062e0d34064401b80360d8c735401f800a00040688015011205240468553021a39dc19580f28023004c00c80150722004200cc005002a02240008149011a154c004801301a20b44014805d003231fc0b786f3000e0014068806115aa2c6c0c18c1a803300141c280d1028a31fc06e4015800e001400080d1028e033474b40018026007c00380050012004c06882d1028a11b400083850082023401481f103ce01740b6806b031236ac03080c5121e244456a876b0ede1dcc07790310f9220f4377819118350006002800700260b440688015071e03b4000810703e2009478c803f101e0cd43e68a7f070d005600982d1020e00460048145002e0174002800700260b44068806100320092004c01307860e8c0048011002a132436b8186802300cc004c009011201fc1bf400982920044009839b028a008c00480e1014e028402d889f00560084013402b800a0514009839b0022029c070805b01a2152c63f8056804f052400880a1005a29f41394023800a008c180808c804700440a4801308da051416885cd0746009c04a854b012e008c2a980a101de12ec3fd85bb109e1b040a880c703ed009e002800701a203043d7876f0ee62b543e4883d01ce0f940958c1b163602341544025800e300c9bf8c16804306140a8401f85a2056a009c007000a01f40688002802306540ad4003800a3b64746833103e237ec14182911d82000c7854005803e00c401c800702d200440ad853d000a05b403e82250062007c0fa81e901a6200c3f480ff054600840ac809504fe023a008c00702d214f4002816d008201f4018801f004a01740c4819f03ea004461d808e8023001c048853d006a07a44288136800b00dc018801d02d2001c01580910062007400280130c4e07a401d811f0546141c0bd80610b9a0042009c007002600ac018801d029200d40f4803b007e0db40af8095013e009c03082a3023201cc03281452255009e00380910062009c61f81da8057001c01a8147062604540f4402580be0df40144013831600c2002c007004a00d40098004804b00c401a80250026044c00e816301d60c240de83350136001c03e832880270094009801f06da00ac08880aa8057001c009818100fa038c01886f30aa200ac63f802e804b001c01a8031003e0114023801d017209941ba810b007a035407c811d059e01f401282d11cf1011e0ad8045822205a4003801301c6043404a81810f5d00fe00380910a7a095a009c047000e00d4018801301ca0bf4081801d00fa060401f8e1718b60424017403f808a00d4108814d025200b2009c045006a00c400f803f024208440a6814b00a600b42b280090026060402480a101720dd416e403f830200c401f86ef006a384c70a82b7061e0c347048e0f027a0c6408640498dde0402022c045008f0bfc0f48139027d01160c08035025e01640d38310807f00d400f80b904ca040c181803d0696385201cc01d03e900de00f81f4806b007c0fa8031006a00740b44035803e07d42a88123006100ce1be816c80630a240198099006100ce0038289076600c614480bd026e001c018801f00fa07d401a8037058a096c0548671016600ca01bc0070062007c0fa803505fe01f40b4853d0aaa200c3d981e906963c9a01ac00700fa082c8a5836d04fe19bc22e80868063001c01a80310aa2019c1444035822200c601881688067046c0ff4031800e0a8c78c88030fd203fc0f4402f80be02140c7402b82da0604746401f8056007c006c065000e017c03e8d291b42001c02f807d1db20a14574800d1d81007e00f802b02d2001c015815b027e07a445d806300620bfa00fc00700fa00ac0178001063a0c840b482890a0e4a3c4018809206220dc0f480cf02ca039c098915301ae03642388332802f007c00b81cc806300ec018402f800e00ac0b4853d00fa0e141be804705fe04cc0f4402b805e01740888137005607a2017c02f0512145c01980650aba00dc00b8034806f051c0b38d2e806b001c692839f187e091a019c00702f20b4405e80d5054607bc0f4402f800e04441918136800f001c024402b801e054a012c0f906a20412008c05d00520082006c1991979000e0068595000600440d091d700a900560d0816c8023052400685950006013c36b91d7112e4ee436c91cf00aa06340cd838f005a) (ReplayFast.packedGroup 2 0xa000c0098001000a000c032801b0aa2001c56f801d15c60044018400380060444002c00d0001000e0ad803b0002013403280c50002142c3b5876d0ede365481887e120ea1f24019802f137600744df802702fa00b2000c001001e006c004805d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32136 : (runProg 6 (evenMask 217) (s32136,get4 s32136 0) p32136).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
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
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  intro h8 h12 h16 h26 h62 h64 h70 h76 h78 h80 h87 h90 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u77 := (R u80 (R u78 (R u70 Z699 70) 78) 80)
  have u74 := (R u80 (R u78 (R u70 Z708 70) 78) 80)
  have u94 := (R u80 (R u78 (R u70 Z711 70) 78) 80)
  have u110 := (R u80 (R u78 (R u70 Z712 70) 78) 80)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32136 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1152,(R (R Z5388 u62 62) u126 126),Z1152,Z1152⟩,⟨Z1879,Z5854,Z1879,Z1879⟩,⟨Z2676,Z7484,Z2676,Z2676⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4296,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u26 Z1317 26),(R Z5527 u87 87),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2060,(R (R Z6492 u64 64) u128 128),Z2060,Z2060⟩,⟨Z2841,Z7667,Z2841,Z2841⟩⟩,⟨⟨(R Z748 u16 16),Z4684,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1461 u90 90),Z5671,(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u43 (R u12 Z2246 12) 43),Z6824,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z3052,Z7834,Z3052,Z3052⟩⟩,⟨⟨Z1017,Z5274,Z1017,Z1017⟩,⟨(R Z1647 u64 64),Z5768,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨Z2522,(R (R Z7206 u74 74) u94 94),Z2522,Z2522⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3800,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1172,(R (R Z5415 u62 62) u126 126),Z1172,Z1172⟩,⟨(R u109 Z1924 109),(R (R Z5871 u62 62) u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2725 113),Z7526,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z320,(R Z4408 u87 87),Z320,Z320⟩,⟨Z1377,(R Z5544 u87 87),Z1377,Z1377⟩,⟨Z2086,(R (R Z6672 u64 64) u128 128),Z2086,Z2086⟩,⟨Z2872,(R (R Z7696 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4724 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1513 u77 77) u94 94),(R (R Z5705 u62 62) u126 126),(R (R Z1513 u77 77) u94 94),(R (R Z1513 u77 77) u94 94)⟩,⟨(R u45 Z2306 45),(R (R Z6862 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3102⟩,⟨⟨Z1033,Z5293,Z1033,Z1033⟩,⟨Z1754,Z5789,Z1754,Z1754⟩,⟨(R u113 Z2556 113),(R (R (R Z7282 u64 64) u74 74) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3858,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u8 Z1217 8),Z5459,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R Z1990 u110 110),(R Z6218 u74 74),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2776,(R (R Z7596 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R (R u8 (R Z377 u6 6) 8) u16 16),Z4516,(R (R u8 (R Z377 u6 6) 8) u16 16),(R (R u8 (R Z377 u6 6) 8) u16 16)⟩,⟨Z1398,(R Z5567 u87 87),Z1398,Z1398⟩,⟨Z2176,Z6746,Z2176,Z2176⟩,⟨(R u113 Z2934 113),(R (R Z7758 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z959,(R Z5224 u87 87),Z959,Z959⟩,⟨Z1578,(R (R Z5730 u62 62) u126 126),Z1578,Z1578⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7098 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3235 u64 64)⟩,⟨⟨Z1077,(R Z5313 u87 87),Z1077,Z1077⟩,⟨(R u43 Z1789 43),Z5810,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2612 113),(R (R Z7422 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3601⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z4196,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1292,Z5495,Z1292,Z1292⟩,⟨Z2041,(R Z6414 u94 94),Z2041,Z2041⟩,⟨Z2809,Z7627,Z2809,Z2809⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4584 u62 62) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1420,(R Z5585 u87 87),Z1420,Z1420⟩,⟨(R u107 Z2227 107),Z6798,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u43 Z3005 43),(R Z7792 u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z995,Z5252,Z995,Z995⟩,⟨Z1602,Z5751,Z1602,Z1602⟩,⟨(R u49 Z2495 49),(R (R Z7157 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3327⟩,⟨⟨Z1110,Z5366,Z1110,Z1110⟩,⟨Z1853,(R (R Z5830 u62 62) u126 126),Z1853,Z1853⟩,⟨Z2659,(R Z7453 u94 94),Z2659,Z2659⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3761,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1156,Z5394,Z1156,Z1156⟩,⟨Z1883,(R (R Z5858 u62 62) u126 126),Z1883,Z1883⟩,⟨Z2680,Z7489,Z2680,Z2680⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z4324,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u26 Z1321 26),(R Z5531 u87 87),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u8 Z2064 8),(R (R Z6566 u64 64) u128 128),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2847,Z7674,Z2847,Z2847⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4688 u62 62) u126 126),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R (R Z1465 u76 76) u90 90),Z5682,(R (R Z1465 u76 76) u90 90),(R (R Z1465 u76 76) u90 90)⟩,⟨(R u43 Z2250 43),(R (R Z6838 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3075 u64 64),(R (R Z7841 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z1021,Z5278,Z1021,Z1021⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z5772 u62 62) u126 126),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),(R Z7245 u74 74),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3816,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u8 Z1204 8),(R Z5421 u87 87),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1943,Z6014,Z1943,Z1943⟩,⟨Z2737,(R (R Z7545 u64 64) u128 128),Z2737,Z2737⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R Z4418 u87 87),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1384,(R (R (R Z5549 u62 62) u87 87) u126 126),Z1384,Z1384⟩,⟨(R Z2097 u72 72),(R (R Z6700 u64 64) u128 128),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2879,(R (R (R Z7704 u64 64) u94 94) u128 128),Z2879,Z2879⟩⟩,⟨⟨Z921,Z5203,Z921,Z921⟩,⟨(R Z1518 u77 77),Z5714,(R Z1518 u77 77),(R Z1518 u77 77)⟩,⟨(R u45 Z2310 45),(R (R Z6873 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u45 Z3117 45)⟩,⟨⟨Z1037,Z5298,Z1037,Z1037⟩,⟨Z1769,(R (R Z5794 u62 62) u126 126),Z1769,Z1769⟩,⟨Z2575,(R (R (R Z7292 u64 64) u74 74) u128 128),Z2575,Z2575⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3862,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u8 Z1221 8),(R (R Z5471 u62 62) u126 126),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2017,Z6304,Z2017,Z2017⟩,⟨Z2783,(R Z7601 u94 94),Z2783,Z2783⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),(R (R Z4546 u62 62) u126 126),(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨Z1404,(R Z5572 u87 87),Z1404,Z1404⟩,⟨(R (R Z2203 u74 74) u110 110),(R (R Z6755 u74 74) u94 94),(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,⟨(R u26 Z2950 26),(R Z7774 u94 94),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨Z982,(R Z5228 u87 87),Z982,Z982⟩,⟨Z1582,Z5734,Z1582,Z1582⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7109 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3252⟩,⟨⟨(R Z1091 u87 87),(R Z5331 u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u107 Z1818 107),(R (R Z5814 u62 62) u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2617 113),Z7430,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4220,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1304 u90 90),Z5502,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2047,(R Z6458 u94 94),Z2047,Z2047⟩,⟨Z2818,Z7647,Z2818,Z2818⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4614 u62 62) u126 126),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u26 Z1426 26),Z5656,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u107 Z2232 107),(R Z6809 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3016 43),Z7797,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z999,Z5258,Z999,Z999⟩,⟨Z1611,Z5755,Z1611,Z1611⟩,⟨(R u113 Z2508 113),(R (R Z7171 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3388⟩,⟨⟨Z1125,Z5374,Z1125,Z1125⟩,⟨Z1862,(R (R Z5835 u62 62) u126 126),Z1862,Z1862⟩,⟨Z2664,(R Z7458 u94 94),Z2664,Z2664⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3765,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1160,Z5400,Z1160,Z1160⟩,⟨Z1887,Z5863,Z1887,Z1887⟩,⟨(R u49 Z2700 49),Z7502,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z4368,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u26 Z1325 26),(R Z5536 u87 87),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u8 Z2068 8),(R Z6588 u94 94),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2856,Z7679,Z2856,Z2856⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R (R Z4703 u62 62) u126 126),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1471,(R (R Z5691 u62 62) u126 126),Z1471,Z1471⟩,⟨(R u107 Z2270 107),(R Z6850 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3082,(R (R Z7847 u64 64) u128 128),Z3082,Z3082⟩⟩,⟨⟨Z1025,(R (R Z5283 u62 62) u126 126),Z1025,Z1025⟩,⟨(R (R Z1673 u94 94) u128 128),Z5780,(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R u49 Z2532 49),(R Z7255 u74 74),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3824,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1208,(R Z5426 u87 87),Z1208,Z1208⟩,⟨Z1970,Z6130,Z1970,Z1970⟩,⟨Z2757,Z7572,Z2757,Z2757⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z4480,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1389,(R Z5555 u87 87),Z1389,Z1389⟩,⟨(R Z2101 u72 72),Z6733,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R Z2888 u128 128),(R (R Z7732 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z932,Z5213,Z932,Z932⟩,⟨(R u26 Z1530 26),Z5718,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 Z2320 109),(R (R Z6882 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 Z3145 109)⟩,⟨⟨Z1041,Z5303,Z1041,Z1041⟩,⟨Z1774,Z5799,Z1774,Z1774⟩,⟨(R u49 Z2587 49),Z7412,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3875,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1242,Z5478,Z1242,Z1242⟩,⟨Z2022,(R Z6316 u94 94),Z2022,Z2022⟩,⟨Z2787,(R (R Z7611 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u26 (R u12 Z475 12) 26),Z4556,(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨Z1410,(R Z5577 u87 87),Z1410,Z1410⟩,⟨(R u43 Z2213 43),(R Z6784 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2986,(R (R (R Z7781 u64 64) u94 94) u128 128),Z2986,Z2986⟩⟩,⟨⟨Z986,(R Z5232 u87 87),Z986,Z986⟩,⟨Z1586,(R (R Z5741 u62 62) u126 126),Z1586,Z1586⟩,⟨Z2435,(R (R Z7136 u64 64) u128 128),Z2435,Z2435⟩,(R Z3261 u128 128)⟩,⟨⟨Z1096,(R Z5336 u87 87),Z1096,Z1096⟩,⟨Z1833,Z5819,Z1833,Z1833⟩,⟨Z2639,Z7437,Z2639,Z2639⟩,Z3632⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4245 u62 62) u126 126),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u26 Z1309 26),Z5507,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2051,Z6466,Z2051,Z2051⟩,⟨Z2830,(R Z7656 u94 94),Z2830,Z2830⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4640,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1431,Z5660,Z1431,Z1431⟩,⟨(R u107 Z2236 107),Z6813,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3033 107),(R (R Z7811 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z1003,Z5265,Z1003,Z1003⟩,⟨(R Z1620 u87 87),(R (R Z5759 u62 62) u126 126),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u113 Z2512 113),(R Z7192 u74 74),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3397⟩,⟨⟨(R u70 Z1133 70),(R (R Z5380 u62 62) u126 126),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1867,Z5843,Z1867,Z1867⟩,⟨Z2668,(R (R Z7467 u64 64) u128 128),Z2668,Z2668⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3793,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1165,Z5408,Z1165,Z1165⟩,⟨(R u45 Z1892 45),Z5867,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2714 113),Z7507,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z305 8),(R Z4382 u87 87),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1362,(R (R (R Z5540 u62 62) u87 87) u126 126),Z1362,Z1362⟩,⟨Z2078,(R (R (R Z6599 u64 64) u94 94) u128 128),Z2078,Z2078⟩,⟨(R Z2866 u64 64),(R (R Z7686 u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4714 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1503,Z5699,Z1503,Z1503⟩,⟨(R u107 Z2276 107),(R (R (R Z6855 u64 64) u94 94) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3098⟩,⟨⟨Z1029,Z5289,Z1029,Z1029⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5784 u62 62) u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2552 113),(R (R Z7263 u74 74) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1212,Z5445,Z1212,Z1212⟩,⟨Z1981,(R Z6176 u74 74),Z1981,Z1981⟩,⟨Z2764,(R Z7579 u94 94),Z2764,Z2764⟩⟩,⟨⟨(R u8 Z363 8),Z4500,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1393,(R Z5559 u87 87),Z1393,Z1393⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6738,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2892 u128 128),(R (R (R Z7740 u64 64) u94 94) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z941,Z5218,Z941,Z941⟩,⟨Z1574,(R (R Z5723 u62 62) u126 126),Z1574,Z1574⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z7071,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,(R Z3153 u126 126)⟩,⟨⟨Z1064,(R (R Z5308 u62 62) u126 126),Z1064,Z1064⟩,⟨Z1780,(R (R Z5805 u62 62) u126 126),Z1780,Z1780⟩,⟨(R u113 Z2602 113),Z7417,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3883,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1251 u72 72) u87 87),(R (R Z5486 u62 62) u126 126),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2028,(R (R Z6348 u64 64) u128 128),Z2028,Z2028⟩,⟨Z2801,Z7618,Z2801,Z2801⟩⟩,⟨⟨(R u43 Z531 43),Z4576,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u26 Z1414 26),(R Z5581 u87 87),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u43 Z2223 43),Z6793,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2996 u90 90),(R (R (R Z7786 u64 64) u94 94) u128 128),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z991,Z5248,Z991,Z991⟩,⟨Z1590,(R (R Z5745 u62 62) u126 126),Z1590,Z1590⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7144 u64 64) u94 94) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3319⟩,⟨⟨Z1102,Z5358,Z1102,Z1102⟩,⟨Z1847,Z5823,Z1847,Z1847⟩,⟨Z2649,(R Z7444 u94 94),Z2649,Z2649⟩,Z3641⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z4252,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u26 Z1313 26),(R Z5523 u87 87),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u8 Z2056 8),Z6476,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R Z2837 u87 87),Z7661,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4666 u62 62) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1446,Z5665,Z1446,Z1446⟩,⟨(R u107 Z2241 107),(R Z6820 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3042 107),(R (R Z7822 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z1008,Z5269,Z1008,Z1008⟩,⟨Z1625,Z5764,Z1625,Z1625⟩,⟨(R u113 Z2517 113),(R Z7199 u74 74),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3434⟩,⟨⟨(R Z1143 u94 94),Z5384,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1874,(R (R Z5848 u62 62) u126 126),Z1874,Z1874⟩,⟨Z2672,Z7475,Z2672,Z2672⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3758,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1153,Z5389,Z1153,Z1153⟩,⟨Z1880,(R (R Z5855 u62 62) u126 126),Z1880,Z1880⟩,⟨Z2677,(R (R Z7485 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4308 u62 62) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1318 26),(R Z5528 u87 87),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2061,(R Z6534 u94 94),Z2061,Z2061⟩,⟨Z2843,Z7668,Z2843,Z2843⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4685 u62 62) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1462 u76 76) u90 90),Z5677,(R (R Z1462 u76 76) u90 90),(R (R Z1462 u76 76) u90 90)⟩,⟨(R u43 Z2247 43),Z6825,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3067,(R (R Z7836 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨Z1018,(R (R Z5275 u62 62) u126 126),Z1018,Z1018⟩,⟨(R (R Z1648 u16 16) u64 64),Z5769,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2523 49),(R (R Z7218 u74 74) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3810,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1173,(R (R Z5417 u62 62) u126 126),Z1173,Z1173⟩,⟨(R u109 Z1930 109),(R (R Z5872 u62 62) u126 126),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2726 113),(R Z7535 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z326,(R Z4412 u87 87),Z326,Z326⟩,⟨Z1381,(R Z5546 u87 87),Z1381,Z1381⟩,⟨Z2087,(R (R Z6686 u64 64) u128 128),Z2087,Z2087⟩,⟨Z2873,(R Z7697 u94 94),Z2873,Z2873⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4732 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1515 u77 77) u94 94),(R (R Z5707 u62 62) u126 126),(R (R Z1515 u77 77) u94 94),(R (R Z1515 u77 77) u94 94)⟩,⟨(R u45 Z2307 45),Z6863,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R Z3103 u128 128)⟩,⟨⟨Z1034,Z5295,Z1034,Z1034⟩,⟨Z1755,Z5791,Z1755,Z1755⟩,⟨(R u113 Z2557 113),(R (R (R Z7286 u64 64) u74 74) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3859,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u8 Z1218 8),Z5460,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1996,(R (R (R Z6230 u64 64) u74 74) u128 128),Z1996,Z1996⟩,⟨Z2779,(R Z7597 u94 94),Z2779,Z2779⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4520,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1399,(R Z5569 u87 87),Z1399,Z1399⟩,⟨Z2177,(R (R Z6747 u64 64) u128 128),Z2177,Z2177⟩,⟨(R u113 Z2937 113),(R (R Z7765 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z960,(R Z5225 u87 87),Z960,Z960⟩,⟨Z1579,Z5731,Z1579,Z1579⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7099,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3236 u64 64)⟩,⟨⟨Z1078,(R (R Z5325 u62 62) u126 126),Z1078,Z1078⟩,⟨(R u43 Z1802 43),Z5811,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2613 113),(R Z7425 u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),(R Z4200 u87 87),(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1293,(R (R Z5497 u62 62) u126 126),Z1293,Z1293⟩,⟨Z2043,(R Z6416 u94 94),Z2043,Z2043⟩,⟨Z2810,(R (R Z7629 u64 64) u128 128),Z2810,Z2810⟩⟩,⟨⟨(R u107 Z557 107),Z4588,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u12 Z1421 12),(R (R (R Z5586 u62 62) u87 87) u126 126),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u107 Z2228 107),Z6801,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u43 Z3009 43),(R (R (R Z7793 u64 64) u94 94) u128 128),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z996,Z5253,Z996,Z996⟩,⟨Z1605,(R (R Z5752 u62 62) u126 126),Z1605,Z1605⟩,⟨(R u49 Z2505 49),(R (R Z7162 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3328⟩,⟨⟨Z1113,Z5368,Z1113,Z1113⟩,⟨Z1856,Z5831,Z1856,Z1856⟩,⟨Z2661,(R Z7455 u94 94),Z2661,Z2661⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1157,(R (R Z5395 u62 62) u126 126),Z1157,Z1157⟩,⟨Z1884,Z5859,Z1884,Z1884⟩,⟨(R u49 Z2682 49),(R Z7492 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z4360,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u26 Z1322 26),(R Z5532 u87 87),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u8 Z2065 8),(R Z6574 u94 94),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2850,Z7675,Z2850,Z2850⟩⟩,⟨⟨(R u80 Z758 80),Z4696,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1466,Z5684,Z1466,Z1466⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6843,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R Z3077 u64 64),(R (R Z7842 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z1022,Z5280,Z1022,Z1022⟩,⟨(R u80 Z1657 80),Z5773,(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u49 Z2528 49),(R (R (R Z7247 u64 64) u74 74) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3817,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1205,(R Z5422 u87 87),Z1205,Z1205⟩,⟨Z1955,(R (R Z6026 u64 64) u128 128),Z1955,Z1955⟩,⟨Z2746,(R (R Z7556 u64 64) u128 128),Z2746,Z2746⟩⟩,⟨⟨(R Z348 u72 72),(R Z4420 u87 87),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1385,(R Z5550 u87 87),Z1385,Z1385⟩,⟨(R Z2098 u72 72),(R (R Z6706 u64 64) u128 128),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2882,(R (R Z7711 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨Z922,(R (R Z5206 u62 62) u126 126),Z922,Z922⟩,⟨(R u26 Z1520 26),(R (R Z5715 u62 62) u126 126),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u45 Z2311 45),Z6874,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u45 Z3119 45)⟩,⟨⟨Z1038,Z5300,Z1038,Z1038⟩,⟨Z1770,Z5795,Z1770,Z1770⟩,⟨(R u49 Z2576 49),Z7398,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3863,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1223,Z5473,Z1223,Z1223⟩,⟨Z2018,Z6310,Z2018,Z2018⟩,⟨(R Z2784 u126 126),(R Z7602 u94 94),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u26 (R u12 Z462 12) 26),(R (R Z4548 u62 62) u126 126),(R u26 (R u12 Z462 12) 26),(R u26 (R u12 Z462 12) 26)⟩,⟨Z1407,(R Z5574 u87 87),Z1407,Z1407⟩,⟨(R (R Z2204 u74 74) u110 110),Z6780,(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,⟨(R u26 Z2961 26),(R (R (R Z7775 u64 64) u94 94) u128 128),(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩,⟨⟨(R Z983 u87 87),(R Z5229 u87 87),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1583,(R (R Z5736 u62 62) u126 126),Z1583,Z1583⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7110,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3255⟩,⟨⟨Z1093,(R Z5332 u87 87),Z1093,Z1093⟩,⟨(R u107 Z1819 107),Z5815,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2626,(R (R Z7433 u64 64) u128 128),Z2626,Z2626⟩,Z3618⟩⟩,⟨⟨⟨Z177,Z4236,Z177,Z177⟩,⟨(R Z1305 u90 90),(R (R Z5504 u62 62) u126 126),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2048,(R Z6460 u94 94),Z2048,Z2048⟩,⟨Z2819,(R (R Z7651 u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4616 u62 62) u126 126),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u26 (R u12 Z1427 12) 26),Z5657,(R u26 (R u12 Z1427 12) 26),(R u26 (R u12 Z1427 12) 26)⟩,⟨(R u107 Z2233 107),Z6810,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3018 43),Z7798,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z1000,Z5259,Z1000,Z1000⟩,⟨Z1614,Z5756,Z1614,Z1614⟩,⟨(R u113 Z2509 113),(R Z7188 u74 74),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3392⟩,⟨⟨(R u70 Z1127 70),Z5377,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1863,(R (R Z5837 u62 62) u126 126),Z1863,Z1863⟩,⟨Z2665,(R Z7459 u94 94),Z2665,Z2665⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3767,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1161,(R (R Z5401 u62 62) u126 126),Z1161,Z1161⟩,⟨Z1888,(R (R Z5864 u62 62) u126 126),Z1888,Z1888⟩,⟨(R u113 Z2708 113),(R Z7503 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),(R Z4374 u87 87),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨(R u26 Z1326 26),(R Z5537 u87 87),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u8 Z2069 8),(R Z6594 u94 94),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2859,(R (R Z7681 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R Z4704 u62 62) u126 126),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1477,Z5692,Z1477,Z1477⟩,⟨(R u107 Z2271 107),(R Z6851 u94 94),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3087,(R (R Z7848 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨Z1026,Z5284,Z1026,Z1026⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5781 u62 62) u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2549 113),(R (R (R Z7256 u64 64) u74 74) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3825,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u8 Z1209 8),(R (R (R Z5429 u62 62) u87 87) u126 126),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u70 Z1973 70),Z6132,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R Z2759 u62 62),Z7573,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R Z352 u87 87),Z4484,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1390,(R Z5556 u87 87),Z1390,Z1390⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6734,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2889,(R Z7737 u94 94),Z2889,Z2889⟩⟩,⟨⟨(R Z933 u90 90),Z5215,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R (R Z1543 u14 14) u62 62),Z5720,(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u109 Z2322 109),(R (R Z6883 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u109 Z3147 109)⟩,⟨⟨Z1042,Z5304,Z1042,Z1042⟩,⟨Z1777,(R (R Z5800 u62 62) u126 126),Z1777,Z1777⟩,⟨(R u49 Z2588 49),Z7413,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1245,(R (R Z5479 u62 62) u126 126),Z1245,Z1245⟩,⟨Z2023,Z6334,Z2023,Z2023⟩,⟨Z2795,Z7612,Z2795,Z2795⟩⟩,⟨⟨Z512,Z4560,Z512,Z512⟩,⟨Z1411,(R Z5578 u87 87),Z1411,Z1411⟩,⟨(R u43 Z2214 43),Z6786,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2993 u126 126),(R Z7782 u94 94),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R Z988 u87 87),(R (R (R Z5233 u62 62) u87 87) u126 126),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1587,Z5742,Z1587,Z1587⟩,⟨(R Z2456 u64 64),(R Z7137 u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R Z3262 u128 128)⟩,⟨⟨Z1097,(R (R (R Z5338 u62 62) u87 87) u126 126),Z1097,Z1097⟩,⟨Z1837,Z5820,Z1837,Z1837⟩,⟨Z2645,Z7439,Z2645,Z2645⟩,Z3633⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4246 u62 62) u126 126),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u26 Z1310 26),(R (R Z5508 u62 62) u126 126),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2052,Z6470,Z2052,Z2052⟩,⟨Z2834,(R Z7657 u94 94),Z2834,Z2834⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z4642 u62 62) u126 126),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u12 Z1432 12),(R (R Z5661 u62 62) u126 126),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u107 Z2238 107),Z6814,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3035 107),(R (R Z7814 u64 64) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z1005,(R (R Z5266 u62 62) u126 126),Z1005,Z1005⟩,⟨(R Z1622 u87 87),Z5760,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u113 Z2513 113),(R (R Z7193 u74 74) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3399⟩,⟨⟨Z1134,Z5381,Z1134,Z1134⟩,⟨Z1869,Z5844,Z1869,Z1869⟩,⟨Z2669,Z7468,Z2669,Z2669⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3794,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1166,(R (R Z5410 u62 62) u126 126),Z1166,Z1166⟩,⟨(R u45 Z1898 45),(R (R Z5868 u62 62) u126 126),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2718 113),(R (R Z7511 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u8 Z308 8),(R Z4384 u87 87),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1365,(R Z5541 u87 87),Z1365,Z1365⟩,⟨Z2080,(R (R (R Z6600 u64 64) u94 94) u128 128),Z2080,Z2080⟩,⟨Z2867,(R (R Z7687 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4716 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1505,(R (R Z5700 u62 62) u126 126),Z1505,Z1505⟩,⟨(R u45 Z2299 45),Z6856,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3099 u128 128)⟩,⟨⟨Z1030,(R (R Z5290 u62 62) u126 126),Z1030,Z1030⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5786 u62 62) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2553 113),(R (R (R (R Z7264 u64 64) u74 74) u94 94) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3501⟩⟩,⟨⟨⟨Z88,Z3831,Z88,Z88⟩,⟨(R u8 Z1213 8),Z5449,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u70 Z1982 70),(R Z6196 u74 74),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2770,(R (R Z7587 u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨(R u8 Z372 8),(R (R Z4508 u62 62) u126 126),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1394,(R Z5561 u87 87),Z1394,Z1394⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6739 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2921 113),Z7746,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z953,(R (R Z5220 u62 62) u126 126),Z953,Z953⟩,⟨Z1575,Z5724,Z1575,Z1575⟩,⟨(R u45 Z2330 45),(R Z7073 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3211⟩,⟨⟨Z1065,(R (R Z5310 u62 62) u126 126),Z1065,Z1065⟩,⟨Z1781,Z5806,Z1781,Z1781⟩,⟨(R u113 Z2603 113),Z7418,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3589⟩⟩,⟨⟨⟨Z139,Z3884,Z139,Z139⟩,⟨(R (R Z1252 u72 72) u87 87),Z5489,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2029,Z6354,Z2029,Z2029⟩,⟨Z2802,Z7619,Z2802,Z2802⟩⟩,⟨⟨(R u43 Z532 43),(R (R Z4581 u62 62) u126 126),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u26 (R u12 Z1416 12) 26),(R (R (R Z5582 u62 62) u87 87) u126 126),(R u26 (R u12 Z1416 12) 26),(R u26 (R u12 Z1416 12) 26)⟩,⟨(R u43 Z2224 43),Z6794,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7789 u94 94),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z992,Z5249,Z992,Z992⟩,⟨Z1591,Z5746,Z1591,Z1591⟩,⟨(R u80 Z2479 80),Z7149,(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3321⟩,⟨⟨Z1104,Z5360,Z1104,Z1104⟩,⟨Z1849,(R (R Z5826 u62 62) u126 126),Z1849,Z1849⟩,⟨Z2650,Z7449,Z2650,Z2650⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4268,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1314 26),(R Z5524 u87 87),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2057,Z6478,Z2057,Z2057⟩,⟨(R Z2838 u87 87),Z7663,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z724,(R (R Z4668 u62 62) u126 126),Z724,Z724⟩,⟨Z1448,Z5667,Z1448,Z1448⟩,⟨Z2242,Z6821,Z2242,Z2242⟩,⟨(R u107 Z3044 107),Z7823,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z1009,Z5270,Z1009,Z1009⟩,⟨Z1630,Z5765,Z1630,Z1630⟩,⟨(R u113 Z2518 113),(R Z7200 u74 74),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3436⟩,⟨⟨Z1149,Z5385,Z1149,Z1149⟩,⟨Z1875,Z5849,Z1875,Z1875⟩,⟨Z2673,(R (R Z7478 u64 64) u128 128),Z2673,Z2673⟩,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3759,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1154,Z5390,Z1154,Z1154⟩,⟨Z1881,Z5856,Z1881,Z1881⟩,⟨Z2678,(R (R Z7487 u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z233 65),Z4312,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1319 26),(R Z5529 u87 87),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u8 Z2062 8),Z6554,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2844,(R (R Z7672 u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨Z750,(R (R Z4686 u62 62) u126 126),Z750,Z750⟩,⟨(R (R Z1463 u76 76) u90 90),(R (R Z5678 u62 62) u126 126),(R (R Z1463 u76 76) u90 90),(R (R Z1463 u76 76) u90 90)⟩,⟨(R u43 Z2248 43),(R (R Z6828 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3073 u64 64),Z7837,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z1019,Z5276,Z1019,Z1019⟩,⟨(R (R Z1649 u16 16) u64 64),Z5770,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2524 49),(R (R (R Z7226 u64 64) u74 74) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3811,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1201,(R Z5419 u87 87),Z1201,Z1201⟩,⟨(R u109 Z1931 109),(R Z5994 u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2731,(R Z7536 u94 94),Z2731,Z2731⟩⟩,⟨⟨Z341,(R (R (R Z4414 u62 62) u87 87) u126 126),Z341,Z341⟩,⟨Z1382,(R Z5547 u87 87),Z1382,Z1382⟩,⟨Z2089,Z6694,Z2089,Z2089⟩,⟨Z2876,(R Z7702 u94 94),Z2876,Z2876⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5199,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1516 u77 77) u94 94),Z5709,(R (R Z1516 u77 77) u94 94),(R (R Z1516 u77 77) u94 94)⟩,⟨(R u45 Z2308 45),(R (R Z6868 u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R Z3104 u128 128)⟩,⟨⟨Z1035,(R (R Z5296 u62 62) u126 126),Z1035,Z1035⟩,⟨Z1756,Z5792,Z1756,Z1756⟩,⟨(R u113 Z2558 113),(R (R (R Z7289 u64 64) u74 74) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3860,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1219,(R (R Z5462 u62 62) u126 126),Z1219,Z1219⟩,⟨Z2006,Z6300,Z2006,Z2006⟩,⟨(R Z2781 u126 126),(R Z7599 u94 94),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R (R u8 (R Z379 u6 6) 8) u16 16),Z4524,(R (R u8 (R Z379 u6 6) 8) u16 16),(R (R u8 (R Z379 u6 6) 8) u16 16)⟩,⟨Z1401,(R (R (R Z5570 u62 62) u87 87) u126 126),Z1401,Z1401⟩,⟨Z2178,(R Z6749 u74 74),Z2178,Z2178⟩,⟨Z2942,(R (R Z7768 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨Z970,(R Z5226 u87 87),Z970,Z970⟩,⟨Z1580,Z5732,Z1580,Z1580⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7103,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3237⟩,⟨⟨(R Z1089 u87 87),(R Z5329 u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1807,(R (R Z5812 u62 62) u126 126),Z1807,Z1807⟩,⟨(R u113 Z2614 113),Z7428,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z4206,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R Z1301 u90 90),Z5499,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2044,(R (R Z6446 u64 64) u128 128),Z2044,Z2044⟩,⟨Z2815,(R Z7634 u94 94),Z2815,Z2815⟩⟩,⟨⟨(R u107 Z558 107),Z4592,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u12 Z1423 12),Z5653,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u107 Z2229 107),(R (R Z6805 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3011 43),(R (R (R Z7795 u64 64) u94 94) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z997,(R (R Z5256 u62 62) u126 126),Z997,Z997⟩,⟨Z1608,Z5753,Z1608,Z1608⟩,⟨(R u113 Z2506 113),(R (R Z7166 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3337⟩,⟨⟨Z1122,(R (R Z5371 u62 62) u126 126),Z1122,Z1122⟩,⟨Z1858,(R (R Z5833 u62 62) u126 126),Z1858,Z1858⟩,⟨Z2662,(R Z7456 u94 94),Z2662,Z2662⟩,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1158,Z5396,Z1158,Z1158⟩,⟨Z1885,(R (R Z5860 u62 62) u126 126),Z1885,Z1885⟩,⟨(R u49 Z2688 49),(R (R Z7500 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R (R Z4362 u62 62) u126 126),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u26 Z1323 26),(R Z5533 u87 87),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2066,(R Z6578 u94 94),Z2066,Z2066⟩,⟨Z2852,(R (R Z7677 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R Z776 u77 77),Z4700,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1467,(R (R Z5685 u62 62) u126 126),Z1467,Z1467⟩,⟨(R u43 (R u12 Z2252 12) 43),(R (R Z6847 u64 64) u128 128),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨(R Z3078 u64 64),Z7843,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z1023,Z5281,Z1023,Z1023⟩,⟨(R u80 Z1659 80),(R (R Z5777 u62 62) u126 126),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u49 Z2529 49),(R (R Z7248 u74 74) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3818,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1206,(R Z5424 u87 87),Z1206,Z1206⟩,⟨(R Z1965 u6 6),Z6110,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2750,(R Z7569 u94 94),Z2750,Z2750⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4470,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1387,(R Z5552 u87 87),Z1387,Z1387⟩,⟨(R Z2099 u72 72),(R (R Z6708 u64 64) u128 128),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2885,(R (R Z7722 u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R Z930 u90 90),(R Z5208 u87 87),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1521,Z5716,Z1521,Z1521⟩,⟨(R u45 Z2312 45),(R (R Z6877 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u45 Z3121 45)⟩,⟨⟨Z1039,(R (R Z5301 u62 62) u126 126),Z1039,Z1039⟩,⟨Z1771,Z5797,Z1771,Z1771⟩,⟨(R u49 Z2578 49),Z7400,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3866,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1238,Z5474,Z1238,Z1238⟩,⟨Z2020,Z6312,Z2020,Z2020⟩,⟨(R Z2785 u126 126),(R (R (R Z7604 u64 64) u94 94) u128 128),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u12 Z463 12),Z4550,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1408,(R (R (R Z5575 u62 62) u87 87) u126 126),Z1408,Z1408⟩,⟨(R (R Z2206 u74 74) u110 110),Z6781,(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,⟨(R u26 Z2962 26),(R Z7776 u94 94),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R Z984 u87 87),(R Z5230 u87 87),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1584,Z5738,Z1584,Z1584⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7117 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z1094 u87 87),(R Z5333 u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u107 Z1827 107),(R (R Z5816 u62 62) u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2628,Z7434,Z2628,Z2628⟩,Z3619⟩⟩,⟨⟨⟨Z183,Z4240,Z183,Z183⟩,⟨Z1306,Z5505,Z1306,Z1306⟩,⟨Z2049,Z6462,Z2049,Z2049⟩,⟨Z2821,(R Z7654 u94 94),Z2821,Z2821⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4620,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u26 (R u12 Z1429 12) 26),Z5658,(R u26 (R u12 Z1429 12) 26),(R u26 (R u12 Z1429 12) 26)⟩,⟨(R u107 Z2234 107),Z6811,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3028 107),Z7803,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z1001,Z5260,Z1001,Z1001⟩,⟨Z1617,Z5757,Z1617,Z1617⟩,⟨(R u113 Z2510 113),(R Z7189 u74 74),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3394⟩,⟨⟨Z1128,Z5378,Z1128,Z1128⟩,⟨Z1864,Z5838,Z1864,Z1864⟩,⟨Z2666,(R (R (R Z7460 u64 64) u94 94) u128 128),Z2666,Z2666⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3769,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1162,Z5402,Z1162,Z1162⟩,⟨Z1889,Z5865,Z1889,Z1889⟩,⟨(R u113 Z2712 113),Z7504,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z300,(R Z4376 u87 87),Z300,Z300⟩,⟨(R u26 Z1327 26),(R Z5538 u87 87),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2076,(R (R (R Z6597 u64 64) u94 94) u128 128),Z2076,Z2076⟩,⟨(R Z2864 u64 64),Z7682,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4708,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1489,(R (R Z5696 u62 62) u126 126),Z1489,Z1489⟩,⟨(R u107 Z2273 107),(R Z6852 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3093,(R (R Z7850 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨Z1027,Z5285,Z1027,Z1027⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5782,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2550 113),(R (R Z7260 u74 74) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3826,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1210,(R Z5430 u87 87),Z1210,Z1210⟩,⟨(R u70 Z1976 70),(R Z6134 u94 94),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R Z2760 u62 62),Z7574,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R u8 Z359 8),Z4496,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1391,(R (R (R Z5557 u62 62) u87 87) u126 126),Z1391,Z1391⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6735,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2890 u128 128),(R Z7738 u94 94),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z934 u90 90),Z5216,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1572,Z5721,Z1572,Z1572⟩,⟨(R u109 Z2323 109),(R (R Z7044 u74 74) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u109 Z3150 109)⟩,⟨⟨Z1044,(R (R Z5305 u62 62) u126 126),Z1044,Z1044⟩,⟨Z1778,Z5801,Z1778,Z1778⟩,⟨(R u49 Z2590 49),(R Z7414 u94 94),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1248 u72 72) u87 87),Z5480,(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨Z2025,Z6336,Z2025,Z2025⟩,⟨Z2796,Z7613,Z2796,Z2796⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4568,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1412,(R (R (R Z5579 u62 62) u87 87) u126 126),Z1412,Z1412⟩,⟨(R u43 Z2221 43),Z6788,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R (R Z2994 u90 90) u126 126),(R Z7783 u94 94),(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩,⟨⟨Z989,(R Z5234 u87 87),Z989,Z989⟩,⟨Z1588,Z5743,Z1588,Z1588⟩,⟨(R Z2457 u16 16),(R Z7139 u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3263⟩,⟨⟨Z1099,Z5352,Z1099,Z1099⟩,⟨Z1840,(R (R Z5821 u62 62) u126 126),Z1840,Z1840⟩,⟨Z2646,Z7442,Z2646,Z2646⟩,Z3635⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z4247 u62 62) u126 126),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u26 Z1311 26),(R Z5521 u87 87),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u8 Z2053 8),Z6472,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R Z2835 u87 87),(R Z7658 u94 94),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4644 u62 62) u126 126),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u12 Z1433 12),Z5662,(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u107 Z2239 107),(R (R Z6817 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3037 107),(R (R Z7816 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z1006,Z5267,Z1006,Z1006⟩,⟨(R Z1623 u87 87),Z5761,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2515 113),(R Z7197 u74 74),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3432⟩,⟨⟨(R u70 Z1137 70),Z5382,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1870,(R (R Z5845 u62 62) u126 126),Z1870,Z1870⟩,⟨Z2670,Z7469,Z2670,Z2670⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3795,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1167,Z5411,Z1167,Z1167⟩,⟨(R u45 Z1899 45),(R (R Z5869 u62 62) u126 126),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2719 113),(R Z7513 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z309 8),(R Z4402 u87 87),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1371,(R Z5542 u87 87),Z1371,Z1371⟩,⟨Z2081,Z6638,Z2081,Z2081⟩,⟨Z2869,(R Z7688 u94 94),Z2869,Z2869⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4720,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1507,Z5701,Z1507,Z1507⟩,⟨(R u45 Z2300 45),Z6857,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3100 u128 128)⟩,⟨⟨Z1031,Z5291,Z1031,Z1031⟩,⟨Z1731,Z5787,Z1731,Z1731⟩,⟨(R u113 Z2554 113),(R Z7270 u74 74),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3832,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u8 Z1215 8),(R (R Z5452 u62 62) u126 126),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u70 Z1985 70),(R (R Z6198 u74 74) u94 94),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2772,(R Z7588 u94 94),Z2772,Z2772⟩⟩,⟨⟨(R (R u8 (R Z374 u6 6) 8) u16 16),Z4510,(R (R u8 (R Z374 u6 6) 8) u16 16),(R (R u8 (R Z374 u6 6) 8) u16 16)⟩,⟨Z1395,(R Z5563 u87 87),Z1395,Z1395⟩,⟨Z2155,Z6740,Z2155,Z2155⟩,⟨(R u113 Z2924 113),(R (R Z7747 u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z957,Z5221,Z957,Z957⟩,⟨Z1576,Z5727,Z1576,Z1576⟩,⟨(R u45 Z2331 45),Z7078,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3232 u64 64)⟩,⟨⟨Z1067,Z5311,Z1067,Z1067⟩,⟨Z1782,Z5807,Z1782,Z1782⟩,⟨(R u113 Z2604 113),Z7419,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3591⟩⟩,⟨⟨⟨Z141,Z3885,Z141,Z141⟩,⟨Z1254,(R (R Z5492 u62 62) u126 126),Z1254,Z1254⟩,⟨Z2032,(R Z6366 u94 94),Z2032,Z2032⟩,⟨Z2805,(R (R Z7622 u64 64) u128 128),Z2805,Z2805⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4582 u62 62) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u26 Z1417 26),(R Z5583 u87 87),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u43 Z2225 43),Z6796,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z2998 u90 90) u126 126),(R (R (R Z7790 u64 64) u94 94) u128 128),(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩,⟨⟨Z993,Z5250,Z993,Z993⟩,⟨Z1592,(R (R Z5748 u62 62) u126 126),Z1592,Z1592⟩,⟨(R (R Z2482 u110 110) u128 128),(R (R Z7151 u64 64) u128 128),(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩,Z3322⟩,⟨⟨Z1106,(R (R Z5361 u62 62) u126 126),Z1106,Z1106⟩,⟨Z1850,Z5828,Z1850,Z1850⟩,⟨Z2651,Z7451,Z2651,Z2651⟩,Z3651⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z4272,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u26 Z1315 26),(R Z5525 u87 87),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u8 Z2058 8),Z6480,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R Z2839 u87 87),Z7664,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z746 u16 16),Z4676,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1457,Z5669,Z1457,Z1457⟩,⟨(R u43 Z2243 43),Z6822,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3045 107),(R (R Z7829 u64 64) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z1010,Z5272,Z1010,Z1010⟩,⟨Z1636,(R (R Z5766 u62 62) u126 126),Z1636,Z1636⟩,⟨(R u113 Z2519 113),(R (R (R Z7201 u64 64) u74 74) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3437⟩,⟨⟨Z1150,Z5386,Z1150,Z1150⟩,⟨Z1876,(R (R Z5850 u62 62) u126 126),Z1876,Z1876⟩,⟨Z2674,(R (R Z7482 u64 64) u128 128),Z2674,Z2674⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3760,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1155,Z5393,Z1155,Z1155⟩,⟨Z1882,Z5857,Z1882,Z1882⟩,⟨Z2679,(R (R Z7488 u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z239 65),(R Z4316 u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1320 26),(R (R (R Z5530 u62 62) u87 87) u126 126),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2063,Z6556,Z2063,Z2063⟩,⟨Z2846,Z7673,Z2846,Z2846⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4687 u62 62) u126 126),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1464 u76 76),Z5679,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z6830 u94 94),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R Z3074 u64 64),(R (R Z7839 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z1020,Z5277,Z1020,Z1020⟩,⟨(R (R Z1650 u16 16) u64 64),Z5771,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2525 49),(R (R Z7239 u74 74) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3813,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1203,(R Z5420 u87 87),Z1203,Z1203⟩,⟨Z1939,Z6006,Z1939,Z1939⟩,⟨Z2734,(R (R (R Z7538 u64 64) u94 94) u128 128),Z2734,Z2734⟩⟩,⟨⟨Z344,(R (R (R Z4416 u62 62) u87 87) u126 126),Z344,Z344⟩,⟨Z1383,(R Z5548 u87 87),Z1383,Z1383⟩,⟨Z2092,(R (R Z6698 u64 64) u128 128),Z2092,Z2092⟩,⟨Z2878,(R Z7703 u94 94),Z2878,Z2878⟩⟩,⟨⟨Z906,Z5201,Z906,Z906⟩,⟨(R (R Z1517 u77 77) u94 94),Z5712,(R (R Z1517 u77 77) u94 94),(R (R Z1517 u77 77) u94 94)⟩,⟨(R u45 Z2309 45),Z6869,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3105⟩,⟨⟨Z1036,Z5297,Z1036,Z1036⟩,⟨Z1768,Z5793,Z1768,Z1768⟩,⟨Z2574,(R (R (R Z7291 u64 64) u74 74) u128 128),Z2574,Z2574⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3861,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u8 Z1220 8),Z5463,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2015,Z6302,Z2015,Z2015⟩,⟨(R Z2782 u126 126),(R Z7600 u94 94),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u65 Z446 65),Z4540,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1403,(R Z5571 u87 87),Z1403,Z1403⟩,⟨(R Z2202 u110 110),(R Z6753 u74 74),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2946,(R Z7772 u94 94),Z2946,Z2946⟩⟩,⟨⟨Z971,(R Z5227 u87 87),Z971,Z971⟩,⟨Z1581,Z5733,Z1581,Z1581⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7106 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3250⟩,⟨⟨(R Z1090 u87 87),(R Z5330 u87 87),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u107 Z1815 107),Z5813,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2616 113),Z7429,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4208,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R Z1302 u90 90),(R (R Z5501 u62 62) u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2046,(R (R Z6448 u64 64) u128 128),Z2046,Z2046⟩,⟨Z2816,(R Z7643 u94 94),Z2816,Z2816⟩⟩,⟨⟨(R Z559 u76 76),Z4604,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u26 (R u12 Z1425 12) 26),Z5654,(R u26 (R u12 Z1425 12) 26),(R u26 (R u12 Z1425 12) 26)⟩,⟨(R u107 Z2230 107),Z6806,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3015 43),(R (R (R Z7796 u64 64) u94 94) u128 128),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z998,Z5257,Z998,Z998⟩,⟨Z1610,Z5754,Z1610,Z1610⟩,⟨(R u113 Z2507 113),(R (R Z7169 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3339⟩,⟨⟨(R u70 Z1124 70),Z5373,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1859,Z5834,Z1859,Z1859⟩,⟨Z2663,(R Z7457 u94 94),Z2663,Z2663⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3764,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1159,Z5398,Z1159,Z1159⟩,⟨Z1886,(R (R Z5862 u62 62) u126 126),Z1886,Z1886⟩,⟨(R u49 Z2694 49),Z7501,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R (R Z4364 u62 62) u126 126),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u26 Z1324 26),(R Z5535 u87 87),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u8 Z2067 8),(R Z6586 u94 94),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2853,Z7678,Z2853,Z2853⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R (R Z4702 u62 62) u126 126),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1468,Z5688,Z1468,Z1468⟩,⟨(R u107 Z2269 107),(R Z6849 u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3080,(R (R Z7845 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨Z1024,Z5282,Z1024,Z1024⟩,⟨(R u80 Z1668 80),Z5779,(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u49 Z2530 49),(R Z7249 u74 74),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3821,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u8 Z1207 8),(R Z5425 u87 87),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R Z1967 u6 6),Z6126,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R Z2756 u62 62),Z7570,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z4472,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1388,(R Z5554 u87 87),Z1388,Z1388⟩,⟨(R Z2100 u72 72),(R (R Z6710 u64 64) u128 128),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R Z2887 u128 128),(R (R Z7726 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z931 u90 90),Z5210,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u26 Z1524 26),Z5717,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u109 Z2319 109),(R (R Z6880 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u109 Z3143 109)⟩,⟨⟨Z1040,Z5302,Z1040,Z1040⟩,⟨Z1772,Z5798,Z1772,Z1772⟩,⟨(R u49 Z2579 49),Z7411,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3868,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1240,Z5477,Z1240,Z1240⟩,⟨Z2021,(R Z6314 u94 94),Z2021,Z2021⟩,⟨(R Z2786 u126 126),Z7608,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u26 (R u12 Z473 12) 26),Z4552,(R u26 (R u12 Z473 12) 26),(R u26 (R u12 Z473 12) 26)⟩,⟨Z1409,(R Z5576 u87 87),Z1409,Z1409⟩,⟨(R u43 Z2212 43),Z6782,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2975,(R Z7777 u94 94),Z2975,Z2975⟩⟩,⟨⟨(R Z985 u87 87),(R Z5231 u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1585,Z5739,Z1585,Z1585⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7119 u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3260 u128 128)⟩,⟨⟨Z1095,(R Z5335 u87 87),Z1095,Z1095⟩,⟨(R u107 Z1828 107),Z5818,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2633,(R Z7435 u94 94),Z2633,Z2633⟩,Z3620⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z4244,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u26 Z1308 26),(R (R Z5506 u62 62) u126 126),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2050,Z6464,Z2050,Z2050⟩,⟨Z2827,(R Z7655 u94 94),Z2827,Z2827⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4636,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u12 Z1430 12),Z5659,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u107 Z2235 107),Z6812,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3031 107),(R (R Z7807 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z1002,Z5263,Z1002,Z1002⟩,⟨(R Z1619 u87 87),Z5758,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2511 113),(R Z7191 u74 74),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3395⟩,⟨⟨(R u70 Z1131 70),Z5379,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1866,(R (R Z5841 u62 62) u126 126),Z1866,Z1866⟩,⟨Z2667,Z7464,Z2667,Z2667⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3773,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1164,(R (R Z5406 u62 62) u126 126),Z1164,Z1164⟩,⟨Z1890,(R (R Z5866 u62 62) u126 126),Z1890,Z1890⟩,⟨(R u113 Z2713 113),Z7506,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u8 Z304 8),(R Z4380 u87 87),(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1360,(R Z5539 u87 87),Z1360,Z1360⟩,⟨Z2077,(R (R (R Z6598 u64 64) u94 94) u128 128),Z2077,Z2077⟩,⟨(R Z2865 u64 64),(R (R Z7684 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4712,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1490,Z5697,Z1490,Z1490⟩,⟨(R u107 Z2274 107),(R Z6854 u94 94),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3094⟩,⟨⟨Z1028,Z5287,Z1028,Z1028⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5783,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2551 113),(R (R Z7262 u74 74) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3829,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u8 Z1211 8),Z5443,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u70 Z1979 70),(R Z6174 u74 74),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2763,(R (R Z7577 u64 64) u128 128),Z2763,Z2763⟩⟩,⟨⟨(R u8 Z360 8),Z4498,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1392,(R Z5558 u87 87),Z1392,Z1392⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6737,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2891 u128 128),(R Z7739 u94 94),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z936,Z5217,Z936,Z936⟩,⟨Z1573,Z5722,Z1573,Z1573⟩,⟨(R u109 Z2325 109),Z7069,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 Z3151 109)⟩,⟨⟨Z1063,Z5306,Z1063,Z1063⟩,⟨Z1779,Z5804,Z1779,Z1779⟩,⟨(R u49 Z2591 49),Z7415,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3882,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1250 u72 72) u87 87),Z5484,(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨Z2026,(R (R Z6346 u64 64) u128 128),Z2026,Z2026⟩,⟨Z2797,(R (R Z7617 u64 64) u128 128),Z2797,Z2797⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z4572,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1413,(R Z5580 u87 87),Z1413,Z1413⟩,⟨(R u43 Z2222 43),Z6789,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R Z2995 u90 90) u126 126),(R Z7784 u94 94),(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩,⟨⟨Z990,Z5247,Z990,Z990⟩,⟨Z1589,Z5744,Z1589,Z1589⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7141 u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3317⟩,⟨⟨Z1100,Z5353,Z1100,Z1100⟩,⟨Z1843,Z5822,Z1843,Z1843⟩,⟨Z2648,(R (R Z7443 u64 64) u128 128),Z2648,Z2648⟩,Z3639⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(R (R Z4248 u62 62) u126 126),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u26 Z1312 26),(R Z5522 u87 87),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2054,Z6474,Z2054,Z2054⟩,⟨(R Z2836 u87 87),(R (R (R Z7659 u64 64) u94 94) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u45 Z633 45),Z4648,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1444,Z5664,Z1444,Z1444⟩,⟨(R u107 Z2240 107),Z6819,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3041 107),(R (R Z7817 u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z1007,Z5268,Z1007,Z1007⟩,⟨(R Z1624 u87 87),Z5763,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u113 Z2516 113),(R Z7198 u74 74),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3433⟩,⟨⟨(R u70 Z1140 70),Z5383,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1873,Z5846,Z1873,Z1873⟩,⟨Z2671,Z7474,Z2671,Z2671⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3799,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1168,(R (R Z5413 u62 62) u126 126),Z1168,Z1168⟩,⟨(R u109 Z1918 109),Z5870,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2720 113),(R Z7522 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z310 8),(R Z4404 u87 87),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1374,(R Z5543 u87 87),Z1374,Z1374⟩,⟨Z2083,(R (R Z6650 u64 64) u128 128),Z2083,Z2083⟩,⟨Z2870,Z7695,Z2870,Z2870⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4722 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1510,(R (R Z5703 u62 62) u126 126),Z1510,Z1510⟩,⟨(R u45 Z2301 45),Z6858,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3101 u128 128)⟩,⟨⟨Z1032,Z5292,Z1032,Z1032⟩,⟨Z1742,(R (R Z5788 u62 62) u126 126),Z1742,Z1742⟩,⟨(R u113 Z2555 113),(R (R (R Z7271 u64 64) u74 74) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1216,Z5455,Z1216,Z1216⟩,⟨(R u70 Z1988 70),(R (R Z6200 u74 74) u94 94),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2773,Z7593,Z2773,Z2773⟩⟩,⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),Z4512,(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,⟨Z1397,(R (R (R Z5564 u62 62) u87 87) u126 126),Z1397,Z1397⟩,⟨Z2175,Z6742,Z2175,Z2175⟩,⟨(R u113 Z2928 113),Z7757,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z958,(R Z5223 u87 87),Z958,Z958⟩,⟨Z1577,Z5728,Z1577,Z1577⟩,⟨(R u45 Z2334 45),Z7087,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3234 u64 64)⟩,⟨⟨Z1076,(R (R Z5312 u62 62) u126 126),Z1076,Z1076⟩,⟨Z1784,(R (R Z5809 u62 62) u126 126),Z1784,Z1784⟩,⟨(R u113 Z2605 113),Z7420,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3886,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u26 Z1255 26),Z5494,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2038,Z6404,Z2038,Z2038⟩,⟨Z2807,Z7623,Z2807,Z2807⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4583 u62 62) u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u12 Z1419 12),(R (R (R Z5584 u62 62) u87 87) u126 126),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u107 Z2226 107),(R Z6797 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2999,(R Z7791 u94 94),Z2999,Z2999⟩⟩,⟨⟨Z994,Z5251,Z994,Z994⟩,⟨Z1599,(R (R Z5750 u62 62) u126 126),Z1599,Z1599⟩,⟨(R u49 Z2490 49),Z7152,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3325⟩,⟨⟨Z1108,Z5364,Z1108,Z1108⟩,⟨Z1851,Z5829,Z1851,Z1851⟩,⟨Z2652,(R (R Z7452 u64 64) u128 128),Z2652,Z2652⟩,Z3652⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z4280,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u26 Z1316 26),(R Z5526 u87 87),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u8 Z2059 8),(R (R Z6490 u64 64) u128 128),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2840,(R (R Z7666 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R Z747 u16 16),Z4680,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1460 u76 76) u90 90),(R (R Z5670 u62 62) u126 126),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u43 Z2244 43),Z6823,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3047,Z7833,Z3047,Z3047⟩⟩,⟨⟨Z1016,Z5273,Z1016,Z1016⟩,⟨(R Z1646 u16 16),Z5767,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2521 113),(R Z7204 u74 74),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3439⟩,⟨⟨Z1151,Z5387,Z1151,Z1151⟩,⟨Z1877,(R (R Z5852 u62 62) u126 126),Z1877,Z1877⟩,⟨Z2675,Z7483,Z2675,Z2675⟩,Z3741⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32136 ok32136)
