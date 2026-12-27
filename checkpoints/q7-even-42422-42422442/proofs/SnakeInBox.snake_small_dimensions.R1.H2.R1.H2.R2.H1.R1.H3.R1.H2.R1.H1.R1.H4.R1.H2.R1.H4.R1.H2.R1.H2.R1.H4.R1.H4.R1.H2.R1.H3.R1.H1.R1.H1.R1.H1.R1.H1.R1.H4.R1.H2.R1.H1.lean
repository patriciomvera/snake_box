import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s26814 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 86871619387416) (lf 57349) (lf 57349)) (node (lf 59926672416811) (lf 1004384089891045384) (lf 59926672416811) (lf 59926672416811)) (node (lf 62127843434569) (lf 1062940782262845478) (lf 62127843434569) (lf 62127843434569)) (lf 62129856946281)) (node (node (lf 900812294652502150) (lf 139651399532616) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 7852154917) (lf 14966816824) (lf 7852154917) (lf 7852154917)) (node (lf 8120901705) (lf 9002803831672416895012) (lf 8120901705) (lf 8120901705)) (lf 16577781943)) (node (node (lf 1253401) (lf 109961766567966) (lf 1253401) (lf 1253401)) (node (lf 1126004373065121946) (lf 666609714423037964) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 8302034753247350751392) (lf 882802288551723056) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3350935)) (node (node (lf 125355601207428) (lf 9150666019036560490540) (lf 125355601207428) (lf 125355601207428)) (node (lf 99135754527527676485877828) (lf 801728704534691860) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 136905372803301) (lf 3227973))) (node (node (node (lf 1409392645) (lf 113260301500446) (lf 1409392645) (lf 1409392645)) (node (lf 130304812884139) (lf 1044957719029415956) (lf 130304812884139) (lf 130304812884139)) (node (lf 679955) (lf 1071953479075741744) (lf 679955) (lf 679955)) (lf 132507192074449)) (node (node (lf 1206988890263601156) (lf 9150296712871999160344) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 135801968418983) (lf 720652915320127496) (lf 135801968418983) (lf 135801968418983)) (node (lf 1007699) (lf 127554355527716) (lf 1007699) (lf 1007699)) (lf 136905574121688)) (node (node (lf 7969714099905612644488) (lf 9298023791147809767454) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106115691372703) (lf 6493992581253686394892) (lf 106115691372703) (lf 106115691372703)) (node (lf 7315726437) (lf 1062947375842525234) (lf 7315726437) (lf 7315726437)) (lf 3408153)) (node (node (lf 31338833174565) (lf 123159530176596) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262142083443753096) (lf 6567806583544469602324) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7449960491) (lf 3408215))) (node (node (node (lf 1105927) (lf 109962706092076) (lf 1105927) (lf 1105927)) (node (lf 8707709974640019669132) (lf 134154579869812) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9002984002601856041108) (lf 134151156957240) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16846315699)) (node (node (lf 10134659219) (lf 139648178307096) (lf 10134659219) (lf 10134659219)) (node (lf 31339772715033) (lf 936836692550746120) (lf 31339772715033) (lf 31339772715033)) (node (lf 2056395) (lf 846773498377797674) (lf 2056395) (lf 2056395)) (lf 14020088513050675347548)) (node (node (lf 156136825372684) (lf 9150359772062875484200) (lf 156136825372684) (lf 156136825372684)) (node (lf 106115557105825) (lf 6567833600744187363340) (lf 106115557105825) (lf 106115557105825)) (node (lf 16443547813) (lf 1062957271447273528) (lf 16443547813) (lf 16443547813)) (lf 3227941)) (node (node (lf 57728186064937) (lf 9150593966940080570422) (lf 57728186064937) (lf 57728186064937)) (node (lf 15906611409) (lf 801722101290909716) (lf 15906611409) (lf 15906611409)) (lf 16175177963) (lf 3342697))) (node (node (node (lf 22541666164743) (lf 123157516910646) (lf 22541666164743) (lf 22541666164743)) (node (lf 132504104607913) (lf 122606687027238) (lf 132504104607913) (lf 132504104607913)) (node (lf 1728663) (lf 6494001601647080685604) (lf 1728663) (lf 1728663)) (lf 1117027414004498644)) (node (node (lf 116558232961156) (lf 9371954879332323426328) (lf 116558232961156) (lf 116558232961156)) (node (lf 16845889725) (lf 8560081958509419560968) (lf 16845889725) (lf 16845889725)) (node (lf 2072797) (lf 8707746001783609655338) (lf 2072797) (lf 2072797)) (lf 1139544861982818492)) (node (node (lf 106113677910169) (lf 9371810772940340330536) (lf 106113677910169) (lf 106113677910169)) (node (lf 1630279) (lf 127552744914956) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 15973449838) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244337)) (node (node (lf 1044928033423917192) (lf 9150666030031676768320) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100949364644900102929465414) (lf 747687708834709540) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 69826572574799) (lf 3539321)))) (node (node (node (node (lf 1106053) (lf 105563317338136) (lf 1106053) (lf 1106053)) (node (lf 26941055082509) (lf 122604673761288) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448521) (lf 93469226237994) (lf 14027448521) (lf 14027448521)) (lf 62129856913457)) (node (node (lf 2885787659) (lf 136354475212896) (lf 2885787659) (lf 2885787659)) (node (lf 7852204053) (lf 127558315638888) (lf 7852204053) (lf 7852204053)) (node (lf 14564368585) (lf 9002812838871671652388) (lf 14564368585) (lf 14564368585)) (lf 13872496543863466164312)) (node (node (lf 10330573011789929414664) (lf 138549069316126) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 16980123837) (lf 81373255860236) (lf 16980123837) (lf 16980123837)) (node (lf 843877) (lf 1098975073886732336) (lf 843877) (lf 843877)) (lf 3227913)) (node (node (lf 1324114368224616454) (lf 136351656640566) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 128106595147913) (lf 1062937482922655764) (lf 128106595147913) (lf 128106595147913)) (lf 136905372803273) (lf 3424585))) (node (node (node (lf 4630814725) (lf 138549069316126) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577765) (lf 14966489108) (lf 130304007577765) (lf 130304007577765)) (node (lf 1744981) (lf 103366039699506) (lf 1744981) (lf 1744981)) (lf 132507057856689)) (node (node (lf 1171471) (lf 7084306412609045069848) (lf 1171471) (lf 1171471)) (node (lf 1107989974220161190) (lf 720657313366704136) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1007643) (lf 93469628776486) (lf 1007643) (lf 1007643)) (lf 8523833459)) (node (node (lf 972865490711117960) (lf 9298059819944828796958) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 17114325175) (lf 8707601870102859120652) (lf 17114325175) (lf 17114325175)) (node (lf 7315693637) (lf 8707746006181656166450) (lf 7315693637) (lf 7315693637)) (lf 3375389)) (node (node (lf 26940786663433) (lf 138553498501216) (lf 26940786663433) (lf 26940786663433)) (node (lf 1925323) (lf 8707628896098669903892) (lf 1925323) (lf 1925323)) (lf 15906726059) (lf 3375457))) (node (node (node (lf 2617434119) (lf 1572928) (lf 2617434119) (lf 2617434119)) (node (lf 62125695672361) (lf 1004393987374891044) (lf 62125695672361) (lf 62125695672361)) (node (lf 729111) (lf 1540256) (lf 729111) (lf 729111)) (lf 8389599349)) (node (node (lf 1220629) (lf 9297978751853001097240) (lf 1220629) (lf 1220629)) (node (lf 4362543129) (lf 10738532360) (lf 4362543129) (lf 4362543129)) (node (lf 1810525) (lf 96768432144426) (lf 1810525) (lf 1810525)) (lf 1711436585663037532)) (node (node (lf 10551960982613777399830) (lf 123156577386536) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115624206496) (lf 8707655913298387664908) (lf 106115624206496) (lf 106115624206496)) (node (lf 7047274535) (lf 1071984262045827128) (lf 7047274535) (lf 7047274535)) (lf 3162407)) (node (node (lf 92919941079177) (lf 9372062982216054931510) (lf 92919941079177) (lf 92919941079177)) (node (lf 14832672909) (lf 103364025581588) (lf 14832672909) (lf 14832672909)) (lf 139104396091621) (lf 3342701))) (node (node (node (lf 79791760605869319544422404) (lf 109964048269376) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 131954281685164) (lf 14161362986) (lf 131954281685164) (lf 131954281685164)) (node (lf 2023623) (lf 6494019616045590200356) (lf 2023623) (lf 2023623)) (lf 8523817079)) (node (node (lf 3691192343) (lf 9372080980121890029592) (lf 3691192343) (lf 3691192343)) (node (lf 12684976283) (lf 1044909887320424456) (lf 12684976283) (lf 12684976283)) (node (lf 778271) (lf 9003074050948594499626) (lf 778271) (lf 778271)) (lf 14093884496544365527102)) (node (node (lf 105563922088088) (lf 9150593959243499175976) (lf 105563922088088) (lf 105563922088088)) (node (lf 13490512007) (lf 747685508603494414) (lf 13490512007) (lf 13490512007)) (node (lf 62129453998121) (lf 129756331606096) (lf 62129453998121) (lf 62129453998121)) (lf 3506485)) (node (node (lf 163830185680906) (lf 9372062987713613070400) (lf 163830185680906) (lf 163830185680906)) (node (lf 131405666967695) (lf 103365100175396) (lf 131405666967695) (lf 131405666967695)) (lf 132507192090831) (lf 3391869)))) (node (node (node (node (lf 1204359) (lf 136349643374616) (lf 1204359) (lf 1204359)) (node (lf 97318390292645) (lf 1004396184787566604) (lf 97318390292645) (lf 97318390292645)) (node (lf 132505178595529) (lf 1062942981286101034) (lf 132505178595529) (lf 132505178595529)) (lf 62129722499121)) (node (node (lf 11476770955) (lf 138554572243056) (lf 11476770955) (lf 11476770955)) (node (lf 1387172460662915092) (lf 1827004) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 16711950553) (lf 1062939679261130788) (lf 16711950553) (lf 16711950553)) (lf 13872496542763149099064)) (node (node (lf 88520954929301) (lf 9297978755151535980574) (lf 88520954929301) (lf 88520954929301)) (node (lf 1564735) (lf 792721504743063564) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 8707746005082144538672) (lf 1892581) (lf 1892581)) (lf 3195149)) (node (node (lf 127005875298439) (lf 116561118134336) (lf 127005875298439) (lf 127005875298439)) (node (lf 128106595131529) (lf 6493992585651732906004) (lf 128106595131529) (lf 128106595131529)) (lf 9150666052579048063176) (lf 3457359))) (node (node (node (lf 13221568645) (lf 109962437656616) (lf 13221568645) (lf 13221568645)) (node (lf 103915460010125) (lf 122607358967856) (lf 103915460010125) (lf 103915460010125)) (node (lf 102762974726248130400632852) (lf 1062947379332612146) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1085498367919587504)) (node (node (lf 86871016292486) (lf 100065759117336) (lf 86871016292486) (lf 86871016292486)) (node (lf 9076653868811560468630) (lf 666607515399782408) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810635) (lf 1044926379994841126) (lf 1810635) (lf 1810635)) (lf 2072827)) (node (node (lf 221195) (lf 9150593953745941037086) (lf 221195) (lf 221195)) (node (lf 1581121) (lf 6494019602851450667020) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 9003074055346641010738) (lf 15906709733) (lf 15906709733)) (lf 3522845)) (node (node (lf 57727112241161) (lf 138555109113976) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027415749) (lf 792714902036152340) (lf 14027415749) (lf 14027415749)) (lf 15772246187) (lf 3490145))) (node (node (node (lf 11208302727) (lf 1835104) (lf 11208302727) (lf 11208302727)) (node (lf 11216124835161333661736) (lf 122606552809508) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 103367511432038938879508502) (lf 1062977066146562152) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 136905641320661)) (node (node (lf 172037) (lf 9150449835259330035736) (lf 172037) (lf 172037)) (node (lf 8120639513) (lf 90169080578056) (lf 8120639513) (lf 8120639513)) (node (lf 8389369941) (lf 8707664936990316838954) (lf 8389369941) (lf 8389369941)) (lf 139104664527037)) (node (node (lf 105014166282383) (lf 7084369471799921393704) (lf 105014166282383) (lf 105014166282383)) (node (lf 1459221259681832964) (lf 8560090967907697573900) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 16040927463) (lf 15838576696) (lf 16040927463) (lf 16040927463)) (lf 3326247)) (node (node (lf 128104447402121) (lf 8265096213702441074752) (lf 128104447402121) (lf 128104447402121)) (node (lf 990906280788394124) (lf 1098981673104474132) (lf 990906280788394124) (lf 990906280788394124)) (lf 16175177901) (lf 3375473))) (node (node (node (lf 110511187370119) (lf 136352327729216) (lf 110511187370119) (lf 110511187370119)) (node (lf 12282388627) (lf 116011094638640) (lf 12282388627) (lf 12282388627)) (node (lf 1777753) (lf 8707628904894762926116) (lf 1777753) (lf 1777753)) (lf 16712130803)) (node (node (lf 10268893319) (lf 8264898036627138740254) (lf 10268893319) (lf 10268893319)) (node (lf 16845889715) (lf 12617580552) (lf 16845889715) (lf 16845889715)) (node (lf 1826975) (lf 846774598292095024) (lf 1826975) (lf 1826975)) (lf 1148555360443678942)) (node (node (lf 123158188531864) (lf 109962706092076) (lf 123158188531864) (lf 123158188531864)) (node (lf 1646665) (lf 96766553096206) (lf 1646665) (lf 1646665)) (node (lf 108807751456828358694338600) (lf 134155988795496) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3375425)) (node (node (lf 163834346430474) (lf 9298167936022699835476) (lf 163834346430474) (lf 163834346430474)) (node (lf 131405532684431) (lf 1062939682751217700) (lf 131405532684431) (lf 131405532684431)) (lf 140203773452495) (lf 3506557)))) (node (node (node (node (lf 872488965) (lf 1294366) (lf 872488965) (lf 872488965)) (node (lf 103915460059301) (lf 14966423564) (lf 103915460059301) (lf 103915460059301)) (node (lf 16175079633) (lf 96767761121328) (lf 16175079633) (lf 16175079633)) (lf 13577312604388730732592)) (node (node (lf 13624270987) (lf 139654889193596) (lf 13624270987) (lf 13624270987)) (node (lf 30239992635415) (lf 15973736558) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711884953) (lf 1098981674178215972) (lf 16711884953) (lf 16711884953)) (lf 136905708437736)) (node (node (lf 119307817394325) (lf 7822284265248361283614) (lf 119307817394325) (lf 119307817394325)) (node (lf 69823216672799) (lf 1044923083876270092) (lf 69823216672799) (lf 69823216672799)) (node (lf 1990887) (lf 9003074054247129382960) (lf 1990887) (lf 1990887)) (lf 3293455)) (node (node (lf 1035927981128999046) (lf 138551351017536) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 7969930299079227113608) (lf 8707601874500905631764) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 9150666052579047833768) (lf 3424597))) (node (node (node (lf 11074183301) (lf 136350717116456) (lf 11074183301) (lf 11074183301)) (node (lf 6936768500368374268044) (lf 14161510560) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 134704470204565) (lf 104464342564920) (lf 134704470204565) (lf 134704470204565)) (lf 16577896691)) (node (node (lf 113260302033030) (lf 123155503644696) (lf 113260302033030) (lf 113260302033030)) (node (lf 8120639543) (lf 747685508200841224) (lf 8120639543) (lf 8120639543)) (node (lf 2056415) (lf 127554489745446) (lf 2056415) (lf 2056415)) (lf 2056435)) (node (node (lf 1269907) (lf 9372026940224896368670) (lf 1269907) (lf 1269907)) (node (lf 175926222979120) (lf 7231889365801174908940) (lf 175926222979120) (lf 175926222979120)) (node (lf 16443613413) (lf 129754989428792) (lf 16443613413) (lf 16443613413)) (lf 3490079)) (node (node (lf 31338833158153) (lf 8265006136212335362102) (lf 31338833158153) (lf 31338833158153)) (node (lf 15906463885) (lf 8707655917696434176020) (lf 15906463885) (lf 15906463885)) (lf 13429734148749317144620) (lf 3178857))) (node (node (node (lf 13355835527) (lf 2080894) (lf 13355835527) (lf 13355835527)) (node (lf 11216124835161333661736) (lf 1062972118612672548) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 2023641) (lf 1071986464424575084) (lf 2023641) (lf 2023641)) (lf 136905641205973)) (node (node (lf 83572884127876) (lf 9150485864056349065240) (lf 83572884127876) (lf 83572884127876)) (node (lf 94300641436780481776779288) (lf 6567806576947399835656) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 1843421) (lf 1098971775351849002) (lf 1843421) (lf 1843421)) (lf 1139548161054703804)) (node (node (lf 8191210140627843104918) (lf 8265006128515753967656) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111478853765) (lf 9395699724) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911047) (lf 13154877508) (lf 16040911047) (lf 16040911047)) (lf 3309867)) (node (node (lf 128104984289417) (lf 9371900858127027437632) (lf 128104984289417) (lf 128104984289417)) (node (lf 1062970472298741900) (lf 8781695095570539806740) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 16980484269) (lf 3408249))) (node (node (node (lf 756688309476966532) (lf 123158724870216) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 3825623077) (lf 1062965522482430002) (lf 3825623077) (lf 3825623077)) (node (lf 5973385241) (lf 792723698129174564) (lf 5973385241) (lf 5973385241)) (lf 17114783987)) (node (node (lf 10671546503) (lf 9150359766565317345310) (lf 10671546503) (lf 10671546503)) (node (lf 16845791403) (lf 720657313635139596) (lf 16845791403) (lf 16845791403)) (node (lf 1585320401457348696) (lf 8781451916583824146480) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 9408965512754617893054)) (node (node (lf 125905692598437) (lf 139649520484396) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535120437257) (lf 738678309751390228) (lf 44535120437257) (lf 44535120437257)) (lf 132506789404841) (lf 3522881)) (node (node (lf 128654404575370) (lf 9372081019704308629600) (lf 128654404575370) (lf 128654404575370)) (node (lf 8781650092566125265038) (lf 792724804620124198) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1144046262788374734) (lf 3408255))))) (node (node (node (node (node (lf 90117) (lf 92369177608216) (lf 90117) (lf 90117)) (node (lf 24741897609229) (lf 1004392885984198664) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192783) (lf 1098969579281874982) (lf 62128917192783) (lf 62128917192783)) (lf 62129856946257)) (node (node (lf 900812294652502148) (lf 136353267253326) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 7852154901) (lf 127558314950712) (lf 7852154901) (lf 7852154901)) (node (lf 5973286937) (lf 96768029491236) (lf 5973286937) (lf 5973286937)) (lf 9372063017957968363702)) (node (node (lf 31337759285257) (lf 123155906297886) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126003272882405530) (lf 7231790286609372577804) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1013431976714764448) (lf 1044931877552980016) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3547567)) (node (node (lf 125355869642884) (lf 105565330604086) (lf 125355869642884) (lf 125355869642884)) (node (lf 99135754527527676485877768) (lf 87970862792724) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 132506789388457) (lf 3293509))) (node (node (node (lf 2483134469) (lf 123155906297886) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125901) (lf 1062965520469164052) (lf 130303739125901) (lf 130303739125901)) (node (lf 1745107) (lf 1098975076840013872) (lf 1745107) (lf 1745107)) (lf 132507192074417)) (node (node (lf 11610988683) (lf 9297870665461944008728) (lf 11610988683) (lf 11610988683)) (node (lf 105015642742935) (lf 6567671468958578475016) (lf 105015642742935) (lf 105015642742935)) (node (lf 679963) (lf 9003074047650059616292) (lf 679963) (lf 679963)) (lf 2056315)) (node (node (lf 972865490711134356) (lf 9371810767442782191646) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 140200686117047) (lf 6567779557548658819084) (lf 140200686117047) (lf 140200686117047)) (node (lf 7852597349) (lf 1098976173398360114) (lf 7852597349) (lf 7852597349)) (lf 3424537)) (node (node (lf 22542605918217) (lf 139652204838996) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 765693304271880212) (lf 1663051) (lf 1663051)) (lf 16040960235) (lf 3424599))) (node (node (node (lf 1006706695) (lf 113261241024556) (lf 1006706695) (lf 1006706695)) (node (lf 8707709976289488437388) (lf 134155385176180) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9003002017000365523092) (lf 1310776) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9224480056519836713138)) (node (node (lf 10403094675) (lf 7084369463003828371480) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136297) (lf 1044923083607834632) (lf 66524279136297) (lf 66524279136297)) (node (lf 1663131) (lf 7231916403891613597738) (lf 1663131) (lf 1663131)) (lf 1711436586065756268)) (node (node (lf 156136825323532) (lf 100066832859176) (lf 156136825323532) (lf 156136825323532)) (node (lf 106115624304816) (lf 792710503989641228) (lf 106115624304816) (lf 106115624304816)) (node (lf 15369543845) (lf 13153894456) (lf 15369543845) (lf 15369543845)) (lf 3260709)) (node (node (lf 57727649128457) (lf 9298167919530025418806) (lf 57727649128457) (lf 57727649128457)) (node (lf 14832771213) (lf 8707664924895688933396) (lf 14832771213) (lf 14832771213)) (lf 16980484331) (lf 3178861))) (node (node (node (lf 40134926082057) (lf 136351656640566) (lf 40134926082057) (lf 40134926082057)) (node (lf 105564995944616) (lf 122608164323366) (lf 105564995944616) (lf 105564995944616)) (node (lf 1827015) (lf 747687701855387684) (lf 1827015) (lf 1827015)) (lf 1135041812513980628)) (node (node (lf 116558434312324) (lf 9372026936926361485336) (lf 116558434312324) (lf 116558434312324)) (node (lf 12685041835) (lf 96766150443016) (lf 12685041835) (lf 12685041835)) (node (lf 794719) (lf 107763548586026) (lf 794719) (lf 794719)) (lf 2089087)) (node (node (lf 123705863954585) (lf 9371846801737359360040) (lf 123705863954585) (lf 123705863954585)) (node (lf 5302198343) (lf 129751768203276) (lf 5302198343) (lf 5302198343)) (node (lf 1908841) (lf 16376103028) (lf 1908841) (lf 1908841)) (lf 3309873)) (node (node (lf 1044931881915957384) (lf 9298239982621621616704) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 100948774286038799349235726) (lf 765702107344224292) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 13503584177088541573222) (lf 3187075)))) (node (node (node (node (lf 1138821) (lf 109961363914776) (lf 1138821) (lf 1138821)) (node (lf 59926672416805) (lf 122608164077576) (lf 59926672416805) (lf 59926672416805)) (node (lf 15101206735) (lf 103365502828586) (lf 15101206735) (lf 15101206735)) (lf 62129856716849)) (node (node (lf 2885804043) (lf 138553498501216) (lf 2885804043) (lf 2885804043)) (node (lf 7852040213) (lf 1540179) (lf 7852040213) (lf 7852040213)) (node (lf 16711885013) (lf 97867541135396) (lf 16711885013) (lf 16711885013)) (lf 13872496543863466164280)) (node (node (lf 10330573028832560988180) (lf 139648580960286) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 16980091053) (lf 738678309214519308) (lf 16980091053) (lf 16980091053)) (node (lf 876645) (lf 11811618864) (lf 876645) (lf 876645)) (lf 3293449)) (node (node (lf 10847144912192706764806) (lf 138550679928886) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 128107132035269) (lf 1098966279941685268) (lf 128107132035269) (lf 128107132035269)) (lf 136905372803241) (lf 3162443))) (node (node (node (lf 9463472261) (lf 139648580960286) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511117) (lf 116009483894820) (lf 103915728511117) (lf 103915728511117)) (node (lf 64327135043605) (lf 855781796473192498) (lf 64327135043605) (lf 64327135043605)) (lf 132507057660081)) (node (node (lf 1215988393071165446) (lf 9150341748868272947224) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1107989974220161174) (lf 6272559592575707807752) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 104576584825608356753915930) (lf 792724797640802342) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17114833147)) (node (node (lf 1269787) (lf 9371846796239801221150) (lf 1269787) (lf 1269787)) (node (lf 17114325151) (lf 9002749775282748817420) (lf 17114325151) (lf 17114325151)) (node (lf 7315693605) (lf 8707908135768241799218) (lf 7315693605) (lf 7315693605)) (lf 3391773)) (node (node (lf 57727649128487) (lf 139653010145376) (lf 57727649128487) (lf 57727649128487)) (node (lf 1663115) (lf 9002776801278559600660) (lf 1663115) (lf 1663115)) (lf 16846282987) (lf 3408225))) (node (node (node (lf 4765048839) (lf 1638472) (lf 4765048839) (lf 4765048839)) (node (lf 62126769446957) (lf 1004396186398179364) (lf 62126769446957) (lf 62126769446957)) (node (lf 778263) (lf 1062957274937262148) (lf 778263) (lf 778263)) (lf 8121131093)) (node (node (lf 204821) (lf 9371765728147973521432) (lf 204821) (lf 204821)) (node (lf 8120705081) (lf 6125057697579801018376) (lf 8120705081) (lf 8120705081)) (node (lf 6510321749) (lf 801734195918815274) (lf 6510321749) (lf 6510321749)) (lf 139105067245805)) (node (node (lf 10551960982613777399822) (lf 131952670539816) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115489988768) (lf 9002803818478277361676) (lf 106115489988768) (lf 106115489988768)) (node (lf 7449927719) (lf 15570108472) (lf 7449927719) (lf 7449927719)) (lf 3211559)) (node (node (lf 128104447402149) (lf 9372080996614564446262) (lf 128104447402149) (lf 128104447402149)) (node (lf 15906414733) (lf 1062930883168108564) (lf 15906414733) (lf 15906414733)) (lf 16175177957) (lf 3162479))) (node (node (node (lf 9740205152083657170950) (lf 113262583201856) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 131954281685160) (lf 14966669354) (lf 131954281685160) (lf 131954281685160)) (node (lf 1630359) (lf 6567806592340562624548) (lf 1630359) (lf 1630359)) (lf 8121147447)) (node (node (lf 3691241495) (lf 92369580261406) (lf 3691241495) (lf 3691241495)) (node (lf 16845873323) (lf 1062924286098341896) (lf 16845873323) (lf 16845873323)) (node (lf 1843423) (lf 129753781469226) (lf 1843423) (lf 1843423)) (lf 14093884494345342271550)) (node (node (lf 123156108132504) (lf 9298167911833444024360) (lf 123156108132504) (lf 123156108132504)) (node (lf 15503843527) (lf 765699907113009166) (lf 15503843527) (lf 15503843527)) (node (lf 66527500509225) (lf 130855843250256) (lf 66527500509225) (lf 66527500509225)) (lf 3522869)) (node (node (lf 163834346438699) (lf 9372081002112122585152) (lf 163834346438699) (lf 163834346438699)) (node (lf 131405532717255) (lf 855774099891798052) (lf 131405532717255) (lf 131405532717255)) (lf 140203907735783) (lf 3416479)))) (node (node (node (node (lf 1204363) (lf 138548666662936) (lf 1204363) (lf 1204363)) (node (lf 103915728511147) (lf 116011094343692) (lf 103915728511147) (lf 103915728511147)) (node (lf 132506252353743) (lf 1098971778305130538) (lf 132506252353743) (lf 132506252353743)) (lf 62129454063665)) (node (node (lf 13624254603) (lf 139654083887216) (lf 13624254603) (lf 13624254603)) (node (lf 1499191) (lf 14966980688) (lf 1499191) (lf 1499191)) (node (lf 15101272217) (lf 1098968476816965668) (lf 15101272217) (lf 15101272217)) (lf 136905775554793)) (node (node (lf 84122774184073) (lf 9371765731446508404766) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738356211743) (lf 87970325921804) (lf 35738356211743) (lf 35738356211743)) (node (lf 1925349) (lf 107763951239216) (lf 1925349) (lf 1925349)) (lf 3244301)) (node (node (lf 100066833784966) (lf 123158187999296) (lf 100066833784966) (lf 100066833784966)) (node (lf 128107668971721) (lf 6567779561946705330196) (lf 128107668971721) (lf 128107668971721)) (lf 9150666052579048063144) (lf 3342673))) (node (node (node (lf 10000375941) (lf 113260972589096) (lf 10000375941) (lf 10000375941)) (node (lf 130304812884133) (lf 116010423418930) (lf 130304812884133) (lf 130304812884133)) (node (lf 134704738771093) (lf 1098976176351641650) (lf 134704738771093) (lf 134704738771093)) (lf 1085498367919390896)) (node (node (lf 927828394254614662) (lf 105563317338136) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4362543159) (lf 8707529810309797806088) (lf 4362543159) (lf 4362543159)) (node (lf 2056413) (lf 1062940778772758566) (lf 2056413) (lf 2056413)) (lf 17114816755)) (node (node (lf 10671579283) (lf 9298167906335885885470) (lf 10671579283) (lf 10671579283)) (node (lf 35738356228145) (lf 6567806579146423091212) (lf 35738356228145) (lf 35738356228145)) (node (lf 16443580645) (lf 129754318340146) (lf 16443580645) (lf 16443580645)) (lf 3359007)) (node (node (lf 31339370061861) (lf 139654620758136) (lf 31339370061861) (lf 31339370061861)) (node (lf 15906513099) (lf 846773496901402644) (lf 15906513099) (lf 15906513099)) (lf 9224444023324234301610) (lf 3514795))) (node (node (node (lf 13355786375) (lf 1966192) (lf 13355786375) (lf 13355786375)) (node (lf 1369155862660481064) (lf 116011094540324) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 1777875) (lf 1071984265401319528) (lf 1777875) (lf 1777875)) (lf 139104664576213)) (node (node (lf 696341) (lf 9371810764144247308312) (lf 696341) (lf 696341)) (node (lf 35737953443865) (lf 6494001586253917896712) (lf 35737953443865) (lf 35737953443865)) (node (lf 761941) (lf 9002812842170206535722) (lf 761941) (lf 761941)) (lf 139104664395965)) (node (node (lf 105014032031887) (lf 8264961092519480180776) (lf 105014032031887) (lf 105014032031887)) (node (lf 11953940565910847266820) (lf 8707664920497642422284) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 16577798375) (lf 15972810808) (lf 16577798375) (lf 16577798375)) (lf 3162411)) (node (node (lf 97318121808009) (lf 8855392024062220468288) (lf 97318121808009) (lf 97318121808009)) (node (lf 1062963874826322060) (lf 12617678868) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 16980484325) (lf 3457393))) (node (node (node (lf 110512261111943) (lf 138551351017536) (lf 110512261111943) (lf 110512261111943)) (node (lf 16308953267) (lf 122608164405296) (lf 16308953267) (lf 16308953267)) (node (lf 6510288981) (lf 9002776810074652622884) (lf 6510288981) (lf 6510288981)) (lf 17114800375)) (node (node (lf 12282175639) (lf 9297915704756752678942) (lf 12282175639) (lf 12282175639)) (node (lf 12819194011) (lf 114358336749576) (lf 12819194011) (lf 12819194011)) (node (lf 1843297) (lf 7231925414389403238448) (lf 1843297) (lf 1843297)) (lf 1148555360443547838)) (node (node (lf 1351717) (lf 123156845821996) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 8707664921597154050062) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751488355205487591464) (lf 130857722298476) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3408193)) (node (node (lf 11611234443) (lf 9372081013107238862932) (lf 11611234443) (lf 11611234443)) (node (lf 8781650092566125297862) (lf 1098968479770247204) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 9372026984762366017742) (lf 3539325)))) (node (node (node (node (lf 1409359877) (lf 100066161770526) (lf 1409359877) (lf 1409359877)) (node (lf 95119232770189) (lf 122606285078542) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353737) (lf 936845490254381104) (lf 132506252353737) (lf 132506252353737)) (lf 132507192107241)) (node (node (lf 13624500363) (lf 86871619387416) (lf 13624500363) (lf 13624500363)) (node (lf 34638307581975) (lf 16376291444) (lf 34638307581975) (lf 34638307581975)) (node (lf 1007709) (lf 12617809956) (lf 1007709) (lf 1007709)) (lf 136905708437720)) (node (node (lf 119307280490633) (lf 8265006123018195828766) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953575607) (lf 1062937482385784844) (lf 12953575607) (lf 12953575607)) (node (lf 1990891) (lf 129754184122416) (lf 1990891) (lf 1990891)) (lf 3326223)) (node (node (lf 126456052375686) (lf 139650862661696) (lf 126456052375686) (lf 126456052375686)) (node (lf 8560226109437932765320) (lf 9002749779680795328532) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 9150666052578913616040) (lf 3490133))) (node (node (node (lf 13221666949) (lf 138549740404776) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488486564) (lf 127558315409512) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9003002018649834406084) (lf 114359947362360) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16846332147)) (node (node (lf 1204243) (lf 131951596797976) (lf 1204243) (lf 1204243)) (node (lf 35737953558569) (lf 765699906710355976) (lf 35737953558569) (lf 35737953558569)) (node (lf 1826971) (lf 134151559610406) (lf 1826971) (lf 1826971)) (lf 2056427)) (node (node (lf 1269899) (lf 9298275992726942973982) (lf 1269899) (lf 1269899)) (node (lf 106115691421873) (lf 8707628891700623392780) (lf 106115691421873) (lf 106115691421873)) (node (lf 15906676933) (lf 134153036005432) (lf 15906676933) (lf 15906676933)) (lf 3522847)) (node (node (lf 57728185999397) (lf 9150449851752004452406) (lf 57728185999397) (lf 57728185999397)) (node (lf 14832771269) (lf 8781442893991406600212) (lf 14832771269) (lf 14832771269)) (lf 13429788191944845590572) (lf 3211625))) (node (node (node (lf 11208417415) (lf 105565330604086) (lf 11208417415) (lf 11208417415)) (node (lf 106114751766697) (lf 14161313828) (lf 106114751766697) (lf 106114751766697)) (node (lf 1777815) (lf 15839002732) (lf 1777815) (lf 1777815)) (lf 139104664461525)) (node (node (lf 954846693886673028) (lf 9371846792941266337816) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12819341491) (lf 765686707202113544) (lf 12819341491) (lf 12819341491)) (node (lf 16980386013) (lf 11408965674) (lf 16980386013) (lf 16980386013)) (lf 1139548161054572732)) (node (node (lf 8191210140627843104910) (lf 8855301938875533361192) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 15369674949) (lf 1062952875548573708) (lf 15369674949) (lf 15369674949)) (node (lf 16040911015) (lf 13960183888) (lf 16040911015) (lf 16040911015)) (lf 3326251)) (node (node (lf 792726454291169416) (lf 8855446067257749012544) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1695823) (lf 8781713109969049321492) (lf 1695823) (lf 1695823)) (lf 9298240007368016167084) (lf 3424633))) (node (node (node (lf 900803497552822404) (lf 131954818023496) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3825623061) (lf 1062972119552196658) (lf 3825623061) (lf 3825623061)) (node (lf 6510288969) (lf 846773497975144484) (lf 6510288969) (lf 6510288969)) (lf 16577880247)) (node (node (lf 12282224791) (lf 9371720695450234617886) (lf 12282224791) (lf 12282224791)) (node (lf 855787295240175770) (lf 6051198665889813790732) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1585320401457348688) (lf 9002812845468741419056) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3162371)) (node (node (lf 94569275629700) (lf 8264961094718503436332) (lf 94569275629700) (lf 94569275629700)) (node (lf 57730333745221) (lf 747685509006147604) (lf 57730333745221) (lf 57730333745221)) (lf 136904835915977) (lf 3547567)) (node (node (lf 1417261) (lf 9372063014101892137072) (lf 1417261) (lf 1417261)) (node (lf 8781650092016033906830) (lf 801732003874881574) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1144046262788341966) (lf 3441023))))) (node (node (node (node (node (lf 90119) (lf 1245208) (lf 90119) (lf 90119)) (node (lf 59926403964965) (lf 1004399483054063624) (lf 59926403964965) (lf 59926403964965)) (node (lf 62128917192777) (lf 11141382182) (lf 62128917192777) (lf 62128917192777)) (lf 62129856946225)) (node (node (lf 1138699) (lf 138552290541646) (lf 1138699) (lf 1138699)) (node (lf 3825508373) (lf 129757338239032) (lf 3825508373) (lf 3825508373)) (node (lf 8120901657) (lf 801730897383931940) (lf 8120901657) (lf 8120901657)) (lf 2039929)) (node (node (lf 48932092846089) (lf 131951999451166) (lf 48932092846089) (lf 48932092846089)) (node (lf 1126004372394033306) (lf 8559955859918876213260) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1013431976714698912) (lf 1062946276330897456) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3178761)) (node (node (lf 1324087979945549830) (lf 123157516910646) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 128106595147973) (lf 103364831641620) (lf 128106595147973) (lf 128106595147973)) (lf 136904835899561) (lf 3342661))) (node (node (node (lf 4630618117) (lf 131951999451166) (lf 4630618117) (lf 4630618117)) (node (lf 103915728511141) (lf 1062972117538930708) (lf 103915728511141) (lf 103915728511141)) (node (lf 1990867) (lf 11812470832) (lf 1990867) (lf 1990867)) (lf 132507191877809)) (node (node (lf 11610988677) (lf 9371657641756916432920) (lf 11610988677) (lf 11610988677)) (node (lf 135802505322663) (lf 630578718380752904) (lf 135802505322663) (lf 135802505322663)) (node (lf 1007691) (lf 129753378816036) (lf 1007691) (lf 1007691)) (lf 8523849851)) (node (node (lf 972861642219094152) (lf 8265042151815214858270) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 140200686117023) (lf 738667308461096972) (lf 140200686117023) (lf 140200686117023)) (node (lf 7047258181) (lf 11945836594) (lf 7047258181) (lf 7047258181)) (lf 3490073)) (node (node (lf 57727112241189) (lf 131956428636256) (lf 57727112241189) (lf 57727112241189)) (node (lf 1486246156383641610) (lf 7231889370199221420052) (lf 1486246156383641610) (lf 1486246156383641610)) (lf 16846266603) (lf 3359067))) (node (node (node (lf 2617319431) (lf 123156845821996) (lf 2617319431) (lf 2617319431)) (node (lf 1450033) (lf 1728672) (lf 1450033) (lf 1450033)) (node (lf 729171) (lf 129754989854828) (lf 729171) (lf 729171)) (lf 2007157)) (node (node (lf 12013707411) (lf 8264961083723387158552) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136281) (lf 1062937482117349384) (lf 66524279136281) (lf 66524279136281)) (node (lf 2056347) (lf 8707655929791062081578) (lf 2056347) (lf 2056347)) (lf 1711436586065756252)) (node (node (lf 1302559) (lf 105564391079976) (lf 1302559) (lf 1302559)) (node (lf 106115624304800) (lf 846773496364531724) (lf 106115624304800) (lf 106115624304800)) (node (lf 1892455) (lf 13959299128) (lf 1892455) (lf 1892455)) (lf 3309861)) (node (node (lf 57728185999369) (lf 9371954895824997842998) (lf 57728185999369) (lf 57728185999369)) (node (lf 15906513037) (lf 9002812830075578630164) (lf 15906513037) (lf 15906513037)) (lf 139104127639725) (lf 3195245))) (node (node (node (lf 9740061028098481635332) (lf 138550679928886) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1080969475564863656) (lf 122608164356138) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 2023647) (lf 8560036937906308562980) (lf 2023647) (lf 2023647)) (lf 1135043461982748884)) (node (node (lf 1237015) (lf 9298275989428408090648) (lf 1237015) (lf 1237015)) (node (lf 12685041819) (lf 8707664918298619166728) (lf 12685041819) (lf 12685041819)) (node (lf 778319) (lf 8707908131370195288106) (lf 778319) (lf 778319)) (lf 14093884496544902529118)) (node (node (lf 123708011454623) (lf 8855364989270316662824) (lf 123708011454623) (lf 123708011454623)) (node (lf 13893181639) (lf 134149814779916) (lf 13893181639) (lf 13893181639)) (node (lf 66528037642313) (lf 130855037943876) (lf 66528037642313) (lf 66528037642313)) (lf 3326257)) (node (node (lf 1044931881915941000) (lf 9372026958916594040896) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 100949364644900102929465358) (lf 792723705108496420) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 13503521126143666995278) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 113259898847256) (lf 1204357) (lf 1204357)) (node (lf 59926672416781) (lf 1044957718224109576) (lf 59926672416781) (lf 59926672416781)) (node (lf 16174948559) (lf 882798996190953514) (lf 16174948559) (lf 16174948559)) (lf 62129722695761)) (node (node (lf 9597722763) (lf 139653010145376) (lf 9597722763) (lf 9597722763)) (node (lf 1387139474911428628) (lf 1728700) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 14564368537) (lf 103365099323428) (lf 14564368537) (lf 14564368537)) (lf 13872496543863466033208)) (node (node (lf 10330573028832560988168) (lf 7084369466302363254814) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 139101174472877) (lf 747685508469276684) (lf 139101174472877) (lf 139101174472877)) (node (lf 876647) (lf 1062952877964492848) (lf 876647) (lf 876647)) (lf 3326217)) (node (node (lf 100616656707719) (lf 139650191573046) (lf 100616656707719) (lf 100616656707719)) (node (lf 114912455598217) (lf 10738630676) (lf 114912455598217) (lf 114912455598217)) (lf 132506789159081) (lf 3359055))) (node (node (node (lf 10000343173) (lf 1376296) (lf 10000343173) (lf 10000343173)) (node (lf 130304812916909) (lf 122606553661476) (lf 130304812916909) (lf 130304812916909)) (node (lf 102762974726248130400632900) (lf 936846589766008882) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 132506789224625)) (node (node (lf 1216014781350232070) (lf 94568200896536) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 1107986125593821334) (lf 6493920521460625080328) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827037) (lf 8560081975002093977638) (lf 1827037) (lf 1827037)) (lf 16980599027)) (node (node (lf 253979) (lf 9150539910550412492830) (lf 253979) (lf 253979)) (node (lf 140200551833759) (lf 90169349013516) (lf 140200551833759) (lf 140200551833759)) (node (lf 7852564549) (lf 8781695112063214223410) (lf 7852564549) (lf 7852564549)) (lf 3440925)) (node (node (lf 31338833174537) (lf 138554572243056) (lf 31338833174537) (lf 31338833174537)) (node (lf 15772278987) (lf 93468420816916) (lf 15772278987) (lf 15772278987)) (lf 16040943819) (lf 3440993))) (node (node (node (lf 9597689991) (lf 1687630) (lf 9597689991) (lf 9597689991)) (node (lf 62126769446953) (lf 950356289404665892) (lf 62126769446953) (lf 62126769446953)) (node (lf 974919) (lf 13154648132) (lf 974919) (lf 974919)) (lf 8389566549)) (node (node (lf 5704458261) (lf 7822284261949826400280) (lf 5704458261) (lf 5704458261)) (node (lf 3825541145) (lf 6493992579054663139336) (lf 3825541145) (lf 3825541145)) (node (lf 8389402717) (lf 7231925411090868355114) (lf 8389402717) (lf 8389402717)) (lf 139105067245757)) (node (node (lf 88521357615247) (lf 136350717116456) (lf 88521357615247) (lf 88521357615247)) (node (lf 1613893) (lf 96766418878476) (lf 1613893) (lf 1613893)) (node (lf 7986798631) (lf 1071986461069115448) (lf 7986798631) (lf 7986798631)) (lf 3227943)) (node (node (lf 97318121824393) (lf 7822320312737077985344) (lf 97318121824393) (lf 97318121824393)) (node (lf 15906611341) (lf 1098959680723943444) (lf 15906611341) (lf 15906611341)) (lf 16980517101) (lf 3244399))) (node (node (node (lf 9740205152083657170948) (lf 123158187999296) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1080969475564863656) (lf 1004400585250062384) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 2023575) (lf 765702100364902436) (lf 2023575) (lf 2023575)) (lf 7986896951)) (node (node (lf 10268893331) (lf 6715371534432717832222) (lf 10268893331) (lf 10268893331)) (node (lf 12819259563) (lf 1098953083654176776) (lf 12819259563) (lf 12819259563)) (node (lf 1827023) (lf 134151828045866) (lf 1827023) (lf 1827023)) (lf 140204578824383)) (node (node (lf 1008911880453079192) (lf 9371954888128416448552) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 15503777927) (lf 792721504877281294) (lf 15503777927) (lf 15503777927)) (node (lf 108807751488355205487820840) (lf 129757942218856) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3277113)) (node (node (lf 1342130966025822218) (lf 9150512912042392404040) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 113813078204559) (lf 936838893184614436) (lf 113813078204559) (lf 113813078204559)) (lf 132507192058063) (lf 3441021)))) (node (node (node (node (lf 80273610948740) (lf 139648178307096) (lf 80273610948740) (lf 80273610948740)) (node (lf 97318390292621) (lf 122608164110348) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206729) (lf 11409817642) (lf 15101206729) (lf 15101206729)) (lf 13577312605488510992464)) (node (node (lf 10403045515) (lf 138555109113976) (lf 10403045515) (lf 10403045515)) (node (lf 31339772796967) (lf 15571083368) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711885001) (lf 11006312484) (lf 16711885001) (lf 16711885001)) (lf 136905641238745)) (node (node (lf 88520954929289) (lf 7379562407478526738462) (lf 88520954929289) (lf 88520954929289)) (node (lf 69823350956087) (lf 103364831576076) (lf 69823350956087) (lf 69823350956087)) (node (lf 1990885) (lf 114361021104176) (lf 1990885) (lf 1990885)) (lf 3293453)) (node (node (lf 126456052383911) (lf 131954281152576) (lf 126456052383911) (lf 126456052383911)) (node (lf 119311039013001) (lf 738671706507608084) (lf 119311039013001) (lf 119311039013001)) (lf 8855486620552901755048) (lf 3375445))) (node (node (node (lf 11074117765) (lf 123156577386536) (lf 11074117765) (lf 11074117765)) (node (lf 130303739076749) (lf 122607493185586) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510330671253) (lf 11946688562) (lf 121510330671253) (lf 121510330671253)) (lf 1085498367650955440)) (node (node (lf 113259295359110) (lf 109961363914776) (lf 113259295359110) (lf 113259295359110)) (node (lf 3825655849) (lf 9002677715489687502856) (lf 3825655849) (lf 3825655849)) (node (lf 1810587) (lf 11140530214) (lf 1810587) (lf 1810587)) (lf 17114816747)) (node (node (lf 10671579275) (lf 9371954882630858309662) (lf 10671579275) (lf 10671579275)) (node (lf 175926223028280) (lf 765688906225369100) (lf 175926223028280) (lf 175926223028280)) (node (lf 15638241477) (lf 130853829984306) (lf 15638241477) (lf 15638241477)) (lf 3408159)) (node (node (lf 26940786647049) (lf 139654889193596) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027415693) (lf 7231916391796985692180) (lf 14027415693) (lf 14027415693)) (lf 1941613) (lf 3539297))) (node (node (node (lf 10134610055) (lf 2031736) (lf 10134610055) (lf 10134610055)) (node (lf 1369155863667154988) (lf 122608164306980) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1827033) (lf 1099005863165591656) (lf 1827033) (lf 1827033)) (lf 139104933028069)) (node (node (lf 117108257235091) (lf 7600959361861928157208) (lf 117108257235091) (lf 117108257235091)) (node (lf 66524816023577) (lf 747672308692598792) (lf 66524816023577) (lf 66524816023577)) (node (lf 1024093) (lf 97867943788586) (lf 1024093) (lf 1024093)) (lf 139104127525053)) (node (node (lf 105014031999119) (lf 7379562412976084877352) (lf 105014031999119) (lf 105014031999119)) (node (lf 1459221260487139332) (lf 97865930522636) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 15638257863) (lf 16375513144) (lf 15638257863) (lf 15638257863)) (lf 3195179)) (node (node (lf 128104984289445) (lf 9150539929242110165056) (lf 128104984289445) (lf 128104984289445)) (node (lf 1062970472298791052) (lf 8707745989688981749780) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 139104127590573) (lf 3482023))) (node (node (node (lf 92919001325701) (lf 139650862661696) (lf 92919001325701) (lf 92919001325701)) (node (lf 16308920467) (lf 1044957720908464176) (lf 16308920467) (lf 16308920467)) (node (lf 5973385289) (lf 93469494558756) (lf 5973385289) (lf 5973385289)) (lf 16712130791)) (node (node (lf 10671546515) (lf 9371702681051725103134) (lf 10671546515) (lf 10671546515)) (node (lf 16845889707) (lf 127552476479496) (lf 16845889707) (lf 16845889707)) (node (lf 12986944728738600517712) (lf 8560090987698906873904) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1148555359906676926)) (node (node (lf 10773348923201055662084) (lf 131952938975276) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 57729259986953) (lf 9529917454) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751488355205353373736) (lf 134156257230956) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3440961)) (node (node (lf 15772000427) (lf 9298276029010826690656) (lf 15772000427) (lf 15772000427)) (node (lf 8191291231262545068174) (lf 11007164452) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1144046262788374758) (lf 3359103)))) (node (node (node (node (lf 2483101701) (lf 105563719991326) (lf 2483101701) (lf 2483101701)) (node (lf 130303739125925) (lf 116009215361044) (lf 130303739125925) (lf 130303739125925)) (node (lf 1080987069898670280) (lf 1044931881311469616) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 132507192107217)) (node (node (lf 7453250302387237781643) (lf 6715326495137909162008) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015642841255) (lf 16376389748) (lf 105015642841255) (lf 105015642841255)) (node (lf 761883) (lf 107763145932836) (lf 761883) (lf 761883)) (lf 1121531563521933528)) (node (node (lf 119307817394313) (lf 8855301933377975222302) (lf 119307817394313) (lf 119307817394313)) (node (lf 12953575583) (lf 10738565132) (lf 12953575583) (lf 12953575583)) (node (lf 133056612319460) (lf 130853695766576) (lf 133056612319460) (lf 133056612319460)) (lf 3391763)) (node (node (lf 1384489) (lf 138551887888456) (lf 1384489) (lf 1384489)) (node (lf 8560262138234951729288) (lf 90169885884436) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7449976939) (lf 3539285))) (node (node (node (lf 13221798021) (lf 139649252048936) (lf 13221798021) (lf 13221798021)) (node (lf 8707655931444491223180) (lf 129756533358700) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8117540287063797563540) (lf 127554087092280) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16443662515)) (node (node (lf 3422724115) (lf 136349643374616) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558553) (lf 792721504474628104) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728715) (lf 6567833617236861780010) (lf 1728715) (lf 1728715)) (lf 2072701)) (node (node (lf 156132396138508) (lf 9372080983420424912926) (lf 156132396138508) (lf 156132396138508)) (node (lf 106115691421857) (lf 9002776796880513089548) (lf 106115691421857) (lf 106115691421857)) (node (lf 15906676901) (lf 1540152) (lf 15906676901) (lf 15906676901)) (lf 3178789)) (node (node (lf 57727112224777) (lf 9298023804341949300790) (lf 57727112224777) (lf 57727112224777)) (node (lf 15906513093) (lf 9002803822876323872788) (lf 15906513093) (lf 15906513093)) (lf 13429788193594314358828) (lf 3228009))) (node (node (node (lf 13356032135) (lf 109963377180726) (lf 13356032135) (lf 13356032135)) (node (lf 132503030833321) (lf 14966620196) (lf 132503030833321) (lf 132503030833321)) (node (lf 1728711) (lf 15973220462) (lf 1728711) (lf 1728711)) (lf 1135043461982863588)) (node (node (lf 116558434312338) (lf 8855364980474223640600) (lf 116558434312338) (lf 116558434312338)) (node (lf 12819341483) (lf 6567833598545164107784) (lf 12819341483) (lf 12819341483)) (node (lf 1810645) (lf 1062952877561839658) (lf 1810645) (lf 1810645)) (lf 1139548160517701820)) (node (node (lf 8191210140627843072142) (lf 9150449844055423057960) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 14295801989) (lf 12617613324) (lf 14295801989) (lf 14295801989)) (node (lf 16577781927) (lf 15570796648) (lf 16577781927) (lf 16577781927)) (lf 3178801)) (node (node (lf 1044931881915957412) (lf 9150593972437638709312) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 61028331806795) (lf 9003074038853966594068) (lf 61028331806795) (lf 61028331806795)) (lf 1957999) (lf 3449251))) (node (node (node (lf 900812293645844612) (lf 136352864600136) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7852204083) (lf 14161428530) (lf 7852204083) (lf 7852204083)) (node (lf 8120967257) (lf 8560081973902582349860) (lf 8120967257) (lf 8120967257)) (lf 17114783975)) (node (node (lf 12282159239) (lf 100066161770526) (lf 12282159239) (lf 12282159239)) (node (lf 1126004373065187498) (lf 6272559594774731063308) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1585320401457315920) (lf 97868346441776) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3227907)) (node (node (lf 125355869667493) (lf 8855337969871575646252) (lf 125355869667493) (lf 125355869667493)) (node (lf 57729259970569) (lf 765699907515662356) (lf 57729259970569) (lf 57729259970569)) (lf 136904835915945) (lf 3178821)) (node (node (lf 26941055131685) (lf 9372081028500401651824) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 91270202982438) (lf 1712209) (lf 1712209)) (lf 1144045712696983758) (lf 3473791))))) (node (node (node (node (node (lf 1161938600137375748) (lf 100065759117336) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 59926403964941) (lf 1004400582565707784) (lf 59926403964941) (lf 59926403964941)) (node (lf 1513271052884099144) (lf 792727003643379754) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 62129856913489)) (node (node (lf 1006739467) (lf 139651802185806) (lf 1006739467) (lf 1006739467)) (node (lf 7852204069) (lf 1826872) (lf 7852204069) (lf 7852204069)) (node (lf 15101272277) (lf 8707664933691781955620) (lf 15101272277) (lf 15101272277)) (lf 66528306077753)) (node (node (lf 10330428896601853558792) (lf 136350046027806) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953559213) (lf 8707529812508821061644) (lf 12953559213) (lf 12953559213)) (node (lf 1013431976446263456) (lf 1071953475719856176) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3211529)) (node (node (lf 1324114369164148775) (lf 131953610063926) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 128107132035271) (lf 1044923084413141012) (lf 128107132035271) (lf 128107132035271)) (lf 128108474212521) (lf 3375433))) (node (node (node (lf 4630683653) (lf 136350046027806) (lf 4630683653) (lf 4630683653)) (node (lf 97318390243469) (lf 14161182740) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728659) (lf 97867272749106) (lf 1728659) (lf 1728659)) (lf 132507057856721)) (node (node (lf 94567463469188) (lf 6715371531134182948888) (lf 94567463469188) (lf 94567463469188)) (node (lf 855784546461073558) (lf 720654014831771656) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 614427) (lf 134151425392676) (lf 614427) (lf 614427)) (lf 8389615723)) (node (node (lf 972865490711134344) (lf 9150485867354883948574) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12819292319) (lf 846766899294666764) (lf 12819292319) (lf 12819292319)) (node (lf 7047258149) (lf 12617924658) (lf 7047258149) (lf 7047258149)) (lf 3522841)) (node (node (lf 31339370061863) (lf 136354475212896) (lf 31339370061863) (lf 31339370061863)) (node (lf 1695947) (lf 8560054943508725055508) (lf 1695947) (lf 1695947)) (lf 15906726091) (lf 3318163))) (node (node (node (lf 2617368583) (lf 1490998) (lf 2617368583) (lf 2617368583)) (node (lf 35737416605737) (lf 1826976) (lf 35737416605737) (lf 35737416605737)) (node (lf 974937) (lf 134153036365940) (lf 974937) (lf 974937)) (lf 68727597867093)) (node (node (lf 7748434236364146507923) (lf 9150404799263056248856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543145) (lf 1098966279136378888) (lf 4362543145) (lf 4362543145)) (node (lf 9224371956932425629850) (lf 9002803834970951778346) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1711436586065690716)) (node (node (lf 10551960965571011592206) (lf 113260972589096) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 869299194305052832) (lf 7231916387398939181068) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7449944167) (lf 1062977062656868408) (lf 7449944167) (lf 7449944167)) (lf 3326245)) (node (node (lf 97318121824421) (lf 9298276005921082507318) (lf 97318121824421) (lf 97318121824421)) (node (lf 15906611397) (lf 97866467393556) (lf 15906611397) (lf 15906611397)) (lf 15906726061) (lf 3244397))) (node (node (node (lf 9740205152082650513412) (lf 139650191573046) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 131953275011240) (lf 1062972119015325738) (lf 131953275011240) (lf 131953275011240)) (node (lf 1826967) (lf 91270471270436) (lf 1826967) (lf 1826967)) (lf 2023543)) (node (node (lf 2080579607) (lf 9372062965723380514840) (lf 2080579607) (lf 2080579607)) (node (lf 16845873331) (lf 9002812823478508863496) (lf 16845873331) (lf 16845873331)) (node (lf 1040479) (lf 127554758180906) (lf 1040479) (lf 1040479)) (lf 14093884496544902398014)) (node (node (lf 123708011454617) (lf 8855446054063609479208) (lf 123708011454617) (lf 123708011454617)) (node (lf 15503794375) (lf 738678309348737038) (lf 15503794375) (lf 15503794375)) (node (lf 66528037642281) (lf 127557308317776) (lf 66528037642281) (lf 66528037642281)) (lf 3391797)) (node (node (lf 1400875) (lf 9298276011418640646208) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929432590) (lf 90170691354660) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 140203907735787) (lf 3375485)))) (node (node (node (node (lf 1138823) (lf 131951596797976) (lf 1138823) (lf 1138823)) (node (lf 59926403915789) (lf 1004392886252634124) (lf 59926403915789) (lf 59926403915789)) (node (lf 123709085573321) (lf 1044928582776586282) (lf 123709085573321) (lf 123709085573321)) (lf 62129722695729)) (node (node (lf 10403029131) (lf 136355548954736) (lf 10403029131) (lf 10403029131)) (node (lf 1387172460663029780) (lf 1540191) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 15101272265) (lf 1044925280483213348) (lf 15101272265) (lf 15101272265)) (lf 13872496543862660726840)) (node (node (lf 10330573028832560971784) (lf 8264961087021922041886) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 138551351550124) (lf 765699906978791436) (lf 138551351550124) (lf 138551351550124)) (node (lf 1594336947366314084) (lf 12617908272) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3178765)) (node (node (lf 127005875314855) (lf 113262583201856) (lf 127005875314855) (lf 127005875314855)) (node (lf 128107668906181) (lf 6272631656766815633428) (lf 128107668906181) (lf 128107668906181)) (lf 136904835670185) (lf 3440975))) (node (node (node (lf 11074084997) (lf 105564391079976) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577741) (lf 122606687879206) (lf 130304007577741) (lf 130304007577741)) (node (lf 102762089264516544363790356) (lf 1044932980823097394) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1085498367919587536)) (node (node (lf 113810124955787) (lf 9150359763266782461976) (lf 113810124955787) (lf 113810124955787)) (node (lf 1107989974220062870) (lf 6567707497755597504520) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1810643) (lf 96768163708966) (lf 1810643) (lf 1810643)) (lf 16980599019)) (node (node (lf 221203) (lf 9298113863140357341214) (lf 221203) (lf 221203)) (node (lf 1144019871287656606) (lf 91268860657676) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 6778560549) (lf 8781713126461723738162) (lf 6778560549) (lf 6778560549)) (lf 3490077)) (node (node (lf 57728185999399) (lf 139654083887216) (lf 57728185999399) (lf 57728185999399)) (node (lf 15772246155) (lf 6567833605142233874452) (lf 15772246155) (lf 15772246155)) (lf 16040943787) (lf 3473761))) (node (node (node (lf 10134560903) (lf 1736788) (lf 10134560903) (lf 10134560903)) (node (lf 1369129474381414440) (lf 1004399484933111844) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 974871) (lf 13959954512) (lf 974871) (lf 974871)) (lf 139104933028083)) (node (node (lf 5704458261) (lf 8265006119719660945432) (lf 5704458261) (lf 5704458261)) (node (lf 8120639529) (lf 8560027915313891016712) (lf 8120639529) (lf 8120639529)) (node (lf 794717) (lf 8560090984400371990570) (lf 794717) (lf 794717)) (lf 139105067180221)) (node (node (lf 88521357582479) (lf 139649252048936) (lf 88521357582479) (lf 88521357582479)) (node (lf 1459221260487163973) (lf 7231925394598193938444) (lf 1459221260487163973) (lf 1459221260487163973)) (node (lf 6912794663) (lf 1099008059235991608) (lf 6912794663) (lf 6912794663)) (lf 3309863)) (node (node (lf 128104984289447) (lf 9150485886046581620800) (lf 128104984289447) (lf 128104984289447)) (node (lf 1062970472298791108) (lf 9932570644) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 139104396091565) (lf 3285391))) (node (node (node (lf 92919001325703) (lf 131954281152576) (lf 92919001325703) (lf 92919001325703)) (node (lf 1466419) (lf 122607358115888) (lf 1466419) (lf 1466419)) (node (lf 9076798002143725928598) (lf 846770199440212004) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 8523800631)) (node (node (lf 10671562903) (lf 7084306415907579953182) (lf 10671562903) (lf 10671562903)) (node (lf 12819259547) (lf 9127264264) (lf 12819259547) (lf 12819259547)) (node (lf 2089183) (lf 801737494453698608) (lf 2089183) (lf 2089183)) (lf 140204310388927)) (node (node (lf 123158188531870) (lf 105564659515436) (lf 123158188531870) (lf 123158188531870)) (node (lf 1035941177416278150) (lf 93468018163726) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 108807456308923179341512744) (lf 130857453863016) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3350935)) (node (node (lf 1342130966025822218) (lf 9150666034429723279432) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 131405532717199) (lf 1044925284241702948) (lf 131405532717199) (lf 131405532717199)) (lf 140203773485263) (lf 3473789)))) (node (node (node (node (lf 1089541) (lf 92369580261406) (lf 1089541) (lf 1089541)) (node (lf 130304007577771) (lf 1062972117002059788) (lf 130304007577771) (lf 130304007577771)) (node (lf 16174948553) (lf 801737501433020464) (lf 16174948553) (lf 16174948553)) (lf 13577312605488242360368)) (node (node (lf 11476787339) (lf 139654620758136) (lf 11476787339) (lf 11476787339)) (node (lf 34638441930791) (lf 15839518828) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564270233) (lf 1062952877159186468) (lf 14564270233) (lf 14564270233)) (lf 1121531563521933528)) (node (node (lf 88520954912905) (lf 7600923336363444011038) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823350956063) (lf 882793497290637324) (lf 69823350956063) (lf 69823350956063)) (node (lf 1925351) (lf 127555160834096) (lf 1925351) (lf 1925351)) (lf 3162383)) (node (node (lf 126455112851590) (lf 136352327729216) (lf 126455112851590) (lf 126455112851590)) (node (lf 128107132035209) (lf 846766899831537684) (lf 128107132035209) (lf 128107132035209)) (lf 9150634525732254580904) (lf 3391829))) (node (node (node (lf 13221601413) (lf 131952670539816) (lf 13221601413) (lf 13221601413)) (node (lf 130304812884109) (lf 14966587448) (lf 130304812884109) (lf 130304812884109)) (node (lf 134705007206549) (lf 12617777208) (lf 134705007206549) (lf 134705007206549)) (lf 1085497268139327664)) (node (node (lf 113260302033034) (lf 113259898847256) (lf 113260302033034) (lf 113260302033034)) (node (lf 3825655833) (lf 738678308946083848) (lf 3825655833) (lf 3825655833)) (node (lf 1827019) (lf 12617826342) (lf 1827019) (lf 1827019)) (lf 2089211)) (node (node (lf 1302683) (lf 9298239963929923944478) (lf 1302683) (lf 1302683)) (node (lf 175926223028272) (lf 846770197829599244) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638241445) (lf 134152364916786) (lf 15638241445) (lf 15638241445)) (lf 3440927)) (node (node (lf 57727649128485) (lf 7822284278442500816950) (lf 57727649128485) (lf 57727649128485)) (node (lf 15906463941) (lf 8560081965106489327636) (lf 15906463941) (lf 15906463941)) (lf 68727060930605) (lf 3162467))) (node (node (node (lf 11208351879) (lf 2064508) (lf 11208351879) (lf 11208351879)) (node (lf 1369155863667154984) (lf 1044957720103157796) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1777863) (lf 15570567272) (lf 1777863) (lf 1777863)) (lf 139104933028053)) (node (node (lf 117108257235077) (lf 8855337958876459368472) (lf 117108257235077) (lf 117108257235077)) (node (lf 66524279021593) (lf 8560036922513145774088) (lf 66524279021593) (lf 66524279021593)) (node (lf 15101305045) (lf 1062942977796014122) (lf 15101305045) (lf 15101305045)) (lf 1139548161054703836)) (node (node (lf 8191075032088930599054) (lf 7822284270745919422504) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 14295834821) (lf 1062926485121597452) (lf 14295834821) (lf 14295834821)) (node (lf 15638257831) (lf 12752224318) (lf 15638257831) (lf 15638257831)) (lf 3244331)) (node (node (lf 128104447385737) (lf 9298113881832055013440) (lf 128104447385737) (lf 128104447385737)) (node (lf 1062970471896088716) (lf 8707908119275567382548) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 15906676909) (lf 3252619))) (node (node (node (lf 110512261243017) (lf 113263120072776) (lf 110512261243017) (lf 110512261243017)) (node (lf 133053122240658) (lf 14966718512) (lf 133053122240658) (lf 133053122240658)) (node (lf 8120901717) (lf 6567833613938326896676) (lf 8120901717) (lf 8120901717)) (lf 16712130743)) (node (node (lf 12282159251) (lf 94568603549726) (lf 12282159251) (lf 12282159251)) (node (lf 12013887643) (lf 130851011411976) (lf 12013887643) (lf 12013887643)) (node (lf 12986944728738600517712) (lf 8707664940288851722288) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1148553160883421374)) (node (node (lf 95119098552453) (lf 138550008840236) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729796874309) (lf 12617629710) (lf 57729796874309) (lf 57729796874309)) (node (lf 136905372803303) (lf 134156391448686) (lf 136905372803303) (lf 136905372803303)) (lf 3506497)) (node (node (lf 15771984011) (lf 9372063005305799114848) (lf 15771984011) (lf 15771984011)) (node (lf 8781650092566125297806) (lf 765703206855852070) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1080995317913796814) (lf 3383707)))) (node (node (node (node (lf 4630585349) (lf 109961766567966) (lf 4630585349) (lf 4630585349)) (node (lf 103915460059277) (lf 1004410478975811604) (lf 103915460059277) (lf 103915460059277)) (node (lf 696403) (lf 1062946279820984368) (lf 696403) (lf 696403)) (lf 132507192107185)) (node (node (lf 1155085) (lf 8264852997332330070040) (lf 1155085) (lf 1155085)) (node (lf 100617327796375) (lf 5460866824533992112136) (lf 100617327796375) (lf 100617327796375)) (node (lf 680011) (lf 114360215797796) (lf 680011) (lf 680011)) (lf 136905708339416)) (node (node (lf 720660063086346376) (lf 9150449838557864919070) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 17114341567) (lf 6272631652368769122316) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 134152230699056) (lf 1876069) (lf 1876069)) (lf 3375385)) (node (node (lf 26940786663461) (lf 139651399532616) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262142083443769480) (lf 6494019607249497178132) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7315742763) (lf 3359063))) (node (node (node (lf 7231862348606289805445) (lf 1409068) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8707709976289488486540) (lf 129757338665068) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 9003002018649834406036) (lf 129753110380600) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16577880243)) (node (node (lf 82814444134824463330082835) (lf 138548666662936) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 66524816023607) (lf 87970057486344) (lf 66524816023607) (lf 66524816023607)) (node (lf 2056403) (lf 792726996664057898) (lf 2056403) (lf 2056403)) (lf 68727732084845)) (node (node (lf 156136825372692) (lf 94569274638376) (lf 156136825372692) (lf 156136825372692)) (node (lf 106115691323553) (lf 93467883945996) (lf 106115691323553) (lf 106115691323553)) (node (lf 16443547845) (lf 12751192120) (lf 16443547845) (lf 16443547845)) (lf 3195173)) (node (node (lf 31339370061833) (lf 9371810780636921724982) (lf 31339370061833) (lf 31339370061833)) (node (lf 14027366541) (lf 96766955749396) (lf 14027366541) (lf 14027366541)) (lf 139104396091627) (lf 3309929))) (node (node (node (lf 1122313) (lf 113261912113206) (lf 1122313) (lf 1122313)) (node (lf 132504104607917) (lf 1004399485067329574) (lf 132504104607917) (lf 132504104607917)) (node (lf 2023635) (lf 16375873652) (lf 2023635) (lf 2023635)) (lf 1135043461982863572)) (node (node (lf 954846693886673028) (lf 9298167903037351002136) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12819341467) (lf 792708304966385672) (lf 12819341467) (lf 12819341467)) (node (lf 16980353237) (lf 12617859114) (lf 16980353237) (lf 16980353237)) (lf 9335178535360133824700)) (node (node (lf 8191210140077751713934) (lf 9298023796645367906344) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1026937276696404100) (lf 107761535320076) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15503777959) (lf 15839232108) (lf 15503777959) (lf 15503777959)) (lf 3211569)) (node (node (lf 8560081976655523119240) (lf 9298167925027583557696) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 61028331806735) (lf 134150351650836) (lf 61028331806735) (lf 61028331806735)) (lf 69826572574827) (lf 3506553))) (node (node (node (lf 7379454317793297612932) (lf 138551887888456) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3422855189) (lf 14966734898) (lf 3422855189) (lf 3422855189)) (node (lf 6510288921) (lf 8707655926492527198244) (lf 6510288921) (lf 6510288921)) (lf 17114783927)) (node (node (lf 6715326495144419672198) (lf 105563719991326) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1126004373065187482) (lf 6493920523659648335884) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1013431976714764496) (lf 103365904629808) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3252619)) (node (node (lf 1026915284316102788) (lf 9150485875051465343020) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 57729796874249) (lf 792721505279934484) (lf 57729796874249) (lf 57729796874249)) (lf 128108608430249) (lf 3195205)) (node (node (lf 26941055131661) (lf 9372081032898448162936) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750412361) (lf 1044926383753330726) (lf 53331750412361) (lf 53331750412361)) (lf 1974385) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p26814 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x136420c84fe8b7f16042df851c9d670c247594efb819604fa2dfc5bf0d5e1b5a746c53702f939a609f8e691d193be62788ef89dd31a947748d809df30c746c54ef789be10fa768c4cf1d551cce3b887770fee1ecc39987b11da2052271dc4231c751cee75580e70f6a05243bd873a9deb30dc623828717d13bce26286da9de3133c23f8eab02163bbe3d68eed8fba1c8a775c6750ce21472774c2fd1d5d39ce73981489d671ac436d4ea5862a3a947594ed589ce133c76a4ee789de0c940ac84c50de53b2676487329dcb0fa42fb4ee38d6a1acc28e4ebd884a1acc32147398e723af419b4ee189de1adc19586f89dbf108c26e843e9dbb108c21f443b86ae10ea76dc5310bb53b66211843a9daf1ecc3d84ed588fe3b0427c4ed3827e39b639587209b2f04b40738e6d0291020e6cb810a8103020400480828d43154429886a09da3112427c4ecf819a3a1620f8e849d9b179c2f5851c9d9712640914ec789ce3b1a764c7f70f513a362738e8c9d8f13e43d487f71d1b1ccc3fa8e8c9d8b12647404e8f89aa3a3a754c4eb1d513b0e3d9872f027d3a4623c841f1d213b0619a8ebf8f623af63d987769d7712542c4869e9d731ea475bc7f70fe93ad627085cd0db93ace273866f062a1b9a758c0d31d2d3abe273866f06321b9a756c32701f6362a747c3171d1d3a6674c872e9d5711fc27c4ea98916135c2814ea78dce3a963fa87f71d471dc419a4ea18cde0c5474a4e8789d63a1a6d0cda10d893a7e3f587e89d3b1fb43cc84309d371e6c74cc7b30fe21b123ccc7dd0f313a5e269841f08e610c46d28d849d2b139c3528e710dce3a4e3f487eb0ff13a46218810b0f2e1fac3904e8f89ce1a9473887e90fd61cd43fc8e8d8292113c3734e8b8d6e19cc744c4ef063e1bca743c4911cf13a1621887990fba1cb409f4e838d8a13e46d0cda10fd13a0607981229cff108c32c8dab0a3939f632286c48cab193c32a851c9cf7368c09f472b8fd61caa73cc4db0a0539de3d887b30fbd39d618985d51ce70cd439987f70ee139c635286c49cdf04b42ea8e6d827e39ae3998e698fee1ca2733c0ef1b1539961d784c69b8b13ac6e24e6389161a6a730c02902e9397e26e835708791d260488dca8abf019c3a487e30e0915762af855d08dd39762d785f49cb71adc72cc67f0de5395e3ef87258f661c9272ac091014d394e29f84390cc9394629885929c6f0a5c2a58e369c9f155c70d4e4d8ab617d2725c49508dd37562ad85af1baa066a724c46d0249391e31485310aae073c2c94e458a7e1972721c5a103d939062ab81cf1bfd38fe2a885f483db022c0f64e3d865e17bc05b4e3b89ae10fa71cc677092a163c34e4e378342061a71ac09703f138ce3a9873c9c63029c00480b08f071e9c3c14e2f9bf61cf2716c3b9079a131a715c6d1061d38a60628e2780660362712c3690029388e21583528f931cfc3e482509c4312242374e1f807610e407046a18c36165234cc69908b21a823dec7d70f79387609d81390029386e02b819a8e231f943884e1989c21b6a70bc7570dfe370270ac51b0be91bee37d80069c271d243f18e118eba093a707c53d0bb538360aa80b09c171f5c3e347279bde095a381c52d08560d521e3c3c7076e131a370c7030e4d1b6636c84b30dc1382602e846e9c0f15442ca4e058aa2164a701c7c90f89380601a823102f537e62cf8df89bff015c0cb4dfd8e221f263f2875e8e031c043e44dfb8fc61d226fcc0891bef37240f7474d807a150c0c046ff8dfe1d326fac05907e215641b74df38b3e07aa2d3c5a50b4e131a6f8c2511bdf1d243f1875c9bdb03f41574deb86da00526f4c5410c7a060c00682769bcf18f432e4de58e961d563f287549bc7071c6f0817f1baf14442898dd69bc3002400581970a2e07e26efc5a903f137764b78261127d376e01e8dd98a860d7a3a9c7e30ea5375e0cb8dd5801e07e21ecc45b055d0f4e1ec84b107a51c563d387149ba71f5c3c04dd1807a150c0bf4dcf8f8e1d063eb87409b9b025c6e5c5af03f137262dc8dc78ea61f8c3e14dc589ae121c2804dc38d9e08b42ed4dc1808e062205cc7f70e6502de05b800f017136fe31e86609b7b193444a4d779aee35c26ddc045128315240c44569928215a44bf4d779aea18046bb48d9939e0b2446c4db983c6076c29b85909b6f026c263459b8ab6168c2fe45998b3614442cc4db589d6108c243846e959f06ac0cf8ace87f313b41fc4db381220854053438f871e0e142374db18b5e17da6d7c6ef0bf136b618183a18d761ae428e439b8742115c1cd4dab8b5a16ac2634da9892e04926d3c497024d36963d585758fd61e5a2b9c5750a1215ca6d1c72b1b431fac3d5444b889e112c3734d9f89da0d941d3840907e90fe61b283f89b3b1adc37a4d9b89d6105426c84fe9b331ac436f45fb95a62b7c0d78ae08bf317ec28b85f89b2f1ccc3fb871e9b2b126409347ff8dce0bf639c87b30ffd04a62d884c6823f04a422d811e85f70bf426282fa9b27151c2d085e49b2303d4099815e9b1f14cc2c84d8d85960cd26c3c5c30ba614722eac4e9025a361a2e2c5c50baa14726c5c13702b1362624282c50d19361e1898d809b0b138c23984cb09f1360e6c182c9056e26ea6c1c8d10566231a6c0c0eb029135fe0478093098d35f62898d7b8072060a6bcc0c504ed) (q (ReplayFast.packedGroup 6 0x1ff46c047e3890e1f8a7dbc6451db93ed624282d105513ece2ce85210ade3ec62dc87a10f753ebe33486e49f5b04dc0af4fab805a01ea7d4c01301b13e9e33486e69ee719147b94fa587560f427d1c5390bb53e861d484c68fb7124428340fd81fa1f6a6d2c49109fd10b626586471b0a36942164f9f8aea1eac27c4f9d81ea00527cdc6691f331a943734f97826e055a7cacf4b0d8919963f686c48cbf199428a865e9e171f240ba4ef181ea031a767c55b03353a166d585f69cff19fc3794ded831a37b2730c03d1b87150c0c14dbb8e561f02003c00701410fd61d383f48e27163c1cd4007800e1c4a6cbc0c91dbd2b3e0168031087925d607e87f780a611ba3f5c35b1db11f961b283988fc7135c27f47dd807211023edc0f700291f5e3288e7e8f9f134c74247cb89c63bc2274c4e91b2d1f162698ece8e67138c39947c189aa3bea3dbc2071bf1091e12389748f67091c41f47a78a5e39823d2c4d51ce11e8e2718f0a8ef716946e144fd83522b3a272c1b11b75052e274814a8863138c27e43e389ca0f8a20fc41f086110b620f842c89f7138c27d46e789ce1b9a0a3c4e9028d1ba627386e88dcb139c37243e789ca0f9a1f0c4e507c10f9627283e48ed71dec3b5472f8f661cba003c7d7000d1c263eb87088eff1f943bf473f8fca1cfa3d0c7e50f8911463ee84508f271f743ed40bf8fd602fa3b3c7eb0ecd12ae3fb84aa8edf1dbc3e0478b8ede1e4a3c2c76f0f091c663d387188e171e9c385476d8f9e1db2287c7e30a1d0e963f183a48df71f8c37d471d8fc61f2a38bc7e30e2d143e3db850e89571e9425544518f46114237ec7a108a10e963c583a4817f1c7405f40078dfa001a7c9c549031513d627184f49f2303ac0a4c4e9029113de27184f68877122426e843a9f1f03bc0ac46eb89ce1baa6c4c66b1b113e3624c8f6a9ccf13c47334e7989de39e2381c0270e0536fe2a08dbe9b3b13bc6ce4643884a190a063c427018d141627585048a0713ac281450189d6140227fc4eb09fd110e2118442887b108c21e4441884611021fac4ed07e9141e275850687ef13b41fb43f389da0fca1fdc4ed07f51be627786f88de313bc37846f589de1bd27c5c0f31b290576278815c82af13c40ab4d8b89e2362a0acc4f102b1056e278815a8de713bc37946f789de1bda7bec48f1ef93cc61938f309e831aac79e4f2386463c8a75ec6791d79378e1088de29b37123c6cd4d9189e236422dfc69b0d323d0433885be82bf13c40af4f8986ce11ba7c3c3a707a93e1624a86978b121a5a7c1c4ed06ca11ba646c289051632327c0c38908dd3dfe19380fb05551c8e32687229efb13ac26c84150a01382e2dc87819c161e0277ec64d1ef93aae0968ee88e47107c26a87228f371e6c3f84e9d89d63bf23efc5370b291ec607981248e471b140698e9c821b138c75587b10f5a1ecc3ee87df0e460432768c4e31da1043624282d700c615ac0864f7d89aa3a12784c0ef1e1113e627184f89ef7058c7564f7989d6058c73342a98cd21a9426a864905521b127bbc7d90d113dd627480e702913dce0648edc8d5f1abc356851c8f131f743c44eef9dde041a7b0c7230fba1dd419a47318ef61cc2086cf6102193dc626d841a8feb1fdc27387f50dcd3dbe2758e789cef39dc3474ec79d8e11247b6c4470ffd3dae33b869e9ed30b0c335868e9cb313c41968e58885f107c2174f678196134c3258e909ecb13ac0b485029ec703347484f61889e1a3a4bec5670ad625f277bc48b1ded3d7e24c869a9d0b034c7424f5d8ce61a6a7adc0d3027d3d66267812d0e7713a439d4f578a6214727aac0e702153d4e32d851c887f108c26f843e9ea3032409f4d8189d20c646c04f1d89de3c723cdc7b30f351e363fb878c9e9f00ac0534f4d89b6043e27581630926140a083c10f0892041a7a5c4a9093604fa7a4c10b1e8f3bb43ba4ef788463bda75fc41f08ee034c32584d3086110ee211843a9cbf108c72f47d589c63c2c75f8d8c8fa71f543e94f4588b611b434d4f4389c2173436b4f418cea15dc34b4f3f89c21b5a79ec4ef0ce61bca77bc6571ded25d612689749e1f11e478745fb995a07142fd4f3b89c21b7279cc41107f139ce066813e8fd313a473942a98d1a0aa43f44f3789aa032c77d8e6d02151ffe27387fe9caf121472b4f359e321a32753c4e71d4d3cce3528f2e9e6313c407d813702bd3cbe3248e829e5b0e9c2634f2b8ca6147275cc4e3099a1a9475c479789a21e5a72bc10b1cae1a32794c0d309a6192c7424e5b863613ac72d42a98fd61f62153c2a708da0aa2793c72f0f661fc23cbc6a50cd2107c23b86470f2d3c9632486c48fff1ffc0a44f238cfe3c4a790c0f3091a048a789c4ef1e253c7e25984b505fd3ab62788eac9e3b0ca472d4f1b87d202da3cbc4310f2e1e6c3f587b30fb21fe43f886890dca18043604f198aea1f6274ac6691d293a0e271847d099a3a0a3cfc7f70f3e114278bc6790cfa14723fec4a91d5d10fe246843e883713ac20d848f09fd1de63bd87788f231ff43ea87909e2b03343238e909e271aac3794f1188d20e72787c0cd02153ba627483191dd13c36324868c9e1711f426784f89d731b9c75c84f89e1313c41958d8a9e0f12042b2868e89eb11ec20284f49e0b10942634f038aae1652780cd7f00293bfe33b869a9dfb) (ReplayFast.packedGroup 6 0x6dc0d581c315952b3656681bd034a2b4a4c0c9811a1d2b366448acc9303326c1048b5c92fb0c243558d8109c2174c36e4569927e25f42b48980a21300b403f50f7a1ee326a6c0c3091e261aac37a8d811e2d43c688490f1166e081459350f1840e43c2884cb5b192e080c66e4d818b4616bc6c086dca20f002400880daa20b186c728414d829a025405851038a7a05fa880c25b068543fe0b08158a1fb11cc3e750fb858630e287cc40b09fd43de5ae820319bd43d60b38f6ea1e715040be42918c960a42878c20f18dd43be01a817aa1db35fc7df476b99fa342c13e827b04f2347c5df909d19050a4675f80d30f3a1dac1484ca398e6328c1008c80a1d7320c596820d194939de13c8bf49a4701d40378014991306c46304c3988fa159c73b84f897d730e413c8bea990b074c0bd4bc5978a321467b81fd190d3216100820518ed31ae00980e0978b334465e820b18d52f066bf90c5014d2e4e5e08bc519120a245c94bc5850e0a145e24bc19a462f041458c84a1d343a459181fd168143a610181ff18ed439e5998cbd041231aa872c53d02f9386e01980e08287156c70d413d827a12740a150e38aa61a0a2e4c4df0b92196c36b50e18192397a057c0af0029437e322843aa1bb00e422150db807200f421e50d9833619f42ad86f8a10b03ac335847d06324214825d04b09f112963c98eed0949435e242810a9b13121c26b8502894b121486b8d8887c312941f050d79ee6042a866c48709ae432c31e8d792199435631e90d38a721972868c48709ae432676c90c91db9433e09b816aa19b197429f843ca1973b7476c80c5219300ec06c4d81896612d418042fd86320bf46c050c78aba066a72fc4891cbd431601980370879430e29881dea12700d484950c1811a02d2744c6b71d110d1e18e83469f2313041e7415b826e056a1cec45b08d60e72764cec91f213ae628d8660826719bc75c40f5826603d40ac4f9f89963e7a85fd02f06a13bc60998ef0a17b039c83b50bb8ade019c85cc70b0f7d42de0749076a16b03a43e550b381a62e327ddc4771f7542c62e786dc9e5311dc79450af827209da7cec0f91f393f760668479025a020a773cfdd0a06116422d8ee69fbb12d425983251fba0c9437950ad81962e3283fc4d920fd42ae0668b8c9ec7134c0748f62a153173c36c408381d6020c7c84e9b9d36107a853cb4b0406331a850d0a12152429c66050a983fa082459b50a784062d12850cc7b214231ba852c1fd04163372851c2051a1942860ff8b26a13f07f41048b3c81ff030407f509d8072426e2a081828727039c0418f74870f0e4c1c3846ea13315542a9846ea12f07f43d350959ac6349c1408c9a8feb1fd427b50938a7a08d40c150918cd219ac433508f81d2042a846c79b1ce1422e24287931dda1a3c227810aa113002c0fc5087811607a2111c2231bbd40fe048903ea10b127424d87fea10707d428e508188ee191c2688f34a0ff1064282507d8eaa1d7a803c4cf200d418626790610f4541ee03b80f31b4d41e615b8f36a0ef032c3e550758e0216e2839cdc703dd413e3a981ee9f83032c8274f719ee2136c20c85cd1f823ad2838c4911d3941ae33b8eba8feb1fd43d440e38d6241aa06ec0e3001a0372837c41f0f3a1dac147506d863a0d0a835c3091d6941a63228f42a0cf36143d585751d7d41962ab819aa0c7134c6c290618f561cac803505f84e6198a82ec4911dfd416e01a80a6a0b30c6c1a150578a621a6282ac6a50e45383e2d48e0ea0a70334269812d1cf739ec7685051a0921b62827c2b70215413604881f8a0971ff43d450498c521a62823c26106853b267648d848dd7191475942fd85fa1baa822c3a707ad1ad62a88ee28d671bcc37b8f5d0d3e1ad435985510a6614722d8c5b1013607e2821c03503054106334868ca07f144c0fc503d8a7240ee2d1851ca06b19fc2f89034a0731adc17f50378b1e1a7a81ac3231dc61bca819c17f0012065a818c1b51a1540be3c287469a27344c2158bbe9fcf17c42f7851c9b0304b46c0415d8bc21a9475b8fe70dd202a4188815ca05b04b40a4502b86de11ba809c0d317a51a2678c868888a31e24228838301ca404a814c65f0c9a034c5e8502788a21fea812c5331b1e408e28c865ca0430eac1eb501f8622362a80eced709f1406e31d865ca03303c403e4fff89be195c7ff5017811a029a80ac2b90d19404e02f8126a02303cc093500f86ca0fca806cd8720171abc36b50098f563e563958e9f1f29401e096813ea00b01bc0788feca00712647fd900188da048a7ffc4990b7d3ff629f835e9ff712647fcc58b0d3d3fde2c586989f3f3e7c20f4ff58ce61a7a579c37706fa2bca7f9c6730de1190e13986429fe319bc7cc4fef8b0a14727f6c49902493fae23681269fd303bc0934fe79d6e1e3435285e10dca11341f34fe580a207727f1c34d0c8a3b627f0c5510bed3cd679a841e8f230f843c886e49fbf2b3c0f24fdd88da05627edc4c107ad00c6018807a9f8b1a943348fc49fb30cac7e94fd780f63f5600880d89fa71adc3794fd18c8a1a6a7e7c6af098d3f3635286e49f970b440858fc9889e1a327e3c46907393f162f086e488d311a434f4fc3806200ac1e94fc189820f541e7803706bd3efe01980a69f7b0ea428e4fbb9d7e192c79a4fb9894a1b923fec0b91d6e))) (q (q (ReplayFast.packedGroup 6 0x144434141938326065402d855c9533065c02d82aa86d30da47104947928e2a628f9c319130947c616882b9119547be12f834aa3db116422d82aaa3d7144c28d865ca3d3039c16886691cad39fe02680788d831a943604d4d864639fa61fcc3f1712040c5624d479a0a351c3048d4ca39307748e481e4a3cf19fc37b4f9b9a16354c3048d4a8d831b047cd51e588aa131a8f1c63d2395478629c853b0885477e32491cea3bb14f40c140838632020a8edc1f3060147662a0818086cb13b41b28e20a3af0c7c6ce4fe59fca07928eac65f1799474e12f834287b311641ec4fe59fca01ea8e8c31f0685473e23e84f90f5a1e4c7768fcaa02b19ac80a51cd80a201f28e5c5410cb936de27786b71b6e0c028e4c05103353ae62898eb89eeb192c20f4121959e0482751c009001602c2670c24d049624fa085c3171d4602e475b8ce0810703a408580830e3e12a475b8eae9d470b547514ce1862e3e9c2548f7493af192432589d69947328c670820b03fa33a2670cd19040a331a5a5cb4b08562bfa661ccc3041a07fc6704cc39a22081c66151c781da031a800c459200101b6026802b00f901ae035800100d91a2e34584470d21471633f867904ed44be107912ea24f06ac89351c3899e412a87dc66b21f53f060748fc0928f251c4a550a383fe447a64cc289193110b60fe90a2884311cc21640bf884202fa747c12d1d1d3fbe29f8feea20b154488250f989b243e287fc0ef21fd446602d9118a26b013c89a4c85805e32128e0c4911eb91e5e27387969df303bc77c5165890e459287ac49321e93b9e0b28ee6a37f136c6d24f1589aa3c528dec0f3223946ee15f8e74a37311dc77e506381a6418a763c6a5062e3b1a30cc4f5080a1ebc3e98618a36f059c6c44ef982c23be2766c67d0cf23b8c76686f49c43108c71043eb87d617da77ecefd09521c8a894c13709e21ac489451b588ca131a74dc64d1d351fd633787f48d831fe474f86c0a367121c26b8ed8a36312448d7c4d90a054666089846e97372e4c5e6827917352b2e0e9817e89fb2b2c8cc84fd18ca06d456b51ad84c2162c0f151ab84c20d2a8d4c2f3098d469e13c91a5a346335c1058cbea34707f41028d04a34319148cfc4750f9d467635886dca32719fc8c9519b96862d5c1008b34a3332b2c5708c7d034632b28cbc1d5230d4656245843ca32703cc237519181f60aba8c7c0d309a639ba86bc2d521ad459626b843c9fdf10e41af4a738afa3fba3e2c4790f891b262a885ab0a391ace24886730d651b0e361849b0d9121162498e78908704b4763484189da13ac422884307fe2102532c4cf025a459239dc49b09521cea52aca7314aa29928c6c4b7095a0e5c1c883d0a067155c0e385372065088e0488222a31716cc28e4def808e37ba8c4c05100f129560fe8a54a20700d488151878a6e299e01a817e942f297453581fd14ed28465338a11040a285a533c203041e299a8c2ca0f1496081c52c518394d6080c50c518194de0834542517d8aae065250aca1522fa29528bfc1b7041224fa8bec20914e545ee1078a96a2f329dc50c81ff14d545de7178184a25b14dc0eb8a51805e05fa504c1d122ed280e5018a0914a12a0e3a2870b00c9282650481bd150529860ff912c8333156c0cc4a5f872e01f2524ca4914de293c0d08a5e949345e452481b314c145e60d3819f14a11ede29487b6a2ef155c02881989503167c0f74a638ab60652505ca731416298c5404d938b3a16e252bc3170632260a506c3df1b25280e50181c50372295a501ca0d0376280a8bac02d00f945ce2ab851c940b29d48ba917314de06840dc8a04a2eb29d40ce8a4f14a2069c0df8a4922da280a8b9c19d033e06cc0da8a6122da2822502c19d14ea297c8b68a04a2e301440cb516f80a2064a531c1a714c52a2683e8254941706745398a81037e07045058a8922db01448b5c557032d42c625c84ad2161251e27684ef129e17844a35169808601924e6c47b1399459e27584f102dd45963528ec6a2c706441565161808a452a8afc1cd22bb01442ad8196a2b713b427880b6a2b301140c5515789da13bc2fc51558b4207ba8a9c60922a3151c2b7514f808e452a8a6c59f0e7a1d4c0f5514b8a9606228a4c4ed09de186c2fc51478b4244aa8a2c5a12279450e2e3851c9283011c4a051418b5e156c2fe513f8ede1d4289ec08b225744ac127513b8ab637fa53aca75150629bc0db8a50a273124c281513789321a7a64cc285193129d689b8a750376293a89bc1b30382295a03fc495093201fa89ac11301fd44ce00e8174a26316a410b8e34a25f14ac0118dcf9b9e16e2896c08922593b962d1855b0c3a3b92011c02302e944b62d08253225741f40f7512989c2131a893c047224d37f66fe80a0a24f15246f7c2531bde0622892c5090a1a16e2891c06722431e14386511f811207ba88ec49302ce048a88dc47d08f627ba88cc46d0de21bcc2ad82a30335445e31e8276a22b0a1413d8c76a227444c142827b190d444e648827f1a4144465c68bf5050a310a887c04f02264422886c48b09be195c76c43f38bda0dac1f9510b89ba0e9c20685cb06b60f3a7e7c4e11f9d360623d83ff09ed322602b90d88feb11ec20287f498b32d1463d820f1a19314e2c2869c98433164610860f18a52b4e10e90e4959b0adc4e04acb959a) (ReplayFast.packedGroup 6 0x326c1028cde9ee310642e684db0dba1b647b884c125154c66358830b0db94c5e2308453024902962e5851c8147028c0528014a29f09443b086ff229d385e70b81eca62b19cc37b518b8796110a25fc425097a12fc8c55313970a311c1448c36a62314d41af530f8b3e07b2986c37906a14c2e2498506a61303cc24b8f88a60f18a472853058722389262ec60518b94c0e007800b00f94c06007800b00f14bfe3028d92a5fb180c6c952fb8116390c05687190eb11d6e3a8875b031200140f7508f857a423a712c5350b2d01c624b8e25002a01c41cc52f9864a25f297bc04d21814bd60b39138a033048c80c811e978f2f1c142827f1a492f1e5e78279178d4bce5c6827f18694bc6578837d1ab14bbe29986930cb90936429824d10913b8e0088013016939660a1855b016e17e42fb8e590a263b8a976c6090c1e35ca975c72b0f5613ea938c47d24e139f673e8788a5d314941be806b25cf44841a852e583d237940c352e3805e4b8629b81809e57109c21180e09acf359c68b86071a29359e30586091acd048624680d70241172626f85c91e561b5a96fc04325bb006403352db8a4215241bf860d0add4b6629292c309c9436675f80d30f3a1cc409e4c59801602d2593cc59164d322686c8c8901f2057a74cc6a509aa3a643e043e58f1a3adc1f252d789a24ab296ac48d09ba3912944c6750ce2147432a9288a5a716a42d28300a5a3372c0078196a59f198c8ca865ca59b021c0504c8f98f2323c0d58c62972b2e541418c9298b34b3462c820916b54b36107820b16892c9e64b8b2718b14b2e2ae902aa5930cc41658d82a58f032c27446ab89be1aac36b52c597be35541428ca69f73030c06c4f8388463ee21b2cf8306ca3ee62128662889b058c0778f9687cf0ca435943e587ce0f942268fb88de31adc37852c38e961dfc1a852c18032148495fc37d06a14af610e91dca577137c32b8eb2a57319cc7fd52b78b5238d295ac0cd07254ace26784f892e313d44b852b19c3a3cb2957c3230cfe3f4a54cc2a70a3219ec54c52ad819a13a28e3c4cd09f51fae32c848b0fd5190e09c91c6894b19ec321445189021142162c2c509492f062118bc09f9712147e54ec7899a3b1a83cc0e920f14aae3eb843aa5530ea42d952a78cae10ea951c48b25454a9631e8662a547195c77f446988ae11a22f8c4ef0be14a862ad8e5ca51f03ac9474359812e0d624bfd22b08f625fa251c4a30f3d4a7e2a08662a53b1a941598ea4964f0834593529b8cea1a7a94cc64d0d854a5e29b8d7a8af715ec34f528d88724a3294ac5390cc50d6e84d835b03054a4e13882aaa5231a94363473b884e109413b449d88fe039c18c866f20961cec24e87fea51f19bc3ff4edf89163b7a946cfa307ad4a2e29f83cea513160434c44cb88fa132a943c2d10572230a942c11703c549fe93f8868a5070f5c1e983a708394a0663a8ca5040e2cb293fc40510dd49f62668e70a4f7109433051c784e2471a7bac3a707ed1b7e2ec86de8997132c7ba527981ce435a71dc5b70d8d0fce21184ed074e10341f98e3a9e5b13b4796435d86ba10f293bc25f23a149d66cf8590a4e70d44885c77f0f75403e16b8c3888130e9c204900e8be30e9c2f88f049c77442c71d4f058a3a0e847824f198cfe0c8c37b468b8c963afc78c868aa4e3133c92084f6a4df159430c46898d12107a936c46101e23c02935c36b08dd49a624690109fd711647f546158ac61852933c0cd083d3d9e07382d11ecd499635585c91d99498e32290409d9b3b3437951cf8996033c32591cea4c30b4416788a8a4bf2fd40cf8c04a4bb3a9c926d24d0669496e062803901c1496618b89ae9fdf00ec7f75257a1161dd292ac24b066d10c62028430a03b40743bb5253807205ea928cac917ea068c602403f892e035c01f524f9ea23b72926c7730e563d2a925c12d01960e4a924c6530c85491e0d49160a48b015c00a524388fa48ac3d68649202b1e4c80a52178c92485a920c7ab0e56401a91fc53b0a723b6291ec03301b536ee7688dbb0f5548ee28b85daa42b16d48cd8207041a32fa670c4d124290d6e1ad84428d231a443d54247848e338441b4acf84960ce2361c5b70d850d6602b80b0807f0d6456790c521b600fa39cc739029148e60fc8304a46f11f4915523585aa0e4a919c40b0a0148c61ad91b2a45f197c26084b320360d6c29c83cea45b0b2c621522b899a13e2914c4d92271489e405840110193f262248fc89c8b10f47228edca44b3c9c0a04f07984a2b240da8bf4870315942408793070211347835223849a0ce2910c4770c9604b43e75217859e485a90fc2b910b50da607883689f131a047c4521d959e049290dc67f06521bda6d4c0f300ee36a24f8c6490c9627c290cc6450d15103e247840f09fd485e2b3868a9fc70c5c4604e3b8742131a3c4c4871c751a4674f86c287031e4c3c486911fc60e0290ac0cf1d35484e0fe8c9a857f19ac15f868ca42314c42c8520f862e0c4c4e2455f89ca01142af4973934a092c4b946f98cfa1be2906c3131309408e2889022a41742642c8520983b6393c0f25207a2e2049a79ac4771e6948160469200a40703cc1575201809a02c28ffca5d145209fc53f51fd84b60d2a8fdc039030147e61cb8598a3ef00e48ee51f5811a02c2039cfe500e60792341c6390cba)) (q (ReplayFast.packedGroup 6 0x2ec0e38bfd161a00d484d8c03051209f48218b7b17f614540628d7901c249a406c40bb95f2150c1008207180e2c4c2a48ab90086022c0ce852916162b141a8877d0f0a1bec38680bb00d204040818e2716f12c4e5b68bf50a9207ec0e38b0d16262da25b6c54903f62f945888b6d17f200d4046805721363064611828904fa2dfc60b80c50029301e0ce85290a86081c1008af903f630246038be516222f8c01a8aa7213630647ee8c22980f3024603819d0a52150c10381fb181e30349c84c0f95f22fd2604c19d181214a42a1820704022be46e09273033a14a40fd8571181e2f945888035213630643438c22981f2fd4606c1c717fa2c3434380352136300a55ccc0b1572071c55b4c0b839a074c5f04c098a524b0a603cabb0a86081c1008af903f62a9c5f181d316162d9c5fbc02b202d2f8e0fd8be516222db40179016954f07ec55b8aa1154e2c4e01a901695770df400f92d88a87302457c8be30b6a07ec2a180bd182605ec01c828916f9150e605819d16263034294854306e22be45f185b503f6301c05e9345267a071c6098c0f15762fdc34385491e05301e57c8be316263034294854306e206742da81fb270e301c9c280352136304c8218537181e183c34385730f761dfc6e18b7d162e2aec03b843b01b9370e0138e2296272be43818be28a872be45f18543181a1c0e01e81fb1b85150e2a18af917c61c0c0ea8c0f038e2fdc2a48b130a4206742da8abb06fa302405e8c131fbb1a1c781c5711bb31eec3bf8b168e072be45f181fb24a62be45f181fb21e61c0c609418b808a15240d8818a9acb13747ee470396fa0a24604454395f22f8c2da81fb270e4e1401a817b03f62be45f185b5270e4e1401a8c072136304c5898abb033a1c0c6bd85370a86303c606837d0c1e2c5c3c187bf271e15ca58bc01f257d1c0e0fd8af917c616d49c39385006a2c4c55d8b7d0e0630346ec83c906b51c0e00d819d03f62be45f185b5270e4e1401a87030f0a1c346048103162e0df46078c4b8a6e410a381c1fb15f22f8c2da9387270a00d484d870318252c4e57c8be30b6a07ec017912d181e14846259387180e4e14307909b182635940ce81c917ee30242a486870ada1ee46fd8dc1162535960fd8c85805e05ea625caf917c630fe0fd8c849863003c0534c018a92011c6b24b6b839e3c0a58bc06900862c4e80b8b6a95f3081460a4ac597ce081460440bd83f643cc84e85412136410c0ce8017007a00bc57c9387158a4d140e38b1318222e246258c51187e30040448549008a01a43828dfb0df6456405e82931bd230c2589c20716fa30346078c0917ee0df49608103008a1e14386806895f306740fd8af9270a2c6c58b8aa1268a071c2948b19161a2c4c1be804502064b9c034539788563132562cac5040e2aea565c02f15954e5628d8662a72744fc2b85391a4e615c2625cc5106fa312a9c7c68718112c3e9c78b0f03fa2c2a9c7c20903fe2f8a9c6cb1d184a07fc60a538ba21615ca9c4c1c9023d4e1e9c3820d040e301a9c3cc1103fe307a9c2cb11163608045875383859241da9c0cdd108810b1607482c49f8f12547e3537f8a5e0d4c817d02f0f4d437602b80b49fbb00f486e4f9d82e205bc0778fac86270c4c15e8fdc8ee33e7423747398cfe0aba373c12d0e720cdc22787710ee63adc3958f4b0dcd4df62709318a6f7137c2118657221a0f1c36b5379862e3d629bbc6731fa54dd61648f36a3bf135406591dea6e704dc263526789a6499a332c799095219927a3c3391e8e041a329c6530d6235e417f439f8b1e0e7a9b8c30b0db54dbe0b28f6ea6db19cc7ec536b89be131a763c12d1d8d4da679387a4a017124c26d84ff0cae44347af86990cea14d41de900aa6cf02e481653198bb24c629b2c397226d48969128e709d37134423a8e9aa6c703b4765439f892a0e7a9b0c3e90bf14d7e2a091faa57f149495f535d9bf61d4c6e0850d03d935960c4913f0ad92bde57b8d6f06fa359237cc19514c61be29adc5cf26314d6626e8357079d4d5e39d8d790c82131a9aac0771b4d3bbe77784f8a6a7192c1688f349d833b04768535183b2047a9a7c0f3055e049c091917580a245d2123c24712de20bc124886e925f026405a492d925e24ec326892c925f1924325892ea32713bc8c947f781e21fda4f3c9e717c931a61038c68a477144491d49e7980e080c58849d793ae279c32689d4a4db03b493650a589b213fa725c0c90279325e20c87e298f7154c84c838f06be122c2cc4c6f8b2a164c33b8e4a885b31bc852842d198131be63d8c97040231ba9a6cee913514d2e69e8c9b034232da9a4c4e11afd4d1e6b186871ab934ee19d833f189132365e48c8d1a754d160ea8e8ca6870c6c6bc497d863e25f28edc0151c3a476a9a0c2b31ce93d6e2698f5aa273126433980ef09e2058c89c84af096612d42378ff31bea055a985c163261540de24c9036a67f054405b4e2f803a45647178174a67b0894642533b8a56083c01153398cee0aaa99bc0f3055548ce26c9232a66b135471d53339d8a3e2c998c02d01c14cbe2888557265b198c34e532b82d60d12994c0e10249474e18691d29cf7032c73d532785660cd2992d01d066d4c8e3528ea4a6433e8428e4f7588163dd298fc66f062a497298ec05d032d4c6e16392229d4b0af4752528b9abe) (ReplayFast.packedGroup 6 0xcfc0b4816f092643e499f4df3830a37946f941ef8b4207ba5a5c6770ce60cba0f7d1611bca07ba5a3c2f523512d0e5a58b46961f2d0c5878c7903fe31b2587c209040632fa4f3cb0f13cd40e609b9038a4c311cc77e435386fa0d4a86ec08d07d24372924c01f25d12c960148b24a2d300648b44f9d88e63e7291ac02926fd1ce60798738a44f14a498643558a5e0d528d7c201261d383e10e8e0e8e1b168c386519788f2499a8bbc63925dd32b635c8caca207089c8cb50bf846a440a3f5c4dd0fd517c66ff85171c6917be2f785f0a06b121491a468988ee1a22039c00900e536de81a8f1886b713741ad4d13a44e203a658c13b1b6d10c623d8430995b19ec9244cab85964982647c03901b10d56014835498fb19d42ab913698cb144428c86750afa2b043314c6381d60522252c6b9094931860158e54982f43cc9c04b258a5e42fc3d34aed800a000c8bb817495c314ac0ba435d89ba0d7256fcd131a3d2b5e8d7841c95ab32441068b248bf72b7c56a85fb038206fc56b4ad595be2b5465581c319612b7e5708adf035206ac5744adf95c22b7c0d88d0295c3069c0d781ad15c12af655e8aed191e069c0d78c7c957b305c55e81b3037632b260bcc6318c207046324aed833e069460b415989e2131c230815895cf144c9ca4ab595da2ad413d8ae698a314ac8994c2188c2131a60ecc21183a18143048c50983b307c3008c1ca59712640b08fe88e4711cc3914f99899e3e62946c4dd25194b1e26d85051fae4afe24981688ff74df441f478f8f1e1fec1f052b58cd603a43cf4f9f88562c227cec0cd1f3d056e7ce815aa55b17dc378414b825a052a750c4d11d4149ce33986f0a4d3178433786e4a05b0c44816522989ba46527d7c2d71f5d3a4e74986c6a40f32945b1820319d548061028a6a9eef337c68782011abd2e6e8b2909d23652e563628e9f1eed2e4e5cd8b9304fa0a045ca51e7837e06b4657513f82c648a2750c64d1d41444e26d8f6589223d92851c2d324453d567698f5499c311e4670506582da48b2099c3150265324e0b2850297372e4c5cd827b04fe324a81ec1d725c540266ff82ae966b2c9459a820516ad40060e881268f0b121416887849ff308948794fdd89be3b627ebc4db09fd370e2d38eda8a47148c1be8dc29f5f133c61c844f0f953e6676880cb20113d1e2a092a49e6f0d0c1a5815124013c0e1088aca9ce7167c8514e6d81c231660048c5896872d0c59281fd166939ae15c8d3c9c4748ac2238f989c3312041544e01a2262f2a6dcc1b3195d368e0ed906503c931560cd8db8989713847964c2f8a924b92615c0cb1e8d308e06e8bce87c30d8c20085e107c23eba60dc0cb09a64d4a60bc1a11a05304e33482cb24b9301e33b8c06981f19dc7fc4c0d8cf609cc1554c0b9b4604f2604c2712671301e2488ff898070cc40b44bff825a1fa25f5cbeb18552fee16480cf1ea92fe619691e697cb136497a4be3a1b6426a5f0c4d31ce52db670492ca96d30af47b14b67825a1f120a4c12d200e39ac0a44b198ce23d7a094c12906092c4e0e8916c962318f46bc4b0d97fe06ec5f04b0b81e6481a57cc6750aee1a7a563c6750ce218dc81e8634821339b408446d784de1d9c14746af89be108c88686571dee1a6473185350076119433a86711f72147435786d68d5b1ab470c4ac5805a3f5a561c31b068916fe26f848b0cae16fa560c48b0d3d2af665881b719551ad633993150d6a1bca55cc12d08f24ad255bc47f1f810fce26e83f2954f135496344cb819e132a550c4d325591e1609680e71e6d0e4e09683928eab05a46c446d78b4e1b5a386c5310c36176a2a1c5a30c3e3e8a00bcaf917ea005c3818c4c80d3040c00d8068804f1524013434f9bf61392013c56f227e370200bcaf917ea009c02f80171892150c103820103f60d3c60e8b19187a00d484d8c550e1a35ec28a8e01038e1d5413e8c2e8eab03146bc80d905b63fac901470d83f600d484d8c55187a0a245c3434f8a86081c2da81fb053e4d149c2429f83f6312a013c0171892150c103820103f6303c0138abd1542465c561402783f644b499e8c1c802f31241a68543040e167c1008af903f6005c1b8837d06ee009c14f8be516162adc01980a7202e02149818b67033a2ae4023854903121d2c0f8c75503e10a7e01c909d053e2c4455e8c1b014e0f0c007801300f6038408d8ed8853f427401c933d15422b0405383c30026038406c80bd891a3b62013c01706fa31242a1820115f2009c5bc8aa9267a2dfa013caf9004e2fd205dd001226d009e00b837d1892150c10085b5017a009c05d8289183102ee013933d05122afa013cc23267a2b1a00bcc490a86081c1008af9002e009c5f28e011621009e00b8c490a86303c10381fb1c0205ec99e817d00122a84288819715762c3200bc5290a86081c57c81fb033a02ec00b801f004e0a7c55c85490e1a2c2c5bc80a7202e004c5b38dc10e961dfc1a7842901c11c3614f8ab90a920674294820703f6074c84d8abf154e2b1c6e0868727250a7e0ce8529040e08040fd8be5157a426c0e48be318462fe460c86870a924e4c6e040bb8a86081c1008af903f6301c2a480bb17ca2c445fc80350392426c60c8c23051209f48218b7f182e14540628d79053e038406c848d024d02ee60385490a86081c57c81fb1816)))) (q (q (q (ReplayFast.packedGroup 6 0x2e72736cbcf0516325271ec541208538c63b58cdb03fa08040ff8c951aa2424c5ac4e2383963a3270accbf050a2e7c1028bb8997f468c65f4e0d97522e7c1058b8e9b4f00dc9884d93848a43ac105820916c530de62d83411a351bde745831f0b26381433e86f697fb0ba47164bef8aae45c461b473986461ce2586cbef161a2ff25f7cd93187a06845f74d93834a06bc5f34c3b8c8a3cfa61bc0f31f16369c2cc4135809a02dc05a813521fe4c02614c55d22e12e166c9831b0676096c5c28c2918764c4c006911698532e149a18b110a2a47ec77a4b85986e30a413c827d04f6311c5f4935f170930ee98991d9187530be28c8e1495db2bb46174c3b986e2fa41428b848dbf1ac427086de985b130c09c8e1f07ad2fb65f68c3b04f230b26d7c5150301364e1838344929f253c4a14d3b85720aa2691c4dd2041331635b8ecc98ff3b8c7364c599e961b1a5a5cd23023d2d2633b8f5e948b29147f64b1b824a291608f89a181de05ba098c49121f104be26a8ed321ad01865948c7f198a080c5a44007827a04fc0838019026204bc03080068fb73adc76b8e228e272d54645820319a91bbe13c827d194d1bb60fc85b10276131a34bcb35040e083c63645ad8b5a1a5c67d827919011a5e143827d18ed16b66848c79050233ba2d5c4950ce61a5a2afc64b1d2d0fc622f8dab1dd50fbe5398698879313547ca4399865640e20f7c04d07d207ba1c7c6011b250096294802506a10d7e3008fb283df025c05a41558a4e06f40ba41538e124b7206dc0890346080c0f740958032157a02ad1a90aa2188c02a83e926c236bc2fb80b709de054c0aa8a45070e36ac26c841c80ab188c2a883990a6a34ec04a9103011a00dc1348055045e08ac06d85f70bea13b41f886ed0dde3cec1af8f2b1f062e5a1afc535071e11bc2c8848b06bd036e04a8d3b0c4609a410a822f03f609ac0ce808d1c8246a406d8153016238f40208293180a30546f98c5a81b746a41cc8535012a0f242d685ab1a1a188c69d826b03b2023402a81270a3609a4115803722060fbc213842301b60d7c2c78661172d0fbe79683ee891f264c48189a1231e2612210c017163630441018bf0812b34ec1cc86232352091413581d503b21c4c522809507df14d42a885f91b5e02dc2778155071e16446fa846f091631641af4095948a14d42a884ed07de0fc424784210b1e1f6c2fa85ab012a2d2c7f5869302a636ac26e84c981ba323204ac3110992055402a8f451d4602547fe8c4f89ba3cb23edc3f106221bbc7f384c902aa3d1475186511ff91326276846f08e23e1c2648c4f264a49fa210c5350aa216441ea834d09c24d6442788550842215a247c5350aa2123a389c6230732154497483f1207615442d185f50dde1bb48a4871300aa02541e347138a6a0e3c237859109160d7c7518153078d1b6e26e8f868a0f14dc0ea859487331b6c1e985510c460e642fa8713235238c418f826b033a4f1a02ac0551c190e6638987db0a0e0fc431185512352144c9288e3103f60e64135819d03b24f0a1ccc31d04b648141cc85949c6309a47188266a4a31b6c1e947138db6440c1e946db8db6440c11493be8db7154431185a30bea1f6c36d8e8b04d51b6e31191a9033a076436d93c504d11b6e3ed81d90e26154431185a30bea1bb419d93b709c2195436d47dba7920c7472091a90fb60f4c88192051c62494441647dba792141c1f78551260e096c3868e310fb54f2631191a904d609a40ce81d5278f07649e2c1fb2787313c9e0cac9189a2fd41bc8b249c63023418e825b1c611f6e27083d0891f123c42845078c46141c134831d016d0e6624a83988a0f154497483d3235208ac624448f8fb6141c2478590a77f15442d1861b0e1a17dc1f784e11cc20f429dec53d046635ea83ec201235e41f412952eb899e4bac09e53bb85a2269a7d1cfa30bb614f484a523586fa48d29dcc48721914ede2a885310e1a096c2ca53678e5211249b353b580523c2a7eac0091fa91c3e38780a0a767325413d8c8aa763063c15753af81ba2f4a466c0d3019623327d4c00b1f510ac62ae82b0a75b09f4621539993ae4e62067c2d1019e192c5e653a1a7423bfa9d5c45b27423d129d4c5350a663b629d3c00d00f94e960b68c48a7474d2c49f53a18a661a7a9cfc27b17a54e763248f250fe21fb439287931f954e6e2438e44a733197c6b153958d3a049481e8b96a7271234722539186220aaa7b9c37124691a8e26a86a309661cac74f813f1ee61b129c7c03925c140d60659034a70f1a7c89b849102d9430e29e90c2a70b2db4157501381ba404a4a7c94f063223aa7abc6d11f45109621285a91ead4e060d58940a6ff0a544a1535383ba2af449f530fa61e1cf2998c1c922e14c562a58186a61f1d4c540456fa21615ba986c70b0ec6093a977c55120771094298903aa5d3187c2d185f6a5cf010c03352e5a24a15b2971c1cd22d94b660198f2aa42b1b4496c51e58846109c998519b808e0612686c45323c933060fd82011af62bf25a2cd0d168a081c6604c71a42a466c0ff8cd6967748546824b299652082410681ff18e12ca658f8b2903fa2cea58fc20104162c7a96cc5391f05326628885130be932365cb82db17250fb6276845d07da131a5e8c09701612e5e6468c99172e0a1c5e852678022004c05851a982a2) (ReplayFast.packedGroup 6 0x11e47e8841e8ccb134c3324c599d920e1c4da881310ca0c5462c4ec98f8a3b2442351439d6e3f32764d32310091f161c388588ccb1f1433291969d43034c8a144af88520cc49b384991d4219dc7c68b490a6603cc82f8f7f055a05bc2574ea1870e3a82411c8611d56208a5fdc2b31a790c4e18a930b025a0c4c76488de82674c8c7558bfb02654d9e198817121654ca629a8594a11b04b47ad42a581e619dc152441fa11a107a98fc8c1262711e477e531181a64c3a985c31518b2228a92fc8a305a623ca750c0d326164c3c92f80d3261e3a844e1530f85664c7a750cea113094c2e4d5926113693d863268e8e8267227c45288a30266227262cc0cd08f23d8235fc6a511c2316435f8b68a32319143e750a9861642a28a1c64d0791052e054814a870f0e1c42a50318bae450a2c1c5110b0647227c3c4290d7a19348ea4bf988163e1a196cbf901f60cb433f91910ab637fc818815ea60f0c2c2d853019b2209da8c8c67f065a4642928c32b1b393eb67ec832b08da3eb2915c32b026e0c1289cc2c7056623b2847c3b50786131a815c01101da40aa800c42901ba0cc40b68f41113a034c1598b829e8303341648b829b4336849154bfb88e611e444f438797f60e1c7a047cf825a3d6c9b387ce870f0e1c78e918f108d2fbe28c908e870f0e1c40c44afa0022fba1c3c4990ce613bc07791392616043c257846f070e11a27a0c85126da11cc26984f90f6a1de49288f4106224c9c78e92c5a0c6206a949cefd10514a2642385d51031497e9308864a4a3498442b52238c8a3ac2909d2611211123e1988429091d47ee1e4877297f72fec198936d02d246c25fdc8051e3a21449b680cd08f23b448298bfaa3a74b5c4e148d787fe235a847c51b0bed0aee15d922298b3033423c84d3211e1c843958e9f18b142ce21480dd2165469644d906311712fee3d68eed211e23f209fc12d019a11e4269813f0e5a3bb45fd4f61857a3d848474c2b859230aa8d1c4d501964e72784c1631e113c4e195815a9d0b04dc26d84eb06563c4c6ce845908be19f487c8e84a33b0fb4237519980ee368a8c0c0f1024d45ce0fa9172a22b0c1c62445f1863a1ac4184813706023cc407d867723a617c2874c6990ce2198a855c4d50c922e521eacbb30c660f541d390aa9b4f0c841a143d58c6e0f3c6d383d4a1cf1f9c99a50d79a1e0cfc6ab50bb89321a740928b13055d3abe1568eaf0022065a522c077148942ae1d485fc9c4b389431b45f18be20aba807c669201d40c626286f2a05f0c8c9bb40a58b82029280ec2cb0671402632286de9fbf3fec798832720113abe24c8af91ff63aba777c2051a351b7e18586de9d2712643958e9f1d253abe0cb917100124ca2752c22319fd3a4e09f8e71019219149ca4d2582e23ab21f2c40307c932463d592b299170b5c69e47918c8a1b7a250c2bd062a11fc19a8ea50936407224fc4a1093d0a96949933285470a8c1528b6c893f127c3c84c87a1b63f7a22ec6a51d263aba1f6c05908ba131c1f6892e86ab40bc1aa473ba2ca0efc3f1464189e209dc39d864126e506f65788c9b037a3572575c20715d5229e64382c90566229a643c951056e22a263bca09157922ae65582c9058e22aa59ac47f1ddd1a5e34b8cd7166a080c64846ef8dde349464582871a6d2c8e5918c77041a321a542ca85178940b69cf8d268ddf1bbc64a82811aa9408687490e6950b2e6413d8a848b5b2c3c2d6827904fa2caa6dccc5b163a30543db8c4c98cf06ac4a0c72712812d16022854921750c0e358830295df343c568cb4519bd28265688aef1412319c685819f1969319e0d08db895a3325464181bf034e2b445048c669c2b2bbc64a8c83037e2b42577ce1515de06cc5714e15837240c2706c0ad0e321d8a285c50b0bc933fe66f92131a1d33c6844817e99bb0c248ce479581ce465c3ca8343017240b25d9c6330aa218da5adccff176609ec6784b4583fe2d7259bcb45166e33740ff8b5a99bb337459bc20d04022cda542ce0d1c2a2a145c84bf385122fca751cea319453f76211936a9c7f497c6124cd99992082c6754c1198ea31a46414b999732304265fc49915f219549448f5e98f3046c7959198983f004400480e0982332fc63c4bf1891a32f2594c01717e22ca460f4bf1802e3042594c1fd17e10186594806099a703748554ccb805e44b484d8698998f032c5e74cbd89be39845f18fdc994b083465e4ba197422e8c66c828319952e865d08bab04f6334a5d0c28904fa2e8257ecb9f041a2bf259eccc7167a08346744b0785122d6257fcaff03fe081c5dc4aff95fe08045834c7185a2215259dcc71167531ce5f18ed898db19dc7a282ae98d307f41008ca4978f07f41048b3e966340846414b218b46186c71f406180c22c841078c6896432c841028b30973346945cc4b2b965607fc6394b9998da08046484a859c1a08045cc4a6d81124c3c99d4a0fa1ae29b45074a6f978e4ecc5ce4a6d94da082c53d8279150929b6537827914d9435e8c090d714b2083452750d784f2083c53d503ba132165a677d03b21ae2ec413f8ceea1af0a1413c8baea07731e488a8b90a073004c00680a6a04333241018b4c9ffb346c7f3c20f169931ae0058c6a9f672cb464181ff18e93e5608b8ef5805a036270ac1e703fa3852766d2c51cdb39b4751c2870512)) (q (ReplayFast.packedGroup 6 0x108c09b84f107fe26121d1d29d13510d3675089a9264622e207cc0070fba199407c415b8cee0d3207cc0070fba03e40ad83a2891f42641b0415ba6da056c077848b084604dc278886707ff19dc1938f7f055e09cc1f9c55d06c1056e19881711d5a056a1d1c7dd26da122c211813709e20cc44e2867701f63ab41938f3108de05c402c8f7f015f0abc138855d18b2232c32c83a107da10dc5228125015e2db21b0c4230fd613740acc3a1264103e6003815901f10aee9b6885882b31f740ac87ce82b74db42474159899e4db42458423026e13c444c81590fd613741f980ef07c6221c23783610566056c05482bb07fa0ffc440843b1cbe0d5c01f83670ca2035403883a1014a35fc69142bb899e13ec3d483a30f55056e9b6813707e6221c077833102b63e5c18883350eee3b5c27d8d8107fa0aec44043e38cea3bac1d08fa087471e341d183e28577162472f8357022e0e6a07cc0070fba04dc27880f902b203bc15d43a38846129c1d186a3098d0aee2458423111a133c3f584dd057623d679686bb07423bac93542bb8566224c4468887080613ec3da8779057620f46a2841d0bdf0d5c03b858f1f8d0566446842f102903e62458423026e13c419886731e263b842f783311e2605c41958d8b01f204dc35b867302b23b822f7c0ef08de15646fa84dd255505663f584dd02b217bc49748f388f62672476c4b50256493a470c2bd1309232e33b8e62916b032c1648a4d113f49347538335089e111c7a4489d81964c3a3eed36d13451f3e9b689aa8f2339843ee466589e204dc358937a891f123c06588c0891f263446082bd21690eb624586571eb90e1e23d88b48667169c2ed4007800e2152189c4b51de50b4e0fa81f30a3a00543409162800f0ccc8388333075a001c40c906308520cc424786771ff60b4c138816f26650b4e24c8af901e619dc757413f9d562612099c2dd05c60aaa083cc59055d001e19983ad070e001c3588107026641a418b87ce82670cc488986b120d210a406e833102da3d04758889e820f1ac409986771d76041c096813f11b646847a14107820e10a419888a511ea0334169907101ba05b45c14133826631fc2799000820f0cc42c58ff70c8a041c33b93872165041e0838133827e463c4654107914a2da4489400786660eb41c3879111c20c4c0038c07113619dc6c287ad1dda03347ce86451f0a498492f892911e6018c08340079b0a1ed43bc87ad1dda1eac74f872b09e6134c0998c03122222744769291019a0b4c19c813d041a001a189c38706660eb43c888e1062641c433b8665062e22e496b8ab905a625aa332c33102da10a4499889f11e2033433282d3170619148838f85124a44240318abe86270e1c19983ad0f220c4c4704e399d5622c2470d07111c238e482988c09c73498449e48e189a625b449a88e105a604b406684791ea931fe8388934980f3b1c9bc88be8f231e446c287ab0e5642341d6921298073b1c9bc88c88f230e1c19983ad0f22300c6038c5312062a8445c4c53862e240a601c333075a0c4e8388c030266243c8e988c482670e1c099831298070c5418b890e8f2341c44d543ad870e0ccc3c883ac962b0acc1638952949b0c544c2479190b203bc24c8af90f2219dc7ef4791a622211a35fc30b04c512be1078b14815f01d405743ad866641c41d6444d90161a940698e9a875b0ccc1d6844d1172034c35884ae889b0ccc1d686b1019a1134257d0691d2d11361988d25075a0ccc3588f430c8a2da44c243f787460fda1d6cec9070e4c441d688e913f210be16490b6875b498447086bf19c10cce429844d06660e1c1d68859085e12bc40c8b49062e4642217cc031d0d0eb62268333070e21649888f4d085203740698a2709b6124427586b1026e211c33b80fb069b46747984333866611341c384d3085226bc4d284731b0a1eac395857501a64c4474b842f20c604f44c38645069a241404f867701f63ab41938f31094a0eb424c90bb0d3a0abc63f855709c2361c82243ad866205c2199c333075a0e1c3c8844d10a2293433b8d850f6a1de43d585750e5611cc24c84d301a64c6c74b813d085e418c4758645013e0d3471c869d094a15f42708d872505293698892c48f2326ac831890a875b0ccc22688510f22488c33b8f7f04e209cc79880ef064e0abc09b849908521a7485d8e410aae032470d8c7f01c237fc01c8c5314e60eb4526830b0b8a090a526c4f11d2e36143da8779107e092c5678287149a3f3a3c8c44d070e21644288f6101a60c2c3c88e969ec336143da87791dfa495441f4efd862a211a76ac677266d1f2e33b80f321750bf633782fc86671f2c8d283310f9605b41c38efd1ec236143da8779019a10a406e82c91daa0ccc19c4f61827e240a77ec9ab20a6242a3e5c3870f964c44764c3311a4a211a750c3311a4a26123e5c8c106621f2c692898c916f138480647cb819a0af407487cb135512be35884db2622206c18b84af0f9e092c3229371107d1f1618b86e686670ccc5c1444d889a215a257c31701a61b9a226c8b7095e1f142268f61103111362488429089a03bc0b18ecb246631fa62cc46f0aba4c7245bc387095e316445b88bf0852033406e82c9179d22de98f88b711761a9467048b79d923bf4750844708ea1fe445a8fcd0bba178420488b69d9319dc24884d3019a) (ReplayFast.packedGroup 6 0x146499746a3812e3cda2eac46724d913ee24292b486bf151c1af432986523622251c12f11610b1626b848704ca0b1439b85d4862f0c5c3738264881f128c38f413989ae121c275842321964ee42529231027203dc158c2c90d020ac2194cc970d46058c207832909f627f449b8733862e099416586e7982636345ff80c90eea11243c4879324c513ee194840f0d46058c48284fb135d103e42b83290d46058c26b840f09f62162207c4d504ca20ac1658649055239c424087e7103e3adc2078fc510410fae33c92ac86531a8c13286850652058c132884723762062194c6b709ae121c275842324360ca433f919301e6156499b82731c8a035c157805d1c3a131c6d583ea8d8b4ea4905438187021e3a351c6a304ca121c6cd90f90dce204c4488885113221fc16a86c48dcf366c0978265102a202c1658e188d8b1b143c746df9cc22e6a351c33104ca1a140b4832b0d6e04dc27584d70846131c79683a90d464ee481185f724a11b1626b848708020e02321c2d50ace495c851412f84ca0b5432491a3019612a41e4812f0fb23f222f5ce9d1d0a10ba2f3d3a90b2116fe862873b0b5740e406c44fb89aa04b418b8e8f0d4a19143c480c91cd113e606a8642886313543958e9f1c9639f2217c1691cf10f9e2e68071882e01c49ac43ad89da1a049354399a18a436c11e40718756397c1ab841701aa01c21c2c32b24c90da64fb89c112623aac4fa43358d6e48ac983839884cb001c42a40af9906342c13c8cfc80b3196c6cc403f86ae0f4a003c00720e2001c02c80af04ca206401f83350cae19147478856866b0f9c42c418d892213ac19a403f84ca19dc0578007007e03cc6da84d708461244275878923661a7406b93a9070a42640c68594866b0d844658e1c831b03cc33b84a506c238746f6818d05de0ab2164c3a102521472132c007015e016401f844b04c90aee70e836084cb0994805890884cb099435e836884cb23f41d689092382191435b9377062209941e480c922ca1f8c26b842309d60ec426382df17f509963b99326807f016400380af0662135c7b24007807e001c2df80ae849709ec61a4007807e0164003842f109e3bdc06483ad066a092c13292590579099677b80c90cae122c33b869d200e0af439583170ee61eac98d843104ca4a9c4b142658b1e267a125c9051dee0aec198848b09be195c33b869d275203cc267910d0076108c2d58cbd04960b242ca8c7b11d6099450242c986620e440b78f8a849716ac65686b10916137c32b86770d3a158c079858f0afa29cc6c388f712023664125847b080a10c499287af06221f4c155861705c6177495442bb85763bdc886803b1f5203f432b84df0916432c26783ad019219dc16490070e561eac27c84491fc60522164d3911eb10aee4828ef7221a00ec7d480fd1f72195c26f848b21960eb477b80c90cee0b2415583110576226a164c6b1114a0b2427d8ec111f60c4418582fe866b213c48183ad1dee03242d58335111916ae32b86de885f016401f8007109e10bc2d58ef70192179c18b82bc8bcf0eb443384cf1dee032473745ab8b5623f477b80c9261d16ae1d6890a89f72b3c3bb8ed708624a9c495442f875a3bdc064842f11c20eb4489920f1dee032432b812d0dce092c27d849b251e1b7c4bd44fb9cde2612217c90f261e24d219ac9730f8900fe01f805910a23c7440c88571d8e216201fc059000e00fc2f385ab085e0cc40b7833509f50cde3958e9f0d8a401c3228d96866b133c09692b924e64ddc53183111892301439982db066a0cdc61a81a726fd179e2d5842f0fba179c41189128bcf4ae458a89108b5710bc481884f099e0da495c927326ee179c2f583110b5500fe0038059085e213c225803e89f74d044338ec710c9112e9a08846807f00fc1b4c81b10564a74414403f8d6e19cc2778903099e209401f87a901724a2201fc4dd084613ec2188403103e20841b4803f256110be217844b268204b4403886501ce11fc9ba444b889610be4818801085e206a492d03d1591244e9a089c4913f24d406582c918a6227a488ce75130916ae89c83350eee3b5c27c847b120216ac32886590a3923869a089869197035c1ae488785f642bc18047e989ba4aa48188be28fbb4d044e147cf8916129e26e8edf2192432c0609338889722e4906812d01ce23843f442bda00e0524395844919210a8e15182ac821f039c9c140af800e213a02cc007015e001c087805885770b2444f410f909e135c087884f0576112c26b8423092213c425388bf0196262c3378315057a4972351cee31b21129e33b80fb064e129a225c2bb109e112c33b80fb064e135c211849109e2129e07c9339219619641d0855d055d112e94e884687ff058c75443a382c636221a6c32711ea4e120adc2c90196227a02cc007015e016207cc13709e2056a057c665109d016609b80f909e2001c198884f0846122c1a683a301de0ffc225898b0cee0c9c79882ab08de0164057444b87fe03bc267848b084604dc27888470cee0c9c798846f055e15746ff88cb0c8a19643d283a10fe20fb476b843709f236a423d884a87ff4a7442b43a3866205c475683a313160e8c19881711d5a03e4003834d0d4a22c476887a91d6e4e0c072901f08950e8e00380f9069a0e8c25088be87474a7407c434d909e0d341d180ef0916))) (q (q (ReplayFast.packedGroup 6 0x3384003899085230a441a6c00713310a46148800712de03ec211849109d61fac1a68f89082a10ec32890310a3a0ea49ac429182e6135c1b1800710b621bc6cd886909061a9426a84d7000e3f0438f87211d6e3a7c21892690d8e027c148886a86c7139c0038da50836216c209886901d219bc435848306c63f042079078869b1fac33b80fb09ae108c24884eb026e0d32335c12f0cd61a3233dc67b04e63dfa346c00713d627a4344c64901960f243ec87211f9519ae00389971f6a2662333c30d0acb4aec132449f884613ac1b885650d8a3572228c6690bc211441b1849e88a319a427385650f1e0d8c22846438aca1a2230bc0071329128e1f6830105fe36d40fa90cb0d023d4a097c12f107d123e24680f327263b7433d863d0555120679488e4870b12042b290aa867319343d24335800e265a195c6770d4a1354079849309d6108c0c683110dd21fe43958e9f1ce2191425288ed091e1a720c6c67701e636d4211849309d60aac15782730aba01740c6412f865604bc45c8ef912050cae09782d5800e264a146c64904990996809884e849b135474a4173800e266a097c12f060e05cc44d8167189105ce0b28c48825f026489f80e5800e23fa04cc8b3000f001c072809902020cc40a2816d049904ae34093b0821716c47ee40e584ca0264080810b01ca04ac003833120c904ae35b873b0f6a1de43d68eed04ca133c04c82d50f5e032c55b866b203a0c4459a908b0256017c2b181c31e3a091464481e31285039608580e51031043e647835a81cb04dc39d87b50ef21eac3b3872b0f5a0994267809905aa41dc8e787af01964074072884f06222cd4845813d02be017c33382450132032c09b84f1021e099416a84a30d623f742d8830504de0a340b9920922fd042e30b8f1d0c2e001c085812f1205042e04c810b04c904be35b832b026e322409784ef021e0264132848505aa001c1c28fdd12e60cd419c826f0eea3bb47e0809904ca0b5419c87730ece1dd40038987019630ac321908b051a017c4a9856302e6078230bc099000e227c33386168cd71cec3d5872b099e3bec04c410fa6fa043a15fc0dd019a2f4a085c84f0c96042a0adc16d1885043e0ad812f057e026408789090ccf001c19880990202349215fc12f0132477c132415b81320afc13282d502b5185e04c8007116a26aa2c1c1790b050afe15f812f8132001c09789a88947026408086170cce128c4c546678e761eb4776809904ca12147e04617800e026409780cb13f24c3c4e1432982de3c8204cc2650132001c1944401a1aa29ba194c33102de48b2154c16f18850936916826481332014194840104ca0b2c3338f31049a3ab409b82650e761eb43c9847d20821914334868f0ac61ed43bc84f11f760aa480e8245109e215c211848d09f2137c3588edd098e321c942809924890936132873b0f5a1e4c23e90410c8a1ed43bc866906623eec154901d105a213c42b824d09be185c3d946679dfa1eba30bc30b0b9e36622f5cd0108563422254cbf7011a416c0ed444f89ba2f02194c3290802201442c82bf0662001c789873b0f5a1e4c3d5857504ca11f4489844f1d7e213a227c6b7026e03bc2788423091a137c1f684c708de0cd433386790d1a35e47db42bf8e761eb43c9826508fa211c15f864910ad112e9d485928803001c42843e58bc20f921f0c419258d0e8e20085650745042e269810b04c90c5e23b8647083d042e06682d502150a462da8bf882173a442278f34800f042c00387c5109d001e13282cb02160f8418b884f08ee134c069864b052241bc3458fbb02e609bc2b285670cd6001c217844b02c620ac78e881a88972114848888120f620f2217c0dd14dd001e13283e10216213c23b80d3000e4a4c1658f7b1e1210ba1f0c2650596042c3348fbb109d0c5e1f0831709263d347eb8419104910be44c909121010f8618b83e10216099442784d31d7e3ca43cc84a90fda3c9441443e18926042c13280ef02c63c247bc831107c23afc3ce877912210f8613289f30246192406491fb12210c5e00382650216213c23b84d301a6192c165906f04de0a440b980dd21b22f245e6830b0da220fc1078e00800f09940858007109e034c32582cb01ba4752085c3170e66042a1d1c5e10c2e1f443c68eb707c10c5e18b83299e3a216218bc44b021720641d1810a858b420c180415b861634f2085cd9b04ca0b2c18b8331090e0ca40ad842f192e135c13281691b8a48cc1fe85eb058a042c40f838110410b1664b815b0662121c194842f062e17ac0658265105622040969035058a49e42b2831110ce1b8409c87e1243117ae412873311250c5e0ad85eb062e226a2f5c331090e0ca421788c082b70994165815b090e0ca419885ea82b7212c13284d7065220140ad80cb0aca422c3ba872d159e04f441f809f0bb22fe442c878f1099056e0658265090a325c194848709ae108c275889302b622741888987026e32b409c80fb0c8a196c82082b10dae1f62495c1a31c5d244e165921e9223363413248ab866222aa1c7c521071d242e1028a6c9203083458f48f78cee4e821a9c52506a523ae9298c1691c3181c50648cb83624b6a411c6b72455055600e81548fbb11b49d547d5803e489a3e2d22104c91ebe3ea82648eef1234465473b8f460992003c685000d1cde00c92c28dcf) (ReplayFast.packedGroup 6 0x3f7418b86450cb60ac4137828f0ed21d9c39287d91f9621c218bc487026e0c9c86585b10609042e097814505aa07ec18784db09d61ac40658101000e042c74391bf02d204dc33280dd144e131c42d884f07660adc61d8f628217032c080866f02e60c5c61181fb0dbe0c3c358848709d6113c58782e902150c5e0038871081e213c0fd84871d3a09a2186cc8502f600e408f42a38f2205ea146cb1117a506365028c5882bb029c048808f060105160a28850829712347308be301790516195812f028a052c0ae8163a1ea0afa0aed0f5031a366c87a84db03f6121c36f8e9d21f20c2464d880f02ba2d74104881110160e8c406415d890e16fa0a5c14b02ba059c8d8816302ce124c26c850107fa48cc7be828d112a2214228887e851b059c7be812d09aa1a942db933508ba1fc4397828d1ea246f2146c6a510c6102c42e416389263a74429415d82ba12448388d9b0262344c0b18813025a1a9477485b7266a201c3f7880d0cee1f4c2f086150d3d058e838880e82bb04b40ae830d109d05762438e9d101e366c4088813101619a435283848297052c87a818d21ea121c9b788008297052c8db81670926136428083fd24663df48d8884f09a6034c0b1815d1df224b449d89290cd2190a0aec0d320aa0ce43cb84750fce249c4f680ef02b9058e0b384931efa3a748d8816301a6134c82a831708ea27ba0b1cef9126d052e0a5884f1b361134409414b890e135c649889a828b0cac097816302960a348df8e87028a10540b4900b025a001c427886901a6467c34686451692216a146c28d109e04b40038652851b052c0a283e1000e21bc438848701320a3426d82a301e6366c24f42a3800e21c426d814512260e04963428d83f61b7c243814509d6001c358844f051a121c87c887110de21ac6cd88691b260e8a146c6d123660ef4963414b851a04b4003809902960a8c4394291818a386a0a5c34d20e2052c148428d83f60c3c0039399013204b4003887110e63ba4146885a82c70cac0978007090202640b1849b1d0d058e1ff800702c6248448c86a520aa0ce422384750fce245475b86e50bba41c448e85e10812245a0b1d07102c6124426c92330a020ff425343ff800e0ffc47f44a782c603bc003887310d621bc352815d21cd120609780990cce129c24046678cce07ec003830f13ae197c623800702c6247c49091b91231199e6c484a7800e126e0b1881c865704bc19589aa80e31ddc038432b82e620540b391b121ea46dc427832b1132225c4498ebf0f364a621c9d0391c350afe1848564831b0c24132412f907e0e4c097818d0936216415f8101094e199c4d444a7872604bc0c6849b10b20afc4d489a7019640248f44393825e063424d8859057e04040969313154e1f043c2884f0e621fcc3d28645134e122c18884a723e50afe36b8393060e0afa1c9c1010726199c42b4393a6fa26c4065868d02020b448f483930c8a0c4409c898a8daf040409693130f82213c39884d7090e1fcc3d2864521960c1c693827d1a7913a616882b71391126e097818d02e61b5c16a86e1093613a4080814522260d32274c0072626264224dc101028a1d521c9c0e7025a13a41c9849b1ed91b8600386e1109e3d9c4cb46e18196039c08080070dc20c444cb82d10cd2395c32281388dc3039c096800709d2126c3ff8669132d1b5e097818d000e05cc36b89b901961a3236bc1010dae1b840658145000e1a3488989bc8dc3295c55346d7800e032c337868d1376121452b8392831b063442842bb8eee0aea363c12d269a2612346c12d0d1a1ff43948f4a831b1fec0c6468d86324a3a24fc49f10d1194e79489968903124c7b74335a22e40b20c6c12f031a0cd4402440b8cd20e12186c30d09010cd641f816722290cae0b3907e831b0cd40b9865301320d34838814b03190a8e186884e831b04b4003830d1321052e0c68311054613540798677025a001c1958e930bba102c39a814b1ee9194e19a817301320d3426a80070ca6213c0699055062e11d46cd89ce8ca704b40038871051b135c146441385be0b94155428d89aa0a3432483110f4a123c3f880c91d850a8e26c867701e6124c2758423031a1fac16f82db1b3623d4151433582e60a46003829113310c3632693691eb50a4609680071dd2260a097c12f05220cd42098903025e0a4419a8413107e040418682650ca64a8c190830d1a7a0d0c16682d104b625a2329c30d0202159418680cb02021a3432980dd1791194e26f830d01960c7409b8bd30ca63aca346c2d115990afe08082be882720fc18681010196104c080883f061a0994346848726de241a346c30d09470b4469e4335825e0a4416a800712de1a3418580e50202128c06e81010196104c5e482d10669128e0808007094625ba205c9950bc2263a1c0c3fd090e105420583808947121c07d84db09d61ac409b8cad064e128c798438190d20e0443546c5a4623ef2347c65701b91a3606581010616104c69e866f82020b446c144138d5e4eba162c3a105890a46097829108262142335cb112195139e1a08c4288630abc1f9c42307e50afe15f884e882710c4209881889070c1c82c441382020594754841288630d8c48483630d12209a1b1c16502020d8c209ccd3109d103e3348c1a86c705946c44291825e19ac16a80e5000e0a4443981730d4a)) (q (ReplayFast.packedGroup 6 0x326c3118d3d0a9e2bc40ec802b009a481403c893f04d605845c2454fa2661cf46fd8045189246a46ab8297030914be2d7838e8a5b151c57883c50796356c6ac92f10c0e14942b78b168a1f07c43a581ad22c100a62978029034601141bc92c32295143602180ac882b391c2ab81cf0a6218a42d48edb0a3a45f432a84a4881735641e58b5c87c32bc42058d58871f0854826438583b2326c295859d070a337c1c78cb70a960f845bb934b1c2d0f86295804d00da10541b883911ab6356497e80290f020d421c7ce410a122ddc6ad8e431b8e4bf21c2c02b1b650dee7208b771c861d5c3a0838518a10dce5fb8b768093357c6ae83bf00920dcc0fd87491eed0dce2908d0f0c1e0f8465b81ab0a9211d466f831584361d22024cd591abe35746878a8b151e35842868cb70a5a06ac2a3859d0a42183c1af838f06f60dcc3e187c70e0237ec38e850f0f7a1d9498a81890bc619b4354856d04a20c5402490271f4d14360178d5f1a1e01440e4807d06e21434296c1fb18c23dda286c43106bd126e026807c87470e5c1d141a7834e34f223ac59f070741d43ad429b8ab616bc0cd8f1d0be9094e3088def04a6380c892417385da05ca14ccc9b0052357c687820b0a56158c2848cb7033e2b8459283550e7a1d1c23a8dfb0e024bfc6b08299229a337a14cc3fd00be2a2c54781ef16ee011c6e0804b030a15341c187870f3e0a6c14c849b1aad142602881d1082914061e590bf1ab206741bc85011aba184c58b92490f061efc2b98d3d268e040c84e8bd28a03007c0ce81cb1a7a32dc02280670e0a1c1c6fd877f06a2142429691591ac60a4c14a8de91a4d13a66cf85f689cf156c2d783e902863c742fe440ba5e22c5c885840a87ff0efc6ac852925fe1f0c3e38dfb0ea6374c9238b17196e35742ab81cb230e086c66f91af07fd136e95b8ad0895f32dc0d78d3c894f071469e44a387b617920d6c1ad1a790e8e31083a2893f06fc69e449b85da349a240c613128105d68aa800302e911465788d5925e2113600f852525ce42e48a94431838234f220ac02b14bd103e2888196881718048a843ff9bfe2dda0d9c1b31a790f860e4915c874715440eb87de86670224043833319bd0e160dc8d3c870309ac19f8b8486c735643ea8d5a800b37ec3a9908703d207ac5bb80050a1a16840c48d61227632da1a6c223217e33fa025c54f00960622199d13116ed0cae1f48db0862f212c031882c85ab34f464d934b0372457c578428fa3660ef46e2426f8a2a146c2ed414589aa4892097c12f01f20514085810101962f4c06e8fa903f63efc13782d50aca128c444426f96ba2a440fd87e30dbe326c10782031abe337c1d986b11fba0bdc69e817384f2349a0b1cc45095e2fa209cc1fb04d1042e0978145020203e40658bd302163ea406e81fb1f7e2d7444681730fd635ec64d820f0406357c6ef8cde82173ea406e81fb0fc61b7c64d8fbf13022d7410782031a7a357c66f82870c560ecc2d4928d1ac503e607c8309025e042c07c81450272058c42793131351058e211812f028a03e4085813903f60c6c065810104de0b34195867709161a6c34f88f70c8a0d8c1c08c0f051e0d040ea81cf171a291c1538163086e0b94171833308410a3e24586770d36108c0fd831702c60a3c21b834d1eae1aec2d483a922f22cc47d984c704f208241728b54870325ac478896d025a3a6218bc1fb177e0c5c7309228862f29bc18b8b9c86c7122c33b869b0ca20c6c27880fb026e10c2195c12f028a040406580f90216108c1378139065509be273826e86574eec0a2426f83f62f3c6858fa904de32546478d7d04e207e471841639f520c6c01980d901fa302209cc1fb0196040409c884f01ba2f3c16881630cbe36f45ef41638636124433b905d0d3e23dc82f8a6f1c460a9a09cc1fb09d6032c080842309ae121c36f8163059a0b446c487e306820cac7d48fbf027219dc34f88f7069a189c2ed8dc30b520b9438982791f650d360fd80611b260ce6171876a827307ec36f848706363a746cd8139204a2b140f2883886572e745378bbf062f07f41718bac856348fc199416383f61b7c2118d89192a0d041378d0a821703e4184814501f2058c4278479025e042c15882b7138a41544e142b1828a04040b180dd198d058e07c830902c50a3e94b909d0d3109be543820b041207f46a88b5919b60bac5fe4163825e051407c810b02c60adc4304163825e03e40a281010196058c62181fb068209bc5e78d0b04121fac6bd8c9482c7051409780f9021605140b9816284df2f3c5ac8fa91f7d05ce4458fb51111058e4fb868913f1042e080810b02c605cc42780dd01964c4c5e782b710c905ce08581630922032c0808ea902ca05cc15b8867103604b474e898710ca135435287c11e4e38ea0b9c4d702e619ac5e7410b86c609bc427830908f2040406e80cb0cbe033c085905512761a344e3426f86120404866817305a20adc431417389ae121c0fd86df09d6140c64a83411a1638c410482eb089e2d62085c4e91f0e27fa07cc145025e042c16a81fb061e1ac4065810109b605cc74386af01ba289c0b4849101f603e20b9c17304de04040038755051d09be0fd830f000e09bc168887084df001c137828f909e103c438426f826e1ac419380fb09b613ac065810103f6001c2118487195a) (ReplayFast.packedGroup 6 0x299a035c01d1e15006e0138cb70006343c6af81a700362bc4035894b0c2218146ad83a31ac101ae00d8af11abe343c14b81a7127e326c121806b1ab60efc14c8d5880d70a5c036837107222c946ac401b8006343c0d38d5f052e001c129801b1ab601246b086d706e20e2c6ac806b16ba0cac890802480d7006c6ad8007052e069c0248d610dae0e2c6ac801f0a520dc449f821b19be0d44002877c803701140d38297000e18444b3856f04b235843b086d70e12153c1b8806700d6006c6058ed084a7357c6878297034e001c64d8c5103df1cfc3af824e809318142b740039a1e357c2ff80030d0a094c6ae86370c62152429081ab180215b45bb87b91bf61d4c132836303de012466f8e7316b909962728af084a7343c6af80070b120a5c0d3893f04ca2bc416c862104a640f412142539ab6343c6af806d80da094c5bb4265834e0a5c2ff856f1ac218846ad82590ec21d046e98c510faa017c64d40038bfe343c6af80031aba18dc3188549035609941b1804916ba083449f823f03de37bc5bb43639a1e06ac6af80071936082c49f823b03de2ddc1afcdf1270109962ff80031aba18dc68781ab15e201141fe8d5f0a422a2c547800704ca2d7400c820d107220d45a28259099e11f41ba876109ee1bfc38487a91f2613ec03242658c6e16fc6ae40039a1e357c0038265052e000c57882d90c42356c1298b771abe343c14b8551260a356481e893f1936090c592837100d90b666af8d0f052e24fc2ff80070c6635841cb914f16ee126c036802f0485000e14b893f0bfe01142b78d6104b21d843ae87410e121d4c6288c9b0bca0dc42a7806716ba000c10d8a8119bd0a5e0fd820d04162d748c38c9a84cb069c687417f805e47620a7cdf109c9053634986951f02178201ec1fb014d009e01e814d0e42009c5ae8cb71abe09140a783630a6a2bc401786e5170a435c19f8d3d052e250c8ec8c6c829f00f40a686850e42001c0138b5d196e357c5468c9b041e4cec49f873d0e8609046fd876d04d60e045c28d571a7a38dc14b8d6105b2466c2d78101050e0a1413c826516ee05ac9bb8d6317a6349c245814f0bea17e41d68b10807b05343908007004e2d746af817f193600f4417825f070905fe003820f0d4e24fa0a6c721004e05fc0a68b5d196e357c1b181fb0422337c2cf853515e2194c0178d5d0a92385c5bb804d00fa0dc41af8d6106e6356c306894a8a6b084466f808903f60914022826b170a435c69e8297150237940c24363927e374441b85b703da3cec41d432b808a4b720a6ccb70e42009c5ae8d5f1936083c49f824126761cf46fd87450f0605fc1958af104d60e045c28d571a7a38dc14b8d6123362ddc0f7804d012e053405890ff1f8639fa195c93f193614ac65b80450702355c69e8e37052e35844958f93233615146ae8b770b260cac29a836282ff357c0138b5d0e4216f464d8839007a1ba40038d3d268e15043538aca807b17fc5ae8cb71abe2bc400c803d1aba1484372825f1ba24bc45a2403d8c5a05fc01e83d282ff001c29b817f0d4f097c41745bd8bfe001c107933b0a5624fc3a3825f0e0225644ae912f0b7a1a9c7974721996e4d2c0d68af11a7a06bc38fd03d1ab9194e29b91f90ca616647818d5b1ac20e4466f86030f6e3562374c007225a097c4244385959644b42a0869884db0fec20e41ed89663f6a013c385004e085413341a389c2337209ac00712b501e600389da804f0e146af8cb719be167c1368267044e326c1c08027105a068c0d28af11aba04d403680790811009e65b8d57044e07ec5bb81ed0eae1bfc9a58027233509b6136822726961b96003882e870b0e1465b852f1ac2357c048821520b6029c64d8037005614ac6ac8af103460f846ae862d0052356a1c2c385196e089c6e88d59220635746af905b00022aec3178af1082e4c0a1c2c3850c46357c370c0011ab90e161c2825f1abe337c64d820527450e166af8cb719be326c6b08007040a25140d181a515e20e146ae46df80b631ba36dcf1d14c51b5e29b8e06873f11a41cf4317862e2012354c05721811a368af8623037919be65588ab059a2342336c7090f9901fe017933100a201fc57c441180da104497b466b8db6376a333c6511cc5199626e93a88cb713bc0ed8da322323822329c5371c09190e63286988c4b13c43b846159e3a37522f2c5510a6e165a2f1c02f2311178603e808109321fda2b7cdf1248d11362958dcf18a10dde1be844c86e7457c65b81d30c4a0dcc5bb837719be12be2cf82071c2d0dde108826686e718941f48f1b26c209ac192813480bf1d346ac4027852e34f2000c001094e2bc48af84ae8003000464d82270a42017c578915f03a632dc6e88d5904ce17fc3128d5b06ee009c1b9405f8002326c113805f196e16fc2b78d5a8b7f0efc2b9cabb1ab115be46587bb0efe2c5c7308d5880bf017c2ad81c7032e37440208d5925e22c5c00f9122800314bc66f859f040a1594578915f196e06948af8cb70a9214bc66f82050b3e148470b8b77009a43041f48d5b0c1a16e43e187c71bf61d043de8ae10ada00047358f928acb14840aa87450e8e1e0c3808b170b72356430683bf1ab5153e1b8815280f3357c88182d52206326c2978cdf040a14ac2a8862300f22ddc9ae873d18a21e9c5788d5903b20e449944079a206))))) (q (q (q (ReplayFast.packedGroup 6 0x53c12f868d105d00160008c9b1abe3584002805d008e3574300894b04be24fc1c8800e808f000c0008d5f15222a3472092e322fa2ddc5788047030a144c1c7836316b9011e12f8047127e003e1078b5c800b001c02e89448003357c5488a8d000600142ff8001001e343c3078d5d03960b52007c001000a17fc6af8a91151a000c0e3800f1ac2457c57882d51aba129c416400f838e17fc5488a8d0c020b546ae4001800a17fc66f80071abe000c64d82050002343c11d86110c1e18144b78d5b1aba3584007819d06860e145bb8e4f06464d82007c1b3127d000664d80050bfe357c001800f033a073c0e68d5d15e218043068d611ab600045ae836316ee0fa472c400f99be357c64d82050006012c02e893f0482003c6b080490dc1003e0028cdf1abe003c001405d99360174001404b800a17fc135400f840a18043018d5d1ab614241bd8af0800b337c0038003009600140ce800f038e07246878f7715e20d2c1a1838516ee0d7c5ae807f811200646fe8258801f00140ce804b1abe337c2cf80070006326c102852b00fe343c0ba8d61001e0794028834306e70c6c767400f99be06746af82050b3e0744007417584a21d843ae87410ea605d2081c19d000e0744055c06b15e101fe0ce81cd001f11345784005801e337c6878f77000e01fc6ae80ab04a200143ae40ab8862343a03fc00300fe02ac5488a8d05a902ae0078f771a1e01fc66f80071abe000c08180ab047e343c31886330aae142469e8af11bfe06fc1c28b768207343c6af859f1ba23564294810322762ddc6e491ae820737446ac8d5f0c62461c3db8b5c801f000c6af8cdf009601fc007894b15222a3469e82d51aba0714578916f020645c216ac537017f06148be400f8b3e097c6e89033017e003c6ac8d5d15e22d749608529040e382a03fcd5f19be000c64d820500fe343c11d893f036a06dc5788b131ab901fe0258cdf1936357c102800300fe01744a5407f84be24fc02ecd3d037206ec03f404b800e000c025819d00ba071c0e58f7712de0e1411f8b7705aa437431b886e85ab18c430b405d8096357c66f859f000e000c64d820512de090411d81cf039a35742b28af08097337c0038d5f0006012c6878f7700ba02ae89d8b77151246ba02ec2d50096001c7bb896f047e34f40038d0f000601744ad81c1037e01fe6ae916d15e101766b08d0f1abe000c31886330a120ffc578404b85aa000c025855b22be065c0ca805d00b634f4578800715222a341b9895b015601fa1b9caf1000e188c1d18d5c80970b5466f80070096265203fc1c51ab9012e69e8d611abe167c001839516ba081c025868500fe2bc41b98d5d0a42151c0e28fb10ad90dce720862d22d62ddc6ad804106e5012e0038d3d15222a3400183971aba18bc0258af1074707144a243979ac2001c2ab8e410c5a14dc2cb8b771ab60fe41ef898e872b089c13142d59abe337c2cf80070006326c102896f04760e548af8af105aa11321cac00719be357c64d820512de08ec120852b0b3e000c2dc8d611abe08143e187c70ea61d047218b771c8209ac6ae862f0822055457843818c72472a1b9c3df25f50d7e02b815123e90d66206914084cb05441ac41ef9e3a050a0d1cc1f200906162ab916b00ba1b7a0a7c55b0db63972082c55b25a1040e01780510bc64c2403e40bf838e2b2c2889170809701442f1802f009601f2055c53718dd012e8b8916f01e60e542ae400f84ca299c007840e8093073c720862314c64abc64c85f91b3e381a023c1cf22d600960048c308007000c0ce8d5f196e001c00d81a31a1e0e040f78b5d041a00946ae860f06be2ddc351814e804b357c6878b5d041a001c0ce804716ee012c0eb8af1068601246b085510b5e0c7c72e85fd0bfe163431082591ab619ac3b08d591ba60de4012404b9abe343c5ae820d000e326c121933b1b9a1cfc6b0875f0c0a0942023c20d000e2a2c547819d008e021c12787610eba1d0437f87090e2e4cec6e0804b030a02ac64d854d025a03ac0eb8af11a7a00648b482950df6041408180bf0df907be65b81ef053207720f7c0911a1e357c0ce83730c0a18446b08d5b0b5e0dd418a8d0f077e356400381ef19350dd60fd81f886e7343c0ce837316ee0a6464d83750d462bc21c0c1a31a1e001c6af8003033a337c7bb859f07022d74044912a8703068c7bb8cdf1a1e32dc6af8003033a0e046ae85490a42183c23a438183460e5c11d8cb71a1e3ddc00d80071abe000c0ce81d715e20d0c1c28049063a2ddc6b08f1b1ab618441c043978346000c1cb84a916ed0e5e0ce83848347006c001825b072e20fc6af85b70346215a1cbc26110a50e4629087491b66358401b802b07c1053e003814f15e10e1668780071abe337c7bb859f227907be0f787a68703075c578819d0532011468780071abe3ddc12887610ebe1bfc3d0912503110dd6295820b000e01aa1b9c007033a0dcc64d81d715e241f466f82570ec21bfc92383151ac10dce003820b04a21d843af86ff0f4244946e04363a6761d1438a820f003a4b321a8c31d10310cae393924685b34d74708410f806a40e408742998122086c82d429786fa4e2c58b4265844e416a129c7170e09009e00e8a8318a1006e00388488007009c65b80030036357468781ab1abe183c41b41a79e2e3a22036cb5d207e) (q (ReplayFast.packedGroup 6 0x9940588cdf19fe02148a3401f8052358400085310aae343c00380370b2a007c385876300be093a01bc1cb193634f41a181731a1e001c66f8cff228900a60008343063e2c82002caf1000232dc002802904c218a46ae81b1105900a600285ff196e2bc40038d0f035200a41958d60805332dc57880051a1e00a46ae8549035217fc0228007000225045bb804102a500a60d480070002186c3138d61042a356a002ccb7000a00a401b8d5c80ab14b45ae403795e206c402280371ab60dfc033834f0e0900de00083c516ba2bc40d88094805301940028af1196e0004034913119be01546b085a101b6356c0148b5d0666143a014c001217e08bc80b8c9b006e00a46ac40db800244c466f83c516ba036c64d822904cd01560008531220a2c8402a86b480d301940028cb715e22ddc0348d610312356c0d683df008a00048b0874f0e161c6403380ad06f20ccc2054189835a00041e28b5d066601148b0874f0e161c6496f80ad06e20f6c20e40698002019400286a11b3e15449744065800a32dc57880070002343c0d480651ac2152c92382150ea2356c3b781891aba18242b780690a3e14ec97891528313343c0d48045000e0004298815300d3000402fc3c500be0002032ccb7000a01a45788d0f000201946ae8549008206a4022800702a7384c0c4404183f6373467f804115a1019668781a9008a001c00080650d42356c1b882d5261a019e00092dd00ce2d7400e90bf193501a65788d0f0352001c0008b7702a6357429880691ac2491c10a8dfb1ab61d7412783c500bf2bbc02f898082a7343c57881a9000e00049c0874f1bf61c2c3ae824f069a07ec5788b5d13024b7c6e892f080d300042d186a10aa213a2002ccb715e20674002815300d235740d38d6105362d7442981df05b3181c6ad429b8a5a00020efcaf1012b025400041a795e200140a980691aba000412d819d196e069c6ad837f008a00042728abb0e9e356438583cb25ba2d720d3d3611e360fa497c923b25d101a6000913119be096c0ce8cb7008a075469e8c9b034e35848b080db0e9e2d74385808d1f7e0f2c1e28bd31ab2356c1bc8068834f1c344be8b2082a700140ce8af1196e011400380011a1e430c14d8d5b042a358416a81a71aba077c309837f008209645ae81530ec1069e00085a3034e2c8216acd0f000207ec6e68cff0a022b4214dc005196e2bc40f18d0f033a001c00080651ac2491c6fd875d078a093c0fd84da80cb168c1f48fe0800b2bc40008005053601946ad82d505b2357418ac37f10a2214c42584031b3e213216acd5b16ee35841ef885110a6213420283f9109501965788cb7000a0a6c0328d5d05aa0002032c19d008a00040ea8d3d1936007416c8d6122c21d3c3858c7100c90b66298855124ea4ba214dc00515e20b646ad829b1aba0e7c234837f10f621e420183f510ed0b660008005196e2bc414d8d5d05ab0ef42b9429b848a00042da85630b1e2144429884b099e1862002cb77033a32dc57880070002343c86180051ab608546b085a3090235742a88b210bee3a2c93a42158c160caa002cb77196e343c5788001218606740038a91151a0a6c00282d51ac2491c3a78dfb0e161d7412781fb003e484491d84e1078a012410a401f86e20e2c973801f1ab10b562d1855109d21642002ccb71a1e0a6c0ce80010afa076c00283c5042900162d48004853732dc578819d000235740ef804116ba025604a83bd25e100160028e0e842b001c66f8ad105b107be0e381b3845243920c2d059241105d62d1855b0bea0c8c0a1414f843a4ada082c5a31c99040e00f8352800b001432a83ee8157001c4f0406da2462c5a035c52700d501262d4804880bf08742d48cf080bb162c569404b94a629c41048a1280931ac437640478b16162403e404183c642fa002c64f0d59000e29c90568003000c6af8007000200146f18d0f008206740e581c91aba2bc43078047062a2d7410682590ebe1c44025804916ed012e0f784e70c6e4a82024c0191a1e357c10692cc808f357c00280030082072c6ae80011bc6343c307863110a501060018001000a378c00d804120b2298a020c0050002000c6af8d610082086c5ae8de31a1e001c013805e8083378c68780071ba2356403680278a52181410692ff1c060952002c0010006001402380270082156c02491d11cb901260258c9a8083011c0ce8c9b1abe00146878d610c0a082c295800704a21d7c3d092fe804f011c0ce8c9b1abe0014687820b0002000c024855b0096397414d81ef1f5a01040288af1004e04049d2404b833a357c687820b0a56001c2ff81030c6e02ac2ad805103363c741ac4049800a001c6af8d0f1ac218144ca8d5f000a343c6b08605008e067464d820b000e000c31881d115e21f2462840479936357c0028d0f04160004001804b127e090c0238d0f041614ac0248d610c0a252a023cd5f1a1e14ac10580491ac2181400380468097326c0d98d0e8093001c2ad814f22e217fc57881b500d5011e31983bf276a3562002cc9b0002000c00280490ab6011c12d82610c2a3972023cd5f000201242978b5d0006156c0e68af1039e35740ce80471cba07bc1b18b768093000c0e78d5d1abe3584300859d033a0004024912f16b9012610a8390808f0674003825d0722003c4b74005800600040038005020a) (ReplayFast.packedGroup 6 0x1eac2ba84cb10a90d8e402833306b20c8418481370d620c04798809706c50de644b8faf10790dde1f28883201e20ca066d0a926b6191426f80cc80b3137c2e280590a390d8e278835f8b62377c0fc8fdd1d721b621acc0fb064219dc95182af109e0c247ce8da70c8a414436c86991dfe000c24a8b6a86a73fdc2c58261239215040c18ccb0012066c8d643338666215a1a6c59f1bed0cce40291df10aa2014989884f1f32191476887ad1dda11fc7e0848b1dfe211a195c423189d0c8e0bc82c484cb122c132431581f60c84278848b0cee303c05ac0b5055d0b6623e87a30c8a40543d642d585aa100c46b42d591ba101446a429b8f5a3bb414d42b188fa34ea14dcfc11305069e0c981950846069a13ad3471a79099657c824906c1095e0ce866e84ab15f432141b588be06d20d6c20d0359094e165928680af4b2402b41c383860dda127c06323dd09263388666845f018c7b842298a2e1fa210bc45f07c508560fd8e30834b069457641f1896a30b20f7c693158d077e3bb83e6839f109c81541bd805a31e2094c6bb025106d6229869e836311941f841ad998224020d3c6750dcd066623183ec8313427c595418598ca408a066cf9d109d008e066802282eb020418b8ac882e7001c4914169a1d6364c7f38c3682ab364c7fe90ea82a709841a4415196622f1c7d9414f8fce1f6c3f84143967e083c63a4109800e246a082c1711849039e60a8b1d17ea242c62d40db977234442158d18819f11cc4e640bf899a368205ac42309163162058c5b7049249ba056c34118bd025600b8c5a81172d64685820d1aa102163f1884e80ff3cc4980406d971a4e5c62f406380c62f9400d406b8cee01a607982ac80cf001c4f14065800e2482031c4d900ca12442818067067a1acc031406789b20194248850302d24db40314065900a215400d80631dce13646cd84eb00ca108c3f18d89090e10641a08309067a019c35b86f30dea353433e86790bce4e6c7ea8ac500d200e41c08fb90d8a131a034c1e5033213f43c2881680cf0c2442b406580360c2442780dd0cbe033a02fc12d01ce017a031c4f301f1014e279812e809f013c0298db480bf11e45f080cd0211017616882b91191015e9438d8280ab108c15840438b62131a020c0e7025a134c0668ed31e1d00de755885a805309d4182402388ee191c268841e803f2a945758ada803b21f40318810800b006c000caf10002001400f801d0c3e18ac130862904be35846ad8d5d06fe00a449f8023226207bc66f8c9b04060152011cd6116ee0f7c0114029803e000400e86291aba129c578402390623ce4419401d803e00145788a91151a000400e802919be008c89d8e4103de35846ae8c9b0b42099c0fd822f02aa2d7439e8333209d008e0008a8d1522001400f801d0052337c0118af1006e129c6ae4037803a00145488a8d000214c405f40298b52085c6eb85db09c20122011caf1000a007c00e8b77004635840148d5d008600dc6ad837f11c219b40334037803a007c578800516ee008c6b080291aba00041e28b5d003200da014c043000214c45b583710082337c04580291ab60f7c03382530a1900a6045837100020f145ae92df00521c1a020c217082900a62d081f08047007400f80050002168c2ad81050bee298c13382291b6e20b429881bc803b007c000801d2262337c00281c71936073c6ae825b033a008c6b0829b16ba080c41f4023803a001400f8d3d039e357412d8af10002168c7728143020a356c791837f0a86176c34c93470a760e6c43e401d95e2001400f81c7193600740e78d5d033a008c6b08029006f2bc45bb804300020ef46ac92f100d900a616c885280472ddc00f8005039e35740e38c9b0a4e096c0ce8af10002041430a8cdf00460c546ad4023803a00041e28b5d0406008c3a287152599007e0028af1000e0004687801f0bfe00a401b81b50386326c6ae90bf0aae186c3138b5d1ac2356c0208b77029e337c56885a11512447a020d0bf0a7a17fc0038043010e0f7c056871b0e2e1e2c3ae825515a2017420383710b2d00de4168029806e3584002802900ae067400f85ff1a1e2bc4003800100be35742a38065000e1684530825716ba1d74046871d094602d201bc029033a007c2ff8d0f000a2bc400380010c36411c0f2834b029e0d7c66f8b5d15a201fa014c19d003e343c0028af100022ddc0148d5d006e358431a83bd08a100de5bb8d0f005235740ce85ff000e000430e8d5b06fe00dc66f822316ba4b7c385876304ad00de5bb8d0f0002010c0ce85ff000e022c12b875d0e2e02b41ed91d10b3500a60ce80010c3600dc6b0401f800a00a400f8d5d1a1e00040208d610c12214a032ccdf256e053c0fd806b193501060ba83428053343c578801f1aba070c0038b77005235842a3860908a2095c3b0875d0f7a1c740208d5b06fe0f7c285915280830ef400040299a1e2bc45bb801f1aba00140148d5b0c26214a014c55b0002168c68780431aba070c00385f70bea0f6c01482230c2a2d740fd80871c1a093a014cd0f000e000466f808b015a1c5c3ae824f078a2b4200fcd0f15e2127c002855715e200a400f80411bfe017e00281cb030901066878d611ab6182c00085310aae2ddc1ef803712ca0fe42ca401f805235842ab801f16ee37fc02b8d0f000e072c1a5834302a2))) (q (q (ReplayFast.packedGroup 6 0x6bc031808104b6474427580ff00e605dc1cb8423090e0b14811868300f6013c0f190f900b62db2039c30101fe0c5c0d7808104b647240f28073030a3eac64640ff862e053c0d780630102409407f81790b22154c2aa82c3072d03fe1808317204a053c1478165035e1364264848709d6108c86887892752482c00880fe862f366c0a743018102053c031910080f701ec62a42c5890e108c27590d10f1200440608ac5218e078a161d0d10f1203046da428f8102053c03191fc835f053c031808104b6059c1a541938102096c031816709260b040c9817902ee075c70e811f024e03b400a80e103e606bc81191171b5906be6e28063051d064e04084eb00c6096c8e881670926093c0c98ef90582368c0d780ed226a2d2c0f980a304710b060379180818f0354063428fa3660efc147823e835f059c24984eb223a4d54093806f037a1554919836e832711b422f90e326aa1454905414f8356020412d81a7029e064c0d7414f833206bc1838081029e46ac0b583130916162c7fb825b15f2472418391ab0bfe06641988d3d1a1e00046ae8117039240b465b911718ce499c5bb414f835e0b0474581990626135442c86a5029e1e9442186450876209440d87f5103d0b060d78e8b0332097e42c83d5103108467998862835f0c1c040825b0696069c0b580051a7a045c8168bd3050a0a2464d91e31ac506ae040825b0905069e183906c833f4abc0854081810220b201fc417007d033634c85fb02fe2af2040c307019a02042798e5b0215020688a80cd02ca0204745819e8103445406681650102067e0cf88568103445406681a704be059c74484590cfa020442380e90582215c42988550ace3c546a5884f09ae112a040c8b1062e22f445d85671b3602020d3d1d110ae05940cfc84710323aac42c40cd819a0164428413f8cea12542bd40cd819a04fc0cf902f0215067e09f80cd1352064e74583e2827f033488a816b09320c4c09f80f306360b141804161863226d209fd115019a05ac1898499027e0cfc1c2934b22de001209fca0b034e067a066c0cd027e01644d3413f819a4454645805902c222e2066c0cd027e042a066c0cd222a064c0b587391e32457c002413fa22a05ac0668313022a064c12f813f120e0c6c1ac89b0827f1e8c3d68793035604fc49c9217127906ae18d84cf06b226d433482cf187226b20c9d059019904fe7998908822b1234211837e819b084488a8115067e03341b4813f07ca0d42066c11504be0844190819311fa0b3c0664193899e43ec16180cd12090456108836304220d0c1888321222a05ac189848d08461e8c23e87ad0f2604540d5898d11fa29944c54115862612342118a771a16064c6578c7723ce06bc5718d17022e045429b8e5f207506ae1618f69150e06ac0c98cb484230c7c35b86f907223a2433c888704224d2a1c8c31f0d6e1be493b911502d60f6c18989a706260b3c1c843dba4ee0c7c246838507b62af21f6cca11a9606e457a4317858622f2040c081062e166457443e79d56226a1f2c9ab0632240a09fc9c5121e04fc4e143e3930a240c0968ee913550f86031834a87b7199437b43d58632211a1d1c45708d6049a0cfcd0f000232dc0cf81ab0e3e326a020c04110550e7e0cc812e835306746128c051c7e06a40bf8ac8873727c44d34391909e0e443454397909e037481443959b3610642e884d907a90e2e28a827686c7240c36389aa8643241c1b189b0819b1e8c3d68793099e11f4190838b0cd203321c5c47d1e190e16246838b07090e462b389a487171d349af91d9087a003488b8f1e870b12343a680bd08823c7c06b8daf1af10d66183831306b213cc1c58345058a13741c2848e858b09cc07980b50cee196425d82af18fa0b121c5c313060e0d64279848d068a0e2c26e831287173b741c2c11700010dfe07984ef0cfe316439c430184e602d433b84ad097212ec34e82af06024ea48b9427384e62a621bcc307063e44021acc359060e0de21bdc27721290de618f84f303324caa1acc12d06b213cc0cc816b060e2b0a1accdbb06b102d633b80b486ef04b46dd88c086c7262475589b286bf397c46d43599c7223021a8c2c31a7d0cce00893a6864b066426789090643262c82589b48627213c189906710a90c4e1899063109d0c4e427819901a63a2c415847320aa20a4184832109320d4474b86450db20c4c34d92d300063baa190c19909e60c82191c31b06910c8606e816b17190afe9af817f023d0a6e1438b788333016400d410d9cee30d2066c9b52486263204bc14d1619016677c800700b2025c76880cd08fe0a6a066c4f300b2349204bc09900b32014768805925f20c949bb847f0f5a3bb47e0809710ca477c4314097a55e01664028ed10f5a3bb423f8fc101961e4c1998059057e025c26f89890dd63f2a04bced10f5a3bb423f8fc1109e473c4c44059866601641908309208e17c409b86b106023cc404b880509e203341af4059900a0ccc1ac8321061204dc35882ff04e60c04798809701f613c4086812b033207d402c884f01ba3e743228323172d0666358830906bd0436402833306b2032c1b1810d06f2224a086c321026e0c24358830103ea201476887a906b20bfc1398f3101f613c4267837b109e137c02c81990d0238841bb888f106e043443d437781520cac1bb437b9da2) (ReplayFast.packedGroup 6 0x59c099821b079645e2021c777008604865938e550859010e24680f3084602948698681075a059c1578b6d0796285201fc4dd010e02c418d86bd004e010c01f845b08da23ac07b91eb04e639148698fa91f7e07e4210403f8d7a021c05880430636009c60681211cbe10ec7d490d31f7e00fa090c0b10d7a021c0ba804389ba0c6c211802701e612341868121181a010c038c07121a610ea021c31b01e630348088123004e4d3c8e6930308ca1a041538fbf014a108417c82f7008502c602c80b0834306843d5872b034a032c45641a5a00e3d2c79788f883433b443d188ae822b398405f84b3096a04542208fa9191e35f40629238822b47ac8f1909b21120c1205fce6118e502e6013826681634abc0588087017e009c05c88f91e6623ea05fc08709e602c40b580270636312405f84890342310c1a4811517ea39840e3933d268a0e7410e41a189e605ac01388eb17ea310c08ac287050a08ba05fc4f302d602fc6218287051209f45fa8b8d186a031464740b1804e06bc0d084f3016201dc83d8115000b0d040024115834202c403b80f30d7a0c6c6068087022902c601380b1034224fc0d282671c2a045c72f41a5804e099c19141a1804e06bc058831b09e6021c35e81a1091a06940d38341000a045c0798c0d25a9069e24680b1010e1af40d081a501e60c6c09581a6834b0c6c149901106460d145fa81d9039a315c1538c050a4e0b8c0d28c14846b329c6b88cbb19da149c0d241a1891a03cc21180270b3223ac49f85691942352c54a83ed034230a465c411583ca161c32e843a8163021c05881151b524abc06490df045f0f243d587a3112e49f43f8872f200e209a08ad2af004e04540d7c4dd0295045604380b1017e1af408a81af0682326c1438d3c835f0c6c079812b091a069e27c8c0d09ba4b542f38f9503c904560d58c42817f02fc3528897034e48da058c0870d7a045418d84f901e63034013848d035e1914811865d2396434c299853f0162099c191820f004a4b540cb8f95043b3c4415741af891a009c151843b035d003e6af800f1935083e0b4834283eb2fd462d820f163906be01380b103ea06ba10dc2ab02660b9c227815083eb13cc3248e6d1f2a00141a08e15107106be621830d03570a1c5fa41a78f563a7c3618892816302fc26686a5107a225c44980b1110102fe05f8e8308f621f205ad1e321a60182043c087062a02d20c9d175055902d605a8145804e20fa05ac677010e398c32292af016a05141bb8f991149051683586a524fa1fc476b8ed1070e02fa05ac31b0cee398c013848b181e43cc57c80f31daa0abc05a81971522297401282e32305021e02c8086815313c4245813707e5021e0138087103202e405481aa817304b46dd88ac815340bc40c812d010e0c6c6dd80a9035e1b0a054c12d099a138c3f387f101723b5c39792b309ea471c8038449088a111c1fe80c9028e064c05481a706bd021e817881910a60c6c0138145010e19143e580c9099a401c395843b0f5625c2043c145004e25e435280870f4a02fc2ef87e7088e450a0a2c4cd0b6e05149488858828b0c6c33b80f3055e122c21184cd0fe23b5c39784f5238e401c20180c9024a01440fa83ad0435034606b921c810f04b426684e30d4a051493e80bf0fce1fc42248445088e02e475b8ed70e5e051c2558fcd238e401c04383dd074a0344387421b863603cc60684cd0fe23b5c39784f5238e401c20180c903ea13b415d41f59cbe21da0d7c6450f9d06ae0968dbb101d069e75b86a51f9a12ac2ee83f68327397c16a41798f6e350a07bd0c9219603dc155416789ba02f20b0c8df119223a484288a2829f325c11740ff81da445a041c48d0e9a436c8ec80bc81030664430405d83322312013d37d029e020412d8179004e24240a7805d20e201740a7808104b60f840b3806306860c4401388bf1542213c12a80fe80bb020412d8483004e053c031808104b647440bc819302c226c4484805d117e032c2428083131505864e589ff11d224f415c848502c2492a0c9c08104b6053c0bc806323a2009c0b38193049e26d44d6898b121226c415c8c3d05fa182460c417980c605941a3414f8102096c241808104b6053c18381a702d60d2a0a7c14f004e05e44d48081004e0c4c2f788f3064905e601389a9004e053c192847d1361053e1bc8080826314642be86752659009e0d58026809f15f494d4027829e013c838814f009e020412a802701ff092412d80630686474427581310fd617e41b090310742147426182f30b6501ce13b805b8ce21a6a013c0ff0102096c0a7804f00c60d0c12a91d107c21244852807302f204c499f85f909b2059c06e84eb033a07ec1988027047e0ecc2e38f0505de40b402d8d530b42336a013c0ff009e053c248808104b6018c1a1825523a20f848528073062e376c09885f902ce0374198821d05da2d6c8168d431aa635440138b5881ff020412d814f00c6013c1a1825523a20f8424890a500e605e41d084d909d608d409885f9043612fc1da84c705de4cfc0b380dd033a07ec198902d00b6354c2ce8d5080f743a434f407389b2018c27591c90b0a01cc1218239084a0ecc5a3407389b2018c27583c5076a08ec0fa82f31e09016e5ad902d16ea44f466d404f829e013c64b804f0102053c031825b23a20e52027c317029e)) (q (ReplayFast.packedGroup 6 0x296a0f3cc831a160a1c68f41a980aa06a418740d1988603445fa41a9846608b40fd90310aae054c15383d908c2119c07982e505ce0f1c06e842909ba432c6268bf503520d520cac06307350626587818904820a241438d7905aa0b0c5c840ad833a065455e406d862603e202ac055004e09bc41f806d242a14e48698f57252a122c2d185a50b521374114815107964b3c50b85a5004e43b2036c06d015a079c3778ecd05ca0b9c17192d914d638b20f3c06d00aa009c41f815103570b8c377419f94b6320c65084c70c260ecc64f40b194ba28641048a76815b01b4013883f00aa079c0a883cb079a02b401980b102ce16aa058c027072502b6013883f03ce05448c5884f15be07f46538c9d08562e72036c055004e09bc41f8e611c1e424c9de82fd109e2b7c03681ff16ca3e7c5af406d99da2eb42158ce280ab009c137834100aa4a540568e61277a01b442740ad804e09bc02a92950dde3b346bc8005033d0156013826f09ba0bcc02a91e105fa176c73085a90605015617984dd004e20fc9de830700aa10cc1a08c43035602b202ad23f00aa176c2d480b0860f4ef417982e906070d04013823b107d0c066bc86ee85fb137491490d308850bce84983cb09ba009c13782f321a6110c0b3803301b2031437742f3879613742118341004e000c8ca877b148e137487642d59af209dc5d18bab001a0a1c8ee8b8e85a7398c7af80dc858b1154232869a81eb03d416d8ef0858707fc57d423f85063102103c207167a08fc2158afc840f08041038b42835b0b0c162827b035a2e7a162cca516650b0e57f8201040e09ec5a042ad97620834580429d96760aac13d829c85370a6c1568d210506353a156c29b051209ec69842ab99ee2d4c0ff8cd08547009c41f8207041a0ce4664429d95fe2ea214dcbdd178609f45e5428f964633dc1048b5283f3009c41f81f900c109a65258a590402293a12dcbc5234e3042127cb23173a09ec56a42418b5a408211fccc3167106260c490a7190108ee60a8bf504062c72117cbf5186a0a0462f421f847610b441f421d8b16077210dc4b31f21083e6858cdb040235420b4c027107e05a41a081f482d3009c0b4883e83f30d0421041e18932392489b41df966e08fc41f41cd848243c441f41af8752169c1e74193a5e62fd208ac2b72179031e4aa88ef12b225742029270810f0b3c4ac4083818e020c08a808717e2098c0c780770afe0782043c087022a020c211848d01e63e2425c84f9018e064c25d83670d021464288830b039a0a7485891570ac215fc13541938d0203cc09582af0322098c18591da818f03cc0418115004e0c6c09581df04cd020e10781f9018e064c26f81af01060454340808701e6123421186b109f2086c176826b0b9e42c4120846f1afe37aa10dc6b10d02476c1b6846f216209aa107c115032606bc13141f9832606bc35f8114818f064c0d781150d021464288808701e6123421182ad0aba12ec13180c7039b0c2c1698302832706bc08a86810a32021c079848d03f20cfc0e69011032640620fcc00521ea137c0d78083091a108c0798681010e0abc2ae8557239a280c4a441cd867e4d0c80c41af822a1a0428c80f3031e04ac15681af067e4d0c79041af835e137c98c41af835e1a04079818f055a0b6c09541af822a09a42bc868101e6063c156812b05da06740d785cd039a12e475a41cd891a108c237855909be123421e826917e218bc1df90f1000e37720d7c11504d2063c5f8857903c2069e08b8c488343001c4774175843e413208ac11501e6123426f842302ea15742ad818f0aae020c53a81a1150e069654e828714b906863688631128d05d608a80f302a71a04091c2af05b60ab208ac681010e03cc2468423022a2fc409182af055a054c84c846f26a60db4176848d09be108c850842d079602f421e86cb01aa3c020a9c68101e6108c2468123055a0abc1d684eb149204f449f93530af215fc420841d152504f61768a5482472a442ae41158bb2137c08a84b90db904560438423091a03cc340846f06da176408a82430476024427c8014822b137c041811501e6108c246868108de0db427c80a2822b123407984230aba1a04156812b0bb20bb411f408789be03cc04340e394224612058d18314b9029e52e917b143101c632b8b4880870a6c5c14005800a038c0214005863600140cc84f300e24caa002c027000a0c244bb819909e601c40b583130636029c62182670162116422d848b07b2303409981c7012a2fd486980d1850e317a058c3090636009c05893451ed60452058ca4718860c240138bf5222209e41438fa9186a02b47df82e5086e01540fa40a7833213cc038816b0645021e24680d080e30c4c02184df063603cc60680710256361c66e4071804e0c2418d82670685010e42b8005862602c4043800500b20c6c01381a101e6303435e92d500e203240d2872b0f5648dc4bf400580b213cc002816b0085001601381af063600140798c0d0162098404386bd004e411c053820f013e4b54064813d0e561eac3d18854814f1af40914043863600140a980b0807f081c6644005810e02c418d86bd09e6137401f816b01e6123c606811700e2001426e831b091e03240798c0d0eee020c01380430246083c04f80a725d60eac1fe8bb31c4a0f3a091c0f3181a123405290d30d02) (ReplayFast.packedGroup 6 0xe5608b8170835306a410c8078850329fc52e828115390e4e31e92ce87230e84182438980c6001c4ac43879456287413f8a32870b068c0cd437f81aa00521bcc70307ad0dde7fc82e185c21a62103c1290641036e10380da86e3145c1d48fce86af001c0cc89de805307cc014428396aa2c241418b6485b32efc67e82831a3d04566c2864d0d2103ae0978199104a185c0978005130e03ac4498eab112103ae30b812f000a261c075831309be3bdc08a91c308e2446c1ab843c822b185c09783131dee00144c3811511c627ec16c843e81d703241b88617025e0014075898686e304bc0cc882483f73bdc0648c62829307ec0a4415b83f6056a0aec1fb02b906260fd818886df420c41f40bf83f602fa090c1fb02410db62c1883e8147028c41f435383f60d4a1b4c1fb24750d9e0fd8f4e821f07ec087402583f60092024c1fb00910d960fd8a5084df07ec137436383f635ea0a5c1fb02950d7e0fd8bf086b707ec877435983f63efa1a8c1fb089d0d3e1cc883e868f07ec6ef433983f633c2198c1fb21d90cae0fd9296864f07ec71e432583f6416a190c1fb0dd90c5e0fd8cca862b07ec65e430f83f640e2186c1fb1ead0c2e0fd8fa2848f07ec123430783f6494a17ec1fb1d190bce0fd8e2a85c307ec9a242df83f643ca169c1fb20850b360fd85b0858f07ec1ad42c383f6426a15ec1fb23b90ad60fd91f684cf07ec8c3426383f6373212ec1fb1b95090e0fd876a847b07ec80b423983f6439211bc1fb213908d60fd8e34846707ec3a4423183f63742116c1fb1bc108ae0fd8de8844f07ec6be417782ee20fa112c225107d0886118883e84330c2c41f4213844e20fa0fec22b107d07ce10c883e83d3084c41f417d83f605f20bdc1fb02f5079e0fd8262837b07ec13341b784ba20fa0d4c5d1107d0696121883e833f08f441f4191847220fa0c2c1fb0bb5060e0fd830e82e707cc41f4161800e274a0a4cfbf25b231ac26e8d7e81d703ac0a483191125056e0c18277005e1ec20a9c05502d1050e5348a7103fa294a081c103069e1df209acf3302c1046e9039281040a050a08cc2dd05b62a12088c4991fd6047c0938f5f01da387a013c027209903de6bc8ecc81b30ad416789ba819f229c15a82c7059a230a03cc0c7019e01e402a830f04661002063c0c7084601e402a830f046629bc17282e724520f1c5438a5d050a28a2021c04301b20a145f940d998820a2c5f340cf80f2015418782331d99010e0218b8a818f01e402a830f04663b3453780ad8a724a9203cc055061e08cc11680630192033c03c80dd015a126408d8119092e197c0f28e150dde04d416d8e67000e031a056c079019e01541878233044202b406c800300f5036618781fb0cbe1bbc31f8d7905260a8411a800713ad02b603c80cf00aa0c3c11980ad0d3e3f4c32f82db0ddd02b60318055061e08cc1168079019e1a7c32f86ef018a03840168e1503ca001c4ac839f057901e603c80cf00aa0c3c56086710cea40c2055ccab1156257203cc055019e0c3c1198221045a08dc26e80792062434c37781e705b60b941738d7904e21a04055818f0322156c0568167076e06940b940ad8876137406c80f7221200ec6868e15076604d40b98d6719562bdc46c40ab82a60f6407990ca80f3015418785c70466146435c811107d6015418782370466018c2e386b90222146426e80cf044208b42da85f302b602b4322863d087202bc11483d109860c14188817300f2359c0cf82791a6901e603c80670156133416586c113c905ce7cd8d4b192a336c5ac8d53036e2982056c15b0a32015418785c70466175c26e80cf045a07ec25286ef05ca03140568173076e059c0d480d91a96350c161802d15e505ce35c85191e0a0694543415b80aa0c3c11b823300c613740678221045a0ecc1de8173094a1bbc0b381a9018a19040ad41738d72146421186390c7a10cc11484c7026e02bc18781fb00c612ec0f48e15015a00b44ba8e1c8223018c19582e5026e042e0b782d51885033e06785510b46042c2988c2f0a39042e06785510a62168c28e83a10cf2042c3798bef05be0b6c195865f1d79042e06785510a62168c28e867905a6033c2a885310b46147433c805507424524977830f0466088411680630c7a194434a88231e3a1bcc06e8bef05be3cb41e383c1021644d408b836517da001c93f886c8217196c3f28594819f06148bb86f1073e01541878237045a08cc088818522ee018c0de863d0a3207ec17080cf1b1e394c1b882d50585033e124858f0216001c4279063019e248482a817285c3015428c8e5104920af407c41bd8a3214c40ce8e150b2a39448c68389049206f406e41e985aa325466d8b591a8602240f48e33212d0b560b7810c830b044428c8055061e08cc11684a5030a1bbc31f82d3242210ec60f919901b90b0e64a8b251a85061628c85310b2a394424a805a822301541878233022235e40c286ee857b001c427906311dd061602a830f206208cc116818514121b92120c2bd11dd06a605e8ed90916015a088c05502220b8416f82db064e06a2114ca8714ba09e453f41a9861e08cc3779295086e10e48699215045a07ec03190310aae061409f8153221e119c0798e15098e05b41d993c117d9044602a830f00c606a4818855702a6044407d816c834b06942638a9b050e)))) (q (q (q (ReplayFast.packedGroup 6 0x16426184b7097a015c32786d305be150411580fb031e056202cc0570da61b3436880b501160c9c16f823700b208ac17280fb0cee34340e5869e80b30a7402c82e9098e29ec13d8a2480b329e413d8a2280af02d404582c3046e191402b91e30cbe0e040c1877706ba3a2402c831b23d90166031805905720b4402e40cb86ea0a7202ed1f1118a017409a4059830604bc0ad82b711ca239c26a805908ba228202bc0b501160c9c03182370c8a1b44095829d02ee032c184800700ae27740b9891f06be04b487e89d482571b4c16f85410c7a08ac17282db1b7e108c18a845508b604ac0ac40b581160c9c16f82370a8216d40b081ad016a18f411582e5031e06340c181b10da636fc21181a3062906c60c685410b6a022c11b832702c206b431e80b505be08ac0c781cb05420b940c186d30d3e114c0d1c45502b106360b085410b6a022c11b8327035a1c0c184818d23c505de161800b05c60b748f68375062a3ae2065c2c300160b8c04582df046e0ae406581cb04ba068c31889871e3a03aa0adc063138e27047cc88c681970b8c04582dd05960ae403182a70612094c065835f121a48844db40b58b6a022c19382370a8206b431e822b05b60f6407d80b5062a36fa07dc2370c7a1504161800d05b608ac1ec815b05be00bc0f187030d26048c07d8177031b48a4952417786120c5414a839a82e706644ee416185c6022c1938237048608345aa827b1611039e59f820116c5022e19380e7011504c61568bca821308dc38180d5058600bc00482df02e60582073c6d101ce04c408481738da2060c19e82370e06035425986d10586002c16f84dd07823d1c32f83050b16097431a4131846e1c0c06a82c3005e002416f81610261035636880d504de48a494a41618da213741e0865f0306162c8d6863506e60d22098c6d1021308dc16185410e060e4c00583470429039e17282e90429035636891eb0619032e0cc89b88157095c05540c980c60e52060c2e9040d02de05b800704b102de3b0875f0f7a1e8497240b3899a0cda057c0b300c60514057819924c202dc79992370c921a244df89d911a61eac1e480c9065102de0a28996815f3c7405740b3852602be0a289972486260a04ec12d099e39ea033c01516910196003895f11de2544755896080a30e1405740158052126407980450cee048c1cb90111d8a00540168f2b00d23162022d35f02fe049200ac2e705b609c431e867701e6104c0918133028a00a424c90111d8a0afc9998051005a10dc8f28659002a011425b8065031a07f48ad809c80cb01440148196808b131c2ae83af0a3900a61cb8045005201940338f8d0147445c588936280cb001c3228063028a019408488cf16ce274432b89df154e0c449bb80f880cb05144598145072e191406580650d1e2e32032cf9901963b449208064805300a41cb8045044207cc2ff81a918ae316c58e8c150a4237e2014c029008a0e5c05181b7008a06a431b84170165028e0db81e503ba01440d48ef503260b8c051819e816706dc0228029001a3f92014c397016e03b476580c500520432034ca2d146e09e451a4029816e0e5c0768ecb01aa030c0628d9526aa004c95c8499058206dc2ff8045035215040e48029016601a494f81310c72073c51d8a2f1462449c50d40698da63fec0d88630805306a40148cbf0bd218c2014c145253e18ec31c802900d20cba05bc39709320b04051839709320b040db8045035202dc0f2819f00ea05cc00a40b7872e12640bb80b70cee03cc80881c9024502de88b839709320b0400a814500ce039c0b98e1d257206dc02281a906da0cbc0608305011a0e840cf8675016e0dac2f685612712387c0f640e79ffe31ac80140c1836e0db424c82c11f0638740b983050972130404e8221043a064c0f28113218d019e02283970352051406082250a8205dc0338499058202ec0738c1d24e603aa073c4990432387489b807b086e06c2033c64500c6039c0b08ef700ce001c06588b280cf2e1c5c48b7f0c1e269445d8f9900cd058600388cd170e2e245bf860f117605845b3891c81cf03747dc8657086e039c0758255183a291c3eb40e789163fd2060c397021901162c5858f0afa0114283839703d207f40ce81a901cd01162be86950b0a0e5c0a280450c7a0b9406080ff04964a94523836084971abc1cd40ff835203747d48fd505c6031421b834f00290306349869501822c44079901103a2048a060c6951d963a0407f4045808a0e5c060811f207a29ba060c0450b16163c1cb8fef049610dc060810d821a310a060c177207a03840608d94849706a4031814518860b541109282808b0e642c5857d0d2a16141cb81a9008a0374328843714e60e841b7834f1f72092c0758c25148e316c6d58c5c849713bc6d58ff2808b0e5c0ce81a9032607cc81e81cb008a092c621404597122e045c18aa916f601145be439b800e23345c643998b0a08647c14397828a0a521c2c3850c1618446b943859ad218146b5429580c605ba0d1c1a3052a341467b827b17710a5614a838504f62eec3008bb6870b340c3008d06852b33e43008cf48347068c302860f17b234b413d8d488347351c0d1827b17ae18245ed41a39a561824697419b8932068c0cd4045852a01146f942af89323ffc57c8384833704c40cd418d81e60abc095818d0dc9) (ReplayFast.packedGroup 6 0x834171829a8263007c0bd8183031a062c0cb805d06561a640e340db81b60b8c0e785eb0261073e0e7828904f633ea0e7cbbd04fa2eba0e3c195054635d20cbc18d03161c0c0bd818303da0cf400f805d09ba065c1eb844308b20e9c1d4836306561bcc28885f301d60a8c61b92ed1ad906360c18703003e01741ad82d30a2614541f7818d032a059c0874195862606520cbc4dd017d06361698183003e017429b817b032e08cc0c68d74832f475c6bb80ea831b017468f820119d9062e00f817b0316039c5a6418b803e05f602e82e316ca2d6413e8b54801307fc106800882f701540c1400999d205ec5d4832b19ca002413e8cd1018a00e43818c8f02ce03820bdc28919ad058683189dc8297197c2148c4d02962fd47838f732049052e5fa8c4d1e0e2b2491a8c56828f1ac4060c2dd05c603020a0c499009d04b6236845906ce0d64092410395f21472074c1a506f5036600380d912ba0ae44a840e582de06644ac4017802e108451f8350816700dc43a401f8682060a004cb3b0d2e2d5c69c933d039e007c6a0837d0a4a00246a78ff9038e32cc39b84e4801334e40e78d410a4a1914059830702fa05ec5e5829b0a22002429181610efa0a4c6fd818b032e32ca059c37d033a071c65985491bb215c43258102815f13640a280630d6e0c7c0c68063063e1adc744867f0cf2221a040c1d90d3d01c681e869e80cf3a2c00d403783f200dc033800500c605c475680e5000e02744044067806e07e4033830900e20204409819907cd02060fc803700e203a415b907703f101c6031808110360274403406783f20664033803703f2207440d84a11001019e01b81f9000e202424e885a806f07e40038199006e019c03880af01ca216c4399063063207ec42740af83f2001c01b80670332133c371830900da20a4432904b063211ec63190e110fd01c60fc8007006e019c0cc8071061220a44329085112901c60fc8007006e019c0cc80e510b6421443840678332133c031800501ca05bc439812d20c60864427808306be32b403888710f461eac3958141013e361c0fa403783f2066400386bd006e00140c18067015d00de0fc8007006e02cc10881f903323aac1588826806f066401b80e481671a940fc8723109e12340cc814b103604b405987350f561fe495991c70892111c23d81471f9a21741ef85dd0812217a0a5c6a503f21c8c4278249028a1a940fc8723109e13740a581990dc6081c3f38eb704be3fc2103c7a50c8a0c0476f41f98dc603e20b2c16506a605120f4c3270425078e1a08170839f1c0c11241cd839e424c0e641cf945628e496c8183070e2874171828b002e29043688a3c839b0a6400b8a3c839708e402e8ff68387296c52e84c6836332546538687194106b60d58980834b2e5c0629094834714e480d8e2c83232f441fd418f859a05641bc418d9b3a1bcc12e845f196105de1668b46816b16a405a416589322be20b0c17b02fa00341c5412b825633fa0adc02b0066047a0acc34700164af20a7c53907960e4a09ac62d0c4e0102095cf7721262bba084c51306e104060db836c81f707e40e640d5859a0512065c2f303510186030819e816b0dd40a2408b8c7a1472042c20108e901ee232821680bf2bbc0c84041964e0692011c3a11cca147200ec007016a040426c90710832018c01188710836021404588271542017c188801d208e20e2011c419016a010403d8023010901ee00380b50832053c439808501163d9c414404180f641c40658041112d032e03d814f113101060658007016a01ec20c8875107a021404582d70081032e00380b500f610640318875010a022c13086470f2a20aa05ac01b00f613648388419029e018c97a8e9d0836021440a8813102211c440584d10c8e1a943348b95049a15ac18890471005022e0b2907e80f73a7420c845909b23a247ec84ff257e141202ec2370a820b0c16f83270e0600bc05a805700b23e0c07d818f253e18ec02e808b00f62acc500817702b1022e342819d177203542ff858b025501ee11b80b500b2063c7a3929f0a360b0c005832700f60c34065407b80ae0b7c2c585ff00ba1a1405a819d0e0608dc03d8bd5052e2f5a03dc05705be162c2ff805d00b2063c94f863b01f615047c18685033a1c0c193823700f60a5c50f8b0303fe05dc5d2407b80ba01640c7929f0c7603ec2a08f83064e08dc09a8a2102ed017602c818f253e146c7a380b501160b0c005832704f6017418683750555017616f82c3005e022c02b858b0bfe08dc38180b500b2063c7a3929f04f606340d1863b0a3603ec342819d00160c9c2a0816103fe056c174825d046a01740848d0d00f5068e342819d19ee33cc06a85ff0b160a5c67a418d80b2063c7a382c3005e063456e418f80ae1c0c11b9228831b03ec2a080591f0602d4161802f064e3d1c94f8ae5140e2a8c31d81ff15b205de1748109098d03ee02b8703046e12c48ca80fb01a6213a0b0cb51052e2d3a0adcccf052e333207dc2df058600bc02b82370e0603ec06a858b076617fc342819d00160c9c31a825d025604d40ac8297174a07fc5814159955607fc54f4135974e07fc582412b976e2ab414b8bb481f701642588541046e1c0c1c980b5064e03ea02ecd2b15ca34a467b8d2f03862dca02cc0b5064e08dc368805900ba03ee166829c80bb)) (q (ReplayFast.packedGroup 6 0x2c3400c802302fe29bc0168f2b022e044c034814c80e70064011817f0932016c57c917114de00b4795811702261b94034809680cb019c032830901650196011801902fe29bc02d801900ca3aec20b81ee80cb00b479581170226126402d8af9004645c4035801902fe019c199930300fa03840268659086e3e5c1d08069029a0334032814506b203044f3405b80b601cc24c8023028a0c240028feb024e119c89b87dd0746047c00c82df00aa018c088807502b608f401e8149012618ec1d0820d043604fc13640758612054a039c0190046018c24c805b16364d7c0858fe904d6018c70a800701c9016e02d821900b6051400c802302fe018c5378073073e042a039c02d0226006401184ef0ce644dc2998f830299016e011805b03ce091c121405b80460c24002801902fe064c00c80230612015402d817f00df0c24002805503e9016e00c802300560c3c01283671c3a01f40498e1b0cb210dc9ac807b26c9006600c814500461a6417e8f5f0ce22d2407b81450d320bf4377401980b60064377405b9692126402d80191d99016e02d8d7880b3018c0b78042803300645a4802309321a64970800d00e50146031816f1b7100ee5b1860f16c1006601d818300461a649c780188077008c5a484991ebe1a647a2867100764e3c180403b8612049481e8b9305c609dc10c8013025a079c0c480a080471264011803b0d323d1409281d71d9900ee011803b00a20164037802900e34db41cf406f83060c5c36886cd02323cf4059405980a2008c24c8fed0f6203bc0768029222e017453740518076008c031805100b226847f64059807612640408673016500ee011803b068201469a880ba8077051401d802300ba0c240a28079000a04641a4403b8932303c0b280231ff619c42328499181e400c0a0806302de00ec10c813700a20404775405186c22b9a01dc1411ff6117c232802300c6400c0b7803b0932303c2c5818300b20abc0ee403b836e060c09b81090ca9008e0118051007601bc1308183036d01be028803b093201bc34f867300e2060c1cf802880e31264037869f0ce2119423680511f1a2c4401d8079004605040a2834106760b046ca9355057601d47f78c6b15ce3874096837503da0c12037c051007601e401181410932018c2c781d90b0a3fbc1d0806f028a3a2c1a0833b25960b047c58d950746028c233814903e20f4c9418305083a12c472e819080df014401d81830052073c059405180462d247af86990ce20754180403b8046195c36986d1026230b401186d30cae1b3409886d1028219541d483d71fde00ec81b8f2b2369008e0a0805108be1194011807101521a4c32b865503ca00e403740a98046014433881410d32161445b40718046014433886771af2050403a80a908ca117c32b865500df038406181088047014433886771af2119422f814100e2045c03a806f1c3a02a434991c9253e150421b8023031902a634c81d70ddd01c602886731fd601c47fb80db011b0514059407180a23fac338846d0d264a140f2929f046e02a4014405189323fec34d821100a200140a280291fb202ca028c051226e161424c869b05823e2c7f4802906c6368a028c0511ff6084403c84990d36045c03a806f00e2387403082dd1f1e0d240c1802880a308447fd807909321a6c019819b022e01bc08980711c3a0144048808d02ae2ca401440518336045c24c869b0226084489b81d10246028c019806f1c3a01c42c2814107423fec03c8f83206e0d6401484f11fb2055c312908f01d637d4028419ba26e16140a0821109321a6c7fd82130a3a194470d80ed1b2a0014110802903b619ec0cd4213806644dc2c2814104220e8424c869b1ff6146c57384370baa36540028221005202a40ed4211a06e126434d8fef1ff6050488686d30caa1b4436682111c364b6401985d50186084c6ca830922ce0422109c1171e5a0ea456b83ce8423126434d86d10da640dc7f78ffb00c64a0a106c5330d91082e7139228841302447d242079f52059c635418d831a123416041a1840e06845c5827b1865068613e82891701045670e839081f3060c0f9409d87120684003809d115100de07c8037022a2262103cc27047e2e0a0fcc1f906e907ee14880bd1c5107e67d4835f18d5073e10c91771fb1038e50782e301c5026e09d8d7f098e026c08d41c7884649ea0cbc229152e29741719200831b035c1bf418b828a006a0bec16d021905ee06282db238a1bca059c007016505860b089d4804313c401040a19d462e62010c06302de290c5168287146d006611081a903e640f4141829b1742022454087590e2a00840508019156102860d4829b03e62e842cf822105060224112903d039e028413e8aaf037e05ea050cab500330064050402184420a0c01081f317420224050417b800e44aa0b9c29b0506083416c401f803e33ba0b4c32d073d0586003806302e6058448f413198d60d640fe40e7848a364c09880e702fa2d72098c20d1abe091402e8d7503fe33ac1718d3304fa3542002c0050305007e098824e800b0014004817b003e29bc12d817b001205a40488358826308241058b5704f20a3a002c0db001205ec00f82e3030601841879117255e001407c40db801206ac004817b003e328c5cc8287182100260bd801f00ba1c0c0c6818b032e213c09880db0012) (ReplayFast.packedGroup 6 0x17fc0e4933d00a632bc81e8d170a92067403181450352346c00a84af0c1a2dc468a83e9083a01dc082405383fe062a023c7570ea61bfc3ae818705660942022c0091a16336c0ff81a9033e354481e8d4b0c1e01143a68178808b3544290860f033a072465a8549010900fe5838b08805300246088c691ddd007e00480e71a3600fc5a640178da248540d140098012062a00ac0291ade35b43028d168013002400a82f300a500560048159002a0b8c1848b9300ae015200ac009056a0bac174834705c60c246358fa900aa015c033400985c6005400486ee802b011c17582e905ba0b3400b82c30a82002c12e83751b3a146c00a865d0cc21b4c68680be802f0b3402382eb05d20b7400f80610da601146868017071e3ae48628db2802f0b740238061008a1b4c16682eb05d20b8c0538fdd1d720dd463591ff002e026a030c183008f0c2400f834105c6043400f81e9031e0b0c26e800b008d015e18482e3003e0d0413082df00c20dd403280110cbe108c175805680cb3ea40c940618612144c7c18ae7003e098416f834105d60b8c02bc069032610dc060401f80c2007c179806100ba015c0aa4061803e014a02bc01f00a6015c00f82dd008a3ae40ba40578846015c3698061218a11540a34061812200f202bc183003f007c111801f00ca0184171806d00ea017402b819517be355413d8d3680eb01841718a6e80db007c02a82e3039629ba030c01f0b5201b402a80610b96004406e80738492122c081406d803e019636a86d11d65018600f8065056a02c4030406789ba108c05e8281078d019600f82b50cbe06b2030c01f09ba108c17585a90641015e00f805d1aca4af200fc06100ba019402b801106120b8c16e82e901c6007c1a480dd000a108c12484370916196457c82c880c3018402b406585ba015c03080570022018c1a4806509e205aa032c05706120d24002801105d20194299805d04ca037401c406585d6018c318863702d6098c1da83c309e230840af405780ca015c0aa8065061247ac0ba40658356002602981450e060c2417182dd00ca0d24004829902e60cac318820704b9019602982e30682068402981450e06089c103837480c3014c0a281ab05c2014c0d5805b028a0b8c34c832b02e5016e0a2829f0d31014e0d581f300a6089c0fc818280a706ac0f9818300a6027c0d581f309c2063a029c1ab05d60b8c0298f3f21260a0a029c0f9035501169bb8014807329bc9528ecc80534bb468d86010c1e347200bca7d14b609fc5134015873e0044031816d002a03741cd4015891610a4031801102da011400a819d00522fd400b8c4d221a060c1aa402980c600440b68c8f0072031461a8053058600a2029d3ad18bd00560228015271e4d7c34c401580c600440b680530306122c02d817d00222c4400a80fe80b7018c008816d01a1014e24580110cae137c88690cb0e9a08ba022c063002205b48568011013100360068063008a0044067801502d202740b68c25222207040df892518ad011600680ab01b2011479080631e3a0e7c0b74045800e058402282cf00c90116031800702c20b3c043855f12ad00360038d3d001a02ac06c80f300a601146b1828917a64e3c6ae827512ba07140d38af0808b01149af848d1b7e40b2029c00d1a7a326c142805b17a5003603084f303324e9469e8053001a358c7af827d051219c46938d7917a500360338c9b23b24d7c006833480cf09e4142828d1a4d014e03084f303324e9424c8d3d169203cc0228c9b050a014a030c067025d016e64d8d3d00b604bc78e80d880b702ac00381991892045c57881b912ba418447740538cee3c741cf812f151a2a44003849901e6041c62c831126960902027c04f0ca9011e5738374808716a40c24023815e014a00cc0e71a1d005e21c8435219608ba00ac011002e005424580dd0032010c1bb82248033037400b8ff92221005600880170cee005434d401780c6078a00acff90022005405c8ead00c605f45fa8c432222027413881b91dea2b2200ac0150cee1a7c00c85331ff23c742bb808d0742060c18d82730a3a198c00b82e3026607dc153822d01f9006631480c6802b0c2435f40118932008c00c8071002219dc7c680f3008e005402d81230306155c1a08b0a80b7016c00880470932008c00c80f3008a3e3433b80710c7a005409182e30306155c1918005014a0184012916a808f0064008807100b6018c32b830905b605bc152401180b600640119117001a4764036801900b6445c076800d00222c44038849900c601cc051812502de011c002814480e70064011805b222e00348ec80ed05c62c4431e8073028a3b2c89b8005061e0d0433a80a500c101ce00c805b00e2018c0b780a280db0c24368911704320b8c0f3830f00c101ae62b860f18490196069895680b701ac02d806700d9016e00c802300d6051416f80650932016c57c86510cb214741d080a500ea0494078807280eb108c0a280d7086e01d41a0833b024e119c0788e1d025101d603a81f701820d64507407580c22f145cc833104f209a2039c49900b62be4032812508ce006432882ba80d7006401180630932019458d935f00ce0e7c031810a80cb0064011817f00ce126402d8af900ca45c40358a6f022e01cc77c833b00ea253c5f540758032008c0bf849900b62be48b88a6f022e))) (q (q (ReplayFast.packedGroup 6 0x8c00c4065822e00b2031c145002a008c0e9802c80131a6431480088033051400c8c3f0059001600281a4809700140254061800a3cea02fc00502850176002830a80b700140ae4059800a04f202bc005024101560028274808300140204053800a017a028c00519350136002821e808f001417f4045800a0bea01fc005068900ee0028d62807300141a14019800a051400c82bd001602d40954031800a0d2a00cc00500320512000c005006200043fd928b0b9a04e2000c00500461fec27086b121ee00dc0008a8d1afe0d9a01bc005152100c600b87fa805f001487b402d800a0002015c0051a7900a60028980804b10e421b82088043001411b8981000a08dc752401f800a2a3200bc00519fd00560028f7680230014624400980121a62007c0052515002600485770b020b14007848b07420d42007c0050b1600241338b970066003c00281a5172e03a458c80de801f00145cb81a5169248f2004c011001e0022008c0050b160bf409a400f801e00142c0858b0c46077c02085af0671003e007858b0c660cfc00283d30462058a007c0050b1600241a1862d001a08c41e9400d800a003a004c0070b16079a003c019000b0024002800d000e05141a0833d0612054402b801f00ba015429e85b5198a359401b884e800f0034031816f073e0034031816f0d6e05c407780070012208c7ec817b08b20492006c005003600240a28309271a025411d81b304c20152002c021000a005c00680150022001c08f8bf5000e2b240048c15004a07f40d482191e0e316c729859f089a17fc0a54025948e002401780948043001400b800d000e002401281fd035230545fa8f0718b645340104025800a005c006801503060c3c0e686b11e7e0ee41e5912902ce386c02c401784420c9c84981830d623cfa006c18b000a459c0c186b102923b34002916703061ac40a4806302de04dc18786b1000a00540038063262e2c6c5378c4b08b2445c16d92030d523cc2002c015002200240a28025002e0d0419e8309000a00ac0068039079a0f2c2e580330052379c811811480570514008832721261c0c01881670329005e0a28015000e005c1938703064a081c08f4017828a0c3c00a8011000e00ac1ac8e1b0126023c24684dd2022049c23393570dde005c0164015802a05141878e27005600540a2830f1c4e0d041848039064e424c087805b032a00c201cc00d1d9a29bc1e6814e8057051400480952126444200ac00900c605c400a91110442424c04a4021800e2b240d48c5118b500560318171000e3ea406e8e2906b210a40fe82211e0e2fd4117835508723132003c18b0056001c00a803b0042060c1b3819702761ac4049934909c205240e18285144d00860158007002a00e40c1802f0da2008201cc02b002a00e201dc02b000e00540048a8719b632541028d51005e00e60658ecc805f060c36781488057001c0048221267a424c1078007044240f40048039005e00ac1008ce6805f001c849933d04420c9c00a802f048500e6003822121264cf4193803104fa0054699802f83060b9c79f402b800e0884849933d064e00c4144827d05a6144c2888015001208043078bad19aa060c173925b0d5617240754007802a001c0048b3f16b200ac99e802f207a2d3402b8b6103522d8c01d8039165e07248ec8b650d3200fc0558117163900e62cf81c10a92011c0f5402b800e2d64596828504f22c245aa80c51f2a2c7200ac0070012051400a8a1916b200ac59680fb050e09e45b287130da20b9486a80ad04ca0152015c015028a4cf40178056802b05140158015064e4cf484983170e0600c41928207058e0c240ca4031801233b46ba82011a3d005600a802d801205140068341012900561e683cb002a00a676681fb0ddd00561e281450a721b4402a85c1006200e4114814906b21314917826518d500360048c1100523362003c00d028a001c00a8a6f0192043200ac00d043200340a28063002a01140b880110c7a032496a865e802b01140068145002a001c031804d222200b40628e1f01c20aa42148c57189a2fd40dd8354809b01147569117162203d2022c00d028a001c76680c901a10036003809f00120544181800c8073435403992a4806300e4537807321a900360038009013e046c065809f000e00240a8811b00620054824800d040606c442a4031800e002404f811b0062032c0068ecd040603245fa4031813e001c0374015800e027c004818b02a2046c0ec862903ce0c2402a400d801231d4676828719b5001e0188089005e00540c0851f0e9a476404f933d00ae06a481e800d18b601140358006808b00c499e809f005e015c0d480150302147c0068c5b0b3e022435e90730b75003600a809f267a00bc02b8145019200340224007800e06a40a2800900c60d340288d7506ae0664038864913b900c6004802f002a4764676933d013e015c0a28c1501922eb41448044802b027c99e802f00ae06a40a2903d001206740e48045002a339c6758a69199232a4535860f0a42449c5b7804d182a03245d6828904f633b466a863d05ca014c0188637016e0b2c4374053828a03240318171002204746df84dd087900c61c683bb076200c46ed84c700221b3496a4015a67a027c0e4819d005e015c0d4903d00a6005468b8caf1a3615242cf85210705015e15e801e802b) (ReplayFast.packedGroup 4 0x5a001c015000e00640048261028a00840018043006a00cc1e58699003a009c187820b15cd00d600c80350011007600a80090032008400e803583b200b2019c02f028900760a2826106d2000c1d08043000e06d489b8465005e0f341988d7f06ce078200cc015001200742c585cb0b8200647759136803b00c400a8021000e0074867803300a60f3401a403380660512010c009000e1ac403081450b8600042708eb3009e114c22a8048801300840048018806b051401a8223078a0f2c013805f142e06ba01ac053008200ce00180428013002405c402780060612010c009028a06f4004801d800e051400e8021009601040588039028a000c0bb84e10085008600e8499028a02440968359007a0d74111803905ea009c34d806115cd00760038017028900260038145001200e400e805905da0bbc178805f009a38b4029401d94de1bbc01080410066015a00cc039063a05ac0184009800e051400480150006170431485cd1dd644dc34f848b254a10ba00ac007002a00340a24015805a001c0a283670122003a003c0230032018c0a290bf053200540a28063037a00740a28063000e14f40334007828a00d400a8299000d00d600e8011028a018c118833f003200d4192805b0436105c981802c80cf0d94016406380ce0a64031909300cf)) (q (ReplayFast.packedGroup 3 0x43540048013000e05142d482f905ee0064766800504c218a41ba8f9500aa002c103894d1e56280c1e340198012004400991310006005c86a833f000e0514137807f02d60194766401780120044009833f000e051402285a900ba00562d4814514de1bbc3158375004a31aa009c00700520512008c0030012001c0a285d30b8600042708eb3002203540e38013007202c45a340138d6213840008145067e011c25d83208023138475980030ba6170c04580070002051411a82ed0c7a198403f816b010609dc0098346801300440038223028a00540048044802b008c00180070446000486a802b00a20a1c01d4009867e) (ReplayFast.packedGroup 2 0x1b000e0514000800f004600040038145001a02441b3802c8003008c0038145000600fc002800109c2007c01b8176800b000c0188005007e00240038145005e0bb400a4005800600fc0048007028a00bc2d482ed00b9000e0048007028a00bc0018011002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26814 : (runProg 6 (evenMask 217) (s26814,get4 s26814 0) p26814).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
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
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h26 h30 h64 h72 h78 h87 h90 h92 h93 h102 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := (R u93 Z1466 93)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z3993 u8 8) u23 23) u72 72) u87 87)
  have u81 := (R (R (R (R Z3994 u8 8) u23 23) u72 72) u87 87)
  have u33 := (R (R (R (R Z3995 u8 8) u23 23) u72 72) u87 87)
  have u97 := (R (R (R (R Z3996 u8 8) u23 23) u72 72) u87 87)
  have u14 := (R (R (R (R (R Z4754 u8 8) u23 23) u72 72) u78 78) u87 87)
  have good : Claims4 f s26814 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4734 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1099,Z5964,Z1099,Z1099⟩,⟨Z2055,(R Z7316 u16 16),Z2055,Z2055⟩,Z2841⟩,⟨⟨(R Z192 u72 72),(R (R Z4875 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u26 Z1316 26),(R (R Z6536 u30 30) u92 92),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2250 43),Z7432,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u107 Z3045 107)⟩,⟨⟨Z565,(R (R Z5226 u23 23) u87 87),Z565,Z565⟩,⟨(R u93 Z1516 93),(R Z6907 u92 92),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨Z2483,(R Z7645 u92 92),Z2483,Z2483⟩,Z3328⟩,⟨⟨(R (R Z933 u81 81) u90 90),Z5503,(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨Z1858,(R Z7177 u16 16),Z1858,Z1858⟩,Z2665,Z3635⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4777 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1130,Z6216,Z1130,Z1130⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7340 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2872⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4934,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1401,(R Z6715 u16 16),Z1401,Z1401⟩,⟨(R u45 Z2307 45),(R (R Z7482 u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨Z613,Z5275,Z613,Z613⟩,⟨Z1604,Z6934,Z1604,Z1604⟩,⟨(R u49 Z2523 49),(R Z7693 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3433⟩,⟨⟨Z991,(R (R Z5572 u23 23) u87 87),Z991,Z991⟩,⟨Z1889,Z7216,Z1889,Z1889⟩,(R u49 Z2694 49),Z3718⟩⟩,⟨⟨⟨Z88,(R (R Z4804 u8 8) u72 72),Z88,Z88⟩,⟨Z1146,(R Z6286 u16 16),Z1146,Z1146⟩,⟨Z2205,(R (R Z7360 u16 16) u92 92),Z2205,Z2205⟩,(R u113 Z2937 113)⟩,⟨⟨(R u65 Z434 65),(R (R Z4978 u23 23) u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1421,(R Z6773 u16 16),Z1421,Z1421⟩,⟨(R u109 Z2325 109),(R Z7569 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),Z5324,(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨Z1665,Z6971,Z1665,Z1665⟩,⟨(R u113 Z2557 113),(R Z7750 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3491⟩,⟨⟨Z1007,Z5699,Z1007,Z1007⟩,⟨(R u102 Z1983 102),(R Z7238 u92 92),(R u102 Z1983 102),(R u102 Z1983 102)⟩,(R u102 Z2763 102),Z3800⟩⟩,⟨⟨⟨Z149,(R (R Z4844 u8 8) u72 72),Z149,Z149⟩,⟨Z1245,(R Z6364 u92 92),Z1245,Z1245⟩,⟨(R u107 Z2234 107),Z7399,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z2996 u90 90)⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z5050,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u93 Z1496 93),Z6824,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z7614,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,(R Z3210 u128 128)⟩,⟨⟨Z809,Z5381,Z809,Z809⟩,⟨Z1784,(R (R Z7030 u64 64) u128 128),Z1784,Z1784⟩,⟨Z2626,(R (R (R Z7795 u30 30) u64 64) u128 128),Z2626,Z2626⟩,Z3547⟩,⟨⟨(R Z1039 u92 92),Z5783,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2017,(R Z7293 u16 16),Z2017,Z2017⟩,Z2795,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4741 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1107,(R Z5992 u92 92),Z1107,Z1107⟩,⟨(R u102 Z2076 102),(R (R Z7322 u16 16) u92 92),(R u102 Z2076 102),(R u102 Z2076 102)⟩,Z2847⟩,⟨⟨(R u1 Z200 1),(R (R Z4895 u8 8) u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1323 26),(R Z6584 u30 30),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u107 Z2270 107),Z7442,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3073 u64 64)⟩,⟨⟨(R Z587 u16 16),(R (R Z5233 u23 23) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1549 93),(R (R Z6916 u64 64) u128 128),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u49 Z2490 49),(R Z7650 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3353⟩,⟨⟨(R (R Z959 u17 17) u23 23),(R (R Z5529 u23 23) u87 87),(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,⟨Z1873,(R Z7184 u16 16),Z1873,Z1873⟩,Z2671,Z3654⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4782 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1134,(R (R Z6232 u64 64) u128 128),Z1134,Z1134⟩,⟨Z2155,(R (R Z7344 u16 16) u30 30),Z2155,Z2155⟩,Z2879⟩,⟨⟨Z300,Z4942,Z300,Z300⟩,⟨(R Z1408 u92 92),(R Z6748 u16 16),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2311 45),(R (R Z7500 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u45 Z3117 45)⟩,⟨⟨(R Z617 u92 92),Z5283,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u93 Z1611 93),Z6942,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u49 Z2528 49),Z7714,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3451⟩,⟨⟨Z995,(R (R Z5579 u23 23) u87 87),Z995,Z995⟩,⟨(R u109 (R u102 Z1924 102) 109),Z7223,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,(R u113 Z2714 113),Z3758⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R (R Z4816 u8 8) u23 23) u72 72) u87 87),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1214,Z6296,Z1214,Z1214⟩,⟨(R u43 Z2214 43),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u26 Z2959 26)⟩,⟨⟨Z459,Z5000,Z459,Z459⟩,⟨(R u26 Z1425 26),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨Z2329,(R (R Z7577 u64 64) u128 128),Z2329,Z2329⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R Z747 u16 16),(R (R Z5335 u23 23) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1676 u92 92) u128 128),Z6978,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u49 Z2579 49),(R Z7760 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3498⟩,⟨⟨Z1018,Z5706,Z1018,Z1018⟩,⟨(R u102 Z1987 102),(R (R Z7248 u30 30) u92 92),(R u102 Z1987 102),(R u102 Z1987 102)⟩,Z2771,Z3817⟩⟩,⟨⟨⟨Z165,(R (R Z4859 u8 8) u72 72),Z165,Z165⟩,⟨(R (R Z1251 u72 72) u87 87),(R (R Z6446 u64 64) u128 128),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u107 Z2238 107),Z7411,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u43 Z522 43),Z5056,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u93 Z1500 93),(R Z6843 u92 92),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7628,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z5409,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨(R u107 Z1819 107),(R Z7054 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2647,(R (R Z7839 u64 64) u128 128),Z2647,Z2647⟩,Z3569⟩,⟨⟨(R (R (R Z1063 u17 17) u23 23) u29 29),Z5787,(R (R (R Z1063 u17 17) u23 23) u29 29),(R (R (R Z1063 u17 17) u23 23) u29 29)⟩,⟨Z2032,(R (R Z7298 u16 16) u30 30),Z2032,Z2032⟩,Z2816,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4748 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1122,Z6052,Z1122,Z1122⟩,⟨Z2081,(R Z7328 u16 16),Z2081,Z2081⟩,Z2856⟩,⟨⟨(R u65 Z226 65),(R (R Z4899 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u26 Z1333 26) u30 30),(R (R (R Z6600 u30 30) u64 64) u128 128),(R (R u26 Z1333 26) u30 30),(R (R u26 Z1333 26) u30 30)⟩,⟨(R u107 Z2274 107),(R Z7449 u92 92),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R Z3078 u64 64)⟩,⟨⟨Z592,Z5256,Z592,Z592⟩,⟨Z1572,(R Z6920 u16 16),Z1572,Z1572⟩,⟨(R u113 Z2506 113),Z7669,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3373⟩,⟨⟨Z982,(R (R Z5545 u23 23) u87 87),Z982,Z982⟩,⟨Z1879,Z7190,Z1879,Z1879⟩,Z2675,Z3684⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4790 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1138,(R Z6248 u16 16),Z1138,Z1138⟩,⟨Z2178,(R Z7349 u16 16),Z2178,Z2178⟩,(R Z2888 u128 128)⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R Z4967 u23 23) u87 87),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1412,(R Z6754 u92 92),Z1412,Z1412⟩,⟨(R u109 Z2315 109),(R Z7526 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z5304,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨Z1625,Z6959,Z1625,Z1625⟩,⟨(R u113 Z2549 113),Z7728,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3458⟩,⟨⟨Z999,(R (R Z5584 u23 23) u87 87),Z999,Z999⟩,⟨(R u102 Z1970 102),(R Z7228 u92 92),(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R u113 Z2726 113),Z3762⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R (R Z4821 u8 8) u23 23) u72 72) u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1223 u23 23),(R Z6312 u92 92),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u43 Z2225 43),(R Z7388 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2975⟩,⟨⟨(R u26 (R u14 Z476 14) 26),Z5018,(R u26 (R u14 Z476 14) 26),(R u26 (R u14 Z476 14) 26)⟩,⟨(R u26 Z1429 26),(R (R Z6792 u64 64) u128 128),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u45 Z2335 45),Z7584,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3202⟩,⟨⟨Z758,Z5353,Z758,Z758⟩,⟨(R (R Z1754 u33 33) u38 38),Z6987,(R (R Z1754 u33 33) u38 38),(R (R Z1754 u33 33) u38 38)⟩,⟨(R u113 Z2602 113),(R (R (R Z7765 u64 64) u92 92) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3506⟩,⟨⟨Z1025,Z5774,Z1025,Z1025⟩,⟨(R u102 Z1991 102),(R Z7263 u30 30),(R u102 Z1991 102),(R u102 Z1991 102)⟩,(R u102 Z2776 102),Z3826⟩⟩,⟨⟨⟨Z176,(R (R Z4865 u8 8) u72 72),Z176,Z176⟩,⟨(R u93 Z1292 93),(R Z6458 u30 30),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2242,Z7419,Z2242,Z2242⟩,(R u107 Z3028 107)⟩,⟨⟨(R u107 Z547 107),Z5203,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u93 Z1505 93),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7634 u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3258 u128 128)⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R (R Z5422 u23 23) u87 87),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1837,(R (R Z7117 u64 64) u128 128),Z1837,Z1837⟩,⟨Z2652,(R (R Z7848 u64 64) u128 128),Z2652,Z2652⟩,Z3614⟩,⟨⟨(R (R (R Z1068 u17 17) u23 23) u29 29),Z5855,(R (R (R Z1068 u17 17) u23 23) u29 29),(R (R (R Z1068 u17 17) u23 23) u29 29)⟩,⟨Z2041,(R Z7303 u16 16),Z2041,Z2041⟩,Z2830,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z4770 u8 8) u23 23) u72 72) u87 87),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1126,(R (R Z6100 u64 64) u128 128),Z1126,Z1126⟩,⟨(R u102 Z2089 102),(R (R Z7333 u16 16) u92 92),(R u102 Z2089 102),(R u102 Z2089 102)⟩,(R Z2866 u64 64)⟩,⟨⟨(R u65 Z233 65),(R (R Z4903 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1374,(R (R Z6708 u64 64) u128 128),Z1374,Z1374⟩,⟨(R u107 Z2278 107),(R Z7459 u30 30),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨Z604,Z5271,Z604,Z604⟩,⟨Z1591,(R Z6927 u16 16),Z1591,Z1591⟩,⟨(R u113 Z2512 113),Z7683,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3388⟩,⟨⟨(R Z986 u81 81),(R (R Z5549 u23 23) u87 87),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1885,Z7198,Z1885,Z1885⟩,Z2679,Z3710⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4796 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1142,(R (R Z6258 u16 16) u30 30),Z1142,Z1142⟩,⟨Z2201,(R (R Z7354 u16 16) u92 92),Z2201,Z2201⟩,(R u113 Z2921 113)⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R Z4974 u23 23) u87 87),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R u26 Z1417 26),(R Z6765 u16 16),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u109 Z2320 109),(R (R Z7560 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5309,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z6964,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2553 113),(R (R Z7737 u30 30) u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3465⟩,⟨⟨Z1003,Z5667,Z1003,Z1003⟩,⟨(R u102 Z1979 102),Z7234,(R u102 Z1979 102),(R u102 Z1979 102)⟩,(R Z2757 u38 38),Z3793⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R (R Z4825 u8 8) u23 23) u72 72) u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1227 u8 8),Z6336,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u107 Z2229 107),(R Z7392 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2986⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z5026,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1438,Z6807,Z1438,Z1438⟩,⟨(R u109 (R u102 Z2357 102) 109),(R Z7595 u92 92),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,(R Z3206 u128 128)⟩,⟨⟨Z773,Z5377,Z773,Z773⟩,⟨Z1772,(R (R (R Z7000 u64 64) u92 92) u128 128),Z1772,Z1772⟩,⟨(R u113 Z2613 113),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3524⟩,⟨⟨Z1034,Z5778,Z1034,Z1034⟩,⟨(R u102 Z1995 102),Z7284,(R u102 Z1995 102),(R u102 Z1995 102)⟩,(R u102 Z2780 102),Z3859⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4871 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u26 Z1309 26),Z6518,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u43 Z2246 43),(R Z7424 u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u107 Z556 107),Z5219,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1510 93),(R Z6901 u16 16),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7640,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3263⟩,⟨⟨Z922,(R (R Z5430 u23 23) u87 87),Z922,Z922⟩,⟨Z1850,(R Z7173 u16 16),Z1850,Z1850⟩,Z2661,Z3619⟩,⟨⟨(R (R Z1091 u81 81) u87 87),Z5868,(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨Z2047,(R Z7308 u16 16),Z2047,Z2047⟩,(R Z2837 u87 87),Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4735 u8 8) u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1101,Z5972,Z1101,Z1101⟩,⟨Z2057,(R Z7318 u16 16),Z2057,Z2057⟩,Z2843⟩,⟨⟨(R Z193 u72 72),(R (R Z4886 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u26 Z1317 26),(R Z6552 u92 92),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2251 43),(R (R Z7433 u64 64) u128 128),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3047⟩,⟨⟨Z579,(R (R Z5230 u23 23) u87 87),Z579,Z579⟩,⟨(R u93 Z1517 93),Z6910,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R Z2484 u128 128),(R Z7647 u92 92),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3339⟩,⟨⟨(R (R Z934 u81 81) u90 90),(R (R Z5522 u23 23) u87 87),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨Z1862,(R (R Z7178 u16 16) u92 92),Z1862,Z1862⟩,Z2667,Z3639⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4779 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1131,Z6218,Z1131,Z1131⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7341 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2873⟩,⟨⟨(R u102 Z283 102),Z4935,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1403,Z6720,Z1403,Z1403⟩,⟨(R u45 Z2308 45),Z7484,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3105⟩,⟨⟨(R Z614 u92 92),Z5276,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1605,Z6935,Z1605,Z1605⟩,⟨(R u49 Z2524 49),(R Z7695 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3434⟩,⟨⟨Z992,(R (R Z5576 u23 23) u87 87),Z992,Z992⟩,⟨Z1890,(R Z7217 u92 92),Z1890,Z1890⟩,(R u113 Z2708 113),Z3719⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4806 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1147,(R Z6288 u16 16),Z1147,Z1147⟩,⟨Z2206,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z2206,Z2206⟩,Z2942⟩,⟨⟨(R u65 Z437 65),Z4992,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1422,(R Z6774 u16 16),Z1422,Z1422⟩,⟨(R u109 Z2326 109),Z7571,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),(R (R Z5328 u23 23) u87 87),(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨(R (R Z1673 u92 92) u128 128),(R Z6972 u92 92),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u113 Z2558 113),(R (R (R Z7753 u64 64) u92 92) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3493⟩,⟨⟨Z1008,Z5700,Z1008,Z1008⟩,⟨(R u102 Z1984 102),Z7244,(R u102 Z1984 102),(R u102 Z1984 102)⟩,(R u102 Z2768 102),Z3810⟩⟩,⟨⟨⟨Z161,(R (R Z4846 u8 8) u72 72),Z161,Z161⟩,⟨(R (R Z1248 u72 72) u87 87),(R Z6368 u30 30),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R u107 Z2235 107),(R Z7401 u92 92),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R Z2997 u90 90)⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z5053,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u93 Z1497 93),(R (R Z6828 u64 64) u128 128),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7617 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3211⟩,⟨⟨Z810,Z5389,Z810,Z810⟩,⟨(R u43 Z1789 43),(R (R Z7033 u64 64) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2628,(R (R (R Z7796 u30 30) u64 64) u128 128),Z2628,Z2628⟩,Z3550⟩,⟨⟨(R Z1040 u92 92),Z5784,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2018,(R Z7294 u16 16),Z2018,Z2018⟩,(R Z2809 u23 23),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4742 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1108,(R Z5996 u30 30),Z1108,Z1108⟩,⟨(R u102 Z2077 102),(R (R Z7323 u16 16) u30 30),(R u102 Z2077 102),(R u102 Z2077 102)⟩,Z2850⟩,⟨⟨(R u1 Z206 1),(R (R Z4896 u8 8) u72 72),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1327 26),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2271 107),(R (R Z7443 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R Z3074 u64 64)⟩,⟨⟨(R Z588 u16 16),(R (R Z5234 u23 23) u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1554 93),(R Z6917 u16 16),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u49 Z2491 49),(R (R (R Z7651 u64 64) u92 92) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3357⟩,⟨⟨(R Z960 u17 17),(R (R Z5530 u23 23) u87 87),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1875,(R Z7186 u16 16),Z1875,Z1875⟩,Z2672,Z3661⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4783 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1135,(R Z6234 u16 16),Z1135,Z1135⟩,⟨Z2175,(R Z7345 u16 16),Z2175,Z2175⟩,Z2882⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z4949,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R Z1409 u92 92),Z6751,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2312 45),(R Z7502 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u109 Z3134 109)⟩,⟨⟨Z618,Z5284,Z618,Z618⟩,⟨(R u93 Z1614 93),Z6944,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u49 Z2529 49),Z7723,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3452⟩,⟨⟨Z996,(R (R Z5580 u23 23) u87 87),Z996,Z996⟩,⟨(R u109 (R u102 Z1925 102) 109),Z7225,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,(R u113 Z2718 113),Z3759⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R (R Z4817 u8 8) u23 23) u72 72) u87 87),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1216,Z6300,Z1216,Z1216⟩,⟨(R u43 Z2221 43),(R Z7379 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u26 Z2962 26)⟩,⟨⟨(R u26 (R u14 Z471 14) 26),Z5001,(R u26 (R u14 Z471 14) 26),(R u26 (R u14 Z471 14) 26)⟩,⟨(R u26 Z1426 26),Z6779,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u45 Z2330 45),(R Z7578 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3189⟩,⟨⟨(R Z748 u16 16),(R (R Z5336 u23 23) u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1677 u92 92) u128 128),Z6980,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u49 Z2588 49),(R (R (R Z7762 u64 64) u92 92) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3500⟩,⟨⟨Z1019,Z5707,Z1019,Z1019⟩,⟨(R u102 Z1988 102),(R Z7253 u92 92),(R u102 Z1988 102),(R u102 Z1988 102)⟩,(R u102 Z2772 102),Z3818⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4861 u8 8) u72 72),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R Z6448 u64 64) u128 128),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u107 Z2239 107),Z7412,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u43 Z531 43),(R (R Z5194 u23 23) u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u93 Z1501 93),(R Z6844 u92 92),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7629 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3236 u64 64)⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z5410,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨(R u107 Z1827 107),(R Z7055 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2648,(R (R Z7841 u64 64) u128 128),Z2648,Z2648⟩,Z3570⟩,⟨⟨(R (R (R Z1064 u17 17) u23 23) u29 29),Z5788,(R (R (R Z1064 u17 17) u23 23) u29 29),(R (R (R Z1064 u17 17) u23 23) u29 29)⟩,⟨Z2034,(R Z7299 u16 16),Z2034,Z2034⟩,Z2818,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4749 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1123,(R Z6066 u30 30),Z1123,Z1123⟩,⟨Z2083,(R Z7330 u16 16),Z2083,Z2083⟩,Z2859⟩,⟨⟨(R u65 Z227 65),(R (R Z4900 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1360,(R (R Z6672 u64 64) u128 128),Z1360,Z1360⟩,⟨(R u107 Z2275 107),(R Z7451 u92 92),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3080⟩,⟨⟨Z593,Z5257,Z593,Z593⟩,⟨Z1578,(R (R Z6922 u16 16) u92 92),Z1578,Z1578⟩,⟨(R u113 Z2507 113),(R (R Z7672 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3375⟩,⟨⟨(R (R Z983 u81 81) u87 87),(R (R Z5546 u23 23) u87 87),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨Z1880,Z7191,Z1880,Z1880⟩,Z2676,Z3696⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4792 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1139,(R Z6250 u16 16),Z1139,Z1139⟩,⟨Z2197,(R Z7351 u16 16),Z2197,Z2197⟩,(R Z2890 u128 128)⟩,⟨⟨(R Z348 u72 72),(R (R Z4969 u23 23) u87 87),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u26 Z1414 26),Z6760,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u109 Z2316 109),(R Z7527 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u109 Z657 109),Z5305,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1630,Z6960,Z1630,Z1630⟩,⟨(R u113 Z2550 113),(R (R Z7729 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3460⟩,⟨⟨Z1000,(R (R Z5585 u23 23) u87 87),Z1000,Z1000⟩,⟨(R u102 Z1972 102),(R Z7229 u30 30),(R u102 Z1972 102),(R u102 Z1972 102)⟩,Z2731,Z3763⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R (R Z4822 u8 8) u23 23) u72 72) u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1224 u8 8) u23 23),(R Z6314 u30 30),(R (R Z1224 u8 8) u23 23),(R (R Z1224 u8 8) u23 23)⟩,⟨(R u107 Z2226 107),(R Z7389 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2978⟩,⟨⟨(R u26 (R u14 Z478 14) 26),Z5020,(R u26 (R u14 Z478 14) 26),(R u26 (R u14 Z478 14) 26)⟩,⟨Z1430,Z6794,Z1430,Z1430⟩,⟨(R u45 (R u14 Z2336 14) 45),Z7586,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3203⟩,⟨⟨Z764,Z5358,Z764,Z764⟩,⟨(R Z1755 u33 33),Z6988,(R Z1755 u33 33),(R Z1755 u33 33)⟩,⟨(R u113 Z2603 113),(R (R (R Z7767 u64 64) u92 92) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3517⟩,⟨⟨Z1027,Z5775,Z1027,Z1027⟩,⟨(R u102 Z1992 102),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u102 Z1992 102),(R u102 Z1992 102)⟩,(R u102 Z2777 102),Z3829⟩⟩,⟨⟨⟨Z177,(R (R Z4866 u8 8) u72 72),Z177,Z177⟩,⟨(R u93 Z1293 93),(R Z6460 u30 30),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u43 Z2243 43),Z7421,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u107 Z548 107),Z5206,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u93 Z1506 93),(R (R Z6873 u64 64) u128 128),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨Z2435,Z7636,Z2435,Z2435⟩,(R Z3260 u128 128)⟩,⟨⟨Z883,(R (R Z5426 u23 23) u87 87),Z883,Z883⟩,⟨Z1840,Z7124,Z1840,Z1840⟩,⟨Z2653,(R (R Z7850 u64 64) u128 128),Z2653,Z2653⟩,Z3615⟩,⟨⟨(R u93 Z1076 93),Z5862,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2043,(R Z7305 u16 16),Z2043,Z2043⟩,Z2834,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4772 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1127,(R Z6108 u16 16),Z1127,Z1127⟩,⟨Z2092,(R Z7337 u16 16),Z2092,Z2092⟩,Z2867⟩,⟨⟨(R u65 Z239 65),(R (R Z4923 u23 23) u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1377,(R (R Z6710 u64 64) u128 128),Z1377,Z1377⟩,⟨(R u45 Z2300 45),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨Z606,Z5272,Z606,Z606⟩,⟨(R u93 Z1599 93),(R Z6928 u16 16),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u113 Z2515 113),(R (R Z7684 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3390⟩,⟨⟨(R (R Z988 u81 81) u87 87),(R (R Z5550 u23 23) u87 87),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z1886,Z7200,Z1886,Z1886⟩,Z2680,Z3713⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4797 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1143,(R Z6276 u16 16),Z1143,Z1143⟩,⟨Z2202,(R (R Z7356 u16 16) u92 92),Z2202,Z2202⟩,(R u113 Z2924 113)⟩,⟨⟨Z406,(R (R Z4975 u23 23) u87 87),Z406,Z406⟩,⟨Z1418,(R Z6766 u16 16),Z1418,Z1418⟩,⟨(R u109 Z2321 109),(R (R Z7566 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5310,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1653,Z6967,Z1653,Z1653⟩,⟨(R u113 Z2554 113),(R (R Z7739 u30 30) u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3467⟩,⟨⟨Z1004,Z5669,Z1004,Z1004⟩,⟨(R u102 Z1980 102),Z7235,(R u102 Z1980 102),(R u102 Z1980 102)⟩,(R Z2759 u38 38),Z3794⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4839 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1238,(R (R Z6346 u64 64) u128 128),Z1238,Z1238⟩,⟨(R u107 Z2230 107),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2989⟩,⟨⟨(R Z507 u78 78),Z5028,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1493 93),(R Z6808 u92 92),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2358 109),(R (R (R Z7596 u64 64) u92 92) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3207 u128 128)⟩,⟨⟨Z774,Z5378,Z774,Z774⟩,⟨(R u102 Z1774 102),(R Z7005 u30 30),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u113 Z2614 113),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3525⟩,⟨⟨(R Z1036 u92 92),Z5779,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1996,Z7287,Z1996,Z1996⟩,Z2782,Z3860⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4872 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u26 Z1310 26),Z6520,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u43 Z2247 43),(R Z7425 u30 30),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u107 Z557 107),Z5221,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u93 Z1513 93),Z6902,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7641,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3317⟩,⟨⟨(R (R Z930 u81 81) u90 90),Z5449,(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨Z1851,(R Z7174 u16 16),Z1851,Z1851⟩,Z2662,Z3620⟩,⟨⟨Z1095,Z5870,Z1095,Z1095⟩,⟨Z2048,(R Z7309 u16 16),Z2048,Z2048⟩,(R Z2838 u87 87),Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R (R Z4737 u8 8) u23 23) u72 72) u87 87),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1102,Z5984,Z1102,Z1102⟩,⟨Z2066,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2066,Z2066⟩,Z2844⟩,⟨⟨Z194,(R (R Z4887 u8 8) u72 72),Z194,Z194⟩,⟨(R u26 Z1321 26),(R Z6556 u92 92),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u43 Z2252 43),(R Z7434 u92 92),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3052⟩,⟨⟨Z585,(R (R Z5231 u23 23) u87 87),Z585,Z585⟩,⟨(R u93 Z1518 93),Z6912,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R Z2485 u128 128),(R Z7648 u92 92),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3351⟩,⟨⟨(R (R Z957 u17 17) u23 23),(R (R Z5527 u23 23) u87 87),(R (R Z957 u17 17) u23 23),(R (R Z957 u17 17) u23 23)⟩,⟨Z1866,(R (R Z7179 u16 16) u30 30),Z1866,Z1866⟩,Z2669,Z3641⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4780 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1132,Z6220,Z1132,Z1132⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2876⟩,⟨⟨(R u102 Z292 102),Z4936,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1404,(R Z6721 u92 92),Z1404,Z1404⟩,⟨(R u45 Z2309 45),(R (R Z7485 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u45 Z3108 45)⟩,⟨⟨(R Z615 u92 92),Z5280,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1608,(R Z6936 u92 92),Z1608,Z1608⟩,⟨(R u49 Z2525 49),(R (R (R Z7696 u64 64) u92 92) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3437⟩,⟨⟨Z993,(R (R Z5577 u23 23) u87 87),Z993,Z993⟩,⟨(R (R Z1913 u33 33) u38 38),Z7220,(R (R Z1913 u33 33) u38 38),(R (R Z1913 u33 33) u38 38)⟩,(R u113 Z2712 113),Z3733⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4808 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1201,(R (R (R Z6290 u16 16) u64 64) u128 128),Z1201,Z1201⟩,⟨(R u43 Z2210 43),(R (R Z7366 u16 16) u30 30),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z2946⟩,⟨⟨(R u65 Z440 65),Z4997,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1423,(R Z6775 u16 16),Z1423,Z1423⟩,⟨(R u109 Z2327 109),Z7574,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z724,(R (R Z5330 u23 23) u87 87),Z724,Z724⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z6973 u30 30),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨Z2575,(R (R (R Z7758 u64 64) u92 92) u128 128),Z2575,Z2575⟩,Z3495⟩,⟨⟨Z1009,Z5701,Z1009,Z1009⟩,⟨(R u102 Z1985 102),Z7246,(R u102 Z1985 102),(R u102 Z1985 102)⟩,Z2769,Z3811⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4847 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1249 u87 87),(R Z6416 u30 30),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u107 Z2236 107),Z7406,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z2998 u90 90)⟩,⟨⟨Z512,Z5054,Z512,Z512⟩,⟨(R u93 Z1498 93),Z6835,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7623,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3232 u64 64)⟩,⟨⟨Z813,Z5399,Z813,Z813⟩,⟨(R u107 Z1815 107),(R (R Z7036 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2645,(R (R Z7831 u64 64) u128 128),Z2645,Z2645⟩,Z3551⟩,⟨⟨(R Z1041 u92 92),Z5785,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2020,(R Z7295 u16 16),Z2020,Z2020⟩,(R Z2810 u23 23),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4744 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1111,Z6012,Z1111,Z1111⟩,⟨(R u102 Z2078 102),(R Z7325 u16 16),(R u102 Z2078 102),(R u102 Z2078 102)⟩,Z2852⟩,⟨⟨(R u65 Z221 65),(R (R Z4897 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u26 Z1328 26) u30 30),(R (R (R Z6598 u30 30) u64 64) u128 128),(R (R u26 Z1328 26) u30 30),(R (R u26 Z1328 26) u30 30)⟩,⟨(R u107 Z2272 107),(R (R Z7444 u30 30) u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R Z3075 u64 64)⟩,⟨⟨(R Z590 u16 16),Z5248,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1560,(R Z6918 u16 16),Z1560,Z1560⟩,⟨(R u49 Z2495 49),(R Z7656 u30 30),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3359⟩,⟨⟨Z970,(R (R Z5531 u23 23) u87 87),Z970,Z970⟩,⟨Z1876,(R (R (R Z7187 u16 16) u64 64) u128 128),Z1876,Z1876⟩,Z2673,Z3680⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z4785 u8 8) u23 23) u72 72) u87 87),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1136,(R Z6236 u16 16),Z1136,Z1136⟩,⟨Z2176,(R Z7347 u16 16),Z2176,Z2176⟩,Z2885⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R (R Z4952 u23 23) u87 87),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R Z1410 u92 92),Z6752,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2313 109),Z7507,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z5300,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1617,(R (R Z6945 u64 64) u128 128),Z1617,Z1617⟩,⟨(R u49 Z2530 49),Z7724,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3454⟩,⟨⟨Z997,(R (R Z5582 u23 23) u87 87),Z997,Z997⟩,⟨(R u109 Z1930 109),(R (R Z7226 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2719 113),Z3760⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R (R Z4819 u8 8) u23 23) u72 72) u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1219,Z6302,Z1219,Z1219⟩,⟨(R u43 Z2222 43),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u26 Z2965 26)⟩,⟨⟨(R u14 Z472 14),Z5015,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u26 Z1427 26),Z6781,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u45 Z2332 45),Z7581,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3191⟩,⟨⟨Z752,(R (R Z5337 u23 23) u87 87),Z752,Z752⟩,⟨Z1731,(R (R Z6981 u64 64) u128 128),Z1731,Z1731⟩,⟨(R u49 Z2590 49),(R Z7763 u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3501⟩,⟨⟨Z1021,Z5755,Z1021,Z1021⟩,⟨(R u102 Z1989 102),(R Z7255 u92 92),(R u102 Z1989 102),(R u102 Z1989 102)⟩,(R u102 Z2774 102),Z3821⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z4863 u8 8) u72 72),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1253 u72 72),Z6452,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u107 Z2240 107),(R Z7413 u92 92),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u43 Z3015 43)⟩,⟨⟨(R u107 Z542 107),Z5196,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 Z1503 93),(R Z6846 u92 92),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7632 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3252⟩,⟨⟨(R Z826 u78 78),Z5411,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u107 Z1830 107),(R Z7056 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2650,(R (R Z7845 u64 64) u128 128),Z2650,Z2650⟩,Z3585⟩,⟨⟨(R (R Z1065 u17 17) u23 23),Z5799,(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,⟨Z2035,(R Z7301 u16 16),Z2035,Z2035⟩,Z2819,Z3876⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4750 u8 8) u72 72),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1124,(R Z6068 u30 30),Z1124,Z1124⟩,⟨(R u102 Z2086 102),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u102 Z2086 102),(R u102 Z2086 102)⟩,(R Z2861 u64 64)⟩,⟨⟨(R u65 Z231 65),(R (R Z4901 u8 8) u72 72),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1362,(R (R Z6688 u64 64) u128 128),Z1362,Z1362⟩,⟨(R u107 Z2276 107),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3092⟩,⟨⟨Z596,Z5268,Z596,Z596⟩,⟨Z1579,(R (R Z6923 u16 16) u30 30),Z1579,Z1579⟩,⟨(R u113 Z2508 113),(R (R Z7677 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3378⟩,⟨⟨(R (R Z984 u81 81) u87 87),(R (R Z5547 u23 23) u87 87),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨Z1881,(R Z7192 u92 92),Z1881,Z1881⟩,Z2677,Z3707⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4794 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1140,(R Z6252 u16 16),Z1140,Z1140⟩,⟨Z2199,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2199,Z2199⟩,(R Z2891 u128 128)⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4970 u23 23) u87 87),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u26 Z1415 26),Z6762,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u109 Z2317 109),(R (R (R Z7530 u64 64) u92 92) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u109 Z659 109),Z5306,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z6961 u92 92),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2551 113),(R (R Z7731 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3462⟩,⟨⟨Z1001,(R (R Z5586 u23 23) u87 87),Z1001,Z1001⟩,⟨(R u102 Z1973 102),Z7231,(R u102 Z1973 102),(R u102 Z1973 102)⟩,Z2734,Z3764⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R (R Z4823 u8 8) u23 23) u72 72) u87 87),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1225 u8 8) u23 23),(R Z6316 u30 30),(R (R Z1225 u8 8) u23 23),(R (R Z1225 u8 8) u23 23)⟩,⟨(R u107 Z2227 107),(R Z7390 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2983⟩,⟨⟨Z489,Z5022,Z489,Z489⟩,⟨Z1432,(R Z6796 u92 92),Z1432,Z1432⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z7587 u64 64) u128 128),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3204⟩,⟨⟨Z767,Z5373,Z767,Z767⟩,⟨(R (R Z1756 u33 33) u38 38),(R (R Z6991 u64 64) u128 128),(R (R Z1756 u33 33) u38 38),(R (R Z1756 u33 33) u38 38)⟩,⟨(R u113 Z2604 113),(R (R (R Z7768 u64 64) u92 92) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3519⟩,⟨⟨Z1028,Z5776,Z1028,Z1028⟩,⟨(R u102 Z1993 102),Z7274,(R u102 Z1993 102),(R u102 Z1993 102)⟩,Z2778,Z3830⟩⟩,⟨⟨⟨Z181,(R (R Z4867 u8 8) u72 72),Z181,Z181⟩,⟨(R u93 Z1299 93),Z6476,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u43 Z2244 43),(R (R Z7422 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u107 Z551 107),Z5207,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1507 93),(R (R Z6877 u64 64) u128 128),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R Z2456 u64 64),Z7638,(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R Z3261 u128 128)⟩,⟨⟨(R Z906 u17 17),(R (R Z5427 u23 23) u87 87),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1847,(R (R (R Z7136 u64 64) u92 92) u128 128),Z1847,Z1847⟩,⟨Z2654,(R (R Z7851 u64 64) u128 128),Z2654,Z2654⟩,Z3616⟩,⟨⟨(R u93 Z1077 93),Z5866,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2044,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2044,Z2044⟩,(R Z2835 u87 87),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4774 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1128,(R Z6170 u16 16),Z1128,Z1128⟩,⟨(R Z2100 u72 72),(R Z7338 u16 16),(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z2869⟩,⟨⟨Z244,Z4925,Z244,Z244⟩,⟨Z1397,(R (R Z6712 u64 64) u128 128),Z1397,Z1397⟩,⟨(R u45 Z2301 45),(R (R Z7473 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3102 u92 92)⟩,⟨⟨Z609,Z5273,Z609,Z609⟩,⟨(R u93 Z1601 93),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z7686 u64 64) u128 128),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3403⟩,⟨⟨Z989,(R (R Z5557 u23 23) u87 87),Z989,Z989⟩,⟨Z1887,(R (R Z7201 u64 64) u128 128),Z1887,Z1887⟩,(R u49 Z2682 49),Z3715⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4798 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1144,(R Z6278 u16 16),Z1144,Z1144⟩,⟨Z2203,(R (R Z7357 u16 16) u92 92),Z2203,Z2203⟩,(R u113 Z2928 113)⟩,⟨⟨(R u1 Z414 1),(R (R Z4976 u23 23) u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1419,(R Z6767 u16 16),Z1419,Z1419⟩,⟨(R u109 Z2322 109),Z7567,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3158⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),Z5312,(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,⟨Z1654,Z6969,Z1654,Z1654⟩,⟨(R u113 Z2555 113),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3488⟩,⟨⟨Z1005,Z5670,Z1005,Z1005⟩,⟨(R u102 Z1981 102),Z7236,(R u102 Z1981 102),(R u102 Z1981 102)⟩,(R Z2760 u38 38),Z3795⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4840 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1240,(R (R Z6348 u64 64) u128 128),Z1240,Z1240⟩,⟨(R u107 Z2232 107),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z2994 u90 90)⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z5038,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u93 Z1494 93),Z6818,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z7601 u30 30),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,(R Z3208 u128 128)⟩,⟨⟨Z775,Z5379,Z775,Z775⟩,⟨(R u102 Z1775 102),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u113 Z2616 113),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3545⟩,⟨⟨(R Z1037 u92 92),Z5780,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1999,Z7288,Z1999,Z1999⟩,Z2787,Z3861⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4873 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u26 Z1311 26),(R (R Z6530 u64 64) u128 128),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u43 Z2248 43),Z7429,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u107 Z558 107),(R (R Z5223 u23 23) u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1514 93),Z6904,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7642 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3321⟩,⟨⟨(R (R Z931 u81 81) u90 90),Z5477,(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨Z1853,(R Z7175 u16 16),Z1853,Z1853⟩,Z2663,Z3632⟩,⟨⟨Z1096,Z5871,Z1096,Z1096⟩,⟨Z2049,(R (R Z7310 u16 16) u92 92),Z2049,Z2049⟩,(R Z2839 u87 87),Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4739 u8 8) u72 72),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1105,Z5988,Z1105,Z1105⟩,⟨(R (R Z2072 u8 8) u38 38),(R Z7320 u16 16),(R (R Z2072 u8 8) u38 38),(R (R Z2072 u8 8) u38 38)⟩,Z2846⟩,⟨⟨(R u1 Z195 1),(R (R Z4888 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u26 Z1322 26),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u107 Z2269 107),Z7440,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3067⟩,⟨⟨(R Z586 u16 16),(R (R Z5232 u23 23) u87 87),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1547 93),Z6913,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R Z2486 u128 128),(R Z7649 u92 92),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3352⟩,⟨⟨(R (R Z958 u17 17) u23 23),(R (R Z5528 u23 23) u87 87),(R (R Z958 u17 17) u23 23),(R (R Z958 u17 17) u23 23)⟩,⟨Z1869,(R Z7183 u16 16),Z1869,Z1869⟩,Z2670,Z3652⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4781 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1133,(R (R Z6230 u64 64) u128 128),Z1133,Z1133⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7343 u16 16) u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2878⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4940,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R Z1407 u92 92),(R Z6732 u16 16),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2310 45),(R (R Z7488 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u45 Z3113 45)⟩,⟨⟨(R Z616 u92 92),Z5282,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u93 Z1610 93),(R Z6937 u30 30),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u49 Z2526 49),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3439⟩,⟨⟨Z994,(R (R Z5578 u23 23) u87 87),Z994,Z994⟩,⟨(R u109 (R u102 Z1918 102) 109),Z7222,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,(R u113 Z2713 113),Z3756⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R (R Z4814 u8 8) u23 23) u72 72) u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1212,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1212,Z1212⟩,⟨(R u43 Z2213 43),(R (R Z7368 u16 16) u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2958⟩,⟨⟨Z455,Z4999,Z455,Z455⟩,⟨(R u26 Z1424 26),(R Z6777 u16 16),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u109 Z2328 109),Z7576,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R Z746 u16 16),(R (R Z5333 u23 23) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1675 u128 128),Z6975,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u49 Z2576 49),(R Z7759 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3496⟩,⟨⟨Z1016,Z5705,Z1016,Z1016⟩,⟨(R u102 Z1986 102),(R (R Z7247 u64 64) u128 128),(R u102 Z1986 102),(R u102 Z1986 102)⟩,(R u102 Z2770 102),Z3813⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4848 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R Z1250 u72 72) u87 87),Z6436,(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨(R u107 Z2237 107),(R (R Z7410 u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z2999⟩,⟨⟨(R u43 Z519 43),Z5055,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u93 Z1499 93),Z6837,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7626 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3234 u64 64)⟩,⟨⟨Z822,Z5408,Z822,Z822⟩,⟨(R u107 Z1818 107),(R Z7053 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2646,(R (R Z7836 u64 64) u128 128),Z2646,Z2646⟩,Z3564⟩,⟨⟨Z1042,Z5786,Z1042,Z1042⟩,⟨Z2021,(R (R Z7297 u16 16) u92 92),Z2021,Z2021⟩,Z2815,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4747 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1114,Z6044,Z1114,Z1114⟩,⟨Z2080,(R Z7327 u16 16),Z2080,Z2080⟩,Z2853⟩,⟨⟨(R u65 Z225 65),(R (R Z4898 u8 8) u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R u26 Z1330 26) u30 30),(R (R (R Z6599 u30 30) u64 64) u128 128),(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨(R u107 Z2273 107),(R Z7448 u92 92),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3077 u64 64)⟩,⟨⟨(R Z591 u16 16),Z5253,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1571 u78 78) u90 90),(R Z6919 u16 16),(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3372⟩,⟨⟨Z971,(R (R Z5544 u23 23) u87 87),Z971,Z971⟩,⟨Z1877,Z7189,Z1877,Z1877⟩,Z2674,Z3683⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4789 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1137,(R Z6240 u16 16),Z1137,Z1137⟩,⟨Z2177,(R Z7348 u16 16),Z2177,Z2177⟩,(R Z2887 u128 128)⟩,⟨⟨Z341,Z4963,Z341,Z341⟩,⟨(R Z1411 u92 92),Z6753,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2314 109),(R (R Z7511 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z5301,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨(R Z1623 u87 87),(R (R Z6958 u64 64) u128 128),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2532 49),Z7727,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3456⟩,⟨⟨Z998,(R (R Z5583 u23 23) u87 87),Z998,Z998⟩,⟨(R u109 Z1936 109),Z7227,(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R u113 Z2720 113),Z3761⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R (R Z4820 u8 8) u23 23) u72 72) u87 87),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1222 u8 8) u23 23),Z6304,(R (R Z1222 u8 8) u23 23),(R (R Z1222 u8 8) u23 23)⟩,⟨(R u43 Z2224 43),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2973⟩,⟨⟨(R u26 Z475 26),Z5016,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1428 26),Z6788,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z7583,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3193⟩,⟨⟨Z755,(R (R Z5339 u23 23) u87 87),Z755,Z755⟩,⟨(R (R Z1752 u33 33) u38 38),Z6985,(R (R Z1752 u33 33) u38 38),(R (R Z1752 u33 33) u38 38)⟩,⟨(R u49 Z2591 49),(R Z7764 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3505⟩,⟨⟨Z1022,Z5758,Z1022,Z1022⟩,⟨(R u102 Z1990 102),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u102 Z1990 102),(R u102 Z1990 102)⟩,Z2775,Z3823⟩⟩,⟨⟨⟨Z175,(R (R Z4864 u8 8) u72 72),Z175,Z175⟩,⟨Z1254,(R Z6456 u92 92),Z1254,Z1254⟩,⟨(R u107 Z2241 107),(R Z7414 u30 30),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u107 Z545 107),Z5198,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u93 Z1504 93),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7633 u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3255⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R (R Z5421 u23 23) u87 87),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R Z1833 u97 97),(R (R Z7106 u64 64) u128 128),(R Z1833 u97 97),(R Z1833 u97 97)⟩,⟨Z2651,(R (R Z7847 u64 64) u128 128),Z2651,Z2651⟩,Z3613⟩,⟨⟨(R (R Z1067 u17 17) u29 29),Z5811,(R (R Z1067 u17 17) u29 29),(R (R Z1067 u17 17) u29 29)⟩,⟨Z2038,(R Z7302 u16 16),Z2038,Z2038⟩,Z2827,Z3877⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4768 u8 8) u72 72),Z35,Z35⟩,⟨Z1125,Z6088,Z1125,Z1125⟩,⟨(R u102 Z2087 102),(R Z7332 u16 16),(R u102 Z2087 102),(R u102 Z2087 102)⟩,(R Z2865 u64 64)⟩,⟨⟨(R u65 Z232 65),(R (R Z4902 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1365,(R (R Z6700 u64 64) u128 128),Z1365,Z1365⟩,⟨(R u107 Z2277 107),(R Z7457 u30 30),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R Z3099 u128 128)⟩,⟨⟨Z602,Z5270,Z602,Z602⟩,⟨Z1582,(R Z6925 u16 16),Z1582,Z1582⟩,⟨(R u113 Z2511 113),(R (R Z7681 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3382⟩,⟨⟨(R (R Z985 u81 81) u87 87),(R (R Z5548 u23 23) u87 87),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨Z1882,(R Z7193 u30 30),Z1882,Z1882⟩,Z2678,Z3708⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4795 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1141,(R (R Z6256 u16 16) u92 92),Z1141,Z1141⟩,⟨Z2200,(R (R (R Z7353 u16 16) u30 30) u92 92),Z2200,Z2200⟩,(R Z2892 u128 128)⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (R Z4972 u23 23) u87 87),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R u26 Z1416 26),(R Z6764 u16 16),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u109 Z2319 109),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5308,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z6962 u30 30),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2552 113),(R (R Z7732 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3463⟩,⟨⟨Z1002,Z5666,Z1002,Z1002⟩,⟨(R u102 Z1975 102),Z7233,(R u102 Z1975 102),(R u102 Z1975 102)⟩,Z2749,Z3765⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R (R Z4824 u8 8) u23 23) u72 72) u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1226 u8 8) u23 23),Z6332,(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨(R u107 Z2228 107),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2984⟩,⟨⟨Z500,Z5025,Z500,Z500⟩,⟨Z1433,Z6801,Z1433,Z1433⟩,⟨(R u109 Z2356 109),(R Z7593 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3205 u128 128)⟩,⟨⟨Z772,Z5376,Z772,Z772⟩,⟨(R u102 Z1768 102),(R Z6997 u92 92),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u113 Z2605 113),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3521⟩,⟨⟨Z1031,Z5777,Z1031,Z1031⟩,⟨(R u102 Z1994 102),Z7283,(R u102 Z1994 102),(R u102 Z1994 102)⟩,(R u102 Z2779 102),Z3854⟩⟩,⟨⟨⟨Z187,(R (R Z4869 u8 8) u72 72),Z187,Z187⟩,⟨(R (R Z1304 u81 81) u90 90),(R (R Z6492 u64 64) u128 128),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨(R u43 Z2245 43),Z7423,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u107 Z554 107),(R (R Z5208 u23 23) u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u93 Z1509 93),(R (R Z6882 u64 64) u128 128),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R Z2457 u16 16),Z7639,(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R Z3262 u128 128)⟩,⟨⟨Z921,(R (R Z5429 u23 23) u87 87),Z921,Z921⟩,⟨Z1849,(R (R (R Z7144 u30 30) u64 64) u128 128),Z1849,Z1849⟩,⟨Z2659,(R (R Z7852 u64 64) u128 128),Z2659,Z2659⟩,Z3618⟩,⟨⟨(R u93 Z1088 93),Z5867,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2046,(R Z7307 u16 16),Z2046,Z2046⟩,(R Z2836 u87 87),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4775 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1129,Z6208,Z1129,Z1129⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7339 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2870⟩,⟨⟨Z247,Z4932,Z247,Z247⟩,⟨Z1400,Z6714,Z1400,Z1400⟩,⟨(R u45 Z2306 45),(R (R Z7478 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨(R Z612 u92 92),Z5274,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u93 Z1602 93),Z6933,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨Z2522,(R (R Z7687 u64 64) u128 128),Z2522,Z2522⟩,Z3432⟩,⟨⟨Z990,(R (R Z5558 u23 23) u87 87),Z990,Z990⟩,⟨Z1888,Z7215,Z1888,Z1888⟩,(R u49 Z2688 49),Z3716⟩⟩,⟨⟨⟨Z87,(R (R (R (R Z4799 u8 8) u23 23) u72 72) u87 87),Z87,Z87⟩,⟨Z1145,(R Z6280 u16 16),Z1145,Z1145⟩,⟨Z2204,(R (R Z7358 u16 16) u92 92),Z2204,Z2204⟩,(R u113 Z2934 113)⟩,⟨⟨Z429,(R (R Z4977 u23 23) u87 87),Z429,Z429⟩,⟨Z1420,(R (R Z6769 u16 16) u92 92),Z1420,Z1420⟩,⟨(R u109 Z2323 109),(R Z7568 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3163⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),(R (R Z5313 u23 23) u87 87),(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,⟨Z1659,(R (R Z6970 u64 64) u128 128),Z1659,Z1659⟩,⟨(R u113 Z2556 113),(R (R (R Z7747 u64 64) u92 92) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3489⟩,⟨⟨Z1006,Z5671,Z1006,Z1006⟩,⟨(R u102 Z1982 102),(R (R Z7237 u64 64) u128 128),(R u102 Z1982 102),(R u102 Z1982 102)⟩,Z2762,Z3799⟩⟩,⟨⟨⟨Z141,(R (R Z4842 u8 8) u72 72),Z141,Z141⟩,⟨Z1242,Z6356,Z1242,Z1242⟩,⟨(R u107 Z2233 107),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z2995 u90 90)⟩,⟨⟨(R Z509 u90 90),Z5049,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u93 Z1495 93),(R Z6819 u92 92),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2361 109),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3209⟩,⟨⟨Z776,Z5380,Z776,Z776⟩,⟨(R Z1781 u97 97),(R (R Z7021 u64 64) u128 128),(R Z1781 u97 97),(R Z1781 u97 97)⟩,⟨(R u113 Z2617 113),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3546⟩,⟨⟨Z1038,Z5781,Z1038,Z1038⟩,⟨Z2006,(R (R Z7292 u64 64) u128 128),Z2006,Z2006⟩,Z2789,Z3863⟩⟩,⟨⟨⟨Z191,(R (R Z4874 u8 8) u72 72),Z191,Z191⟩,⟨(R u26 Z1315 26),(R (R Z6532 u64 64) u128 128),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2249 43),Z7430,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u107 Z3044 107)⟩,⟨⟨Z559,(R (R Z5225 u23 23) u87 87),Z559,Z559⟩,⟨(R u93 Z1515 93),Z6905,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R Z2482 u128 128),(R (R Z7643 u30 30) u92 92),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3322⟩,⟨⟨(R Z932 u81 81),Z5478,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1856,(R Z7176 u16 16),Z1856,Z1856⟩,Z2664,Z3633⟩,⟨⟨Z1098,Z5872,Z1098,Z1098⟩,⟨Z2054,(R Z7315 u16 16),Z2054,Z2054⟩,Z2840,Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26814 ok26814)
