import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s24441 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244331) (lf 90117) (lf 90117)) (node (lf 128105521160359) (lf 116559775957036) (lf 128105521160359) (lf 128105521160359)) (node (lf 1613893) (lf 78074720927756) (lf 1613893) (lf 1613893)) (lf 1892455)) (node (node (lf 9597722763) (lf 3309929) (lf 9597722763) (lf 9597722763)) (node (lf 7449485327) (lf 9298239990318203011150) (lf 7449485327) (lf 7449485327)) (node (lf 114912724033677) (lf 6789194534027151147028) (lf 114912724033677) (lf 114912724033677)) (lf 139104396091597)) (node (node (lf 1237015) (lf 112163071557696) (lf 1237015) (lf 1237015)) (node (lf 134702322573477) (lf 1004407180038225934) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704470204565) (lf 134151828045866) (lf 134704470204565) (lf 134704470204565)) (lf 9224480056519836713138)) (node (node (lf 15033958558) (lf 6863008537417445982238) (lf 15033958558) (lf 15033958558)) (node (lf 34638576115755) (lf 950373882933149752) (lf 34638576115755) (lf 34638576115755)) (node (lf 8389402717) (lf 8781695128555888640080) (lf 8389402717) (lf 8389402717)) (lf 17114816759))) (node (node (node (lf 1409392645) (lf 3522871) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 7527136373262611120182) (lf 1400875) (lf 1400875)) (node (lf 1026937276964839556) (lf 6567833600744187363340) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 13282160193960349040680)) (node (node (lf 94567463469188) (lf 3391869) (lf 94567463469188) (lf 94567463469188)) (node (lf 7583703085) (lf 1004392885984198664) (lf 7583703085) (lf 7583703085)) (node (lf 114912858300559) (lf 8560036937906308562980) (lf 114912858300559) (lf 114912858300559)) (lf 8523735119)) (node (node (lf 1253401) (lf 131955220676686) (lf 1253401) (lf 1253401)) (node (lf 34638307680295) (lf 1004396186398179364) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777863) (lf 129754184122416) (lf 1777863) (lf 1777863)) (lf 1135041812513849524)) (node (node (lf 1026919682631073957) (lf 8855355976573503766558) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1126002723126591642) (lf 16376291444) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 778271) (lf 16980517057))) (node (node (node (lf 7231862348606289805445) (lf 3227973) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926672416811) (lf 112162668904506) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912455614601) (lf 104463000387596) (lf 114912455614601) (lf 114912455614601)) (lf 1080992018976014504)) (node (node (lf 927828394254614662) (lf 112160387203096) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 32439284441139) (lf 1004384090159480844) (lf 32439284441139) (lf 32439284441139)) (node (lf 53331750412361) (lf 127554355527716) (lf 53331750412361) (lf 53331750412361)) (lf 62129856946225)) (node (node (lf 7969822186296669536392) (lf 94568200896536) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 7010591510958326464662) (lf 14161330214) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973385241) (lf 134152364916786) (lf 5973385241) (lf 5973385241)) (lf 8389615675)) (node (node (lf 1035927981128999046) (lf 100066832859176) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8523341883) (lf 1071986467847127148) (lf 8523341883) (lf 8523341883)) (lf 942181) (lf 3211529))) (node (node (node (lf 40134926082057) (lf 3391835) (lf 40134926082057) (lf 40134926082057)) (node (lf 130304007577741) (lf 9298239982621621616704) (lf 130304007577741) (lf 130304007577741)) (node (lf 15772278987) (lf 8707655914397899292686) (lf 15772278987) (lf 15772278987)) (lf 1941613)) (node (node (lf 5704425477) (lf 112161729380396) (lf 5704425477) (lf 5704425477)) (node (lf 1089973376486105234) (lf 1044957718492545036) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 1008921229322191048) (lf 9002893904764476096550) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 132507192074417)) (node (node (lf 156136825323532) (lf 123155503644696) (lf 156136825323532) (lf 156136825323532)) (node (lf 35737953443865) (lf 1004403883784994864) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827037) (lf 134153170223166) (lf 1827037) (lf 1827037)) (lf 1711436586065756268)) (node (node (lf 31338833158153) (lf 131952670539816) (lf 31338833158153) (lf 31338833158153)) (node (lf 864796144299327646) (lf 8560036922513145774088) (lf 864796144299327646) (lf 864796144299327646)) (lf 7315693637) (lf 3408159)))) (node (node (node (node (lf 1161938600137375748) (lf 3457327) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 128104984289445) (lf 138550008840236) (lf 128104984289445) (lf 128104984289445)) (node (lf 11953940565911115702276) (lf 81373255860236) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 6912794663)) (node (node (lf 10403045515) (lf 3244397) (lf 10403045515) (lf 10403045515)) (node (lf 4228210703) (lf 138552693194836) (lf 4228210703) (lf 4228210703)) (node (lf 130305886822541) (lf 97866467393556) (lf 130305886822541) (lf 130305886822541)) (lf 139104127590573)) (node (node (lf 2080563207) (lf 139650862661696) (lf 2080563207) (lf 2080563207)) (node (lf 134702591025301) (lf 950350790772703252) (lf 134702591025301) (lf 134702591025301)) (node (lf 9002984002601856041108) (lf 9003083058147849257002) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 68727329169461)) (node (node (lf 10773348927599370633253) (lf 100066161770526) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 11585104751532957843482) (lf 1071979319209607224) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8389369933) (lf 8781713156148537688168) (lf 8389369933) (lf 8389369933)) (lf 17114783935))) (node (node (node (lf 4630683653) (lf 3391803) (lf 4630683653) (lf 4630683653)) (node (lf 10994736881380184383498) (lf 9298077847537477845046) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 13490512007) (lf 7674638245168773726220) (lf 13490512007) (lf 13490512007)) (lf 13282160193960214593576)) (node (node (lf 918828891447050372) (lf 3539325) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 62125695672361) (lf 950360685572194312) (lf 62125695672361) (lf 62125695672361)) (node (lf 113813078204559) (lf 8560081973902582349860) (lf 113813078204559) (lf 113813078204559)) (lf 132507192058063)) (node (node (lf 10330573028832560988180) (lf 138552693194836) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 93696104703966975552176150) (lf 14161313828) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2023635) (lf 8707718983484380266544) (lf 2023635) (lf 2023635)) (lf 2023543)) (node (node (lf 1368103) (lf 116558836432926) (lf 1368103) (lf 1368103)) (node (lf 35738356244511) (lf 1071972722542493758) (lf 35738356244511) (lf 35738356244511)) (lf 1826975) (lf 139654890127552))) (node (node (node (lf 2617368583) (lf 3490121) (lf 2617368583) (lf 2617368583)) (node (lf 26941055082509) (lf 9371954898024021098554) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595131529) (lf 129751768203276) (lf 128106595131529) (lf 128106595131529)) (lf 7315742763)) (node (node (lf 10403094675) (lf 139648178307096) (lf 10403094675) (lf 10403094675)) (node (lf 11289920815357093109778) (lf 1004396184787566604) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 62128917192781) (lf 8781587017975575740452) (lf 62128917192781) (lf 62128917192781)) (lf 62129722695761)) (node (node (lf 221195) (lf 9297978751853001097240) (lf 221195) (lf 221195)) (node (lf 9076653869361651826838) (lf 1044951123167608870) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272277) (lf 127555697705016) (lf 15101272277) (lf 15101272277)) (lf 8255266875)) (node (node (lf 31338833174565) (lf 9297996775047603634216) (lf 31338833174565) (lf 31338833174565)) (node (lf 69823216672799) (lf 6789032397843495747592) (lf 69823216672799) (lf 69823216672799)) (lf 1892581) (lf 3244301))) (node (node (node (lf 79791760605869319544422404) (lf 3375457) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1062946280693907596) (lf 138551887888456) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 59928820162635) (lf 107761669537806) (lf 59928820162635) (lf 59928820162635)) (lf 62129722466349)) (node (node (lf 117108257235091) (lf 123157382692916) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339638579221) (lf 1098994316951322636) (lf 31339638579221) (lf 31339638579221)) (node (lf 696403) (lf 96768432144426) (lf 696403) (lf 696403)) (lf 16175177937)) (node (node (lf 10551960982613777367054) (lf 138548666662936) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 101717107974313) (lf 950367285326413872) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810587) (lf 130855843250256) (lf 1810587) (lf 1810587)) (lf 16980599029)) (node (node (lf 57728186064937) (lf 98967589650476) (lf 57728186064937) (lf 57728186064937)) (node (lf 35738356228145) (lf 96766150443016) (lf 35738356228145) (lf 35738356228145)) (lf 6778560549) (lf 3522847)))) (node (node (node (node (lf 1138823) (lf 3195187) (lf 1138823) (lf 1138823)) (node (lf 128105521225897) (lf 109963242962996) (lf 128105521225897) (lf 128105521225897)) (node (lf 117111478853765) (lf 90169349013516) (lf 117111478853765) (lf 117111478853765)) (lf 15638257831)) (node (node (lf 13624500363) (lf 3457393) (lf 13624500363) (lf 13624500363)) (node (lf 7449600039) (lf 138553498501216) (lf 7449600039) (lf 7449600039)) (node (lf 8707800064226900869260) (lf 114359142055956) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 9298240007368016167084)) (node (node (lf 10268893319) (lf 1638472) (lf 10268893319) (lf 10268893319)) (node (lf 1098979476296319124) (lf 14966489108) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 729111) (lf 9002812845468741419056) (lf 729111) (lf 729111)) (lf 139104664576181)) (node (node (lf 99517413531813) (lf 102265185058846) (lf 99517413531813) (lf 99517413531813)) (node (lf 105015911211163) (lf 14966882372) (lf 105015911211163) (lf 105015911211163)) (lf 15101305037) (lf 9408965512754617893054))) (node (node (node (lf 11074084997) (lf 3408193) (lf 11074084997) (lf 11074084997)) (node (lf 102266125508746) (lf 9298167919530025418806) (lf 102266125508746) (lf 102266125508746)) (node (lf 1035941177416278150) (lf 8707664920497642422284) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 132506789388489)) (node (node (lf 2080497671) (lf 3441023) (lf 2080497671) (lf 2080497671)) (node (lf 132503030833321) (lf 950363984107126792) (lf 132503030833321) (lf 132503030833321)) (node (lf 8191291231262545068174) (lf 8707664933691781955620) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1144046262788374758)) (node (node (lf 10268893321) (lf 1966192) (lf 10268893321) (lf 10268893321)) (node (lf 101717107957927) (lf 1044957720103157796) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826967) (lf 8781587024572645507120) (lf 1826967) (lf 1826967)) (lf 17114783987)) (node (node (lf 10847144912192706764806) (lf 9371954882630858309662) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 69823350956087) (lf 1062965524495695952) (lf 69823350956087) (lf 69823350956087)) (lf 1585320401457348696) (lf 3162371))) (node (node (node (lf 13355786375) (lf 3211601) (lf 13355786375) (lf 13355786375)) (node (lf 97318390292645) (lf 109964048269376) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560226109437932765320) (lf 8781587004781436207116) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15906726091)) (node (node (lf 7748434236364146507923) (lf 105563719991326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816485367955) (lf 14161117196) (lf 102816485367955) (lf 102816485367955)) (node (lf 123709085573325) (lf 96768163708966) (lf 123709085573325) (lf 123709085573325)) (lf 13577312605488510992432)) (node (node (lf 10671579275) (lf 7822284261949826400280) (lf 10671579275) (lf 10671579275)) (node (lf 31339772813353) (lf 14161362986) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101272217) (lf 8560226100085774745656) (lf 15101272217) (lf 15101272217)) (lf 16980598971)) (node (node (lf 26940786663433) (lf 7822338313941447966760) (lf 26940786663433) (lf 26940786663433)) (node (lf 140200686117051) (lf 6125057697579801018376) (lf 140200686117051) (lf 140200686117051)) (lf 1990887) (lf 3408153))) (node (node (node (lf 92919001325701) (lf 3490145) (lf 92919001325701) (lf 92919001325701)) (node (lf 4228259883) (lf 8855446073854818779212) (lf 4228259883) (lf 4228259883)) (node (lf 59928820162573) (lf 134149948997646) (lf 59928820162573) (lf 59928820162573)) (lf 110016824868412175078228012)) (node (node (lf 117110136316053) (lf 123157516910646) (lf 117110136316053) (lf 117110136316053)) (node (lf 64324987412501) (lf 1004392886386851854) (lf 64324987412501) (lf 64324987412501)) (node (lf 1744981) (lf 101166478721066) (lf 1744981) (lf 1744981)) (lf 16174948529)) (node (node (lf 8191210140077751713934) (lf 7600815249972386922526) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 101717107875993) (lf 1062965522348212272) (lf 101717107875993) (lf 101717107875993)) (node (lf 1728715) (lf 130857722298476) (lf 1728715) (lf 1728715)) (lf 16980484317)) (node (node (lf 97318121824421) (lf 105564659515436) (lf 97318121824421) (lf 97318121824421)) (node (lf 1441187619047669808) (lf 7674674271766769500168) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 15638241445) (lf 3260709)))) (node (node (node (node (lf 1089541) (lf 3326259) (lf 1089541) (lf 1089541)) (node (lf 8560081976655523119240) (lf 138550545711156) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1026937276964864197) (lf 9002758782482003574796) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 15503777959)) (node (node (lf 5167751181) (lf 3449251) (lf 5167751181) (lf 5167751181)) (node (lf 11142328850567661961230) (lf 139654889193596) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 100949364644900102929465414) (lf 6494001601647080685604) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 9298240007367613317292)) (node (node (lf 10671546503) (lf 131955086458956) (lf 10671546503) (lf 10671546503)) (node (lf 1499191) (lf 1062965520469164052) (lf 1499191) (lf 1499191)) (node (lf 974871) (lf 104465416306736) (lf 974871) (lf 974871)) (lf 139104664330421)) (node (node (lf 125906229469349) (lf 9298023791147809767454) (lf 125906229469349) (lf 125906229469349)) (node (lf 855786745484361882) (lf 15839420524) (lf 855786745484361882) (lf 855786745484361882)) (lf 1135030266232471756) (lf 17114734817))) (node (node (node (lf 13221601413) (lf 3522881) (lf 13221601413) (lf 13221601413)) (node (lf 128655344099466) (lf 139650191573046) (lf 128655344099466) (lf 128655344099466)) (node (lf 57729796874249) (lf 8560117989505461846028) (lf 57729796874249) (lf 57729796874249)) (lf 1080992019110461640)) (node (node (lf 86871016292486) (lf 86871619387416) (lf 86871016292486) (lf 86871016292486)) (node (lf 131953275011240) (lf 1071979315988381704) (lf 131953275011240) (lf 131953275011240)) (node (lf 1712209) (lf 8707691955289546227748) (lf 1712209) (lf 1712209)) (lf 1144045712696983758)) (node (node (lf 101715094446217) (lf 6862900447727854010392) (lf 101715094446217) (lf 101715094446217)) (node (lf 135802102669479) (lf 1004396186532397094) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002143725928598) (lf 101167015591986) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16577781943)) (node (node (lf 127005875298439) (lf 9372080983420424912926) (lf 127005875298439) (lf 127005875298439)) (node (lf 4228341815) (lf 1062977070374420584) (lf 4228341815) (lf 4228341815)) (lf 1843417) (lf 3293443))) (node (node (node (lf 11208417415) (lf 3490133) (lf 11208417415) (lf 11208417415)) (node (lf 130303739125925) (lf 9298113881832055013440) (lf 130303739125925) (lf 130303739125925)) (node (lf 5302231115) (lf 81373390077966) (lf 5302231115) (lf 5302231115)) (lf 16040943787)) (node (node (lf 3556974613) (lf 123156577386536) (lf 3556974613) (lf 3556974613)) (node (lf 133603213598867) (lf 950367282910494732) (lf 133603213598867) (lf 133603213598867)) (node (lf 132506252353743) (lf 104464745218086) (lf 132506252353743) (lf 132506252353743)) (lf 16175194349)) (node (node (lf 837756402512576650) (lf 8855355973274968883224) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 31339772715033) (lf 1062972119015325738) (lf 31339772715033) (lf 31339772715033)) (node (lf 1007691) (lf 114361960628286) (lf 1007691) (lf 1007691)) (lf 16846315707)) (node (node (lf 57727112241161) (lf 116559507521576) (lf 57727112241161) (lf 57727112241161)) (node (lf 105015911309471) (lf 8707601867903835865096) (lf 105015911309471) (lf 105015911309471)) (lf 7315726437) (lf 3440925))) (node (node (node (lf 900803497552822404) (lf 3309923) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3288653839) (lf 138552156323916) (lf 3288653839) (lf 3288653839)) (node (lf 130305886871749) (lf 6789167512429386874900) (lf 130305886871749) (lf 130305886871749)) (lf 139104127639725)) (node (node (lf 954862087250813074) (lf 1523770) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 64324987297813) (lf 1004403881503293454) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632852) (lf 114360618450986) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16846332147)) (node (node (lf 15101075609) (lf 9371702681051725103134) (lf 15101075609) (lf 15101075609)) (node (lf 7084382990303170461848) (lf 14161428530) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1663131) (lf 8781695118660283990078) (lf 1663131) (lf 1663131)) (lf 14093884496544902398014)) (node (node (lf 101716705222823) (lf 109962706092076) (lf 101716705222823) (lf 101716705222823)) (node (lf 12953575601) (lf 114358336749576) (lf 12953575601) (lf 12953575601)) (lf 16443547845) (lf 3211559))))) (node (node (node (node (node (lf 155653) (lf 3260715) (lf 155653) (lf 155653)) (node (lf 128104447402121) (lf 8855446056262632734764) (lf 128104447402121) (lf 128104447402121)) (node (lf 46734412161093) (lf 6493920523659648335884) (lf 46734412161093) (lf 46734412161093)) (lf 7449944167)) (node (node (lf 10403029131) (lf 3342697) (lf 10403029131) (lf 10403029131)) (node (lf 4228210727) (lf 9372081009808703979598) (lf 4228210727) (lf 4228210727)) (node (lf 130306960662733) (lf 96766955749396) (lf 130306960662733) (lf 130306960662733)) (lf 139104396091565)) (node (node (lf 2080579607) (lf 123158187999296) (lf 2080579607) (lf 2080579607)) (node (lf 134702322573461) (lf 1044957718626762766) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002018649834406084) (lf 9002893906963499352106) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2007157)) (node (node (lf 15033958552) (lf 7084369466302363254814) (lf 15033958552) (lf 15033958552)) (node (lf 11584834533905444192282) (lf 1044957721445335096) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 794717) (lf 9003056057440805912656) (lf 794717) (lf 794717)) (lf 17114816751))) (node (node (node (lf 2483134469) (lf 3178809) (lf 2483134469) (lf 2483134469)) (node (lf 3959791659) (lf 105565330604086) (lf 3959791659) (lf 3959791659)) (node (lf 5302198343) (lf 6789194529629104635916) (lf 5302198343) (lf 5302198343)) (lf 108807456308923179341512744)) (node (node (lf 112159649513604) (lf 3416479) (lf 112159649513604) (lf 112159649513604)) (node (lf 4362477609) (lf 1004396184519131144) (lf 4362477609) (lf 4362477609)) (node (lf 131405666967751) (lf 93469494558756) (lf 131405666967751) (lf 131405666967751)) (lf 140203907735787)) (node (node (lf 31337759285257) (lf 1687630) (lf 31337759285257) (lf 31337759285257)) (node (lf 93694038668630720082395158) (lf 1004399484933111844) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2023641) (lf 130853695766576) (lf 2023641) (lf 2023641)) (lf 1103514964915290292)) (node (node (lf 1026915284316102788) (lf 112160789856286) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1564735) (lf 16376389748) (lf 1564735) (lf 1564735)) (lf 1843423) (lf 16980385985))) (node (node (node (lf 1105927) (lf 3260741) (lf 1105927) (lf 1105927)) (node (lf 24741897609229) (lf 116560715481146) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595147913) (lf 107761535320076) (lf 128106595147913) (lf 128106595147913)) (lf 1925227)) (node (node (lf 3422724115) (lf 123155503644696) (lf 3422724115) (lf 3422724115)) (node (lf 11289668611578937106450) (lf 1004392886252634124) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 62128917192783) (lf 129753378816036) (lf 62128917192783) (lf 62128917192783)) (lf 62129856913489)) (node (node (lf 1269787) (lf 98966247473176) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925158) (lf 14966636582) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288969) (lf 104465953177656) (lf 6510288969) (lf 6510288969)) (lf 8523833451)) (node (node (lf 126456052375686) (lf 9371765736944066543656) (lf 126456052375686) (lf 126456052375686)) (node (lf 69823216705567) (lf 1099008065611399276) (lf 69823216705567) (lf 69823216705567)) (lf 942183) (lf 3227913))) (node (node (node (lf 9740061028098481635332) (lf 3440987) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130303739076749) (lf 138551351017536) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893197963) (lf 97866064740366) (lf 13893197963) (lf 13893197963)) (lf 68726792478797)) (node (node (lf 5704687637) (lf 1409068) (lf 5704687637) (lf 5704687637)) (node (lf 1089973376620322962) (lf 1062965519932293132) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1080987069898670284) (lf 8560226090190170095654) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 16175194289)) (node (node (lf 10551960965571011592206) (lf 9298167903037351002136) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 94298575369917379513745432) (lf 14161412144) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1810643) (lf 129755526299716) (lf 1810643) (lf 1810643)) (lf 1711436586065756252)) (node (node (lf 57728185999397) (lf 138549740404776) (lf 57728185999397) (lf 57728185999397)) (node (lf 1144019871287689374) (lf 8707610875103090622472) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 7315693605) (lf 3440927)))) (node (node (node (node (lf 1106053) (lf 3506479) (lf 1106053) (lf 1106053)) (node (lf 101716168319113) (lf 100067638165556) (lf 101716168319113) (lf 101716168319113)) (node (lf 117111747322053) (lf 9002677717688710758412) (lf 117111747322053) (lf 117111747322053)) (lf 16040927463)) (node (node (lf 11476787339) (lf 3309933) (lf 11476787339) (lf 11476787339)) (node (lf 7449600043) (lf 139652204838996) (lf 7449600043) (lf 7449600043)) (node (lf 130306960629901) (lf 101165002326036) (lf 130306960629901) (lf 130306960629901)) (lf 130307497500845)) (node (node (lf 3691241495) (lf 112163608428616) (lf 3691241495) (lf 3691241495)) (node (lf 134702322458773) (lf 950356288330924052) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002017000365523092) (lf 6789203556619568693296) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 13724936101522781798452)) (node (node (lf 10773348923201055662084) (lf 9371765731446508404766) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 11585104749883086422042) (lf 14161526846) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 761933) (lf 9003083094431732973676) (lf 761933) (lf 761933)) (lf 17114718399))) (node (node (node (lf 4630814725) (lf 3506491) (lf 4630814725) (lf 4630814725)) (node (lf 102815948431499) (lf 9371873831031705026614) (lf 102815948431499) (lf 102815948431499)) (node (lf 15503843527) (lf 8781442889593360089100) (lf 15503843527) (lf 15503843527)) (lf 132506789404873)) (node (node (lf 112161729912964) (lf 3359103) (lf 112161729912964) (lf 112161729912964)) (node (lf 62126769446953) (lf 1004403881100640264) (lf 62126769446953) (lf 62126769446953)) (node (lf 131405532717199) (lf 6789203550022498926628) (lf 131405532717199) (lf 131405532717199)) (lf 140203907735759)) (node (node (lf 10330573028832560988168) (lf 131956428636256) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 93696104730989123407757334) (lf 14966620196) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728663) (lf 8781505959779352690736) (lf 1728663) (lf 1728663)) (lf 8523800691)) (node (node (lf 3691323431) (lf 9371900839435329765406) (lf 3691323431) (lf 3691323431)) (node (lf 69823350956091) (lf 1071979319612260414) (lf 69823350956091) (lf 69823350956091)) (lf 1843297) (lf 139654889996480))) (node (node (node (lf 9597689991) (lf 3391821) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416805) (lf 131953878499386) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107668971721) (lf 130851279847436) (lf 128107668971721) (lf 128107668971721)) (lf 7449960523)) (node (node (lf 12013707411) (lf 92369580261406) (lf 12013707411) (lf 12013707411)) (node (lf 102816619602099) (lf 950356287794053132) (lf 102816619602099) (lf 102816619602099)) (node (lf 62128917192777) (lf 9002947946860493013028) (lf 62128917192777) (lf 62128917192777)) (lf 62129722695729)) (node (node (lf 483355) (lf 102264782405656) (lf 483355) (lf 483355)) (node (lf 9076653868811560468630) (lf 1062965521677123622) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564368585) (lf 129754720993336) (lf 14564368585) (lf 14564368585)) (lf 17114833147)) (node (node (lf 22542605918217) (lf 9371783751342576058408) (lf 22542605918217) (lf 22542605918217)) (node (lf 8523341855) (lf 76974940848136) (lf 8523341855) (lf 8523341855)) (lf 1925349) (lf 3293453))) (node (node (node (lf 92919001325703) (lf 3408225) (lf 92919001325703) (lf 92919001325703)) (node (lf 1062944631225090188) (lf 139651399532616) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928551710733) (lf 114358739402766) (lf 59928551710733) (lf 59928551710733)) (lf 68726792233005)) (node (node (lf 117110136283283) (lf 1474612) (lf 117110136283283) (lf 117110136283283)) (node (lf 64325255864371) (lf 1099000914021089292) (lf 64325255864371) (lf 64325255864371)) (node (lf 1745107) (lf 6789203553321033809962) (lf 1745107) (lf 1745107)) (lf 16175177905)) (node (node (lf 10671579279) (lf 139648178307096) (lf 10671579279) (lf 10671579279)) (node (lf 101717107974297) (lf 950373882396278832) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827019) (lf 134154378182736) (lf 1827019) (lf 1827019)) (lf 16980599021)) (node (node (lf 57727649128457) (lf 100067101294636) (lf 57727649128457) (lf 57727649128457)) (node (lf 1441187619047669808) (lf 8560081958509419560968) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 15906709733) (lf 3178789)))) (node (node (node (node (lf 1204359) (lf 3227955) (lf 1204359) (lf 1204359)) (node (lf 128104984289417) (lf 123157382692916) (lf 128104984289417) (lf 128104984289417)) (node (lf 125908377247941) (lf 7674584201973245181964) (lf 125908377247941) (lf 125908377247941)) (lf 16040911047)) (node (node (lf 7453250302387237781643) (lf 3482023) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7449403407) (lf 139653010145376) (lf 7449403407) (lf 7449403407)) (node (lf 8707854109071898132620) (lf 129752305074196) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8855504637150434525356)) (node (node (lf 12282175639) (lf 138551887888456) (lf 12282175639) (lf 12282175639)) (node (lf 9002839869819446395028) (lf 950363984912433172) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 974931) (lf 101166881374256) (lf 974931) (lf 974931)) (lf 134706483601589)) (node (node (lf 95119098552453) (lf 9297996769550045495326) (lf 95119098552453) (lf 95119098552453)) (node (lf 138001528610987) (lf 14161674320) (lf 138001528610987) (lf 138001528610987)) (lf 14832804045) (lf 17114833137))) (node (node (node (lf 13221568645) (lf 3440961) (lf 13221568645) (lf 13221568645)) (node (lf 128655344107691) (lf 9371954895824997842998) (lf 128655344107691) (lf 128655344107691)) (node (lf 1646665) (lf 9002812825677532119052) (lf 1646665) (lf 1646665)) (lf 132506789388457)) (node (node (lf 5301854223) (lf 3473791) (lf 5301854223) (lf 5301854223)) (node (lf 132504104607917) (lf 1004407179635572744) (lf 132504104607917) (lf 132504104607917)) (node (lf 8781650092566125297806) (lf 101166076067876) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1080995317913796814)) (node (node (lf 10268876937) (lf 138554572243056) (lf 10268876937) (lf 10268876937)) (node (lf 105015777091751) (lf 1062965521542905892) (lf 105015777091751) (lf 105015777091751)) (node (lf 2023623) (lf 8707908134668730171440) (lf 2023623) (lf 2023623)) (lf 16577880247)) (node (node (lf 100616656707719) (lf 131951999451166) (lf 100616656707719) (lf 100616656707719)) (node (lf 4362592287) (lf 1071972723750453328) (lf 4362592287) (lf 4362592287)) (lf 1585320401457348688) (lf 3227907))) (node (node (node (lf 10134610055) (lf 3375445) (lf 10134610055) (lf 10134610055)) (node (lf 97318390292621) (lf 112163071557696) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560262138234951729288) (lf 9002947933666353479692) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15906726059)) (node (node (lf 1220629) (lf 1294366) (lf 1220629) (lf 1220629)) (node (lf 133603213615283) (lf 14966423564) (lf 133603213615283) (lf 133603213615283)) (node (lf 132505178595533) (lf 7010555472807673069606) (lf 132505178595533) (lf 132505178595533)) (lf 13577312605488510795824)) (node (node (lf 12550660251) (lf 105563317338136) (lf 12550660251) (lf 12550660251)) (node (lf 31339772813337) (lf 14966669354) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564270233) (lf 8781587028970692018232) (lf 14564270233) (lf 14564270233)) (lf 17114816755)) (node (node (lf 57727649128487) (lf 112161460944936) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115691372703) (lf 6493992579054663139336) (lf 106115691372703) (lf 106115691372703)) (lf 1990891) (lf 3424537))) (node (node (node (lf 110512261111941) (lf 3514795) (lf 110512261111941) (lf 110512261111941)) (node (lf 3288686607) (lf 123158993305676) (lf 3288686607) (lf 3288686607)) (node (lf 59928551661581) (lf 90169885884436) (lf 59928551661581) (lf 59928551661581)) (lf 132507057873101)) (node (node (lf 117110136283269) (lf 1490998) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339638464533) (lf 1004393985898496014) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135043605) (lf 9002839863767970807850) (lf 64327135043605) (lf 64327135043605)) (lf 8892402629997261095088)) (node (node (lf 12953313433) (lf 8264898036627138740254) (lf 12953313433) (lf 12953313433)) (node (lf 106115288703145) (lf 1071972721602969648) (lf 106115288703145) (lf 106115288703145)) (node (lf 2056403) (lf 134156257230956) (lf 2056403) (lf 2056403)) (lf 1139548161054703836)) (node (node (lf 101716168335525) (lf 7527172396562072010796) (lf 101716168335525) (lf 101716168335525)) (node (lf 175926222979120) (lf 8560117987306438590472) (lf 175926222979120) (lf 175926222979120)) (lf 16443613413) (lf 3309861)))) (node (node (node (node (lf 872488965) (lf 3391797) (lf 872488965) (lf 872488965)) (node (lf 8560118005452542083208) (lf 139650057355316) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 954875284611965060) (lf 6494019602851450667020) (lf 954875284611965060) (lf 954875284611965060)) (lf 9076870068535266164902)) (node (node (lf 9887797121270128132100) (lf 3187075) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11142328850567661928462) (lf 1004379691844468744) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 100948774286038799349235726) (lf 6567788577942053109796) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1957999)) (node (node (lf 12282224791) (lf 1671244) (lf 12282224791) (lf 12282224791)) (node (lf 34638441930803) (lf 1062972117538930708) (lf 34638441930803) (lf 34638441930803)) (node (lf 103367511432038938879508502) (lf 107763951239216) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 134705544077493)) (node (node (lf 99517413499013) (lf 9371810767442782191646) (lf 99517413499013) (lf 99517413499013)) (node (lf 1126004372998078634) (lf 15839518828) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 794719) (lf 17114734785))) (node (node (node (lf 11074183301) (lf 3547567) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 7527136375461634375738) (lf 1417261) (lf 1417261)) (node (lf 99135754527523827993837576) (lf 8707691942095406694412) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 1080992019110461608)) (node (node (lf 113259295359110) (lf 92369177608216) (lf 113259295359110) (lf 113259295359110)) (node (lf 131954281685164) (lf 950337596096102412) (lf 131954281685164) (lf 131954281685164)) (node (lf 44535523156041) (lf 104464611000356) (lf 44535523156041) (lf 44535523156041)) (lf 1974385)) (node (node (lf 12416393353) (lf 86871619387416) (lf 12416393353) (lf 12416393353)) (node (lf 105015642841255) (lf 950356289538883622) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777753) (lf 8707691962986127622194) (lf 1777753) (lf 1777753)) (lf 1144050111280365750)) (node (node (lf 100066833784966) (lf 94569274638376) (lf 100066833784966) (lf 100066833784966)) (node (lf 34638576148511) (lf 1071984268823871592) (lf 34638576148511) (lf 34638576148511)) (lf 1843409) (lf 3318163))) (node (node (node (lf 13356032135) (lf 3539285) (lf 13356032135) (lf 13356032135)) (node (lf 130303739125901) (lf 123158187999296) (lf 130303739125901) (lf 130303739125901)) (node (lf 13893214411) (lf 91268994875406) (lf 13893214411) (lf 13893214411)) (lf 16846250155)) (node (node (lf 5704458261) (lf 131952670539816) (lf 5704458261) (lf 5704458261)) (node (lf 837769598330101906) (lf 1004410478438940684) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 123709085556937) (lf 107763280150566) (lf 123709085556937) (lf 123709085556937)) (lf 132507192107217)) (node (node (lf 156132396138508) (lf 9298077831044803428376) (lf 156132396138508) (lf 156132396138508)) (node (lf 35737953542185) (lf 1071979318270083114) (lf 35737953542185) (lf 35737953542185)) (node (lf 614427) (lf 127556100358206) (lf 614427) (lf 614427)) (lf 16846250171)) (node (node (lf 31339370061861) (lf 123156577386536) (lf 31339370061861) (lf 31339370061861)) (node (lf 140200551866551) (lf 6494001586253917896712) (lf 140200551866551) (lf 140200551866551)) (lf 7852597349) (lf 3490077))) (node (node (node (lf 900812293645844612) (lf 3178857) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7449485351) (lf 139651667968076) (lf 7449485351) (lf 7449485351)) (node (lf 130305886871693) (lf 93468420816916) (lf 130305886871693) (lf 130305886871693)) (lf 130307900154029)) (node (node (lf 7822230218758660702340) (lf 138550948364346) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11363716797751741530148) (lf 14161133582) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 121510599237781) (lf 127554758180906) (lf 121510599237781) (lf 121510599237781)) (lf 16443662515)) (node (node (lf 12886196376) (lf 94568603549726) (lf 12886196376) (lf 12886196376)) (node (lf 864792845495992488) (lf 1062965522482430002) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 2056347) (lf 8781713133058793504830) (lf 2056347) (lf 2056347)) (lf 14093884496544365527102)) (node (node (lf 97318121824393) (lf 7600977387255553949740) (lf 97318121824393) (lf 97318121824393)) (node (lf 1581247) (lf 127552476479496) (lf 1581247) (lf 1581247)) (lf 16443547813) (lf 3227943))))) (node (node (node (node (node (lf 90119) (lf 3326251) (lf 90119) (lf 90119)) (node (lf 101716705222821) (lf 123156845821996) (lf 101716705222821) (lf 101716705222821)) (node (lf 11953940561512800755716) (lf 6567707499954620760076) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 7047274535)) (node (node (lf 11476770955) (lf 3178861) (lf 11476770955) (lf 11476770955)) (node (lf 2886000655) (lf 123159530176596) (lf 2886000655) (lf 2886000655)) (node (lf 130306155323533) (lf 8707655917696434176020) (lf 130306155323533) (lf 130306155323533)) (lf 132507057627309)) (node (node (lf 3691192343) (lf 131954281152576) (lf 3691192343) (lf 3691192343)) (node (lf 101716973625493) (lf 1071979316391034894) (lf 101716973625493) (lf 101716973625493)) (node (lf 8117540287063797563540) (lf 9002947950159027896362) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 68727329415221)) (node (node (lf 1351717) (lf 7600878300367170224158) (lf 1351717) (lf 1351717)) (node (lf 11585104751532957909034) (lf 1062965522885083192) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8389369941) (lf 8781713142954398154832) (lf 8389369941) (lf 8389369941)) (lf 17114816703))) (node (node (node (lf 4630618117) (lf 3277113) (lf 4630618117) (lf 4630618117)) (node (lf 3959775243) (lf 9298023804341949300790) (lf 3959775243) (lf 3959775243)) (node (lf 13893181639) (lf 96766418878476) (lf 13893181639) (lf 13893181639)) (lf 13282128667113555558440)) (node (node (lf 918828891447050372) (lf 3441021) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7583703081) (lf 950356287525617672) (lf 7583703081) (lf 7583703081)) (node (lf 131405666967695) (lf 6789194542823244169252) (lf 131405666967695) (lf 131405666967695)) (lf 132507192090831)) (node (node (lf 10330428896601853558792) (lf 138552290541646) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 93696104730989123407855654) (lf 950360687451242532) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777815) (lf 134152230699056) (lf 1777815) (lf 1777815)) (lf 9298262528114529304756)) (node (node (lf 1026919682362613892) (lf 9371864810638310735902) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 35738356244535) (lf 1044957721847988286) (lf 35738356244535) (lf 35738356244535)) (lf 1827023) (lf 16175079617))) (node (node (node (lf 1006706695) (lf 3293509) (lf 1006706695) (lf 1006706695)) (node (lf 59926403964965) (lf 123157785346106) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035269) (lf 114358605185036) (lf 128107132035269) (lf 128107132035269)) (lf 7449976939)) (node (node (lf 3422773267) (lf 1245208) (lf 3422773267) (lf 3422773267)) (node (lf 11289920815357227335731) (lf 950350790235832332) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 53331750395977) (lf 134151425392676) (lf 53331750395977) (lf 53331750395977)) (lf 62129856913457)) (node (node (lf 253979) (lf 6863008534118911098904) (lf 253979) (lf 253979)) (node (lf 9076653869361651925142) (lf 950363986120392742) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288921) (lf 107764488110136) (lf 6510288921) (lf 6510288921)) (lf 8523833403)) (node (node (lf 1384489) (lf 7600896320263237877800) (lf 1384489) (lf 1384489)) (node (lf 4228309023) (lf 1099008066416705644) (lf 4228309023) (lf 4228309023)) (lf 942187) (lf 3293449))) (node (node (node (lf 9740205143286557491204) (lf 3539291) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 792728653582860428) (lf 139650862661696) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1053955576194228362) (lf 101164599672846) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 68727060930637)) (node (node (lf 83418980840614172431630340) (lf 102266661453876) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1482805) (lf 1062972117002059788) (lf 1482805) (lf 1482805)) (node (lf 1080987069898670280) (lf 8781587019075087368230) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 16175177961)) (node (node (lf 10551960982613777399830) (lf 131951596797976) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11511025036863824265240) (lf 14966718512) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1810635) (lf 127557308317776) (lf 1810635) (lf 1810635)) (lf 1711436586065690716)) (node (node (lf 57727112224777) (lf 139649252048936) (lf 57727112224777) (lf 57727112224777)) (node (lf 1144019871287656606) (lf 9002776794681489833992) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 7852564549) (lf 3473695)))) (node (node (node (node (lf 1138821) (lf 3211569) (lf 1138821) (lf 1138821)) (node (lf 128105521160357) (lf 102266661453876) (lf 128105521160357) (lf 128105521160357)) (node (lf 125907840344261) (lf 6493992581253686394892) (lf 125907840344261) (lf 125907840344261)) (lf 16577798375)) (node (node (lf 13624270987) (lf 3342701) (lf 13624270987) (lf 13624270987)) (node (lf 7449436175) (lf 131956428636256) (lf 7449436175) (lf 7449436175)) (node (lf 8707854109071898132676) (lf 7010591491709087449108) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139104127393965)) (node (node (lf 10268893331) (lf 123158724870216) (lf 10268893331) (lf 10268893331)) (node (lf 828761849185206420) (lf 950360686377500692) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 729171) (lf 97868346441776) (lf 729171) (lf 729171)) (lf 13724904574675183108148)) (node (node (lf 10773348927599102173188) (lf 7084387480700872769566) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 105015911276715) (lf 14966833214) (lf 105015911276715) (lf 105015911276715)) (lf 1024093) (lf 140204578824383))) (node (node (node (lf 9463472261) (lf 3350935) (lf 9463472261) (lf 9463472261)) (node (lf 129205167038635) (lf 116560447045686) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893165191) (lf 6789203536828359393292) (lf 13893165191) (lf 13893165191)) (lf 132506789404841)) (node (node (lf 1171471) (lf 3383707) (lf 1171471) (lf 1171471)) (node (lf 11216124835161333661736) (lf 14161084424) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 131405532684431) (lf 97867541135396) (lf 131405532684431) (lf 131405532684431)) (lf 140203773485263)) (node (node (lf 10330573028832560971784) (lf 1835104) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 93696104730988573316399126) (lf 950363985986175012) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827015) (lf 8560226095687728234544) (lf 1827015) (lf 1827015)) (lf 8523800679)) (node (node (lf 3691307015) (lf 123155906297886) (lf 3691307015) (lf 3691307015)) (node (lf 4362592311) (lf 1062972120760156228) (lf 4362592311) (lf 4362592311)) (lf 12986944728738600517712) (lf 139654084690112))) (node (node (node (lf 10134560903) (lf 3359055) (lf 10134560903) (lf 10134560903)) (node (lf 59926672416781) (lf 138550948364346) (lf 59926672416781) (lf 59926672416781)) (node (lf 8560262142083443769540) (lf 134149814779916) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16040960235)) (node (node (lf 12013723795) (lf 98966650126366) (lf 12013723795) (lf 12013723795)) (node (lf 100617462112403) (lf 1004399483322499084) (lf 100617462112403) (lf 100617462112403)) (node (lf 12396716473473078755400) (lf 93469628776486) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 62129722499121)) (node (node (lf 3959676955) (lf 9297996766251510611992) (lf 3959676955) (lf 3959676955)) (node (lf 1515577) (lf 1004399485335765034) (lf 1515577) (lf 1515577)) (node (lf 14564368537) (lf 130854232637496) (lf 14564368537) (lf 14564368537)) (lf 16980599027)) (node (node (lf 57727112241189) (lf 8265006128515753967656) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115691405495) (lf 7674476113383164837896) (lf 106115691405495) (lf 106115691405495)) (lf 1990885) (lf 3293461))) (node (node (node (lf 110511187370119) (lf 3440993) (lf 110511187370119) (lf 110511187370119)) (node (lf 1062946280693858444) (lf 113263388508236) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 59928820162629) (lf 129751902421006) (lf 59928820162629) (lf 59928820162629)) (lf 110016824881924623630630956)) (node (node (lf 99516071190661) (lf 138550545711156) (lf 99516071190661) (lf 99516071190661)) (node (lf 29140480991253) (lf 950340894765252622) (lf 29140480991253) (lf 29140480991253)) (node (lf 1990867) (lf 97867943788586) (lf 1990867) (lf 1990867)) (lf 16175145169)) (node (node (lf 12819095695) (lf 6715371534432717832222) (lf 12819095695) (lf 12819095695)) (node (lf 106115288719529) (lf 1044951123838697520) (lf 106115288719529) (lf 106115288719529)) (node (lf 2056415) (lf 129757942218856) (lf 2056415) (lf 2056415)) (lf 16980549869)) (node (node (lf 57728185999369) (lf 8855274919476792344620) (lf 57728185999369) (lf 57728185999369)) (node (lf 175926223028280) (lf 8707664918298619166728) (lf 175926223028280) (lf 175926223028280)) (lf 16443580645) (lf 3195173)))) (node (node (node (node (lf 1204363) (lf 3277107) (lf 1204363) (lf 1204363)) (node (lf 6789194545579406164104) (lf 9298167918430513791028) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 117111747289221) (lf 6494001588452941152268) (lf 117111747289221) (lf 117111747289221)) (lf 16040911015)) (node (node (lf 1155085) (lf 3178869) (lf 1155085) (lf 1155085)) (node (lf 7449600015) (lf 138554572243056) (lf 7449600015) (lf 7449600015)) (node (lf 8707854107422429315212) (lf 130851816718356) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9298240007368015970476)) (node (node (lf 10671546515) (lf 113263388508236) (lf 10671546515) (lf 10671546515)) (node (lf 1098977826827436180) (lf 950367283447365652) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 778263) (lf 8560118009296671146032) (lf 778263) (lf 778263)) (lf 139104664461525)) (node (node (lf 125905692598437) (lf 9371783745845017919518) (lf 125905692598437) (lf 125905692598437)) (node (lf 102816351084699) (lf 15570985064) (lf 102816351084699) (lf 102816351084699)) (lf 16980353237) (lf 17114833121))) (node (node (node (lf 10000375941) (lf 3473729) (lf 10000375941) (lf 10000375941)) (node (lf 128654404575370) (lf 131953610063926) (lf 128654404575370) (lf 128654404575370)) (node (lf 44535120437257) (lf 101164465455116) (lf 44535120437257) (lf 44535120437257)) (lf 128108474212521)) (node (node (lf 113810124955787) (lf 3506559) (lf 113810124955787) (lf 113810124955787)) (node (lf 132504104607913) (lf 1062972116733624328) (lf 132504104607913) (lf 132504104607913)) (node (lf 8781650092566125265038) (lf 7674674287159932289060) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1144046262788374734)) (node (node (lf 12416393365) (lf 2064508) (lf 12416393365) (lf 12416393365)) (node (lf 135802505339063) (lf 1071972720797663268) (lf 135802505339063) (lf 135802505339063)) (node (lf 1630359) (lf 8781695110963702595632) (lf 1630359) (lf 1630359)) (lf 17114783975)) (node (node (lf 127005875314855) (lf 138549069316126) (lf 127005875314855) (lf 127005875314855)) (node (lf 8523358271) (lf 1098994321514725456) (lf 8523358271) (lf 8523358271)) (lf 15101305041) (lf 3252619))) (node (node (node (lf 11208351879) (lf 3391829) (lf 11208351879) (lf 11208351879)) (node (lf 130304007577771) (lf 9371864829330008408128) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560262142083443769480) (lf 9003056020057410568204) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16846282987)) (node (node (lf 3556941843) (lf 138549069316126) (lf 3556941843) (lf 3556941843)) (node (lf 102816619585683) (lf 950363984375562252) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709085573321) (lf 8560081975002093977638) (lf 123709085573321) (lf 123709085573321)) (lf 13577312605488242360368)) (node (node (lf 12550627475) (lf 9298023787849274884120) (lf 12550627475) (lf 12550627475)) (node (lf 35737953558569) (lf 1004407181917274154) (lf 35737953558569) (lf 35737953558569)) (node (lf 1007709) (lf 8707908139066776682552) (lf 1007709) (lf 1007709)) (lf 17114816747)) (node (node (lf 31338833174537) (lf 8265069178910537269288) (lf 31338833174537) (lf 31338833174537)) (node (lf 140200686117047) (lf 6567779555349635563528) (lf 140200686117047) (lf 140200686117047)) (lf 133056612319460) (lf 3375389))) (node (node (node (lf 110512261243017) (lf 3539297) (lf 110512261243017) (lf 110512261243017)) (node (lf 7449485355) (lf 9298167931624653324364) (lf 7449485355) (lf 7449485355)) (node (lf 100344827939109294114947140) (lf 91269397528596) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 132507057873069)) (node (node (lf 810731505810817156) (lf 138550679928886) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 64325255864357) (lf 1004396184921784334) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632900) (lf 104465013653546) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7852679219)) (node (node (lf 15100797081) (lf 92369580261406) (lf 15100797081) (lf 15100797081)) (node (lf 106115288703129) (lf 1071979318672736304) (lf 106115288703129) (lf 106115288703129)) (node (lf 1728667) (lf 134156391448686) (lf 1728667) (lf 1728667)) (lf 2089087)) (node (node (lf 92919941079177) (lf 7600959372857044434988) (lf 92919941079177) (lf 92919941079177)) (node (lf 12953575609) (lf 8707691939896383438856) (lf 12953575609) (lf 12953575609)) (lf 15906676933) (lf 3326245)))) (node (node (node (node (lf 2483101701) (lf 3359031) (lf 2483101701) (lf 2483101701)) (node (lf 8560118009301034123400) (lf 8264979114614571089974) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1026932878649892996) (lf 93467883945996) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 1908841)) (node (node (lf 112711552835723) (lf 3219847) (lf 112711552835723) (lf 112711552835723)) (node (lf 1450033) (lf 1004380791356112904) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929465358) (lf 6789149506826970382372) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8523751535)) (node (node (lf 12282159239) (lf 138552156323916) (lf 12282159239) (lf 12282159239)) (node (lf 31339772796967) (lf 1071972719723921428) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777875) (lf 114361021104176) (lf 1777875) (lf 1777875)) (lf 1135041812513980628)) (node (node (lf 125906229502117) (lf 109961766567966) (lf 125906229502117) (lf 125906229502117)) (node (lf 1126004372998078618) (lf 15973638254) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 778319) (lf 17114603713))) (node (node (node (lf 13221666949) (lf 3178821) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131685) (lf 9298023806540972556346) (lf 26941055131685) (lf 26941055131685)) (node (lf 110514274869385) (lf 8781478918390379118604) (lf 110514274869385) (lf 110514274869385)) (lf 1049465172316979368)) (node (node (lf 113260302033034) (lf 94568200896536) (lf 113260302033034) (lf 113260302033034)) (node (lf 131954281685160) (lf 1004380791624548364) (lf 131954281685160) (lf 131954281685160)) (node (lf 53331750412365) (lf 107763145932836) (lf 53331750412365) (lf 53331750412365)) (lf 62129856946281)) (node (node (lf 14563877001) (lf 92369177608216) (lf 14563877001) (lf 14563877001)) (node (lf 135802505322675) (lf 1004399485067329574) (lf 135802505322675) (lf 135802505322675)) (node (lf 6510288981) (lf 104465550524466) (lf 6510288981) (lf 6510288981)) (lf 2056315)) (node (node (lf 126456052383911) (lf 98967321215016) (lf 126456052383911) (lf 126456052383911)) (node (lf 69823216705591) (lf 1071984269629177960) (lf 69823216705591) (lf 69823216705591)) (lf 843877) (lf 3350935))) (node (node (node (lf 1122313) (lf 3359063) (lf 1122313) (lf 1122313)) (node (lf 97318390243469) (lf 9298167925027583557696) (lf 97318390243469) (lf 97318390243469)) (node (lf 15772262603) (lf 93468018163726) (lf 15772262603) (lf 15772262603)) (lf 15772246187)) (node (node (lf 46732801155093) (lf 1376296) (lf 46732801155093) (lf 46732801155093)) (node (lf 1089973376620331187) (lf 1004417075508805644) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 132505178579145) (lf 130853024677926) (lf 132505178579145) (lf 132505178579145)) (lf 16175194345)) (node (node (lf 156136825372692) (lf 116558433779736) (lf 156136825372692) (lf 156136825372692)) (node (lf 35737953542169) (lf 950357389721616432) (lf 35737953542169) (lf 35737953542169)) (node (lf 1007643) (lf 129755123646526) (lf 1007643) (lf 1007643)) (lf 9372081034555501134010)) (node (node (lf 26940786647049) (lf 9298167911833444024360) (lf 26940786647049) (lf 26940786647049)) (node (lf 140200551866527) (lf 6567788562548890320904) (lf 140200551866527) (lf 140200551866527)) (lf 7047258149) (lf 3522845))) (node (node (node (lf 1006739467) (lf 3211625) (lf 1006739467) (lf 1006739467)) (node (lf 4228259855) (lf 123159127523406) (lf 4228259855) (lf 4228259855)) (node (lf 121510062301381) (lf 9002776801278559600660) (lf 121510062301381) (lf 121510062301381)) (lf 132507057823949)) (node (node (lf 954862087049461892) (lf 139650460008506) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716973740197) (lf 14966439950) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771093) (lf 129753781469226) (lf 134704738771093) (lf 134704738771093)) (lf 16577880243)) (node (node (lf 15033680024) (lf 8264952079822667284510) (lf 15033680024) (lf 15033680024)) (node (lf 864792845361676440) (lf 14161477688) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 9224371956932425629850) (lf 9003083072441500418116) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 14093884494345342271550)) (node (node (lf 128104984289447) (lf 8265060173910305767468) (lf 128104984289447) (lf 128104984289447)) (node (lf 1581241) (lf 129751499767816) (lf 1581241) (lf 1581241)) (lf 15369543845) (lf 3522857))))) (node (node (node (node (node (lf 155659) (lf 3359023) (lf 155659) (lf 155659)) (node (lf 97318121808009) (lf 131952938975276) (lf 97318121808009) (lf 97318121808009)) (node (lf 11953940565910847266820) (lf 6789068428839538032652) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 7449927719)) (node (node (lf 13624254603) (lf 3195245) (lf 13624254603) (lf 13624254603)) (node (lf 7449436199) (lf 131955623329876) (lf 7449436199) (lf 7449436199)) (node (lf 130306960629957) (lf 9002803822876323872788) (lf 130306960629957) (lf 130306960629957)) (lf 139104127590605)) (node (node (lf 2080563219) (lf 1572928) (lf 2080563219) (lf 2080563219)) (node (lf 134702591025317) (lf 950349691261059092) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834406036) (lf 9003074050948594499626) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 68727329300533)) (node (node (lf 10773132750418941878276) (lf 8264961087021922041886) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 11585104751532957909018) (lf 1071972722139840568) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 761941) (lf 9003083079038570184784) (lf 761941) (lf 761941)) (lf 17114783983))) (node (node (node (lf 2483200005) (lf 3359035) (lf 2483200005) (lf 2483200005)) (node (lf 7181131819) (lf 9371810780636921724982) (lf 7181131819) (lf 7181131819)) (node (lf 15503794375) (lf 7010555458514021908492) (lf 15503794375) (lf 15503794375)) (lf 13282160193960348811304)) (node (node (lf 112161729912970) (lf 3506557) (lf 112161729912970) (lf 112161729912970)) (node (lf 7583834161) (lf 1004399483054063624) (lf 7583834161) (lf 7583834161)) (node (lf 131405532717255) (lf 96768029491236) (lf 131405532717255) (lf 131405532717255)) (lf 140203907735783)) (node (node (lf 10330573011789929414664) (lf 1736788) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 93696104730989123407855638) (lf 1004403882979688484) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728711) (lf 8560145030894435418160) (lf 1728711) (lf 1728711)) (lf 1135041811574325428)) (node (node (lf 1026919682631049348) (lf 113260301500446) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 4362592315) (lf 1062972120357503038) (lf 4362592315) (lf 4362592315)) (lf 2089183) (lf 139654890127584))) (node (node (node (lf 2617319431) (lf 3342661) (lf 2617319431) (lf 2617319431)) (node (lf 59926403964941) (lf 9298167921729048674362) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912455598217) (lf 127552744914956) (lf 114912455598217) (lf 114912455598217)) (lf 7315742795)) (node (node (lf 10134659219) (lf 138548666662936) (lf 10134659219) (lf 10134659219)) (node (lf 11289920813158069854226) (lf 1004393985764278284) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 62127843418185) (lf 8560226089090658467876) (lf 62127843418185) (lf 62127843418185)) (lf 62129856716849)) (node (node (lf 221203) (lf 100065759117336) (lf 221203) (lf 221203)) (node (lf 9076626847213796245654) (lf 1004407181648838694) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973286937) (lf 114361557975096) (lf 5973286937) (lf 5973286937)) (lf 8255332411)) (node (node (lf 26940786663461) (lf 102265856147496) (lf 26940786663461) (lf 26940786663461)) (node (lf 8523341879) (lf 6493884492663606050824) (lf 8523341879) (lf 8523341879)) (lf 1594336947366314084) (lf 3326217))) (node (node (node (lf 9740205152082650513412) (lf 3318163) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1062946280693907620) (lf 123158724870216) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1679437) (lf 104463134605326) (lf 1679437) (lf 1679437)) (lf 68727060930605)) (node (node (lf 99516071190675) (lf 105565196386356) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339638579237) (lf 1071979316256817164) (lf 31339638579237) (lf 31339638579237)) (node (lf 1080987069898653896) (lf 9003074048749571244070) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 132507057856721)) (node (node (lf 10551960982613777399822) (lf 9298239960631389061144) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115288719541) (lf 1004407182319927344) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056413) (lf 129756331606096) (lf 2056413) (lf 2056413)) (lf 1711436585663037532)) (node (node (lf 31339370061833) (lf 9372080988917983051816) (lf 31339370061833) (lf 31339370061833)) (node (lf 1581121) (lf 6789194527430081380360) (lf 1581121) (lf 1581121)) (lf 7852564517) (lf 3490079)))) (node (node (node (node (lf 1204357) (lf 3162419) (lf 1204357) (lf 1204357)) (node (lf 128104447385737) (lf 105565196386356) (lf 128104447385737) (lf 128104447385737)) (node (lf 125908377215173) (lf 6789140486433576091660) (lf 125908377215173) (lf 125908377215173)) (lf 15638257863)) (node (node (lf 11476885643) (lf 3285391) (lf 11476885643) (lf 11476885643)) (node (lf 4228177935) (lf 9298240000213807661152) (lf 4228177935) (lf 4228177935)) (node (lf 8117504253868195217548) (lf 104463537258516) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 9298240007368016167116)) (node (node (lf 10671562903) (lf 131954818023496) (lf 10671562903) (lf 10671562903)) (node (lf 1098979476296319140) (lf 14161182740) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 974937) (lf 8707664940288851722288) (lf 974937) (lf 974937)) (lf 139104664576213)) (node (node (lf 10773348927599370608644) (lf 8264979101420431556638) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 138001528610995) (lf 14161576004) (lf 138001528610995) (lf 138001528610995)) (lf 15101305045) (lf 140204310388927))) (node (node (node (lf 10000343173) (lf 3375425) (lf 10000343173) (lf 10000343173)) (node (lf 129205167022219) (lf 123157516910646) (lf 129205167022219) (lf 129205167022219)) (node (lf 15503777927) (lf 97865930522636) (lf 15503777927) (lf 15503777927)) (lf 128108608430249)) (node (node (lf 2080497675) (lf 3408255) (lf 2080497675) (lf 2080497675)) (node (lf 106114751766697) (lf 14966390792) (lf 106114751766697) (lf 106114751766697)) (node (lf 8781650092566125297862) (lf 7674647265562168016932) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 140203773452495)) (node (node (lf 10268893333) (lf 138553498501216) (lf 10268893333) (lf 10268893333)) (node (lf 105015777091763) (lf 1044951123033391140) (lf 105015777091763) (lf 105015777091763)) (node (lf 2023647) (lf 8707800048277673082928) (lf 2023647) (lf 2023647)) (lf 8523800631)) (node (node (lf 6912663591) (lf 9298167906335885885470) (lf 6912663591) (lf 6912663591)) (node (lf 35738356211743) (lf 1044951125986181200) (lf 35738356211743) (lf 35738356211743)) (lf 12986944728738600517712) (lf 138554573062336))) (node (node (node (lf 11208302727) (lf 3457359) (lf 11208302727) (lf 11208302727)) (node (lf 59926403915789) (lf 139650460008506) (lf 59926403915789) (lf 59926403915789)) (node (lf 7969930299079227113608) (lf 8707800028486463782924) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16846266603)) (node (node (lf 12013756563) (lf 100066161770526) (lf 12013756563) (lf 12013756563)) (node (lf 133602945179827) (lf 950360685840629772) (lf 133602945179827) (lf 133602945179827)) (node (lf 114912858317001) (lf 6789194543922755797030) (lf 114912858317001) (lf 114912858317001)) (lf 62129454063665)) (node (node (lf 10671579283) (lf 9371783742546483036184) (lf 10671579283) (lf 10671579283)) (node (lf 35737953558581) (lf 1004403883382341674) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101272265) (lf 134152767569976) (lf 15101272265) (lf 15101272265)) (lf 16980599019)) (node (node (lf 31339370061863) (lf 105564391079976) (lf 31339370061863) (lf 31339370061863)) (node (lf 106115691405471) (lf 9002641686692668473352) (lf 106115691405471) (lf 106115691405471)) (lf 1925351) (lf 3375385))) (node (node (node (lf 110512261111943) (lf 3473761) (lf 110512261111943) (lf 110512261111943)) (node (lf 3288686631) (lf 116561923440716) (lf 3288686631) (lf 3288686631)) (node (lf 44535388872717) (lf 130851414065166) (lf 44535388872717) (lf 44535388872717)) (lf 110016382146554406048989228)) (node (node (lf 117108257235077) (lf 139650057355316) (lf 117108257235077) (lf 117108257235077)) (node (lf 64324987412517) (lf 950349690858405902) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728659) (lf 9002812842170206535722) (lf 1728659) (lf 1728659)) (lf 16175145137)) (node (node (lf 105014032031887) (lf 6862945487022662680606) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115288719513) (lf 1044957720908464176) (lf 106115288719513) (lf 106115288719513)) (node (lf 1826971) (lf 130857453863016) (lf 1826971) (lf 1826971)) (lf 16980549853)) (node (node (lf 89464347826477860678582280) (lf 102266124582956) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 175926223028272) (lf 101164197019656) (lf 175926223028272) (lf 175926223028272)) (lf 15638241477) (lf 3227941)))) (node (node (node (node (lf 80273610948740) (lf 3309875) (lf 80273610948740) (lf 80273610948740)) (node (lf 8560118009301034123428) (lf 131953475846196) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 125908377182341) (lf 8707610877302113878028) (lf 125908377182341) (lf 125908377182341)) (lf 16577781927)) (node (node (lf 5167489029) (lf 3252619) (lf 5167489029) (lf 5167489029)) (node (lf 11142328842870677880846) (lf 9372081028500401651824) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 8707854109071898083468) (lf 134150351650836) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 9298226494919463764140)) (node (node (lf 12282159251) (lf 123158993305676) (lf 12282159251) (lf 12282159251)) (node (lf 1098979476296204436) (lf 1044951121959649300) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 974919) (lf 9002839867066505691184) (lf 974919) (lf 974919)) (lf 139104664461493)) (node (node (lf 99517145063557) (lf 105563719991326) (lf 99517145063557) (lf 99517145063557)) (node (lf 138001260109995) (lf 15571083368) (lf 138001260109995) (lf 138001260109995)) (lf 16980353229) (lf 17114833089))) (node (node (node (lf 11074117765) (lf 3506497) (lf 11074117765) (lf 11074117765)) (node (lf 1053944578930204810) (lf 138550679928886) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 57729259970569) (lf 7674674273965792755724) (lf 57729259970569) (lf 57729259970569)) (lf 132506789159081)) (node (node (lf 113810124955783) (lf 3539327) (lf 113810124955783) (lf 113810124955783)) (node (lf 105564995944616) (lf 1071972718918615048) (lf 105564995944616) (lf 105564995944616)) (node (lf 8781650092016033906830) (lf 8560118002699601379364) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1144046262788341966)) (node (node (lf 14563877013) (lf 2080894) (lf 14563877013) (lf 14563877013)) (node (lf 101717107859607) (lf 1071979317867429924) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023575) (lf 8781713125362212110384) (lf 2023575) (lf 2023575)) (lf 17114783927)) (node (node (lf 127004935774343) (lf 139648580960286) (lf 127004935774343) (lf 127004935774343)) (node (lf 69823350956063) (lf 1062977069569114216) (lf 69823350956063) (lf 69823350956063)) (lf 1843421) (lf 3285391))) (node (node (node (lf 13355835527) (lf 3424597) (lf 13355835527) (lf 13355835527)) (node (lf 95119232770189) (lf 116561118134336) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560262142083443753096) (lf 9003083041655174840332) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16040943819)) (node (node (lf 5704425491) (lf 139648580960286) (lf 5704425491) (lf 5704425491)) (node (lf 133603213631667) (lf 1004407179904008204) (lf 133603213631667) (lf 133603213631667)) (node (lf 132505178595529) (lf 8560118003799113007142) (lf 132505178595529) (lf 132505178595529)) (lf 132507192107241)) (node (node (lf 12550627467) (lf 109961363914776) (lf 12550627467) (lf 12550627467)) (node (lf 35737953558553) (lf 1044957720505810986) (lf 35737953558553) (lf 35737953558553)) (node (lf 761883) (lf 8781713129760258621496) (lf 761883) (lf 761883)) (lf 17114816699)) (node (node (lf 57728185999399) (lf 9371873823335123632168) (lf 57728185999399) (lf 57728185999399)) (node (lf 140200686117023) (lf 90169080578056) (lf 140200686117023) (lf 140200686117023)) (lf 1876069) (lf 3391773))) (node (node (node (lf 756688309476966532) (lf 3162467) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 4228259879) (lf 131955086458956) (lf 4228259879) (lf 4228259879)) (node (lf 130306155323595) (lf 6567806583544469602324) (lf 130306155323595) (lf 130306155323595)) (lf 139104127639757)) (node (node (lf 954846693886673028) (lf 139650191573046) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 64325255864341) (lf 1004399483456716814) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762089264516544363790356) (lf 107763548586026) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16577896691)) (node (node (lf 15101075615) (lf 9297915704756752678942) (lf 15101075615) (lf 15101075615)) (node (lf 101716973658265) (lf 1098994319367241776) (lf 101716973658265) (lf 101716973658265)) (node (lf 2056395) (lf 8707908142365311565886) (lf 2056395) (lf 2056395)) (lf 14093884496544902529118)) (node (node (lf 128104447402149) (lf 8265042159511796252716) (lf 128104447402149) (lf 128104447402149)) (node (lf 12953575601) (lf 104462731952136) (lf 12953575601) (lf 12953575601)) (lf 15906676901) (lf 3162407)))) (node (node (node (node (lf 4630585349) (lf 3424567) (lf 4630585349) (lf 4630585349)) (node (lf 8560118009301034107016) (lf 102266795671606) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1026937276696404100) (lf 9002776796880513089548) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 62129453998121)) (node (node (lf 112711552835717) (lf 3375485) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362477613) (lf 950340894362599432) (lf 4362477613) (lf 4362477613)) (node (lf 100949364644900102929432590) (lf 7674593222366639472676) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 7584211023)) (node (node (lf 6715326495144419672198) (lf 123159127523406) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638441930791) (lf 1004393987374891044) (lf 34638441930791) (lf 34638441930791)) (node (lf 1827033) (lf 127555160834096) (lf 1827033) (lf 1827033)) (lf 1135041812513980596)) (node (node (lf 810742502202318980) (lf 9371846796239801221150) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1126004372998013082) (lf 15973736558) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1040479) (lf 16980517089))) (node (node (node (lf 13221798021) (lf 3195205) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131661) (lf 9371810782835944980538) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107132035271) (lf 9002839847275296391180) (lf 128107132035271) (lf 128107132035271)) (lf 1080992019110232232)) (node (node (lf 113260302033030) (lf 102264782405656) (lf 113260302033030) (lf 113260302033030)) (node (lf 1466419) (lf 950340894631034892) (lf 1466419) (lf 1466419)) (node (lf 62127843434573) (lf 114360215797796) (lf 62127843434573) (lf 62127843434573)) (lf 62129856946257)) (node (node (lf 14564139161) (lf 9297915701458217795608) (lf 14564139161) (lf 14564139161)) (node (lf 135801968418983) (lf 1004403883113906214) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973385289) (lf 130853829984306) (lf 5973385289) (lf 5973385289)) (lf 8523849851)) (node (node (lf 126455112851590) (lf 8264961092519480180776) (lf 126455112851590) (lf 126455112851590)) (node (lf 4228341791) (lf 1099005866588143720) (lf 4228341791) (lf 4228341791)) (lf 876645) (lf 3178761))) (node (node (node (lf 40133852209159) (lf 3359067) (lf 40133852209159) (lf 40133852209159)) (node (lf 130304007577765) (lf 131954281152576) (lf 130304007577765) (lf 130304007577765)) (node (lf 13758980235) (lf 96766553096206) (lf 13758980235) (lf 13758980235)) (lf 9224444023324234301610)) (node (node (lf 3556941829) (lf 109962706092076) (lf 3556941829) (lf 3556941829)) (node (lf 1089971177462849682) (lf 1044951121422778380) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 132506252353741) (lf 134151559610406) (lf 132506252353741) (lf 132506252353741)) (lf 132507192074449)) (node (node (lf 156136825372684) (lf 9298113859841822457880) (lf 156136825372684) (lf 156136825372684)) (node (lf 31339638497305) (lf 950360688256548912) (lf 31339638497305) (lf 31339638497305)) (node (lf 104576584825608356753915930) (lf 130854635290686) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2072701)) (node (node (lf 57727649128485) (lf 9371954888128416448552) (lf 57727649128485) (lf 57727649128485)) (node (lf 140200551833759) (lf 6789149491433807593480) (lf 140200551833759) (lf 140200551833759)) (lf 7852630117) (lf 3359007))) (node (node (node (lf 2885787659) (lf 3260777) (lf 2885787659) (lf 2885787659)) (node (lf 7449600049) (lf 9371954909019137376334) (lf 7449600049) (lf 7449600049)) (node (lf 130306155323589) (lf 6567833605142233874452) (lf 130306155323589) (lf 130306155323589)) (lf 132507057823917)) (node (node (lf 954862087250813060) (lf 109964048269376) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 99517816152213) (lf 950363984509779982) (lf 99517816152213) (lf 99517816152213)) (node (lf 134705007206549) (lf 130853293113386) (lf 134705007206549) (lf 134705007206549)) (lf 16846315699)) (node (node (lf 123158188507288) (lf 98966650126366) (lf 123158188507288) (lf 123158188507288)) (node (lf 1531963) (lf 14966784056) (lf 1531963) (lf 1531963)) (node (lf 6510321749) (lf 8707908152260916215888) (lf 6510321749) (lf 6510321749)) (lf 115457101795695841518534718)) (node (node (lf 101716168335497) (lf 8265069181109560524844) (lf 101716168335497) (lf 101716168335497)) (node (lf 1581233) (lf 8560226073697495678984) (lf 1581233) (lf 1581233)) (lf 9003074085041038983332) (lf 3162411))))))
set_option maxRecDepth 524288 in
private def p24441 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3bb616583469dd713b42be4ee581b20572742c5f1034139ae0a2873f078605747358e849db3057473588aa9d831cfc76c8d949d3b160c74e48718e8a3b923efc82f106e22b443987df10e23b040b24ee9876e167c34e82a707de20bc45687df1156059428c877c9c7f13ac71f4ee58756167c7724ee79d3a040c43a81650fd320ec3f44ee590d221c44568873104e22ac41b83890ef63b8e13a83ee9dc3226440f4edf8b06151474e81291dbb21b476dc8990fa53b6641f8e9e9cf739ec0b24e9987623a647524e779cee22aa75aceb50fbd3b5e3aa87530ba93ab627687530e011f9e3f38ead07dd3b561468d229da7169c3ab83dd0f213b4627585930a0d3b3e27585069d9b102c2814ecb8bd61a42764c4eb0a053b1e439887085b7032c16d4ec582960572761c7d70fa139be0a281031cde0592760c5110b613afe15383f09d7b036c741c4e91d053aee16583989d731d043b14eb7858234f2353c2cb07391a8e35186a70ba93ace2cf8eb29d6b22b44344e858b3e3a12759c5b110d222b4742c7df11563a12743c58d1d0d3a262a084e91d11208641d88209d63365c757c3ed10e23ab643988369d5721a4754c8ad11553a9e16583449d4b167c39783b10ef13a8e0718e8c9d4321a46cb4e9f8b3e1cbc1e487789d0f0edc7434e9d8a8a16c274dc7791d3322ac456882f07d93a5e34e877a9d2b05343a085a102160b041dd83871052228c3f081649d270a9c1f74e91884a1152450c8a311413a3e2d083a9029a0592452c8a509f2215e44c88569d1b161c274853d09f236d66da8d969d17167c39f8e730ef2228445188ae9d1313e4094885590aa228c3e84e878b3e1cfc73988a111461f844578e8582ca14643bc4e8389f2215c44c87d902b936c66d888a09d031c0c3b14e7f90e61f9a3ebc8a30fad39f61d78d9b1cf70fb473cc7df1cef22b44174e7582261cdc1a24e738e7e1d8a738c1451b3639be0ae8e6d8fbe39ae45687d49cd300ac0c54e678b26102c2824e65810a3782731c6190c2e14e2730c6590d610ce61bd83391c7b14e430c8e3c9cbf174c06782e09cbb013c0df4e5b806a02a272cc0850141395e40787ea9cab17e428087269ca717ac31d4e518bda18ea727c2c30006063a726c653010a096c11b4e4b8c22387a055c08f0af9029e053800d015537ce30a86591be6070a724c65304651bf630686fd067a1e2439d4e478bf21c7a722c64d04d507f630881fd1119390e04684a90172014c29c4e418dc60fe415e4e3f8b1e141a71ec05b037d38ee0458234881311cc2044e398df60b7a422c867108911ee23d848b0af938de0658e35806a03d2719c253046d38a635e8e289c6310a400b4e2f89e6101a716c5cf0ba6070c00982e29c57004400a81c30ba20b8a714c6450cd9389e2a585389c4b00f428080fc9b7700f46dd4e238c9a1a42710c15702aa005a70fc055038538763c686b08f631ec40044e1b80aa08d42e781c29c3305541ce4e098c161b747044e178bee1a4270ac4890841384e24384790af9203e44d880e9c23184431d4e0f80b614e2446c055037d1ef63de888c8fef226c3fb4ddf80fe11cc6ef82289c1b00fc2fe81a4910b182c31d47fb910a19ba3dac7b50ff5382e02b84ad0c2610c2704c78b0d61381e34786518c9e19442be4e058baa005c0dc85d5002e1ce4701c11d069138062fd86fb034e003c16f4dff8df61c7a6fec1f11bfa068c6fac5c90b9637d26fec00b001a06fc2e782349bf7194c11a481581860b0a3dbc7b7102937e6407889b10451f3601f85fd08391eee01f85fd083d039607287bb0f991ffe44d87fe9bef194c3494811913a20426fac1bf1be7004411a44978a4a0d22248c4970aca12426f8c55308a91f2e43387ca9083225c4204def8df60b826f6c03f0bfa068a6f5c8890fdf225c3f74de98bc6009c0c74de78cba024411b4de58bf61bec170800f034d378e0458de18cb208d26efc66f0ffe226c442469985b60b7400785cd034d1a5634a85cb0d31377645687de9bb7182c6d040bf8bde18e205ec0bd002202fa6ecc6fb06021c8a6ebc8eb124e1c2449a49f99376187c4fc4dd5843a08542f886389ba718e410485eb04d53746048857c9b9f1bec2f6871c9b9b02342be4dcb8ca608e26e4c6150c9a1ae26e3c5f9083d1906376863f8c82172431f4dc58de20af26e1c5a309d6152429c4dc1814616440c04ad78cb21aca56acad515ae14e26dfc65b046936f63ad87590ba9115e0a7817102a2005a228c4570a4211426ddc5010bf210826dcc6570caa15f26dbc553028136d6435862991462152313c6290b7a189a6d9c7d71b63228c4354daf88c612da6d6c5a70a721e042be4dab86ee03c40a045158a3214543bc4da98b4a109422d84cf0961369e3a887729b4b116c2464da38eae1bfc1704bdb97b62f9c0eb8bea8d6f196411c46b58d6e173c35a48518ef220fe3f38873116913360a58386873710d420284cd107e22744284399873615ec1cc414f822a053c0b84da18bda18e26cfc6770d0e17526cdc5a1028a366a344c6790d1217526cec34f074a0b041934d9b875e36526b6c6c30d7e35b26ccc3770281365e2cd853d0afe16c24a1c9431b2e288c1a98a0e9287254c4a3834f1285365e1ae83571415365608581649b27020c043857c9b2300ec0d34d8f81960b7a6c6c0350145) (q (ReplayFast.packedGroup 6 0xe72357c8470fe91ab635786ad0ba93f2e2fa841c9b2b05146ca4fc9828a05927e3c4310a713f1638480e3192d3f0e61b82f518253f066ee81669f7f17b46d08fbd8ba21c7a7ddcec70b613ee637c871e9f6f02040504fb58eae1e427d9c425095d3ec64358faf8fae22847b74fad828a05727b9cf7309f13eae20f85f5092536962698da48ff7171c3fd470185ae1c027d4c5210a6a05027d3c72f1ee13e962fe84209b9f0c346e78316909f213c4374fa39b3e1dca7d0c197002d3d9e1dd814d1ecd3e7e21284e29f3b19343494f9b809e085a7ccc03908393a0e74184f881bb161406e870909f13e5e0da87390c353e562dd81829f271cdc1ef87908e9f1d3c2be40a5890a0292798c7031e61224e246808111253e4601a80a09f1f11742ea4f8d8e660b3c3804f8b8ab21dda74fcddd1d523a7c6ca4f8988c21a942574f8782a60b2c756839d07321d6c71d4f8582a605c27c1c02f00f13e0600a80f49eff174438e4f438e063d0a7becdb9095611927bdc4730da53de622f848e9eef14940b84f758be61a4244ec11d1139058e081814502c53dce314886b0b6116be27b862910d616ba08ac115002d3dc639f87789edf3ca43b14f6d8bf21072393c45b095d1c8639385cd0e413dae30a81c29e571ee44314ee58d3a1df275ec58d1d713a0e42a81269c0706cc7014e6f807e17f40d3449988b21262735c2cb068139a601e841c8f931f2404d4e298d3a0f1c3be482380fa1ec4411447788ee15f23e4c0090f91377e0698ed09ba700bc01985049b570474456c0510a71228e01d8508913b045c00b489b9ba618fa281c4eb0a05225e2f08dde911f161c74148878b1a39aa2d0c5a11cdd220e2c38ebc8fbf166c3ef44578b52115a43cc72f1e5521de2c68ee490e717a473448678b1a39ca41dc5d91c5110262f084088b3b15346d541678b42059a24dc59d093513e627484f889eb13a427a45b38b3616ca3bcc59f0ef1058e2d0816282d316840b4477b8b3e1dea3bbc59f0eed1dfe2cf877e893f167424f44998b3a126224ec59d09391ff641d87fc8fb721cc3ed484990e62122004c89700111f0e44b87c28fdb22743f64865913a221a3d9c8a30f65212e451884a9037228c40d485f915a217a413c8ad104d201e4568806905b20b44414847905a211a3e2c8670f89209644788248b8f226c2e347b191361ec22e3c8770b8d218e43c85c68abf21942af486190c6157a42fc85f0abd1ece430855e80131ecc0044f698c0a06c22d6c59b0b593d9e08581658b4205922d7c59b0b5d3b362a585931d991df62cf877c9e4b16547924dd98bf637626f2c3011bc938061808e009e2f185456b4daf8b4a36ba380c4ed0e01034627780d08a1713ac285450589d61412284c4eb0a1112c62d284b08967169425944af8b4a12ba25ac5a5096912de2d284b68f23169c3c84ead87b23c5a6fec7311d5918761288dfc829f16a40a741718b5205c221dc61d08753d9621385389ec7116c2494f61805a01da7afc5d10c753c9627587151e493d762d284250a713d6e1e383429eb30bdc17c8cb29eaf0f6408d83449eab13cc5bb48a58e12229276fc59b06b23b7a7a9c58d1d893d3e3848f4e9ea3051476048a589d21634452485990b2229a452c76301c6229274ec59b1d393d3e2c68e828b63166c2d84f4d828a3bf27a5c5790cbd3d262d0810302c93d1e2c380db1d893d161d383ee9e87034c7674edd905e0fba3a7c74f0e9a175244cc5690af61dca092cedd02491f4e3e9889910660fb27a0c8751d8a1f7641d87dc897712ec4fe48ab915a167c45587789027225c4094e978e8a0f042cf8e969e7f160c3a28f2382960f0c759ceb30a22143c4284ef58a9a3bd278ac7450b3e3c5227bc4e909ed140e2818ecd081e1a4a744c0db1d11207e3eb88308fc71f8c44c881f1e453a0e0718e829e7b038c0ae4f2f861e3cbc1884f3b85e205723dcc00910ce1ee2790c3db1e413ce62c181451dcf16847734ef58e323bd279bc35b07d93cd60ab8de09e6717ac2ea450789d616542834d958b420f246ca4f3189d2034c27c4f2f8076068a77ec5a11df921664398858909b22b44264f2d8ea21a9a096c02d01410496096851102493cae1e38f229e5315742aa815c9e4f04a476d88329d9b13ac7664e6789d6399a449c0390141224644988909dbf041476f4f2185963c82792c40f0a053bee39b8efb1da53bfe2a08efe9deb13ac2ca8ef497b733540f68bda9e4706ac19548099126202273dc5a11cf53c861b58e749e3f13ac77a4e798752040c1f68e791d1d3c7645088309e37163406c8ee51d8604a277dc75707b6054c77d8f1690a3167c4284e9b8b3e3a6a78cc0f301d6005a78bc5a90236054c0b84f1587821de2789c14b1dc93c4629a853306893c3e2ca87729d57116c2be43438b36160439f8eaa86830d0429b83429e1b1f6c43988a690a321440b24f0b8ace15a41ce4f099cf20fc2783ce7707dd3c16018830c9e070f6c7534829914620a242ec4e9080613d240ec8ad1039146e456885d0a353c0639887350ba93a7e2ae8e9e8a0f15342834839907620e2427c893109d3bfe06d81289d8316841e48ec09dfb0f146ca4eab8ef23aac2d84efb9bc60e7a77cc3a507d93bde16084cc9deb03c42834ef38b3e0f2c74b4ef185960c42777c2f7024d16b62a184cb0b59) (ReplayFast.packedGroup 6 0x956013828113162bf2024c5dd0d8a180c8168188804f2b0c84f823b05ca14b429785a70b4614c42d4851f04c22d9401387eb0fea1fdc3de898504aa094c5728ad50bc60124563909b15ce19141fc83e506760ccc186830f0f5a2b942b585610d761bc43378add092611b46dd8ada8093094c2d285a70b52262c55e804905262b9c85386b515c20acc7b4831907c9262e2d285a9017926165b282610b4a16a44c28b5521562eac14680bd160126161fc85a70b522bc41f24983809e005a130d09f0ade15b41d18261073e0e74165898d0b4e16a44c183c7078a0eb44bc899b06e62d8418f8b3d16de426c57b829516e9260e2d285a70b5226544b6898513161a841da8b751306429c84d8373042d26562d285a70b520f2c51580b3214126362d3825504a626344ca83cb0766270c7fc8a26932b26342d385a912da262c7fc83b5130526362d385a9078e0f141d68ac112f1098684f8261156a095412985a7159226344ca89cb07663fe451f49958796263656485a70b5226544b783b51ff22632564c3c10b4e0efc2d48979074e2b067fc899a956b098456680850d6e2dd441dc291167a2dbc14a8af684c3427c2d285a704c2099c5a6828b212e2dd2130cac305ca2c8401387f50f7a0984145823b0b4e168c55a8b5710761d7c3d582b30f4d2ad61488295167207f457a426185162b241308b58804f08ec43981870312007401385dd0bce178c5dc8ab504c22b6c54d8ac1213a2baa55acab516362f145d6909d8a021122590c5a50b4e42745904bb99772098457050ab8b4a169c84ec6e30d692c862d285a916b60a2405e8b048daf16942d386d70d692bc684e83e29587427c5618b210b4a16a485480bd15e20ffc1398b22a153168c2d48180966f19ec2ea4ac3a13e2b0c1298b2321522dbc578909b05022cda84dc5a50b4e426a854c2530b4a16a485480bd15e142a658f82791645426e32c909aa14f16942d386590c161ae2852c3670691428e04586b6a14302f457b509d8ade15b484e509f8322237284ec2cb0741426e30a86b8a13309e459c50978db21ad284ac6151119424e011818696df16942d48b6e970716942d4827104fa2d6c5828b6f811601540604325864a2e0c5b081df164d2cc61798cc4864b0c945b781e316450c960ed81e916610c8e19285190645424600e818aa11f17dc12c90790f421a5a846c5e3210e422e6f5866ea113180c2ee902d210f008c0c550858f9a1074019821e89371a843bd44238846130424d50838d3e130c24e46a98d5210ac25750818b26116c269867d082612323a7c5970e9d112622485ef0066107a83fc05520853abe2c18eaf0b6141f66128ca7049e348283dc2330472021413650798ca617dc12c86928153095c01b80a8a0ef16542cb8420a0eb17ec1838722a0e733ec660823d1a3d41c66608c470492347a4fcc9f9140d34ee18b80cb05c5090e1218d3b183a09146084d3b848e34ea121cc491986090c67e506f801a005407b506d8016004c07b506b82d6022405c506983321c5c1875067826601da832cd191976092c6ae5063806241862fb81a2a0bf0004114505d8bf6068265fccbf188a092468e4d3b849e328a655c037033d30b611e8241047e32ac69d8e731859416e6c98f90a0b31964119505780d6005a82acfe71e25414e5098a45058228ba828c01501f9413e6c9902f014141362fb81a09c3f00d407e41618c2a387a0adc15b0aae058278dc6371e3502de3cd88ee816b02dc05a8016a09700e404080a2a093021405150478076142a822c03b007e1412821c1c30e6a18543c84fe39fc616c2820c5f30e3d40fe76490371d9d40f60a9817ca0771c7c2fc8504a0733b3c76480cb206f00f407a4fdf8ace15a41cf4d9587923f7c6ca50359cc6070a819c14f206605c422b8579085a12c2819c535023212c4818c463002d399e2a58e66a05f00d401c85049ce700dc739502d8c4640ae41687f4a05317e42ea5027879e054c1ce50258a4a14d422950238ba61c8a810c72f0685407e3848e8c9ee715fc7b9501d8d5e1012440c7c51101406e4358e9ca03300b40514459897a116424e50178ea20e7280ac15505bd404e37f82de822b046408a4e898b0e04147444f49828a3d22808c6650e821d92807c5d30d2540363358764a0171a0c1365005a00a40348058ce8a01b08f41248c1ca017090c6125005994e40146515009847a092c67e5007848a3482802c23f1821400e01d90018bf6069a7ffcfff143e0f0451c4fff878a0ee41e3899488971cbc4a3443f889610fc29c460f8c1e183429c4e738bee098c0d34129820a04a242cc8591ce536fe1ce8dbf07313ff600682349ff7096c6fd4ff9855e09b27fbc22d0ba9208641088b69feb052c2c6815e9e37109426b845486a70d4c78d4fe581b23f927f9c3cd05963c2a7f8cedb1dfd03fe3ed882a81f303fc00780f89fdf18440e14ee59b2a39fc45a83c90e5e3b927f6c03701413fae04580169c37022c70d4f8787a63e1a79ac2cb0eae3f3c39b83991e6a1e4270bc6531c2d3fa67a98fe79b663a727f2c35302513f8e74f88689fc317ec38e4fdf907e1df27adc72f1eb53f763848eb89fb7182c2f685d49fb319747ebc09104693a9e2928523079a3a9a796c1531e593f5601b81a68c6b18bc31a85d49fa717cc7e8c64d0ba93f3e1658fcd8eae))) (q (ReplayFast.packedGroup 6 0x1a3a78ec5230a4a0d12781c6f90eb93b9e214806f08a53ace2e585d30e3d3a9e02580769d0f172c2e9871c9caf355465c81e517e938ce1a08349022e0b825bfc21716fe087a714cdc91755389e28f857c9c2b1bec5c84dd18be617d42854dc98b9a174c3474dbb885211526a3c5f7034d2f167dd88a6977b08ac1cf4bb98bf606925d6c3cb077e29225d5c5f30e392e9e38182bf06212e962d2842515e52e6e5cd821e974736c475c46758cea175224bc523092d2e7e555819117373e6c03c4b9788a63e7c2284b918bf61c7a5c4c4b3096e10942734b838b4e1d5c6e8839e96ff013c0e14b759f721c7c16b839c96df172c811490f898a243a111c2230711140e2a5850296cf3c741f74b618016003405c4b5b8e7210ac6e14b598cca1d825abc5bb1a8d2d561b4819104292d3e11b85cb034d043616880d1821a034248fcd1b1a4a13cc641442188aa113c2f78420897f132425f891e969b20a41c34b47862e0c3437d82e296871cdc39882de8093077c0244b3f849e423259ec58920212ce60828fe495570dcc5554b318bda2212595c02f20cd2c9e3978e289647194c8474b2185ee2cc258fc23d200d2c6e1ed8fce9623160c7d64b05828a3a1a1c2c5f9070902a604280a89607022c1184b0186ce3a9a2d7c3d91e5903762a080dc88130094204457f8a7a15fc2d748838a92220a57ec30b20052be62a58f2495ef0afc1c5822104d12b361c3882b105239fc4578acc95eb1f9c0b344b5896a12cc2169030954f0b2c0cc8197154d2bce2758e2695e315f40468f7c95d71cdc7814ae7822601d42ce443d80a210f42184a9b95360c5a452cf4f0aba2292572cd5907d2351a570cd4b1ae60bd46614add8a92163c7644adb9afe34b43608d8095ab081c0d14acd829a2b261e18779158f14640b24ac3872215f2560d07b04cd2ace39b8ab2957b154c2274ab984123cba55ac20912e12ace0898538955f046c1a44aab83220abc10f4245849609141278d1319e230d40428e32954f0d040d981b51c4236f41ce4aa383220c3a441c58f0a090e16280841e87070e142ae83828ecf150444147618ec215543b34a3f804e28fc47142ad828a0ab2550c5550aba3b9a54ec3170be62a6e18686fb0e3928fe51f8995119602147fd898c932b2d944ca8b52952f00e42fa8e1495032c445d184f3172128fe1ff90a894570bfc1ce4a27846208cc006898493af08d41d049d5810a3fea4e5c65f0ba9271672b82c8938708d41cf499ba05618824cac23d165526365cd8b6504962caa4c5c03720c126162e581a292f3021411849718be225be01b81a292db1bd416448cb95a61b5e595824916c91a9e3e188008ad717b431e452f8be2083c1fcc0310345095616583e48183173c3494027804e07142d385a90a5e030412a86a7037a06ec2b58611009e0fe436b46a784aa030429780270b4e16a41fc86a7168e074c13d826f174a2eac8538b548d4f09dc5a1456b84fe20345c143f987ea0f92060c52f053a009c353836707f215ac0e2828104e6030484d8615169e06fc0f3804f154503060e28b891196079c06043f98d4e0fec1fc48cb977a07a45c446a784aa0dac35342558a5e0a7412a802690e30b0c72b818e8a5f14bc854483b952e1a84540480d8c2a06f2297c3ff16c903060608ab887f314bc29890a484ab2d9412a83f916fd15ae2d285a9214207144c5856b160618440de81bf06ce013c57c81e7153915ae0e281e903d62be454e83670ad51b5e55981eb17491a9e2d185a902fd188e2b7856d0d4d0c96192880d0dae2d840e481e10c45203619281c516462c9c0e781e7163e030455046d7838a071c0ed81dd167e03045554623838a0c9459e80c1154d15ae02781ba87f3073c5a14255838a2d945bf81e703d22abc5cb80c1809e18440df4027804e0fec8544027a152009c04a83f903223fe4157837304ca15ac12a808b01810fe62b6856f07f20e741658b8d0b52188c2d385a912f20f144e1462387960f1c4b643f98c4616a44c58b01119602cc1fc46238b4e188c1e583bf1395188e2d385a912f20f044b746018ac2147c17f83011d9d0fe62d285a70b4616a44ea8971138a3cfc4eb40c18b4a16a45b780c10429095612a83f88ad71b5c84d821684ab095413f883a84ab09545b343f9960a2eac13e8b74855b1cfc75941b983720d1a130c14b10e2365a12dc58d0e823c8a12ac28104f62c045b78b46804f2b0c84f823b05ca16942d38027053a0954130801d030e1fd4416856b04b609b457386530dae2b842ee86b50d721aec36d860107f22b7212dc23b004e095413082e5158600740c387ed101a427c2b5805d053a16942d3898521361ad485386bb04320ab41f3898d04b5011e02381b084b719642d285a70d72180435a86bb214e021435b909b05ca08ec00e81870fea20b412d43f98872188a12dc25b0a5e169c2d185310b520fe41f2838d068e0dac4ba89db1e7224f24c6c5a70b520ed41d9897887f32e9c1fc8ba4930b09545cf456b853a15aa130c255004e0a7484f82610ad7099c4c585a50b4e15ac6e4898515ea09bc579498584e642622b5cb5b04e62c12130c255004e098412d8ae7153616942d385a91b922b1c13c8abd01160302130c255004e0a7484f826d010a09821fcc5e30c4109862d285a9173e2abc84d8b4304f22bf4060c04b0181) (q (ReplayFast.packedGroup 6 0x463e08d849f0af605c2094c357025146362a98e31002e01b4227461786ce0b2c73583450c2e22328c5c3031b1d46262f6871ea30f004c00a80baa30b03240ac51838fae21ac2d951819d0238fa8bfc7f7101e011c2e182c69b6736cc7a9517d8be206928bdc4ef09d603f2815c30b205545e60458238a293012c03c800d0175093e1279148a2ef410c83f811902e13c7e2a68f1e8083152c0205175879a2a9c165839906820c3418781b503663c6438d8713045e1752553c3cd154d45ce32d8236a2e3350466282e71a9d44e64348875104e20e41c383ed057e44e2455c73f076e05143f383ef0a3222aa24ec84d1d5212728b7c58d0fae22847a990fb1d7145b63ea889f1ea63af487dc0d321f540ee2a6859320763b4224ccea9109a1a8424c8776a2d7194c327839e896712bc259842d017141f66f08011037d32966528cb703a63272127c24f20fa0924624424f849e092c61251499986452483e4fc79cc63f1a195c72f065545a632d82329f1703642d04ebf875a3afa24fc7370f21127624f849d0a2e3e2a771c77b1dc60e228b3c01b0bb211cc21b8404a2cb0e3435b5163867605828b0c2591a8d223e0a5888ea2bf0ebc085915d828a1f9a8adc6531c753f867f08310a2b3160c2d84fad868217443998faca2af036c2d04169876e3aa46ee81689cf316042d94e2d90d622842c0912096630d7473c40d182aa0342380c7330e01197636e8b30812319740484e2b86760e347158e2d0471413e275904e86a704141a94e838a823a0a1cdc01f07352e8e2c08ba32181455618086fb0e492b260a68ea91bba1d1456451538e12290a269c45b0ea2134a89bc6151cc1134e34084d3226e446c3b985f92101431e04590cc9d1b1aac863451581a63a320b4c16702d2157428a51518dda1b94248514f8d0a137424948ab915620ba8a6cddd1d521dec3be855d158d452e2fd8724a2930934608514790d216ca8a2cafd20461dca86cd00121b2069a777c73f0ec904ae777812aa2872a642ab8a36a28313bc27682dea27f171c3854fe3885612c2550c35910f1155e2a2810307921cbc7f18aa10aae214289bc75b0d4a431e2d2845b09a6431c3934499897a126288fc377223d18c63189136a04b154c8128140a27b0644186513b9b9e087a89cc34d068944de31585d4a26b117c049441388263b5a899c29f07dd44c6099821ca25f37b42fe90ad083d3f867f0830ca25b35cc68082411a4944ae03590ae81a30b54068512980da36da893c45b096544963468772a24713bc27682e2a2431d043338764a23f01d46db511d89ba1bca775c4eb0b4a116c26986a91dd53aae2d28eaa882b1054282511b8b4a116c26986a91b4a19f43398ce2924b02cc492511987fe087a88bc45d046942a622d84cf1f6542062d286a919c51f960b3829910121f92775d0812151338e2ea8dbd1dd5072e5ff8cc70396338a6fec42b0a711a8e6fe86a2a22b036c27c51139e021e42888c3bf1e71443e74d910da1fe0fb2885c0cb221300ec07e4385807a0e12883c7df07dd440e2cb91029edb14147b68ecea20b3eec41b51038d02369a086c83107e5039e073810ca203154c0778040894f044c39b83db1f6a169c3a884eb0b2a153429c8e210c2610c4253857ca1ff20c43eb8f28a1fb1c6471f50fb8e0638fa87cc36902c143de3878700a1eb066c13250f38d5a1e42787c7191e1d43c62fa85f31d911f8e08583c50fc63bf2877c03501ed3c367868764a1db3f9c7fa50eb8b9e1a42874c415091d439e3898f8ca1cb012c00b492987de207c0af44039252244c201891ca1c71c0c551410d82aa04327d5cfab091d24ce3cc82a71265171e2e38894a1c3162c04c815e930b00dc0428257130a08d286fc7750f5543760a68acca1b72054072c0c301c94366209850aa1af17740c750d584560e82869c2c90b82063a072c0e5102d2bae1b48aeaa1a30d2c1b4888ca19f0f9c3d450cd80aa02e2865c369037d104681780a2808310446e9902f208a01023f3c7e702c943261d980b3054e2bd2863c5270af93a4e3ef8e92a18b104c56e50c38aee159c766840b1f7217cc24650c18b0216c27e0cfc1105d216e41c885aa17f169c39b81131f6a128c29c50bd88d61d92723c5051c8e3b3a85dc3b307dd42e61d981668ab30f9c3d744758b121d942ac8474a16f3c340af501186ee4042214c111085142d6207844c9e3701d478d4f658e723d92859cdd3028142c639b83db1f6942be0898371028142b6089807506e236da806c589201942ae2308f0088cb0e7c32e8464a15336f42be50a785962a8a71fc5491c7d126628b8498a14b153c21284d5089d428631b86f2a13f17ac31c509d8322402a12ac3a104aa0e7a84dc7350f21426638a8ecea12f00dc5dc4fbd8b923ef2847ccb31a720bb4645508d8c1e18e2725c2151c96087a833c3c51465418602580b8a063111c222821f1f4b00fc7d2502d883610643e680330bde087a815c03b0349408e01d8d46a023064418b4d3b9a760c3a807c0cb05c1401e39c87330d11400e5cd806f043d3fee21685389ff32bf43e68adc9fcb06ec0de80591cc53f3e2a48e3f1eda220a7d6c1bf00b20d12048c091047110a62148af29f3f17348074f9b8ca608da7bec21f0c6a3da610f82150c2236821c5c2bf07153cb60c88ff89e4b17dc0d24f238ca6) (ReplayFast.packedGroup 6 0x2b0a7eec0cb01ed3f360a98fcc89a7165c2694f738a7a3dca7c6c58d1ddd101e04591fa805700ac2034e178226474266bc54121c111b62f0846c912f091c44b4cd584b2385a4b6c2f112d91a9623086a4999f1bdc8c445818eb2160255ac25d1569262e131898a994b22342e78e3a973f0abc5cf4ca187b642fa64ec00b2005326601f912e9817164c86c4bf3a06240b25c1c1571705225e324889697d716147ee45818e6643da10cc217027608620a6c14d0b02441a380c7590e012f9e1fe8be1866e04fc1be44158b2610525efc6bf14692f6e5f38bdf17b607a40f38be097bf2f9c5ef8ccf03d6335a5f3cbeb17ce07440e98bf297cf2fac5f381d91a292fae0e781d703aa2faa0e6cc0b039a32940e781d71951302e60591e303b6078c66a4c0b993a32640f48ca0839b071c0e68f8c924312f44904c078342067c2e5800d046d30166038c0b05d630127afc5cd1ebd484e0c88377042942e605990b89f63160c7d84dcf8322373a908c103107d483e764830b0a09483617f83010a153dce06d8f72a4171a841da877ca4130b2c1b38fe09fe305140b348339fe220ca8a3c49d228d2f4e0f481e317a540862a19020a40f036c094520589e6324a901c0d30e0648027f3cfe71e8d48062c68f530fba22a475c51a1a34221d26c1c5bb1b05207e40f8f46a3ff220c57e8adca31f0f7c8c7517187fe2bda177c2ef22e147f62a68504a3d315348f442ad87960ab2336c6450bc619b46f590908cff165476446758cfe19d22edc5f30ba900a62ed843700513ec674e80d91f6145562fd9154a3f705b483051f984a22b528fbcec71cf147d6860850f1ee1072660a8c23039230328f9cdbf046a174c16f4fef842a3fbc10f51f1838637528f7c0e7002d44fe1538f069f1b072468a47118e223e3288ad11521c2179489f51ed8e6647ae16b8344a3d303c42844ea190e63a8279ac3d11e69479e2d885111d1d3f1e5788fb49e0f3c1c3bd4e898a6612ba736d0452001383e7078fc691c30d5c74448df91c2131446f4165828a2c447368164a3171bec8c54aa1820a2a826cec81d1b393f5e2d483cf02a615f47eb839e95732ae418751e58ba21ce417083449d870d5c0828f471d863bfa8f1ccd703be333a8abc3bf1f153f06199880c9dd7164c7754f8b8b1a3e2a75bcfc107d527de82e9047033d27ce2c3915691030e9475b44bb9102130425d488193ee12f44f94627808a10dc03388810c4d05be0b78089096602f2032c045003e178421a806508d947862a68ec89c5f1bc43d74029805238ba8c8c0c32321477e2c99046a3bb01e48edc011014125b6061896c95ab00c456a403380663f2a460c0991181476604c891aa3af174c34b51d58476029a40fc81f233d3a060c882cb06d20e74187873d1d0145366f68508a27345bc4184873876e4532357c14b2271101e2f484070d5e21ca823c03f208d474e0c18181021e3e128e8c36f0e6e0d2276ec3b715923b725aec14d0fcd2cee5af8b5d063a2cea5ddc6c10d962eea8e7c1450fce0fbc28c882f10623aa43eb8f290ef13e363a68f8ca1c3036c27b500da1c2157480651158b0e44528e6c5950af9472e3ea87d71d5221ac3bc850f0b6147260a283b702be1f546ee8ea91f9214647b851c780e20502786c6611e1947161f391c38ebe1eba8dac191236937fe2fd8399060237fa815c5fb20550b6e17f82daa383054c3ab83dd073d072e8e08c9f03b2072a8e0c18503ca072a84dc1bd101a426a8dfc5eb0d1d3bce2c9840b0919393e1758e4e907f0f2c779883f1f9144ce1d39132824b04942d851bd9bce194c055823689cb138c76684e4a377020c05151b987522d9a8a9d153149929be3848a6ea36f34a44bf50f3869e23ca695c08d017534a64da87091351349e2e982e2908f349c69586bd1a511f1e76b90f280cb211c3e380649567169c55948ad822222b2875c7890a7140262e490ea9eb33a1c7ba4e7b94c6295c3848a0e9adf2a5450b8709150d35b61d389909ad3044c08783e099870edc0a2873f1d36146473d4ca3994635b46b286bd1acd328e6b48d6f0d9235c258fcca320122c7c6744ca3994e330c1208ca29a733d6464542ef85de0bac17a8cac85df32cc1778d389eb33d646a751b5855e2aac10b91b3809e410a8d8c017235f38845de46a58d4a3eca8d6c34f1cf93cf62c38f3ca35712b405e51a98b2e1a346d351a782da02f2727c3651bf20b1a438ce4f100208a4000800710e1393e3f788131c9d0cde19b8fe4a27701c4076819722752b3641391a487871d140a683c315993fa606c8fe88447052c11151a58e82088a8d1c741099944161a783ec9f7744141f7470d8a1e3eea2e3c5c70e19465675e80d3057e1c0c18950e38596438a74cc73f1d31449e268912695d72bac8ca51a19072467e1538f44a33b1a748a64e9986ae3a628cdc3b7229a3b726ccc52b0a3a36628ccc67d0ba9465e04e809f002d465624f8737212a0d2a4e2c7570e6e0e7c7018e208b7f16fc2e289c5031d37466e8850b1d9e12242a58f98a3271e2c35a50d38c2222324e5c4ed0ae215cc4e5446d88da10d42024d41888a1062349c23b0d250ce640087ef1026434a19bc33706710be6324822885db0bb46398cc505e232b2176c2ed19120bbc64b42ed85f20bb46a040778022003403b42c78dea0b1a8c8c31d22fd)))) (q (q (ReplayFast.packedGroup 6 0x62c7b18fcf01e23acc0b7839b0e522d847e780d3015a241c1f7882f1062377475487d703963ca47f887791371072e41888a10fae20bc7548f7114f616247b7416f83161c0c2d283a302de0b0c1c990810e7a17ec1358a0913e20fbc41888a10b1a1d8a0c5cb61010212cc22d80a2808f0fdc0b681810f3e1b8c375800307ca05ec08991a707c60dfc0c48b5b000216ec0d885b7024238fc56e8f1f026604d402380812096116c25940479ec62d8420e87cd0bae1aec14e83a3015a084c0c5804703fa072c2388ae08397304417a81cb03c22f3a0e5c1cb05ea2f3a0feca1b03fa28620e5d0910fe21fd4412882d06ca0bd462b8c550c0610e431240478d76072c0238c53189e31445e68c131f8619b450d897f141e16248e441cb838a22340e58bf8808f1aec1f2829d008e360c6c08d7f17fe331c17a866d143607f64bf88ab141d011e35d80470c0a180c6728d871992223417a82b113d1011e310887b10fa21fc3fb87ed104a421c1b28ccb17f20bac0238caf0676327a0c5c1fd186e354c5f88cb51aa2006c0f286031336062a0fec1fd187630f45e48c0f1872079421c866d14a229ac661899c83fb11c472b8d5717ea355465c8439211106260b683f700060f941f191a7000205ec0c085bb036216dc2d5855116c20a741d180ad031207f43d486bb0dd61b8c009834d06660cd41b5813b073612cc35482c30102022c6de8fab0bae106c14d8e7b236e0fc44178ddd1fe1084e52980b91345004e371811304260adc009839b0d520b0c446838f068d004e37187010226004c5b085330e720cf47c484af08c641840a080fd0baa09560ce830e84271b8c375811303622d841588fb7042614cc19e8f89095e38ec2bb85790741084e5b0839b0d523eac1618dbd08360e3c2ff81f1068d07f61f183e50aa2004c5b0879f0ea2238c15e837103fa369c045808904be095407e801d11d506260b683f700060f941f1818102f6154400082130f3e1d443b688e3057a0dc40fe8081011602240c48dd90741084e0b691a700020fdc0bd81810b7606c400183a3080e1c0c14e80ad0b16100c48480b9133e26ac1f7885b0425100e2c5840311fe12a410989268953214c6ee84219fe22342201c92708062d9c433440388063fc446a44038b16119c3f086291226100c29f84f4880f05b45b091a700020fdc0bd81810b7606c46e3870300060f942db8551053a02b420382bb057a07f4040808d1f560e8c21083a3095202e44d2400387ee05b40c085bb0b6e05ec2a891a70f120e6c00144a9944228ec1ed8a548843240448e873f160a268434e8f06880f1bac3cc8da514f6294c53c8b05134507f61b8801316c2418486690af0436064407e41b18aa606c472081fc87c314e42be805720d50e6e2d285711c850b0e257816f00d1000e3c5816f234e1e14034878b02da16ec257857100050a6e14d839b0586339c1438d0685870b0c681828719c10e6e60c8287183d0b0e239889717ca0e6c682429b9afa342462b88971b15084e29f885c83130fdc15d816d04d6431c0c441fd9f663a4423190608363154c03a8e9083130fdc15e82bb000209ac203821a8173051457a40698b4a149c254857c80031bbc000401d9a722c8463982f5192d004e00980150171000e00184630171000e02980570b72000a003c6b11cc23912001c5a521d500061fb82bd0412084410982bb234e05b40bd81810aa200040a0852b00a641ac05c80810116023413585eb1c12400a000c3e107ee05b415e820905762d848d380010102022c044808d04d617ac70490030ae635a412a917a80030fdc0b6817b025e0f840c08551057a08440fe91a71b4203c400085291ad23bb41f2400182da02e402b83e107ee05ec0c0855102420af410982bb16c2469c2d285390c1e00042b285b50b22370425784210f1e398444d40018e520b9405c805700860dfc15e82090422084c0e282bb047607f45b0829d074602b426a87890f521bf41f2875f200e41a43888319205a18e42ea8ac3095e10cc210864302861a6c23381890fca06c414d80030586001c4008229000201a43df87c10fee1fb402381871935001e3da87c3008e01a400e8c9a8007000c00380690d4e08a214dc8170f6e1f14401905f00d106c614d85bd17b22f8c43881b10b821fe440882c48b7b38743fc81b117a2178c438429b97da2f745ea85e30ce206c43da8888831316f42e1829b0fca1fbc5f68bd50ce237ac0c447ef90e20b145ec88190f7a19c214dc7e50fde16f411490a50536202c4048e7f1166059c81847ef8b8616f440088050fde204c3de9091058a32c2852c001000e01a43df87c122fe1fb44329091196319c465847e58fca0a6440488b320631df44db4da18172015c00982bd04260aec5b085a501fa45ec6e1858f0c1e36843c487a91b4e401c1f24da19b423894852502d8aee11842ea85ed0ee513562d284a109a213541c980a3113535a62b8852707ee05b40c09031234d0f861fb816d02f606042a882bd04120aec8d383e107c635a481685270ae240c63c585bb095d40b639b85a515663d743078057213e02e4040808b04d5400e0c085a5200619ec2688591095e15f43c2842b19c60f8a801c1810b4a16dc2be8e070ea21d2c1f14e098c9a382270ec81110ca0b142e0867095871694259860b0afa36e470e43938726) (q (ReplayFast.packedGroup 6 0x20f42044185860e2ab40f38b7c82db15c427585631f4a1eec222849282c313b432985f70ba904e6308813903d62e5209ccaad00122d4401884ef009e005c0458afb000e019e1408b9c8087001c0048b5105ca13bc58e80430272184458b81eb153e00c402780170116019a09cc2e500122d440218007163a071417c8a9f03d62c5c869806785022bb2021c1c509da13ac0118b070492077c0ee8b17153e434c308844915da2c5403e85e9031e1fcc3e5809b067600a63298f32800f00245a8804300520614586813915da0ff414e80950aea15c427685270a5609e4584861500ce0584115826d0cea0ce478b8007062a12c458d9165101a05c41bb85bb02fd04e60148185161a0ff40148185161a08a45848277008600a40048b51053a378c04a90a304da2c4c1c683150db21e2c3b687a88053010c011818500122d4414e809505ca00a46f1823b04da084c09c8b4116fa2ca40e181870fd6203c5a083fd05ca0e84851837f071a05b45bc881506320cf20e1c1c703b504e630a822906720c5a014c3e30272010c011818500122d4414e80950051058630a86b70022070c0df40298476196417284ed16fa2ca45a0826d0c2a084c2ea8339172a05842fa831517421fcc5c78331108a00a40de81ff155904e60c2800916a20f8c5be8b4100cf18546f08df30022432a021c00916a219641f282c505fa0c1c17a838116f22e845878b951682074c1f180210cb20f945ca84eb09de022c6f190a303360dfc00b896d0086012c40b8aad108a1f14014806702722e3a1c0c1f31f810bd616282fd00122d442ba8573073a428c1c7865909da18542ea819d20b10b165be818580122d4432c834d05ea06141c9823b049a378c1cd9059046a0e340088b9915f60b141c0439b80122d4417a8393047615d42b9839b06020e7482c439b80122d441c9823b1bc60f841cd43e589da182c2f885d487370d341888b4120b20b2c6f9439385ea0d340048b510cb213b41c986150baa06640ce85fb101a3bc482c439385ea00245a8865909da0e4c2ea8199033a17c41cd89ba87272d041c9860b05ea00245a883e51bc60f8a1f2c39b00122d442778191033608ac00b83e3009614741a6852b0282062445d439380120e4c5a843e384f22bea1f0c27704f22bfa1cdc1cf03d22d2217ac34d053a025417a831704da0ce430a839b069a0c340048b51071a2d041d0c27717150e6e14e834d00122d4418b82f5012a09b419c86150727428c1c7cafb070309e45a0433b963211cc58a42f5869a00245a88659053a0c3418b9059059637cc17a827104922ca217ac4ed1fb509c610b81cd137509be32685f30eda1a420b0d0d7031e179c5df400984e2002417a826f04e62e2c5a0916315f5008e0118021160d00260048b7880ff16ec3d74009961e09d40dd800907022e2c19d80c302c2008c11f82e5173a0e3c84987f316fa01fc1998f6b00861ee21c7c615038a07747e08e5d15510cee0b08185057e0d34186433989da3f4a0b0c16116510b16330864d067505860b08275058a06ea17cc1f51cb90b1611f8273173a2bec84a819103ea36640c488bc82c306ec0b0827504e62df40f98b9d212a2bea0b0c1bb00120e045928b2d066609d41398b3502c22bba0edc1d3165d002600481bb84de2d02004c1db047e01fc1728009058a2c345928021018606ea162c009047e01fc1728b0f0042030c0dd827315de08a413a8b348453185487c888c837716fc19c822880132c3c0c281db057e08fc03f8221012a00840618009102e09d413887b9008606ec162833317150b1613a82f9170d06ee16281bb03e62e1a004c0c3004208fc03f82e5059220542e28229100200241c781f316f90e3e18c804303750b162ba857109de18540b081c101263e820edc2bf047e01fc172834d05ea0b143f581db161e008406182f9059220542e28319063a08a4400800900863dac5a042f9902e1edc40182f90452190c13787b900860cec5a0433d8f160f9219dc4ed0c2a06fc2ea8199062617cc59942c58ffe203c11482730b8a09bc16282c90632030c57681611611076e01181db030d0cd65b182f584ea2e72161c4671f490ade106917c853713ac293851d08a611542408fa484d713ac2779108827310cc3dd40fb806213ac2778305027203ea121c6bb0579084e305821283870da40e1421b8e122802109c4ed0bd63f420fed06d037d07ee0178fdc83971db45d541b1805a13bc04090e4831713ac277813301ed06265878123155905be58581231549023628e8e26808f3484612824719d1004e3908dd72259000e124824d166500060b691a707ee2d84000817b030215442db85bb0362000c1f183e502260c64023823b05760adc7db86eb0dc61e7c1b88f6302de004c3908e87059638ec0c4814120c207ec0468e89068d062611d8afd048505be11d8fb7030205ec7e7813303163fe4866808b0485011e0b683f700060f8c1bf8189008e05ba0c5c2b11ff2086a0b7c16d07ee000c1f2817b234e06042dd82bb02262d6c27583e30b6e15442d2829d074602b43d487510b021a246d387150baa118416183e10afa1a6c394814302de0fbc57a882f1d5240c20b7c3a312121df445a8e7f0841011e0b683f7000605ec8d3818107c60dfc0c484eb000216ec0d885b70aa22d8414e83a30dd61b8c3cf80470e06) (ReplayFast.packedGroup 6 0x1cdc3a9874b0eae0df47198345111a072c6d1427b84521d2c3a985670b72391c4ae42778eae0e9c49c4229827e1cdc1d1874b0eae1d4c2b3820f045207fc3908c9701c6249a122cc97074638cc00e8d4f06b60fa469281f101c62762114c7570ea60e8c39b820f0e96159c0ff83a722a5083e089900f026a0d120ffc54d1c8d00ae5f78d4f1caa1c7c5c885ed0be635146598d491a9610dc0f28245005504fe1d383ad0eae287a024c58d0e7a159c3eb88a102ba3d0c3b140018f0a1d5c3a58a4d0eae1d2c3a9800105ba220451b4001800201241b8874b027e26d4598896880031e143ab874b027e07fc000818f00921d4c3aa8783038d07fe1d983a71325071e68c8d5f00fa33640f88cbb05e60b9c647900f1a79063e3aa875707d21e0c3c280679abe09d4140806680031d543ab800104521e0c6a640018e961d5c000814503fe23ea000c74b0eae1cf44c9814b074e0002024c13f0eae1d2c39e8049031e264c4bb814b074e0d6c15180019a861e346a68d13074e350c1f58001105e071c632418f828a063a0edc7851a85063e0c783a90eaa1d5c10781db1a861e346a6822984ea0a04678917918c9076e3a581da841f063c3a581db03ff0ea439e8d431d6e0fac3c6882f1a9a071e413828d071101263ab874b069a012414e81c7041e07fc4a683b31e123d220ffc3e7041e0de439b81c7028a012414e834d0e7a15cc2d383a91d6e0fac4178ddd104e3a3c2668389020207fa107c7570e9629341f3837b02261cdc0e3814500920a741a6873d0ae6169c1d48eb707d620bc41384cd071207fe15f81ff0f1a0ccc142828d19b907fe5f0834a838f04fc3a589b4809304fc3a585730b4e071c10781ff12ee0e9c3c2804883ff083c0a5874b0752278c1a680490f1a0a8c75b81ff19a1083e1a6874b0eae27244c983b3054605140248eb719a21e340ffc2931a45071e1f38be0827f0f9c0e385ab027e060a0dec34517ce0d2a09fc7570eaa06f41ef857b023605c48bc81c70e6e1d2c3a98567027e0dc41a48345036a368c8078015001e42b42ea81ff0a9a40ec7b641ff8e4200740ca81f10026282209fc7370ea61d2c3ab813f06920d1402a81bf1b46403c0e5c5c9001e06947de801c827f1cdc1f3874b0eae15cc2d3834d027e0cdc1a58da3230e3d740ff88751072072c1f641ff8b0616c42a18a6883b70d6c4f141d1832a0994133868b0145004e11d80a1200a17dc00941c7838e1d5c3a581cb874e23ea0e3c1bd07be15ec08d81710e6e1d5c3a587530eaa159c0e381cb1b46403c64780d901c6258c4af85491b8614147679187085640a20e5c74b07ce06f40e383df02361cdc1a2834b03060df40fc89331a31071e3a58175125d070e1b88336837b1e140c787570ea60b74440874b146d063e3ab874b1499061e0f982ec8273318c8bc8cec8137209c417407d85260a1c033cc6722f233d2024ccd91a32071c0e981d11976356c5fb8031056d01161db8ac71ee1010e3a283ab07da3a6c38688368053178c8458de880131e64498400786d60502002c0050d821b345d9400597821b1c5d84003800a001c0048b5109da149c29480030ca600a402180491c56011430d85db062d012627684eb03960c52021cb8b000e010a00dc4ed09d6006a021c27f173900a6003800916a2001400180430eda0c5c18a8045005218440248277168101265d4827b1689011627684ef0089010e37285eb0ae613b4277852900460c5c18a80430f2201161c6832f05c5010e1fe87a8804713b4275871c8007010c022800700062e640118067009211cc5c7406789d60124233847101362e4a024cb3f0c8a2e72011c6c11739000e5cc804300060a74002809504da0b940118045030e1fd43de800700122d4403382e51776178c2758b9d172a2bec322807d00922cfc5c7843308ce10642e58e3a813717bc6a04045800a2ca2001c249000a00245a880030476001c59a915b00890016003800916a2026c0c8800500c6063c5ce4005813606440028043000e00245a88b9d0272063e8ad828115f5026e0028043000e00245a8809b1376096409cc4eb17322e745ca8bbb0c8a180c2ec862110fa219403e866f05862e3a04dc5270a5208ec0318ded161e2e745ca85f702c22e3c01086c50346186c0188ca5155a189c57d4063849a2e6200dc76d0e39001604a8563027215c40b684950086001c2758005041e14bc11d8b99161e2e745c785e100fa0084239888913a221042798405174210cc2b5861104f62d02002c095027205b4021800717322ab45878b9d171e093400d85e108e601f4444888b10821f0c3e584090136001406d8062830b0c7451a413980122d440b08611000e2d0413d8b9c808700245a881c5008607440c2818f04b204e20c7c043038e2ca20c2c043038e2ca402181d3039e001c04a8b0f16fa2e645ce8b9505fa0c1c322860702da2de45d08b8f0dea177c2798863108a102209cd0631559010e0218b4080fb1b0432284730cdd01161408aee805313b40144043808601143088b2903be2e52022c043038a001c0048b511cba06f403e8045066638ac186407d80fa09fc59a407d83ba09fc55b4045965a0774558404382720be4556818500122d4409c8161008607140f381eb004202545cc8ba116fa2e5417e90d302da2de457d8b8f018601f402284f30f62))) (q (q (ReplayFast.packedGroup 6 0x43ce88eb005601f40bf814b03b62a12015c02b0272061c13d8960805704e401588eb030e01f40bf81f3027200ac4758187000201f40bf893b07aa1cdc39e83bf07fa350c0e581010a220d145d182bf05ee03fa0e5c14b1f9205943f082e9169904e6475817f00fa3fa403e817f000223ac8ab802b0f3a26b2015c8eb00560364000879d041e01f40bf87530eae1e0c09c813f057e403c07f8c8304fe325209ccfe901b207e2015c00111d6083c0e5818700fa05fc3a987550eae1e0c14682dd005604e2146c7810f061e741eb87530e961d5c2bb8567027e046c8c78da3201e0ff48c38e471c662e94290853b095e139c4b08ba30e06142c14681b5082509ee3ce800084ef199c51a42298296163485b8ebc8437152481f420f87fe00020fcd053145e0ee407f41f392763a544a341db8e121d9a0e5c79b0001061e000879b00fa05fc0c38000831f4484566889e830f1e140a5874b030e12e4475818f022e072c26584c9124e2444861891a8397063c47581730ea61d2c3ab8567039626cc0ff8e95201e04d473a8a34831f23ac2b3879d02e61d4c3a5818f03fe1c847e289268397052c50b8117150d063e3a98757201e04d473a89ad1d2a28ba0c3c79d02e61d4c3a5878107fa063c47587570ea63a540e5874b0ace07fc3908fc5077e061a0e5c58d01a6083c7a987d710d616cc517418f8b1a159c0c780d31ea61f5c43585b31359063e0ff872112fe34a464b80e31351045e29e8f4e81cb06d41a440dd801a3e02000c07d02fe000406e8a0f0f0a1e043a987550e961d5c2b985670b4e03943cc81750aa2297c0c78113022e1f744548beb1d7a2cf452b870314a607fc862900f03e5045e0a58f531e7a034c0ff8a5681cb052c2c6873d0ace072c0ff854d01a601240ae886b0faa1f7445487651d7a1c0c52d859b218239e4286854310be29442348ecd14a5037603e817f000207e40ed81f90f0a1e0403e817f029600043a987550e9615cc2b385a70f3203944a98a5f10ee1f643ee88571152037475e8b3d14ae1c0c5298117207240fc76690c5018e29442ea85471cc60d4c1a58a2283f3000450741f38baa398c1a541db94b63fa44a941cb9cf6283c52b888f0a7a296a0c7c9971d2a288a072c53b0a923d3c4a880f901b203920bfc75711f104fe08d83d50e6e0ff41a2407d839601f40b981da80fb072c3a5818f000201f40fc81f314ba15443ab87530ae6159c2d387810f0a04fc089817f201e39d40e1c1c3069507ce3a581f283f31d2c4cc879d135d04e669f8d0d04ea0a0409c418f8e96063c4da41c78bde17b4764418f839601f43a9874b0eae159c0ed878503f21cdc089836f068a0afc80781ff149a1d2c0c7915910d2209c39e81c683f31d2c3ab81f90faa1f5c6ee886b22b214447e48a4d04230eec51b41f98e96159c3a981f884033774434915883f305145888f3d01a607fc54441f38f3a2a420edc0010e96298a0e5c0010e96298c0e5879d0e9601f4548874b0eae07462c1901b0fae3c4c52641cb8e9625a20e3c3bf0999063e29e8a8882ff07fc52c80e301c904fe51e82dd144a0b041dd8d3c81cb1c8473d8c968187160c82a407d8e962862033cb670ec9000600088ea8027030c01080e5058d000600980010e96019c278870903a1019e3c287570eaa0f9c0098783027e05fc0ed837d1abe01f40338cd903f234620bfc13f0eae0f9c00080130f061d4c3aa835b06ba250c49e895d02fe063c0e3417f8eae252c1f383df02fe45bc0c788311e8904fe00980010e961d5c3a9873d0ace04fc0ed834f030f076c3a5873d0b1a061c3b188a70fb6072c0e8c7210f0a35820e5c58d0ea61d2c3ab85730ace15340ff80d3201e05747a98145143e264455983df1e21061e3a9874b0eae159c17b82eb01fe290c50f81ff0e6e1e1410740ff9ea603fc8d1413f869a04d41f681ff105e20c452188270fae22840a583870b1a3cec75e402b8582251a009c01304520f9c3cc8182802704fc0e5811b005608a41d1874b07ce1d4c2bd85770ae6159c0f982450f0616ec2dc8dad030e391c13b8012830f1cdc3a987570ace403c07c834b068a18641008ed721e2328a009c7570eaa04fc0e5811b074615ec0b8802b03e60f9c3a58001048a1e0c2dd85b922f21cdc2bb85730ace36b43a9873d1c8e1c840c38da3002a003c8c3842b1dae08440e8801304363492108c3e70576065400e834d04220fcc65188310cc21a2c45087610eca162453741878696061c1a242778e42375c6ba86c71ad509163a587ae83e70e8c09f87370396046c01582290e961d5c1f387530ae6159c2d387af0b7209dc80780f906960d147318ed721e207cc12242779c8e1c844b28d6f01b2325a122c73707461d543ab834b068a07e483d8ac1163e0e9c4f641cb845206f61f3817a805708a409f873700021d2c3ab8753005613c438480f907ce0df43908244822f1524723402b87661d4c3ab827b037a072c80783e7045205fc09f873707461d2c3ab87530eaa159c07c854901f20f9c1be8345022e03d481f802f0e0600ac1ad835d1279072e1f38229039609da0dec229027e0e8c1f3857b023606f40b841cb86ba0df464541bd8ea61d5c2b981bd201e072a0dec7370b4e06f213dc22907ce034c06c827b03050a363ab85730b4e22342e48be7003a479400781a48397) (ReplayFast.packedGroup 6 0x5145888d9b1f923fc40af80d701c20d94084882288df27ac6cd897a8447088c49687930a7a161c1978fbb075f0eb4479432f854e24c2111c22312690ac6479835511b90a4e2e4863316fd088e2c382b10526088c21a892d1d620d340c78191075d088e21a84f102520fbc4178837104e3b1c6cb8331065e28143a08222886b0e9c1d68a1e875f161c49688f311f214f42d88869075e21aa149c587003213c43af91c507ba054c3ab917705260ac2148cc2718560a4460a42b1925a23cc29e878e852704a4158818f85462372094c29f11c502e60768292815f0e9c2c382a7031e1e045ae877d015e02e200cc8c50f8213c406d801901f21e543908dd7192d00663e08799003206f2086c9b3233e264200cc1290f821e542ec8019152a207c52640198252176408d83df01b61cdc00c834d068a0afc47c818d01fd006600c81290bb20f7c06d810d06d232340c6c3a711f1006609487c10bb2046c1ef873700320d341a282ff069a24c447c82a7074e1ed200cc2e509e204340e28369068a0b3418182ff1fba43bc61a8b571966353c00c803d005e179c6a28bef031a11bc21a901c85eb0bd44f0410d91f223747a382f5021917661ef85d88253231447980db0a8204a22ecc11b0bb23ab2094c3ad02511f4e15381450fbe3d123e5c3b3075a26223e4c5871dfe215466b47c59e2e0e7a3e1c73707be2aba3e0c3e70305091639b83df048a1e423dfcc5f1daa33a23dec267212e09a23dcce65049d1e3e2d8887510721e3a189c6610625041e08785a7020e0d223dacf45105e20c441387d70f0b22843c2478b97262e543648b98863f344c68c831f19a10ebe41387d711421ed2083c1071f26463c2b982ab9cc62232083c3df021e185484a81bf02e2016c2ba8ab281630aac46c40af8f1602bc058810701c21f22085c3af02161f9a3dbc0e3203d1ed61d28784821b1f5c08647b3a34216c23d8c2a70f1f0eb41f7478d854e457a3c5c3a9028a057490080ff0faa1f5c6ee88311d1e0fb41f781070556393a369c4c90da504a61ab87d30251019e153866500cd1e260c88785a34646547a946a989b20b2c22d87270d5214cc8688f108f07025484e4781a3722cf23bec145075224a23b3c14b02bd19161ee91d2802720a400940298c8a00a2230c4610cbd1d8e39983448eab16ac3d3475380ea3fba3a5c1911e5a1cf682482668e2319a4504470d86de39d2384c4c91cf236c459e46fd9bba0f2c7a446ef9712138a35bc5770af20e72353c8a10fae4032338c4c90cca09f414a86d28cdb1b0c68f462187f618820c7c14b0b1a063a323c5670aee123a321c7d50fae377443591e68c4f0efc8d1431395ee0c4a312c86910d6209c3eb80139142004a310c3ff1a31026e8d2809b2265088e1dc82228c0f0f7c39b8e03021e05c422b857500e203b47d48ab28c0b19cc8cc460380e20852158c37703220ac490982190266373a2ffc703051917be1d98e928bd3015483545db89ba428204fc09f21e91766165875715d5175e2d58182893b1a84261849c8b8b21ac8ac45c38b5605f22e0c3cb0b410ab62c182ac8b7f0f2c8ce45bd87ba1d5c0a985350a66149c7e38f848b6b0d3c1d28eaf1df214442878d9d105d162603a821e8ad71a74153919a8027052c8d1858d1d7a3d4c7fa8f3b00251596136826521e23c8a2a3c979049d14fe34e869f150514ee2c88eaa80d3015c293857d00d234aa289d00504ca26ea27ac1cd17b600c479241258a8a049226ac6f70e7512ee4c583731ce512ce67f828118b912a66018bc70246308a049c5650ad2024a235c23f19f511a66898c35049a352a233c2d11c31118e7fe81a2887332cc678823d1a2510de25d89ff13f613144fa440988122eb41e089b088573494626823f1a0110865b28b53047e2b4a023c047084210ac11f8c48885733f4210c24d0482307220dc4eb239910661e08413877228ca204cbad131d101e2a684058b2a39bc736867e8807165428543f7847e31fc64382eb19010fc608981410a460d121f5c3eb18f233cc1788cea87d70fac63e82e919dd0fae17b82eb18ed0fa67368ec887cb3a744a543e39cc6183c0e643e1802a003c05040418b2a01021ddc00d20a10e862fd8fd4873714ac2948344872707dc742438f8b923dfa1c3c3d10c76221439a8fb4870317c431d437d87aa385a14cc0ad04420a621bdce631cb90de60a9839e86e30e64809839e86a7165c892434b92ee0f2c4f3433d8af205547128494834b17340d2433b822244a20f0c33b03c2079c654433b9a2a077465b4045876e3dc4395872d0a261cfc2cf858d028a2c14455804523921f8445087b31f1a191c2ef824d08d61fea022c14500890ce61d28ef70136441219bc10b10a10cce7a08d96866328bc6cb8a2c865f29146cb8a4285eb0aac49842ed81f23f7418742dd846a3f6411981570af90b1616281da858f364c72d42c586c20d544a342c38b2a4262149c377238d0a362c68fae84f72b747348e3e841f0f747e641f986022ee2012c5e1004a10120f9c08b0175076e49e89cf06ae27020e5c5f704be2b5423f825f0f7637b410484548183172406041878b2e124a0bfc5931d5504e62f882090c75045e2cb848e80fb160c8c1815a80571c6c7674001800200ac475818700fa05fc0a581171fd22572000c187000204e43ce88c28273)) (q (ReplayFast.packedGroup 6 0x124c536414d829a26b2253c019124e1f0432586830ab218a485884eb0a9a2acc30983db02261cdc2ca85a701de129c3598db91c42016c09a8348894f13ac2a68ab30e6e044c7ae842d094d18a6354858311d61abc31489888d5f46b446946a9942626b48d68a2e8d070f743ab81530f82043c7c2864b0b4e0064493854d09d615642ca857d00d22acc29c8731041e2d0c6c78459058642aa325c019124e1f041f38ef50f5d18a60a285ee8bcb1c546d345c5823a06cc1a344d9829613622cdc7031bbd157e43585518a8616c2286c0ef082913e61cc9015073d0ede3a0814b0b06166c1db83ec82cb2c440b287d70a22171227bc58d028a330c582804505ee3b6226cd16f0d5e45b2269d139233d11668c3814e874b0e9419c90ff220907ce72f8db880af015c25681f286cb12f41b2845887570eac2c1874523963b12009c73f0b060eac31291cb23ea004c457446f964e39dc75f444ba21a3a6c1f685190a1e3c9a207c4eb21e2381a1dbceaf106220e428687d71142157c85e8ff486cb213c2d943379cde228a199c40f0a110cae33286d282cf399c9018ecc81c7194434840d781a6056a062c5251f0900661958019018a23ac06b817511a605141db816681af0314475832b0dea2312062c32b003203142a880e3028a3ba4498833311e60dac08980d7031e3b743a188f901a60b2c19b8f050281035e06280e30b0e006419581451dd224c419988f30226154409081c501720cdc47c874515923b7406b87d5053a04a449a87830ecd0cde06280e300320cac0a28ee912620ccc47983b701ce0cdc8cd8af50d361a84056892309b212d219bc01904c21e7c3818b0512690cce7a8879f1269038e00c846f018b0cac2c380c5028a0edc4f980e312961d145648edd21ba20bc3ea82a3053e0afc1f6815d127a25041a680d32279038e19583b713e60514774896500320ccc1db81450e7e330c58288ab01c60d3438182a3053e0b2c49e8aa312810cce3cf896881c7251c2258336818b2314071832b11a60ed406288f902961c2a062c32b05ca0314479811b076a150406d80190b0e16bc1ec8ead126a1cfc27c870304c20fbc78388310d361a843eb86291142248c0ad8cd71dde1aa43254261831e04a4084c369214d038e19588c50f0224c2062ce990189006600c82610212038c47c4261866600641b2810904c22832199c019021229141b28a1301c71d141d580e30b0e3b143ea8827099a1f5c4188ea90ef20fb428782eb111d00661b281090032161c5498a1b0666293a084c92d0656365c43483b509a614f42c38fbb0212234a269c153125a14f41b2858706560ed47588d971f7621a44358ea90fae18a42f283d911d604a419780e30f6e056c79484f7126a126c341892309a63574325c4731235179687988ea85930b24187459f85963aec1a08f1d073608b473185d4837308b411585d5002e1ce40dc42558e2e09521b2c32b0b0e0d94496853d1b2e21ac314826111f20b2c1da8fbb1d62063c094834d0c9504260848ea08a3705140a5899086cb23cc496832b1b2e21ac3eb88691d5214f42c384f107623a947dd8eb10aba3ca414e834d02be034c04a832f0252063c0c88364818b3b0c06244e98aa63c6a195c019126d0c9e076819b061905a604c8916818b167c2a084e911c204140b483570e5e0ec43e487cf0fa23b6c28d85e5103a3aa4314832b018a0c9a37ac3b50efd059e79e87d51bba059c37a828110e51dfe1ae80db221e0fb428c88328e171d14385433381c60cca3bec72f1b29182671e8346818b18240624743876e473a385c77d1e8d035e1d58b051986035c443440d8922124c2068f8e8deb0edc07191ce8c97064455182c99e620c32062c6f50a82167c2c384e9222a1c2c3a188950efe203c32582c9018a218206bd0dd01ae393a3c0c0db0c851df63ea87d70d5f209c75488311dc51a2e08e889d1c424352321c2a7076a02bc87f83ee89f3216427c45e7836a085a0b4c541240d04261408168815f1a741da913e803302bc3cc81090032051479e87d710620cbc85d4019803202bc237c17511a502be057833187ce0602070c3b30fa502be08480e301c202bc000858707ce24b429e8d9710d221ac43a886f109a1f5c314883911223cf4762815b09ee156c47c86450f2602b4200809512620cbc3d8908311e6248c7c984a509561a6c08b891b09923dea084c0af11d5038605788eb125a1edc49a40af82121e5408489350f3224c400c80e11e42042447c8319024205d405788d2821300640708587021224b429e8f2111f21e4c3d9893085eb0a9c17a414da17229f2084c109003203841b58f210b0e24b449a88d311f214f42d88643075221a4435814d104e22840c787890251042607083df00323c8439b81130b0e24b449a88f90a7a1d042d8818d0d5d0386479810900120382084c331054e0422198c01902ea0382111c7d710521e12085c68b166d04268af88d281c30b9411180e10212161c085853d0b6221a46ee8d9b11a503862c384f1145e0cc44c4853d10d221ac1d98ddd0fae3eec75882a301c1042e2c384f1135a05146cd8e711cfa042c3f080d3069a0d5414e82a70fae276c546815f032202541b2c26d20162a72084c2230b0e042429e85b110d23774237829f0f963eea084ca2f135a28140a2829f0215038600c81210b0e) (ReplayFast.packedGroup 6 0x63439f84d8808b026c49a858d008a010c009858f0a9213ac04d88d3028a0ecc8678737065e24c48ae892907de432408080951062248c6e1916f0092116c268842d0a7623e48748e20808b004c3cc80d7126d010e02180130b1e026c2d180af0236011407f8a7914f629dc39b8dc30b7a134c52040ff813624d402280af0236004c2c7809b0b460f9c3d487371b8616f4498818d00cd02be04d893512360114009893111a60ecc033c2a70b1a019c1f7855d10621f5c450815d21f62d62022c04300261e6449b40438086026c07f81070e7e01140578a76820f26d42b58a94808b162c1da80130e7e019c4d98045028a13dc6618b05115622bc0af8a17069a1c0c17a916f140e429c52540ff8086035e35d809b002624d446984f7008a2c1445588eb115e1c0c8b7826111f103562c680d480871dd404d83e70f52246c04d80430026035c46283b50236163c2a4858b01fe034c4418e3f0056100438189350e7e3a2c43387290a1e145c44f88a711523aa4424883909360fbc1f68923053a063c1a68123174a244421d908481ff026c021801301ae23141da811b08960d341b0893511ba1cfc07f88310fa222bc1f7849b1ee21dec14e812912461ca428c850f0d3606445ad8ba5024e017410f86e50c6609ec38187132402175447c875b03a103fe009916f0d4e0a3447c90e311c5035e06f88c5076a112c1ae88ea81ab1f5c45080d72301026e00c89270136004c07f90fd01aa00a449880df0c8503fe06980290c8624c206fc8c501b223aa06ac09b002605d401489310ad6234a04dc0130f2a24da021c175002500a63cf8013925a0064493802911f2004c02187c11dea23cc2da88ea80871f04198810f002600a421a8043029615342c188f3126a026c2da88e311d6035448d83b7069a0ac488f81911222088c2af40d59da2399c38189111d72150c5e24043802600a43e080d301e223cc06a82c111d5004e01488f901be004c39b87c10662010c0148319021e160c0908019126a03fc0c6862481ff16c42d985431222399c5d2891b097a248a06fc33100260f7c39b83e70f82010c2d4854d09d600a406980f1020e0afc06ac18d01fe24d2009c7c100860c640908012808700a447c83a70f8203543c981f31dea00a42c187c111d6037c49b874500860ba41ad84cd11ba20ac8568ec70aa224420f9c02901a6037a0d6c4dd035a3bca014c029066107461168460835f169439c8dfc82bf162c04c829f125100a6496858302be00a475680ad07b21f042d481130386153427580d503a2246c0f98923044a12e426289111eca2e9421286a50e6606bc2ea42258f8200a475680ad02be24b42c180d503860f640e8891b03e6248c1da81530b5213ac1f385b310ea20e41f783ed069a437c3a88ae5094247320f9c6a106c9074605681530b263bac22c89230d42451c25c84c11222102c88081ad231a0204247415f925a160c01487c10386035475680ad02a616a42a684eb126e1d5c8588ab30d361aac03489230b260d9448d402991e6057c3e081c30a9a00a406a83b1125a160c475834f220a20bc41b881d1d523b1c2d885110a861cbc488920b10f2248c78d88dc82bf057c014810c82bf057c49b41ad88be399c20584dd01d246320afc7c10386153401480d5125a057c47988eb0f26160c1d681ad220a1aac41b8ed31d8e14cc39885b3097213147c489111e0206be31890b4835b23ac4918935220a12f48fb883682bf0f9c32281c300521f0406a891b07ba1d5c0a9810f0b52153427585931d1a01a422c85391686083a014c3310f820f9c0148775035a070a014c92d0f8200641f3815f035e054c3e0810f01ce0b9406a86bb0eae0f747908f850386153407881d1047647048bb8c8f045607cc68c86eb0de21b8c12982511aba35646af8c41197611c401441f3853a063c90980b921c907463e080d50f26070c078858302520fbc7dd88310a86238c49a89110d4e399c48d41c38032249a0afc7c100320f9c0af81af951606b677a87aa82bf1f0479083ae829f074450c414d92d23ce44da41439e023b4a06ac3e701aa1eb2010c02121b5043647988d3235a23aa070ca93145e26b47a88a9081bf23e41d589368027006449b80131269035649881430032249c3e083e701aa044c39b80df0a3624b42c1814d01c2146c2c1814d029e0064493810d054e20dc7dd8ec70a8616cc4ce84c3174a269a0a7c3a91ad905362f7899081bf13ac2a68ab30e6e044c2d3824507be184c06f87af0b2a041c0f986b3095a10b40a784571bde03bc76741078226070c1a240df8e6e044c1ef84eb0a9a2acc078836b0282041c03a8e0b0c0d03560a18019124e1f042a685591dea165406a88eb029a23ca06ac435148a284c5179053069e44141d2833901aa037c153882f106220d406987470e922074413881b11223b3c19183830e0606bc0d68287044a0bec79585e30bba1b420a6c5b511f1050e341864b0032249c3e0854d09d615642ca8143151a26cc50b8583028a46b451a90b11566160430983b302ca1f7c0698f37058614144f086ad087a42ba0a1c019124e15642ca86830c96169c3e0854d09d618a408990b11566160430984a705863b3c28286ad0baa1db421e8db90cae05048578143069a0bd41f9882f106220dc6ee87d71d8e05342c185b302be12e426184c9012a))))) (q (q (q (ReplayFast.packedGroup 6 0x12b446284bd09a2237447983b9054a1882268c3d70f2e1cdc08d8367068a24d40a58e9d10d6228443488270b0643b43a080950eca19848b844bd918a12b41eb879709a20dcc25e88f90bb2054c3ab917707fe238c47982a1063d134646282b909a2238c46e88f305520d641fe8d1289a3231425687971e6a23e425ec8e3097a24d2256c5ab09a11246041849088bf117c88b436186c212b2203cef5080d0dae244836a89bf180451f433d8ad20cf200cc5a9003101a6296806889b3071427a41cb83963e92269c19b062e00d413244d192621e9c46289371d3a21a47548b2711e63a744348ea91d2e16bc47c40d5823603547564119879e06441578fef1c9604647c244cd8a7e20ea265c45b099e36a44498f62898f0ab44c843c19dde177c0e1c3c11e2a070c395872d0b8d088e58182230461131629e80db098336cc86041ef9e7e25ea030c0610b5a187c0f787fd10e90c4e3a0814b0b063a74434886b104e1f5c4508f531fea3af43b280d3012a1c0c18943338a960cca25ece2d1d390ebe0048a6080a3260c1d7404d80f201340288dc28967150406d8126887b10f409e44ad86b2288a23ac84b114211d2253c5cf0ba21d72252c2591bd912862e484a0874b0e9449544a18b9e1a5a24dc65304b217dc231449187c20562237ccf718f613cc680446d847e3112230c65308c23922124cb2916c6092456844618ea20b72052c26301020292225c3ad16c510fe6048c4309e631320e9c1cf03a6352221dc52b028110d66cf80a6884b07dc20ac5f11c21104e37b8b9083d7095c4bc41df83be1efa0f2c1eb1a3e344c0f68be883bb07746538be903ca347a1f9c61520f90fbe00591da87db08ec11a43df98da090462e43dd881602fa1edc08504ae3fb21ecc23b01410a167ec86b51cc2378c14243b78342067c2e58ffc85e7048c153428f863a2de20c4c18916f90a2632a86b0850b184c2584283850a0a2462d828318b90a26147828919990b9e1738cad05d231ca173c2e705e63222142cc6719b20a1467a43b580ea05f209ec13d026214e21d9c593038d0a8e46d82a3120908ce11d8232822b04540b843b1872e1bfc17143398672087a1d7c89d068d0eb60018ad08757337c66d84f318e90ea65d08b8f09e62c3a0f5c1eb17f6079c6a441eb83d607a45f741df896609d41398c6e83bb07745eb81eb198107760ef81dd17f50e9e36d8f9c874b248448c43898bee097c56a43838706132448743839232132c485436b8bea3e621b4c4a515ad02c649580b112050d96263891686bb1a7434f8a7e8473104c52440918ca60244055823886630cc4547871114e90cc61988a030cca27f204cc09912390d6e2e685d30d210d5e32d875c869f0ffc0c142bb84760aea1a6c02d23b90ce60168b9a8663199c3358a70865f417419b819e85f70c9471e428784760a1a17ac5cd23ad0ac62a68e6f1cda4782153c2a712ce19ac4ac42a78cce19a44ad4287849e40148788df6835b041c0d6427b84f60a1c15382b1126e284c17a87a314310bd62c685c101a6036c4938e3f0e06219c37e889e850f0bd415382b104f624dc1438a910f4203641978a8c85eb0a9c15882f5126d0a1e17a87a301b20cbc3d28a9484f70a9c158827b05f60a1a197c103079620fc2aa85a085f7002450782fb01b20c8c3cf83cb001216847a485550fd222dc3bd869d14bd0c8e0048a6285f7002450782f587963e2a158c2b112590b1635a84cf089d0b0671080171b7a2ef2158c29302f223120c6cdbd03190a9e149892d02ee234a14fc54111490a6639982d71ead0a4e0048906851b00244e741ff8a9a044c0ff8ecf0e661bec1a242878012296a13dc00914c909be68982491965039639c80e484c300e42464253832a0a4a122c19504d9089e1168e04844b1a1488e422382a205c210dc0a70b26413a0f9cfcb04d907560c88218826b04d489841d1838e18ea0e1c749044e0e220deced10f99063e21f8638831b3fdc1cf417586d22a9a0afc3e70589034617480d082bb0f54386402588e6009200dc5f3003504a636c826e804717b4011410f86023852086c58719ad007e00f846c820f1534286410186e646d207fc377227503a61ed89c481bf0da48ba40d786e62e7a06ac3cd0c2d03460ea9190815f163c2a4826d04ce0214208409b836a0d02033c75921cd00a60ab845f19c5001e08980068033054c3ab8ead15e242c2004c0090385004e38d90c48013004c004801902ea231200cc09b126e0064479806706ae00a423789308137019c3ca801280cf00240098175002600644798935118a3a6449b87990026168c2c784eb003223cc4628e99126e0eb41ab83ed106245bc47c87570012054c2be83dd105e201c2a48931065e019c48d845f1d56248c22c869f0136011408a91c1053205c204dc58f01be17fc10d4009801206f477a809a8013006400980af0d7623cc46989351ea2002449b40af8032234c479878d1261026e00c810c8093071c31c404581e61052021c0e901a1006600c8927013624d400980450236163c2d180490e6e370c02181531d5a1d5c03440438086004c49884d311f1012604d90cf0087026c49a80450086004c3cc804902a60f642c6817509be24dc77583b50e7e248c22c86a109363c1c457818f0252228406a868523023a0404a903709210126009893711f2) (q (ReplayFast.packedGroup 6 0xffc0b1875707a2169c1ba854d09d6025c38d81d900e201ac09880752086423410c810f1c420e720ecc0970eae169c275859d0a6e04447da8fef021e0e64785865905b9025e3ab80f10a9a47a418b8ed1012e1f3419d80752086076410e41ab91e60ae40d540eb862e03ac188427f87fe030c092875502c602e43ab83d1004e0dd4078854d09d609fc0a39011032204047b4871b0262423212dc63f070e172412d427f8186058c47981ab91ba0f443ab909b03560f1466982a51261096e1c38e51066508d67ec8de1096d08463058fb483b3119c00b8e21073a0e7c169822f0c69070e132826d045a1a3a0dec2ff037a14220b3c22f073d03ae17f914c80cf3aec116822b0596019c0a7830d061e03cc075871b1c09053e75d822b0c46066c0ce889d0b3d03b624689d5091d02e649a80b9029e03b40b3414f842203b4061814f0a9a290411a8a4a82cf096c0e1891b0e1224c20b1c0f10a9a001c089837509d6169c39b83d506fa36ac06a8e63037e0be457383170e36059a0a7c14f0f36252c0ec83e510d237740b18f3910de22443388a4a83b303b4520414f829e096c0ec42358992199473c886b0fae228458887610e06034c284840108e908463cd814e82cf169c1ea873715660df40038dab0c321f1c218414f855a293a0a6c94f1ea22512076c14f0f3603b447c8935018615340b3814d0a8624420a6c4c10b362e8a076c8f90172018411a80ed04220532076c0610a36030c0b38583077e3ce44b280ed12ae3ad42d642358172018411a83bf029908d618c80b9018613c40b383bf0b063ce44b286250b5a255a0a7c14f126d0766888896a829f053c5268061098d05761268d1c829f018479f88d2828f0dd40c882af028d05261ff8c28828f0cec3a940c3924e030c05c87971b2e21a449b87a10b7e24c209fc5971f45030e06189271bae3a8c47580c381861e6c05c80c3126e1e84095c2ad126903b677e89468187249c05c8d9710d237740a280c301da3bf447940ed824a14f42c185ab1e4236d407641258b5601840be40ed86ea0b2c1e68b011cd6188c7f98ebb022603b41cd82c91cc61e9c24d82f91b4e0c2c00340ed86ce0b2c0ba82c8805f00c4017831681b316ac3af87a6818723e406c879b0185036647c80d90f2e02e44938d9710d237747b388f301b203b405c89271b2e21a4413815d057e189c49a40ed924e3f9c46240d981b2030c4938d9710d2293c2df8a4a81b3030c0308990818702e479f89368173018446940ad8a9a167405c9056812f03b4194406180320a4a02fc73d04d9015e35e8d30803305cc2eb814f118a3a742a2886d1db62ce447988c5029e0364030805f0002051c3cd83d702a61e5c2d4811b21621cdc756813f07fa0b5c8e08efb0f86015c84a86151e2e030c1b4817f09d62bcc00c8539070613ec648406987fa446202fc069118a3a744368edb0a8a017c59c88f280bf017c3d088c51d3a21a47548061012e01a40308a0a812f285c5938a1a80d3017c3d088c51d3a21ac3eb805f028e0f4c0a98751073a0b5c1cf8ead0116053c08d80610b5201a41b680e5015a08b4095892701f23dcc3818096815b1d4406c8dfb1fb208d420d8b6f11c6369c2cb91d902b501a602f8147029e052449b83d302a61d441cf822d118a3a744348221073a0b5c75680ad023616a409289270b2a106c09580690e722bcc498863f0e72201c056827f0956186c0d4869d052e0a9446e41259d3a21bc4488869100e03642c18f730e0624c446e91a90d3a0d7c152891b024a0a5c26481d90da9052602f814707a6054c3a8839f1d5a022c0a780610b52052213fc49d124505267ec8235076e106c5b780f907fa00720a3c8c5097a053a095c5950d1217942ea40c381f21c8404bc4ad0039017e49a89370186054c4628e9d10da3b6c43588a10fae21a4754884d0a8a160c39f814f01b22ce47d8829f10ee3bbc0ad87030e0e1c14493855b0292051c330809511e6046c75680ad0eaa0f0448d91d90932198c04b847308e2238c49182b304da017c1a1877704fe347468d84d70f99017e39485190e5a2e940958f2b00be24421e0ceeb1d9a248c2118910829f018447540c3818601840a788c48187231403083c111fa030c47743c1878212f606188f887833a7443588a110d23aa4413858311ca052c75e84c5078105fe275817e895b06540c64371a3e60dc2030c0610bad07ce3e681f281ab0b3c3b1406180c21e8406a893486b31e84504432b9bda483206ac0610f3624dc462854506b20cac03080d503871e6c49b40d5918a15140e180d506b33d6c479432b86e6070c3af8f870212037c14c8703124e14549044329832e0c5a189c96b077a251a0e1c0610f36231447c8e9d10d622844348ea9104e0b942c1814b0e82131475e87650bbe070c49b406180c224c214acf831fdd050e8e0822d041e0b4c31a8191062e373c38d8ddb0285049e68c829518bd018625e88c51d3a21b476d8545095a018418984f507ae06441b988f311f204148e08757041e0464116810105a6017431a812701a60c5c2f68ddb22250c4e0c88373055e1e5c189893480c312b4462879709a213d474e886f112221b476d8869103a160c46e893511e623e41ac82a50356041476f820f00c23bfc06982bf1222249c1948e670e52246c769869b065513d62ec88f889a3) (ReplayFast.packedGroup 6 0x31c5558c9d06723e0c54e8f2c818f06446e7906d052901ce0338191055e153c039858f008a02bc26d8ecd1cce102c1fd918b01d902be2c785a3015e0b242b2407380ce064415783fd018e2aac0398b7f0b920e3c1768a9a818f06441fe82af0f3a373c8368fef0c5e153c2d1844300e60bb407b802309aa031c29c40ed8d6e03b41cc411980de36ea08ac02702031e741db40ff9b7a388400b839d05b20632079c179004d00ae3a0802b1e1a3d4a05dc3c706e900e647b83c511ad00ae3a0814b03220abc1fe8f2d04ce025411082291fea1c0c3ea830f104e0e2a013c1a50072019c013802b0f4e03cc1e78ebb04560ff473581b31d5a02ec0da82cb227a0a640848ff302a60abc0c8829f03363cb42fc911b1b1903ce01c802700ce0abc01587a707fa0f3c0b9815300320644129811900ba28bc549896103361cbc08283c70c5a3dc410b8c9d116206a476d8ee1065a12cc15f8927227a0e641158f1880570f3c0b9815300ce064415783fd23821e6c1f28757041e2c6c0808119045a0b4c8bb8155005605fc0a1863501e6452408a402b83f6373a013c03900ce0ff401383cd059639ac75d817d064e06cc11591ee804f05f40a780670072009c07f83a3018600ac0788147043226dc810899c81ff28bc1b48a92804f00e4073814f00ce1e9c0138067055e00e407f80c30f4e06441fe8253153604cc5558e4b0dda1b7425a8a9307ae26b2013c2af004e0ff4275854d03b21c6c38982971556075403581312069053e01c806702fa053c0cac0c31259053e790875707a20ff43cd84eb0a9a03c40ec8101028e1c6c100403984220f2c1088039003209ea01cc067007208443d3817d04f60abc1fe83cd0186053c50d82ad12fd025e1228096829f07f40a782b30e01053e2a68043022603940fe8195029e0a5c0d98135225508460d2803900ce0ff41f281c7125901c62758070838f0f5439b8e0301860184275817d008601c62a68017156601c40778fa8807300e413d8039038e018410c41c780c224dc7a888d2832724dc15688d2807300e44964155842e08548df901904d900e603382af07fa02e406180610f360f441f2817d0a9a13ac00085a7007206540c981c7040208440aa91b100d6044410e805b04b614e20e3c54d09d609fc0e3862f042109fe2d38155236210a412dc7311e0208b427c4211873e08b42d38f011f6a084430a8613027a0872108c39f073a063456b82d9236204447fd42018b4e423431c85370421071e1cf822d073a169c2ea8f0105b210a48d840398a9a00042d380390b2608040e382172366087a0e3c54d09d63efc0e3908d025e3b3a100c0751d9a087c7f78ccf085107f608981fd0e42010c100821f00e201ac09991b10ace07fa100c633199e47ac14b41fd8e02007409982a48357019c0c882af07fa34ec7668dc90e95032e18b80cb061d053e0ca8193058103860708535085a115a070cdaf096e15e408a406791ba03840bb88d301c2019c0a7893507fa16ac0bc817703561e9420989368357232445c88c7117e221c56480d3113e09ec1e18ba71d79053e3ce80e080cf03840d583cd0f3a05e41fe827f076e053c16580671cd60c3c0fe8fe0835703843ce87a5126a05e40bb88c504020eca0cdc3cf1b7a0634169902681c3038400c892c82570efc4d740e1925a03840be88d3018605140958936828b153427582d681c3066c070819b0432234c0a2835103563d4449a42199312086451b41cd8772263c1dc83c51439066e0cd81a5817224b20cdc17d07a21d5c84d892d01860ffc2a684eb07a21e6c3ab85a707fa06940ec80f10e36096c5ed81cd033637fc087822d073a388478088ac834b1e6c1e883e507fa15340d28039070e0732209c73f242224c20fec38f03f90ece47a88f70e7e28d490888ce83572a4c54c81ab14350e1e1d9838686cf030c1b3440f8eae38841cf43e587a21d5c02f43d7818629f451786a10ef90806100893687a7293c4c8894b0aae287a1e5c0b904f50ee61dc83bf130d01160cd800d0a92163c022414d829a24e2022c045014508e61e382388783291c1dc8a3083e71d441a9859523c2141c6d3836b007a07ca1dbc5ab04f50e6e1e5906686eb0f2c467420195420f1c4108fa6828b05143f18f4d0a1e08021b4cf5113590d9e4ef8973137e3d444ee435f80c2276a1a1c0c313b506962a683430349017e008800d235d00e6051805f0071070e8a18968814710442b2405f8b263c2c7ef8e390456003c051805f0be6070a1a1ce0d20562ee4282800f1c723c2a01cc54d0b263c2c01c850901de363c6e4805e80730d0c20b803903850d0e051805f0bea070a0d2c54d1c1a47842848f0b01de06946c743298b56153427587a705af044c2d387371c7a0df2164d1bb081d0ace0ca8193021e104c7dc868b06890a9610f8633052d0a7e37285e70ce90a5e36e86e50c5a17540c68dbd045a3d2a13fc2d71f59049608786fb1ef9037e4de8a170c3e284204bc26904da08ac11681930baa2274072402b812e1e6c0618125035602e413f800786ea03c42a682cb1fe6001c186802b01be0fe213fc14504fe23ca0d5c0c3017204941ba809703561e6c0a2821904ff3b0449b4219855a28e20ecc0e701e2153478f83170622159c0cd81bd067646c20d5c3cd00cd025e09280c3017209fc3aa81630356))) (q (q (ReplayFast.packedGroup 6 0x87c06d876d213e3b347cf4007803200440098797000e010a019c0190065010e02489ee8067170c1fd80110f42030c2ca854d1dea001c0198f5f03a21ce43088e32806700440618595022601cc0098797000e00cc021804983de24da021c3ff0f42153477a80130b2a0ac427580e701b2032c2e9874d0e1e0774281867f06d6144c46591bc8067004c4f783ff0186165477a8013056203640ee89c6802302e4003c00701ae16ac0be83ff00e2001c3cb879b2162035c0198013141200441be83cd06de044c8f687571e6a024c7378b9103ea048403880131412169c06184eb0a9a086c03385091566026406991ab009100ce00986950252193434885f500ce030a008c36f00263cd43cd8797028a0ae406a40078022004c7c385ab02fa004c00880070185004603085ab02fa0044038801306b200443d083cd06de044c8f680c30a9a0484008806100e2004c02182b5006639bc05f80911722019c7ef83370a12029c04c916101a604cc09a90c7009301f46218bcb18920194600404387fe004c061854d065e0f341b7801100c201c402185610ace15a42c98fdf043602641278c410dca45ac34b834b1bea1362021c011079a0dbc03880c300261534197811303fe01cc069813301961b9403081dd12ee0d2c0b2401180c216ac0be80c30b561d5407683ff06de044c2ca80730026101c3a883cd23da010c2a6801101ca0124099806b0586388400b81670ba901261e68069042a012431a81b31c42059c00b40118226165420387510a9a13ac4dd832504360f8c0e88271037e0bec446837b0022016c19f81410d6e0e641ce84611cc208d46d38501067a2e5c377843713f207845ff40738a9a01ca076c0c30eaa0f341b7811323da03b41ff80db82260dbc0728013080e153406c814101de036c06540ed8186004c1e6836f022647b415c80e78b2a004c203836f0a9a044c27580d9028203bc065876d23c2036c060873909120d244658e3c81b7165421a8d9f050d03662ca84070a9a04cc6e985070eda032a06bc0131df501c603880c281ab0f3439090b10002004c0898e7506fa0b541f98615073e055c06a904d1fda011a06acb1f200a394c70f812d20e600746db80de818f004c4714071803201c205fce6f072618cc24b8d9101a901c6038879b032500ce1b6811301ca0ad40098033049e029c05f80c6806715343729041043e181403a81330066142206ac5050a1215a42f68b74819b0e547ec808c818f041c06380cb849e396458f40c78a9a044c275860520821ce40d780670692383c24488ca817f06b48208ecc80e3006403840bb860206f204fc547163d025e838897920e5024e0098078812339bc1f440798f722c7a038c5c300f2153400980d90b4e058c000821b07aa127c1be87370a9a044c275875f017202447ae8f17028a010c1be84eb0a9a2acc02d836f07aa01c48d58093170502463af80b900860f5424f837d09d61534559805b06de1cdc2d381130026383c7058ca105ae01c40ab817f11be0ffc68e8d5904fa31aa03cc54d02260dbc275875f002616ac05c83cd000e01e404880d900021cdc1be90b1038e3d740ab87c481231d7c05c83cd06de044c03c854d0086004c00384eb01b2169c000873715660df4858821b1c1e380c251807102ae05fc34a83831ace31141ff815c80f31d7c194407381de42ca033c59323c1017e1c1890d06ca24aa01ccbdb068500ae05d80388027004c3d18045005624b40098797126e234c79f88f8805700ac0be819507fe010c2a680130b2a0ff41e68067022647b43a8805f0f421e5c03980910eda1c543de8079044d024608991ed01ca1a2404b875100be16542a6804300e640bc20887152362381422e912b036601ac701822d0cbe14046ea8533058901e6822902f04d901ce0218595022647b43a8805f03e6369c57c91010cf23812033c11323da0b2c75d80e704aa0c9c0dc405d80c223c2015c0130f4600ac026c17d008b0184496402b82e6234c00987a10f2e24c449b8ee511e5009e0e189b4802724d4033811503220abc013802b009a1e94022807307f6004c3d281910b1e152427585a3055e0ff40bc85bb00ba02445cd8049211a06d408e807916a90246766840b06060d04788844f0406113202ec4eb062e399c7b48b9b00f20474846404d804e1e941fe8115004e1e740338191009a00ac2d182af01e616dc1fd805d071e3a1c7818ac1153a38a400d810b20de024406a809f113901760c882af07fa0c5c065906f05da43bc2698dcb1e590136015802700ce0ff41e687a50b6e16ec08a82cb1cd6042475d913d036a06cc115804d1e5a38a42f980ed007a03fa026c0351b1a03fc2fc80ec8057009c0268115005602fc38180670b4615240c881790f4a0abc022807300260174069920111f102fe03382af0f4a01141fe819102f22b7469d81ab0ba202fc06b405d89d606441fe830d168e399c066908d01ad00ae0138177124e161408a806700ba034c015804d11f10176013804d022a05e41fe806703221e743d289270b0a0abc1868317153a1c0c74381251e5a017404a8229029a036c7418103020a2602057cc73197a13cc66240a38d92347a039c58f0a9202bc00680a2809b009c07981150f4a019c0c882af07fa01cc06385490b1e011406b80490c1a18440268214818f019c0c882af07fa) (ReplayFast.packedGroup 6 0x8e620c823914390db617f900e86d7003c66a4369a3aa0f6424580831b261dac07143658bee00ec0b343638f4605521b0c2f517550d6e8ea8ad103122302194c219044202ac0b143198ca60d6214cc2990b9a363a156c27f001a458205bc00911ce1e9405b88cd00c223a205bc00911ce02dc3d088ec816f02dc47480090f4a239a05bc00911ce0ab405b42df8b960ca2098c52d026103361cb80cc84730c6411c42d785ae0b7a157c2af018d092e37f824a837b06f406340a5806e02921acc3ed018d05168028144849f1bec2ea414b849e052a059c9230166234a1abc0090f4a241a072c6d90dca18147cb853501c90d4e15c845684832d445b1824117310d462e785d30ca610321a6c04704ca010a1a5c2ff03dd092e1cb835683b72ca45cc824b16c5057e0ed815f06c2254a1a4c45b0cfa420219fc2550321070e04581fb03850cf60408055002d0cde28e843a8227182c08943318dfe1d72197c13303050cb624184768217149c276861b02150cae32885f5029d0bee2fb81248067357467a82411a3100662fb82fa802300cc00886cb00310ca62e7845d0e9d0c9e68c8c41047e33d2192c06114b50c5636c861a84772dbc1f640a184760282039c23b00e50bee11d8e2285eb08ec17a4071847601c2178c23b1955088e11d822285bf08ec4fb40cd8476033204bc23b012d024611d8090819708ec0654079847601e216ed14f11c50b668cb88e285af08ec19540eb847603aa11ac23b04690b2611d84ca858f08ec25042c584760dc2161c23b06990b0611d9008825b08ec096428584760a1215fc23b1be90ae611d83ee856b08ec23042b384760fe2158c23b09210abe11d845e854b08ec198429f84760d6a14cc23b1b210a5e11d8406852b08ec7c8428784760e9a10dc23b0435089611288e28217042c47140e38476038a13fc23b1bf509f611d8462818308ec060427184760b1a136c23b20b509a611d91fe84cf08ec1d0426584763fb2131c23b05b9097e11d840484bb08ec1f0425b847646f212cc23b1d95095e11d8978825308ec094425584763e6a129c23b22b5094611d8f9c848b08ec56a4237847639ba118c23b157108b611d8fd6845708ec7ac422984763f52113c23b22e5088611d9168843308ec7ec421184763262101c23b2289080611d8c0a83ff08ec80041fd84763dd20fdc23b1b7d07ce11d8d4683df08ec81141e1847639220eec23b169d076611d852e83ab08ec4b841d38476378a0e8c23b1bc1071e11d8fb6838708ec58141bf84762bf20dec23b1f0d06e611d8f2e836b08ec70d41b3847637ca0d7c23b1cc906b611d8dec835708ec6f341a9847637920d3c23b1c01069611d8698834719ec47141a184c6238a0cfc25f11c5067611d81a68337095c471419384ba238a0c8c25911c5063612888e2813b0274471417f8322238a0b3c23b0345059611d82b882c708ec118415584761a520a7c23b0d2d053611d8236829709b44714147833a238a0a2c26511c5049611d869082470d4c47141038d1a238a068c30105fe050a009c01311c614240a340a187de02847108085073d029e5a88b63047a2ca203dc91f08de09049028d6280e7483c048401f8026238c04a800f0492401412786d70ee21182007c01311c60ff40078afd0bf6417438c8dd907f225bc17287a10f461db41ff846900f6007c1268c9300e62ff200fc01311c611a46f683e70c4234346418d1b17d20c6c091801f107a210c068882519a20d8c20a81e4803f34848b38025003e347c21986411a3901ee1fe800f0eda004c2fd896f11c60ffc23487a320ba0fe457e8c2518122f2c039c12303ce049449e4049863620546fc8362801f0ffc0098ded001e17dc0d1803b080600344c588e3124e37ec0a1400f87fe004c0a2896f0b9217340a587a3001e01cc4ed835f009205f2039c14d0aee15b42b98567002605144b785c90b9a052c4b88037001e0ff46f681e5014e0fbc1f08b2b091a3d8403d8403062201cc2208927027a0cfc081414d802605144b785c90b9a04fc053414b8ea2369c09f80a907f63f7a0a2c899001e004c6f688e307fe0fec0a287511e1e28ac0a3c11d124d051600983ff144e011a007c013209a32ac0078c0707fe011a007c013033e003c00681a10b9a172c82688990ea2051416f83cd138505163a8801313ad050e215891f087e08fc63d84f319ed01f63a8807c8263148429a85330c11049677a8342823b247c21f824d1926358c2798d72822b0e6c4be41138cb21752084c0c3151a187c533410581862a32081c91f03a60eaa04fc013013e238a07fc2e504f5014e298852b00a638846e68016817f0fac05f80da81e700043d340ef96d23d5458540ed8186284a073c5932082142a05fc2f705e202fa06dc3f71809036612e8dec81af28d43348667145103560098978817f30b46854093874a12fc04984c3122d024e25f89148087099c0214073968e068c2e6871700e501f61e78378808f011c13488e280e70b8c188407181023e447f6831480cb1db4390405788ba1944246404981723bd40614011853a004400c4043963e238a019c0331a5a34cc35f8d34806700cc36486c31a6d00ce02b8d2e80332b6c36386cd1b11004636286cf1b09001e1fe80190b5605f41fd80110186004c2038595022601cc01980070f4203941ff80d90196)) (q (ReplayFast.packedGroup 6 0x2d440b0862f08aa01d407b4005804a06b414e803f09d63e942fe84ed09de14a428e8b8516f609040318ae30902021400b85c5023218dc0fb8113169600140c2418d804a06345b184eb0a4e14740e58b98831b15cc2b186610ee613ac0128fa50bfa149c28e818d046e067c0ea81cf848a115426d83ff1c5d067e01281ad0cc200fc2758fa50bfa13b427785290a3a09040318acb090202145b580170b8a046431b81f702262cec5ef8b72831b19840a3c009018e15cc2b1877314c504e616e82bc814b124c03fc2dd09b61eba012c0a516c609ac012830516fa01fc0f481e7039e2e545a0861105f22ab203fc26b00fe05fc063828c814b09ac03f814702fe031c01282ff060a04e40c9818d033e02940ec81d71731076630889cb0dc20af20ebc0c70a5214ac1a38b8f16fa2de45688b4108e60c740048a20814b149c28e844d04d601fc0bf80c71b8901fe135802505fe0c2c18285270a3a01fc0ea8453071201fc28e852704d60094182830b05fe07542298207027202945cc8247171e2df45ca8b5108e618744e981d7168107562f88230814b0294568407f814a009403f83650343018c568407f8a521474135802500fe149c2268453014a08fc5a8803b027213bc0cc8ee703ea3fac13c8063050e0582031c06316c501fe13580a5047e2d4401282ff061600ec09c85750ae615c427684eb09de149c2b1851d03b217c4089844f02ce068431b877301ee01fc0bc86ef07f6070a052c13923a90096052826b04fa0c1c29580251b6e04e41ad40a584d609f4183852b004a36dc28e8527089e031c7ca4025814a00941c48b62804b029413e85fb004a09145b14025814a09ac13e85fb086605fc0638b8f16c62e640c991f90bc22b445a88473004a1924422888b048619ba052c0a504a22d4419b81b103a90cde1d6826a84a309ac14e8250850f0a1c30d40a584d60a740528251866e112a0d0c6e720f10296135827d0a3a149c227845300060a7456881a10482084c05281de83430c1c0018ad1053a17ec0bf81a104a219740c44337827202a2148c61b139503be077829100062ba2148c0ef00062afc2798ad884d713b4275826b0bf61c8a135c26b04fb13ac1d4892684a31b7c31589ca83ab09cc57d413984a204e426d84dd099e15c429385290ac614740ea84950bee09f42298389056608fc03a81f516a2058466a861b03061e5c35a427d84fa08240b2427d8bee08fc5a881610ca618bc13e41d584a204e4242829103aa08241ed824083130cdc5cc8b6303122e743608964852304e4242803704a2137427785270a3a114c1bd8241010a0a4400b437b840e0592148cee713090a2e11f8b5084f32b2c5628279157508fe568823f16c509d626d84dd0f5d02c603080b084a304e426d80c70302031c00483248293136c0c141398ae2149c2b1851d091a123c227844d03b2068206fc1e1018d036e17b8c08817f02fc1f580db01be08fc68882e91a2d037e05f8139187d03060a480c081a303440a240c181821b6406f4139817e30141748c3281bf03cc06f83ff1896307413a8c2481830fec063893106fa094407980c105160ffc09c428b988e1b146254139818e03cc06f832706fa094460d828b1855030606380f306fa09440aa893101820dec09c800f03ee0a421c5c00700c200aa148c2a105210df62fb837b81be03cc1ff814486f3018454940df81be078e0bb80448293476406340df81be2c8c1ff83fd0292194c07980c704de05f43d086e5029e41c42f9837d0266087c0f688dc8293194c07980c702aa030483c86930f2e17ac1ff8e6123b2031c838893102fa05241fe83fb09ce16240f1426f84de30d20a4cc4b0d8a1b0c0a441e39262031c00f8c41186a078c4f2897513b60f2400389c083c70aa40f18c0c86c733e42368d1c85eb05a4063419d818e06741b98166858f05140639047007e00ec084c143124d037e06387a506c500b61ff80c706ea0514016876d05ea04241638fbd0916122406f836181e247f206fc0df0f4a05f20f6c1ed17a50ce61b982170672152c73142f586ea00b42f9876d07fe031c0538145132a1c8438e83610df21bec245847b04da2a741fa8399056104261ff8375018e26540a280a7005a1db406f810905ea031c8ea87130c090bd62f990411f7211ec17a410987fe031c1ba80df0f4a029c0a289950ad215ec1368109091247f40be4109828a03ce8ea80c681bf0ffc063814506ea00b43b68155091207f4327837b0252029c4ca826d0456220c28287a70a460fec3c8402d87fe031c0538145132a0dd41bc837b07fa0e0c1c591d5090a1224033802d06d20f642f586871b2641cc0798317026601a42288109068500b61ff80c7028a47542428489005a00d47d48317003a037c55e863f213e184430140df87fe031c839902500d2037a1c5c38302f90e1e1bd865101c61a4c3b5847a87070dd41bc80c707fe05141bd87a302aa05e42448add04ba43bc11e437987fa0dd41ff8145018e4754339867d0912122c37287a10f361e94053899506f20c5c187826d066236f40be8133025e04dc033806907c60d0a1bcd1d5016e0de400e806707760a521bec317003a02da1bdc7710916055211ec1451ba202be0a280c7124e2a5c48f846f047a02ba1bcc2e505de38dc00e437587fe010a1b8c92511a90dbe27780c91c25) (ReplayFast.packedGroup 6 0xcf40dd404f804a0014001817f007e17f40ce84eb1f4a013c54b848116c62e645c986cd0545013e00180230895000e012803f0bfa00140ce800309d63e942b885270ac6147411b8e0d056e082c14d845505ba136c8e14023804a00fc00284eb09de0c1407e4005804a00fc027818b004a0014706805109d6075c011404f800a009401184a516a213ac7d2847f00a2149c28e845504260cd2011c04f004a008c00281ad00c6066c5a88051018e17f40c08b63037618444e586dd0161013e0128023000a06b4031819b16a201442fe835716c638440dd4023804a00140d68063033613ac7d284ef05b2031c2fe85750a560a6c0d8804f00da36a4011818302f60d5c0864063804a00140d680c700061d7c27580a480a300940d680c709d63e942b8856301b204e2011c5270a520a42002c0030ebe00942758fa50a4e147402880050412081c13a8454800b008c012803f09d63e942b884ef0ac6018c03a818d000a0874223806f0926021400b4005804a01d40c6806309d617f427684490c6e044c002818880eb018c028802300061d7c01284eb1f4a17f4276817f0e4a01d410e8445001239ec5bb8bc3176a1b3431b8a5e80eb15c42778563088e01bc16c849280c7014401180030ebe00942758fa50bfa15c42768563152e11fc031817f05ba068c3928635001239ec5bb8bbf176a1b3c52f4063804a000c3af85270a5206340b78cd5062a0582028c02300061d7c27580251f4a13b42938529018e0ffc0c6806302de0142031c025018e08dc03183ff031a00fc2758fa50bfa13b4277851d089612040428017023201bc31b819e80c70ffc29480c7004a008c001875f007e13ac7d2857109da13bc2938563031a001410e844700de005c042849300a3335418a8604800b009411b8b7d0a5214ac01182ff068e000c31b816f16820014333828f146900160028b70804713ac0128fa50a4e14740f881f703ea0a6c22a847f00460684063402389d600947d285270a3a07dc0fa845509b613748e180038006014403180750045018e01284eb0892018c2fe84ed037e075203ac025088a13ac22480631f4a17f427681d9020601fc391830b02fe19744e5862b031101460018063004a00fc2758fa50ae213bc29385290a3a01d422a80e901f6031c081818705b2027408c806d03f201440af8b7c81f7149c28e8455004a13ac7d285fd0ae2158c122818d07b61db424940e98a4e147403a8455000600942758fa50bfa15c427685290ac603a40d6824503ea06341ed835109261754094861a81d3009427585270a3a01d422a8fa509de031c0748a9705b201b43c583af06ae060a074c003004a17f427684eb0e4a0c2c03a807f089501d60018025088e018c2958075061636dc01284eb1f4a120426d834f089501d6012806309de38940128237018e13ac7d284db088e14ac6db818280c713ac2769074800713ac0128fa500c6000c10681ad007e17f40ce85730309000e012803f0bfa018c0ce84eb1f4a149c28e8003046e06b41bb820b02921152001c025007e17f4031819d09d63e942b9812300ea111c1058e0d05fa01fc0018357044a1a8c3d54003804a018c2758fa50ae6048c03a844700fe082c70680fb007e17f40ce83af027603a45b68baf00061b3456f8a97176d03a627580251f4a082c01f84470bfa06741d78ea71b5201fc2ba84ef0a5214ac0748a97032244d400b804f021605ec086d19302e103a607486cb0d9e2ec2074cb6b0d922dc203fc4eb1f4a15c429385630a3a072c0c9849280eb009401f85fd033a13ac7d285710a4e158c28e829b00fe1152031c06301d201d42b985630ee6051c01284eb1f4a17f4293851d046e0bfc08681cf04810436012823709d63e942b8856307b6124c26e844b07fe0aea03ac10d00c613ac01285270a3a072c03a8237031a0b2c0f040e9821a018c275802509da13bc293851d01d20db4170816d0396075e54b844a82df149c275851d004a072c0d6818d0c5e05820b6c063021a03a4012816d03d600940b68ab5048213bc03184ed021a03a417084eb08920db40b7862b0c1606220b7c17f0bfa0e0436e89ca81d30094275803f1f4a15cc16582371c1a031c09181d90c6e03a43d4410d80c613ac0128fa50ae6149c295851d22820bfc08684491b6e075c063812302fe079c0b781cb032605b20f3c4eb004a05fc063852b089236dc00181e7152e057c56741e7804a05fc22281e682df2d7c0b7893f12920d544aa41e7818e057c5c08b8503061b341ab893083b3066c0c8816c83af018c8a082ff004a13ac086844909da17f40eac1ad0c6e18bc104818d02c2067e0898188831b13ac5a88241152e08fa086c06322820bfc012852b00ea06b488f810d004a13ac7d2803f22820bfc0d6852b223e13bc27682e30aea15cc29385290ac614743b98d9f2206072c54b847f047e115408c8b5103ea0e347f5861b02e20a143cb817a821b00942758401124e28dc4b48323021a030c4298a910f3a05dc54c8e9f136906160918322814b3e942b885630149018e031807589d600947d285730246031c1914063831a0a74012803f09d63e9427785290a3a06b403a824100c600145be8b7915a212040428b93002e1b342e281190c6e07dc51a831d168101d60128237062206b40c6829d007e13ac7d284ef0a4e147454b847f047e)))) (q (q (ReplayFast.packedGroup 6 0x602098c439014e186c10b85350262057c01683fb02e105263b685f3028e053c245826c828f1db42f985d30c9e19cc13884ff0e3904ee3b685f3029e122c0df89d5014e26542ea86f904d904e61ef8c5e824b03dc7f0411782c608cc00a8d2680c70bbc03140fd895e12d42168fea81631664058407780ee04b207ac0f500ce03f207ccd1d0cda348a079c14d1e0606ac05540ef8be60392046c177018e0ffc2dd83fb01190276063831902390236016801b011a0274072c65302490346046809c819f1af469140af8f4a24c2051cd25049a3132046c6b70355022604486cd014502266b286cb1a3901f6623846b1a3d01a61e7839880af031c01b84bb07b241bc188402f806e17dc1b4401d842205f2001c01d019e006c00180370106005c15c80c6803b000c063801b018200741a5848b1ba212242fb89270752015c1c387a5005d015e2d1802e80870ffc0ef402f8006006c06380c1003a0d2c2458dd10329000e063801b005e0ab40128771018e006c1a5802f028e03043b5800f0f4600741ff819700ae000c021892700d203bc1964069818e086408b400388f211fc709841b00063eaa02bc0c7069616a429884df124e2a043dd911f02f900be06383fb07fe0c9c00d80c1003a00941fe828b084219dc3b587970ee21e8c2fb82c703e600bc23f8e13019e015c03482cf000e38140a8840880d3033c17185d100d205ac81986b903bd01a605780c680af031c1ff828b004a1dac21080c1003600743b882c703e600bc709847f08f20d2c1fe87a300fa38840be833b1e3e3eaa017c0c700860344493402587f6031c00d8057035a00bc17e80c1004a0b3c07280c100ae121c1ff80c70036335421082fb051619440128069003200bc16682cb0f4e05dc0ac80798112077a034c0c70f360bec00c864f093d009600d802f05fa0ffc0638057007e030424382ff003a009417d8019053e33543278421051604e406782e31c42054c034879d1f6a148c76887bb067605f2034c0c707fe01a2012c01b005e0ffc06380570182121c3cd86e50f4a1b643398079011a0cc48918025084204e40a880af9ffe0c9a012c0c10ce60092046c3ff003600bc02b879b0dca1e9436c8079018e030417f801d05a618140608673090e11fc0ab834908f2023489a8045017902360ab80c7035a092c0468ed10f76000c213822d076a115203cc0c10ce60bf406381ad007e01e416982d10c0a005c21781b70c36087429b806b0096025e7c2817c80f303040638331067e448c2108e13019e05640b581de80d300ac1934057805e006c17f80c70182007402183ff018e249c0a18cd50f4a0652021c593241900be060801b018e00740f991df03de08dc1ff8109003f0ab4063401d837e1bec180876d229608dc073401b87fe031c00e801b028a052c12488cb0ca61db406085f303fa093c3cd838f0496164c131401b81e6007437d83ff018e006c021898d03b602140178397072a0fb422e801e805f0ffc00d80d50085007e2e5857d05be164c38e401b803a1bec1ff80c70eda17cc2458489090a006c7268995014e0974171801f08f6038c02b879b1e05007e726802d02ee0ffc06383fd087204a43b683fb0af6020c24f812d003e1b943d3401f82ee0ffc063809700d200ba00dc0c70036051c0a9802c80371224245801d0be61db41fe83fb07fe031c8b581fd049e1b943d2838f1f7a006c1b08a3f0606007c7338505005a10e4839852505860ce4017c1ed06bd007e726839708f5007603c80c107fe031c00e84eb0b260fec00f85a9005e05142448dd1006a09b476481c70af63dda017c01f07f601e4060801d0b26031c0a3802f1d9214940bd401f803a01e4016801f005f031c0a380c10b2613ac1ff848908f2232c2be839701bd007e01680c702de007403c80c10b263b2428f80c7005a194c2758262803b052409d807901820ffc06383fd015e194c4ea801d062e41bc1768255005e00f41cb82d302c2454412c813f1262184410a801f06860aa40e4401d81f20074076417b84a605c2057c14900f20ffc063814504ba43bc0574149827601e406083ff018e05243b8848b090e164c0a2865302da05061ff83fd028105b68a8825882830584099814082c3031c137821f02c105261ff80c7029205140b6816f872e08820b6c07902920ffc0a28653018e232c124826282c3031c83881ed0685052603c89d502e600b20a3c57b0ade15d42b4839504b504ee3d180c700f21e94060859102ee16ec1c18653024a17d418c80851ef101e61fe83ff008604ec1c6839502960214063829500f1050600e831701d901e618b807907fe010c0a58085018e0974162407987fe031c003827b00f242c209dc3ff013d037606e80670775048e42381230d961b046bc4123824635da09cce130655048e3628d7a8233037414b83ba821b1a04060410b816e285a081c52300e503ee00489cc81d3193c3ae40d99a260bac68640b188ca15f2052c5370a4604b414a8140813b052c065826123a901fe6388c6909e6316203ac005061a02da036c751044d0146004805080c70c3c05b4051864a0602027cd930699009611980c6804741bc7f0400585ce423a001c005000608140284003804a00140118003009e06b4105820d0536112a027c025007e13ac7d2857109de158c02782dd16c6066c5a8827315f6) (q (ReplayFast.packedGroup 6 0xf341ce806922160172034c595019a097a02ec0c7124e376408e405780021d44063823707f60e740d38da70b2a249c885811c80a30934051403381b600f200ec05702150056028815d188900061fd8033018e000404d801c800300041fd801d0066035403980070812000400e8007002a1e6c546804f152100ce00a801d000e01a400083ff07f6031c0238033006e0174038879b151a013c0958a4680bb031c0e3811b06a5007602e879b018e0ffc000801d07f600cc00a80b90471017606383ff000200741fd8033002a02e4546804f078100760638257003a00541fd83fd07fe0004063846900ba0204039806d063628d402780b9146101b6617824d1a19017600a80b900020fec039879b0471013e06386670101007608b80c6802b01a41ff8001018e003c02781a9003a069416d8199032e017412b8079076200540364079818e3c3c3b9892720ee047202ec01d0f2e0fec1ff8001018e00cc03e80c7003a0ffc00083fb00661e5c11c401d800201a4063804f03522264007879707f60ffc003827b032e007402e8071881200ca00ec797000e09ec0638257000e000403480c7009e06a444c87970f4224c400783fb07fa0ffc0cc819705fe017400e9137084a1024091401d818e125c00990771d9e007202ec0c7023605c411181c7008d013e3cb806900020ffc1fd80c7009e00ec0df889900f201c402381c700ba0214003806101860a5c1e94085881205c408d823880bb031c034804f00760ffc0008071008e071c04a8079037e2264069879707f6056c3eb886b010a10240b8813b02360172042c0c7000e030c74e8297062501c602780690002031c0388085018608847874085818e021403c879707f6102409d805d0137046c1114071807601c2042ca4500f21e5c003807d80c23ffa03cc3ff0002031c1fd803300d2013c0df8079029a089c2e785d3027e02a4039407987fe000406383fb00660214039c0c7010218841268c4080e304640ee404f809e01a4063806101860a5c0be404f818e0ffc00083fd0f2e09ec188804f08961dbc1fd804700e210242d4832880e3011c5c68328809f031c12b87690ede1e5c1fd83ff0002031c1208033081216a4027406987fe000404f40578cce2852021c07b0402249a017c469007a0364175824d185d0006063800105ca0ffc1fe8003008600bc73980708087001401282ee8003015c1ff800100861b640348071818e078402186d9018219cc3cd85f700060fec1fe83ff018e0c9c1458421017201c411c811b06823c7404d82ab03bd01a60638e4d006e071c0ef40438182010c034848909161e9c06382fb0c9e00641fd8791020608aa034c043014e031c17d864f0bee0394160801907f60ffc06087a70f2208ac291859300e611fc1ee836301f21b3c03e404380060ff41ff8069008601e2053c0b9151901e62fb80c701ca0a7c0608311046e039c08440438bee031c072806905f6193c00c803b00f2029c3d38173018e0ffc2fb80e507f600ec145842105f6193c00c80c10f2214cc393804302d619442c9845901ed029e06380190bee039417d864f00d202e41ff83fb064e102405c80c707fe0fec193849f039901e61ff80c7051610841fd80c1065a032403c817302d603dc07084e480f30ffc03c918480e302e42044069818e17dc0728019000608a403880428003000c1fe83ff00ae03040638001028a00b4245825d02e601a414f80a7061e38d411e40a78be60094186871e80d301d403480628003000c1fe83ff00ae030406386531c9a095400085930906121c65f816d20e2029c012807503f9029e493830f02160eec367891e8003031c12a808f07fe393446582490356194c00183fd0afa029c077829f061e000407440a787fa031c3cd80f300c5015e06080c70b2e0ffc3b5802f014e393412a81ab0492232c055402f87fa1db4086879700060fec1ff80c10d0e19dc063800f01be04c404d802f028e0c9a017c1730b52000c063822900ae13ac017414780c2291402e813b877a0de204dc11b01360d1439985d48263037c3b5876d00060fec1fe83ff0f2e04ec0988007081104ee06085970d0e031c193822906222e2c5c6826d018d04c63cb8ffe814f029c14940fb88b63f8a053c37501f6165c3b683ff0ed605140538295047903ee0638292815f154c27040a381020a4a028c0510103031c1ff8d2100ca0a8449840658d7602bc49683fb1aba1e6c1c5403d814635ca014c35719a900962f981bf0102051446582490ca61db40fe814f00ca04c407d8025071e1c7437486e50db203c46de80290dee0e1401e836f215238c407b843d1be10096040876d00ca03ec01283fb1e1503ee0df808103c20512078c6e9055e123a032c13101e20c2403240f181e202040df81450ca61db40fe86e520e209bc0f680fa826306fc04081450ca61db40fe86e90be6053c12488cb0a0213fc323826281f706fc04081450ca61db40fe86e506ae0604078821f00c203ea078c1bf01020514329876d03fa0d5c19740a7810a020c4ca80a708f502063b68069037e27540aa81fd132a029c245864f04d901a63b681bf13aa26540538147027617cc0a7848906ae1b6437286e91f7a0e3c181830909fa05242bd82b901021cd43d58f0300d200b2040c0f1014e265401a8f19010204c430c8e63089a2e6c7f2811b005a) (ReplayFast.packedGroup 6 0x168c1ff857306d2013c144912706e204e2008c01902ea066400a8013006e031c0e383db057209748ea80a107323f7c2b9856d1b7a0bfc00181a70022007c78f8ecf018a05f2008c3ff0f4a24c40bc81770b7616e408f80fb0c1e1ad4008401f87fe031c00983db0732000c00c8175034e44b417f8927006e071c0cc80a11b7a1d643ad91d5014601ec24087bb0c6a022449886f30c2a0a0a00cc013006e0ffc06382371ce6099c1ed826523aa44b406e8042802b004c01b80c70eae0282009c3fd07fe031c00c85a70f2e1e743cd8013000200741cc8f0b0d6e083c3ab819719aa05f41ce8467034201cc0ab8e21006604442ce8927002a12e400f849508021eec19d84450592034c01e8ad7017a15fc54682a11a3e033c0598c60803f0074088859d07fa0ffc00081750026139c5f98553172e07dc06380c3005d005624980151f4a463402f401987fe031c00f85a30f4616dc01080190052068419440198042007c08081990b6e1e943d185a303c60ff41ff80c70516011c193800301c600647ff83410bd2077a010c3ff0042011c00183988043007c3d1802900e604040ba81e30055007e00e81990002007c3ac801702ea0b941bf803103c60714063803f037e1c74278817d0242008409480270056357a010c3fd07fe031c1f3846900e60114024804b1a1e0084642404998420124601404b80da3094641802186360082022c0c707ce0204126806d0092302201fc01d0332000400f8dbd00621e9c31680170ada15cc0f183fd07fe0c440be803d826e04d40978e62805f0a940b48c1718620c844784027808a000400b8399003a031c00f857b038605d40158c670502188200fc3ff003a0dcc00b80010d6e3c2c1cc8175032e066401880c7204e0e742ba856f02ae388401981d104c609fc2e785d3005e009c10e805500b2016c11a801f0de61cec29c803d015e05f201ec4950bb605f42ce841e803f007c2664027818e00740008017073a055c1cc827f1e1600c40cc9027032e1adc3d386ed0c6e124c20e802706c240f2013c001003a05d406182f5004d00ce035817c8063007400781970002005c1fd90171c42055c2b785750f2e1e843a8893108ce1adc785839906e60ffc0ba8199018e0ad413181d10ee63c3c2e780c309aa00c41ae802f805e35c2018c0fd085a12dc02981b50096063c10e4017803a000400983ff001e065c0cc82ff0ea20c04001807880270ffc00e80010026000c0238397072a031c0d0819509be005c01882190afa164c03080650cd629ca018c013032a05f400e80010f36031c1fd830105fe0b2c0b9854d1da24764013c02b1881005e0ca801307fe000c023801d06020bf417f800105a2031c00b817323d215340d6803f01763b44274833b01320dc47f58c00802f007400080130f360b2c5488061004d004e00083ff0006011c1cb80c7003a0bf40d082ff05960b4c3d385a7002619640d9878704c6005c2c9805d035a17f42ea81130c26087409e804c802f0ffc0018047018e004c3d381a10b4e1964000839704c600741698599002e00c435684e280630c0417f833309cd005e1ff8003008e031c10c81d3003a000418082fd05fe0b4c00a80930d5a12c40cc852101d5004e1fd800107fe000c02383970f4e1e4429b8523018e007417e846906020bfc16582d10062004c0d6803f0bfa3c041178017007a02ec76880ad00de0144019907f018e028c017824d024d014606380a318120bcc5e5403d8002007400183fb07fe011c1cb87a70f22148c17f8301002600fc2fe80c7035a14dc20f911f009900ce0638051018e028c18f8276806300041ff8003008e0e5c1ca87a70b4e031c0d082190afa0fec3c88533006212bc25b83ff0006011c04585370a46007418082ff00020b440638013035a00fc23e80b50b3202b40be40318f4e0fec00083ff0006011c1cb87910e6a148c00e830105fe0b4c00980310bfa1752018c00300020ffc02383970f4e169c0638395034208642be80810002007416883ff0006011c11783fb072e1e9c3c8852305fe0c04009803f002e031c0d6853705fa00bc01980bb1da200c4056806f054e12a43608a94805f00bc063403380020ffc0018047045e148c3d385a7072e0e54063801d03420fec18082ff002602c423e80150d7e0412018c5231da20262017cd23049a312a00fc04f126100761ff80078062001c00e8927018e08dc8aa910b0286007c08e401d818e00c400e8007124e08dc01980c701020ff4390802e806707bc0f9800d07fa1c84063809d017d0076076800780ae00c4063823700020ff42348069010200f400382d5003a03fc3cd810f054a00cc8ef80f4807b015c0408069018e0ff423481a7053201c405b8033807a0bdc019824d190501c60008057008e01a41cb83fb0062031c11b81a70026148c292854d0f4e1e440e9809680d3031c02b83fd07f600c411b80011e161adc04884951e3a031c1fe846907f60204039806d0636035c05b802f05d206fc641824d1811015e01880c7046e000406081ef01ce164c285829f021e0fec078839880630004063803107f6000c15683988063003c00080c7008e0ff402b815711321e84018823a8083030c08a4031913207fc018800b0ad21d44101804707220e542b781a104be010478e82630b9e47c202bc04700021d44063823700ae))) (q (q (ReplayFast.packedGroup 4 0xc00580c7035a003c0008015002e00641b583ff07fa0fec3d381a11e16083c5c1817d06c20fb42e58e870371006600083fb0731005600080070006003c063803707b60ae41fd840f0f4d004e0638003000e0592005c0c702020bc400e40078f4a00040638003001e0fec00985fb021e059c006800702a607ea003c003018e004c2fd816700161e9400083fb001e043c78582b3037e0ffc003879b07fa06b40be836107e23ea41c7836703822f6c31e86ed1579004e00187a507fe001c1fd83fd0002031c00980150ace3c2c0508016802b1e9400183ff000e0fec00080c7035a005416b91e91d920e6481e817d0a4a070c0b84007818e0bc40034015924e1e6c1fd83fd07fe1e9400080c7000606b400981670bee00540b98019023a071c13291d500fe020c88d80b2803305cc2f880010006031c17f81330732006415f8e6a8033000c00781e506cd005600180c70026059c2fb85cd0b960004007817d037a005400b804700460fb200ac5f10b92000c06382b900ee070401c4013806e00ec00b831080230d64023400387f6031c0098037002200042d187a302021e740bc81770b7216dc0cc83db04ca0ac40438003094e0052001c0c704ba0ff41ff857d043613b4120800302490056063800123aa0f6c01b81c702ee1e94498879d0f46) (ReplayFast.packedGroup 3 0x102003c0c700060ff400d83ff000e0fec00581010b6e16ec0468177061e17cc068802c8017031c00183fd00360ffc00383fb00021e9c1cc8757041e0e740be808f001602940d787908017000c00d8001018e0ff41ff80070f4e083c0be83fb0732052c060865301de039412c81410bea019a003c07500c600940a580350195000e0638003035a002c003898b04ca475404385910b761232003c00b018e000c0d68269124e001c007800d002606b402383650456050a006c00b02f2031c00181ad04d2001c007802902ca249c06381ad001a047401d906f02ce172c008400d801e031c2fd8e8702ce0034008400b800e)) (q (ReplayFast.packedGroup 1 0x1e8c0008399202e023c13f80070f460004001801b07f6405c81e8399011e1d44813879707fa0ffc063814b20ca032c8ea8295025a041c186800507e2) (ReplayFast.packedGroup 0 0x48907018e000c1fd801b000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24441 : (runProg 6 (evenMask 217) (s24441,get4 s24441 0) p24441).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h8 h16 h23 h30 h60 h64 h72 h78 h80 h87 h94 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4037 u8 8) u60 60) u72 72) u124 124)
  have u81 := (R (R (R (R Z4038 u8 8) u60 60) u72 72) u124 124)
  have u33 := (R (R (R (R Z4039 u8 8) u60 60) u72 72) u124 124)
  have u97 := (R (R (R (R Z4040 u8 8) u60 60) u72 72) u124 124)
  have u14 := (R (R (R (R (R Z4765 u8 8) u60 60) u72 72) u78 78) u124 124)
  have good : Claims4 f s24441 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3521,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1024,(R (R Z5496 u60 60) u124 124),Z1024,Z1024⟩,⟨Z1731,(R (R Z6892 u30 30) u94 94),Z1731,Z1731⟩,Z2575⟩,⟨⟨(R u65 Z221 65),Z3799,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1158 23),Z5848,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1982,Z7228,Z1982,Z1982⟩,Z2774⟩,⟨⟨Z512,(R (R Z4860 u8 8) u72 72),Z512,Z512⟩,⟨Z1342,Z6140,Z1342,Z1342⟩,⟨Z2201,(R (R Z7603 u30 30) u94 94),Z2201,Z2201⟩,Z2942⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z5247,(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨Z1477,Z6546,Z1477,Z1477⟩,⟨(R u45 Z2332 45),Z7834,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u128 Z3238 128)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3579,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1042,Z5664,Z1042,Z1042⟩,⟨(R Z1782 u97 97),Z6971,(R Z1782 u97 97),(R Z1782 u97 97)⟩,(R Z2650 u60 60)⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3874,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u23 Z1205 23),Z5972,(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨Z2026,Z7406,Z2026,Z2026⟩,(R u23 Z2807 23)⟩,⟨⟨Z565,(R (R Z4885 u8 8) u72 72),Z565,Z565⟩,⟨Z1371,Z6300,Z1371,Z1371⟩,⟨(R u107 Z2228 107),(R (R Z7656 u30 30) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z2995 u124 124)⟩,⟨⟨(R Z931 u81 81),Z5288,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1517 u94 94),(R (R Z6594 u30 30) u94 94),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u45 (R u43 Z2395 43) 45),(R u128 Z3305 128)⟩⟩,⟨⟨⟨Z87,Z3635,Z87,Z87⟩,⟨Z1099,(R (R Z5729 u60 60) u124 124),Z1099,Z1099⟩,⟨Z1870,(R (R Z7001 u30 30) u94 94),Z1870,Z1870⟩,(R Z2680 u124 124)⟩,⟨⟨(R Z352 u87 87),(R (R Z4743 u8 8) u72 72),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1255,Z6036,Z1255,Z1255⟩,⟨Z2054,(R (R Z7456 u30 30) u94 94),Z2054,Z2054⟩,Z2844⟩,⟨⟨Z615,(R (R Z4963 u60 60) u124 124),Z615,Z615⟩,⟨Z1407,(R (R Z6366 u30 30) u94 94),Z1407,Z1407⟩,⟨(R u43 Z2246 43),(R (R Z7703 u30 30) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u45 Z3115 45)⟩,⟨⟨(R Z986 u81 81),(R (R Z5360 u60 60) u124 124),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u23 Z1587 23),Z6690,(R u23 Z1587 23),(R u23 Z1587 23)⟩,(R u49 Z2492 49),Z3352⟩⟩,⟨⟨⟨Z161,Z3735,Z161,Z161⟩,⟨Z1137,Z5784,Z1137,Z1137⟩,⟨(R u109 Z1930 109),Z7114,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2734⟩,⟨⟨(R u14 Z477 14),(R (R Z4805 u8 8) u72 72),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R Z1305 u81 81),Z6084,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨(R Z2097 u72 72),Z7550,(R Z2097 u72 72),(R Z2097 u72 72)⟩,Z2873⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),(R (R Z5048 u60 60) u124 124),(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨Z1430,Z6456,Z1430,Z1430⟩,⟨(R u109 Z2313 109),(R (R Z7774 u30 30) u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z1003,(R (R Z5412 u60 60) u124 124),Z1003,Z1003⟩,⟨(R Z1619 u87 87),Z6801,(R Z1619 u87 87),(R Z1619 u87 87)⟩,(R u49 Z2528 49),Z3462⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3540,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1028,(R (R Z5506 u60 60) u124 124),Z1028,Z1028⟩,⟨(R Z1756 u33 33),(R (R Z6908 u30 30) u94 94),(R Z1756 u33 33),(R Z1756 u33 33)⟩,(R u49 Z2591 49)⟩,⟨⟨(R u65 Z231 65),Z3813,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1162 23),(R (R Z5860 u60 60) u124 124),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1988,(R (R Z7239 u30 30) u94 94),Z1988,Z1988⟩,Z2778⟩,⟨⟨(R u43 Z530 43),(R (R Z4867 u8 8) u72 72),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1349,Z6178,Z1349,Z1349⟩,⟨Z2205,Z7630,Z2205,Z2205⟩,Z2965⟩,⟨⟨(R Z905 u17 17),(R (R Z5255 u60 60) u124 124),(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R Z1490 u30 30),Z6560,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2337 45),Z7843,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u128 Z3244 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3591,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1067 u17 17),Z5685,(R Z1067 u17 17),(R Z1067 u17 17)⟩,⟨(R u107 Z1819 107),Z6976,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R Z2654 u60 60)⟩,⟨⟨(R Z298 u78 78),Z3879,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1214,Z5990,Z1214,Z1214⟩,⟨Z2035,Z7429,Z2035,Z2035⟩,Z2819⟩,⟨⟨(R Z588 u16 16),(R (R Z4892 u8 8) u72 72),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1384,(R (R Z6314 u30 30) u94 94),Z1384,Z1384⟩,⟨(R u107 Z2233 107),Z7663,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2999⟩,⟨⟨Z936,(R (R Z5300 u60 60) u124 124),Z936,Z936⟩,⟨Z1575,Z6618,Z1575,Z1575⟩,(R u109 (R u107 Z2421 107) 109),(R u128 (R Z3312 u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3658,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1107,Z5746,Z1107,Z1107⟩,⟨Z1879,(R (R Z7005 u30 30) u94 94),Z1879,Z1879⟩,(R u49 Z2688 49)⟩,⟨⟨(R u65 Z437 65),(R (R Z4750 u8 8) u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1279 u17 17),Z6052,(R Z1279 u17 17),(R Z1279 u17 17)⟩,⟨Z2063,Z7476,Z2063,Z2063⟩,Z2852⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z5000,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨Z1411,Z6382,Z1411,Z1411⟩,⟨(R u107 Z2269 107),(R (R Z7736 u30 30) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u45 Z3125 45)⟩,⟨⟨Z991,Z5371,Z991,Z991⟩,⟨Z1591,Z6721,Z1591,Z1591⟩,(R u113 Z2506 113),Z3375⟩⟩,⟨⟨⟨Z165,Z3758,Z165,Z165⟩,⟨(R Z1145 u94 94),(R (R Z5814 u60 60) u124 124),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1946,(R (R Z7138 u30 30) u94 94),Z1946,Z1946⟩,Z2750⟩,⟨⟨Z489,(R (R Z4833 u8 8) u72 72),Z489,Z489⟩,⟨Z1310,Z6094,Z1310,Z1310⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7569 u30 30) u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u128 Z2880 128)⟩,⟨⟨(R Z749 u16 16),(R (R Z5054 u60 60) u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1441,Z6466,Z1441,Z1441⟩,⟨(R u109 Z2317 109),(R (R Z7784 u30 30) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u128 Z3185 128)⟩,⟨⟨Z1007,(R (R Z5440 u60 60) u124 124),Z1007,Z1007⟩,⟨Z1630,(R (R Z6820 u30 30) u94 94),Z1630,Z1630⟩,(R u49 Z2532 49),Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3555,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1033,(R (R Z5622 u60 60) u124 124),Z1033,Z1033⟩,⟨Z1772,(R (R Z6937 u30 30) u94 94),Z1772,Z1772⟩,(R u113 Z2605 113)⟩,⟨⟨(R u65 Z239 65),Z3829,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1166 23),(R (R Z5866 u60 60) u124 124),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1992,(R (R Z7259 u30 30) u94 94),Z1992,Z1992⟩,Z2782⟩,⟨⟨(R u107 Z547 107),(R (R (R (R Z4873 u8 8) u60 60) u72 72) u124 124),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1356 u94 94),(R (R Z6200 u30 30) u94 94),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u43 Z2214 43),Z7641,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2979⟩,⟨⟨Z920,(R (R Z5265 u60 60) u124 124),Z920,Z920⟩,⟨Z1506,(R (R Z6576 u30 30) u94 94),Z1506,Z1506⟩,(R u109 Z2357 109),Z3263⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3615,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1089 u81 81) u87 87),Z5700,(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,⟨(R Z1833 u97 97),Z6988,(R Z1833 u97 97),(R Z1833 u97 97)⟩,Z2666⟩,⟨⟨(R u23 Z317 23),Z3883,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1240,Z5998,Z1240,Z1240⟩,⟨Z2044,Z7440,Z2044,Z2044⟩,(R Z2835 u87 87)⟩,⟨⟨(R u80 Z596 80),(R (R (R (R Z4898 u8 8) u60 60) u72 72) u124 124),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1388,Z6332,Z1388,Z1388⟩,⟨(R u107 Z2237 107),Z7675,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R Z960 u17 17),Z5306,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1579,Z6658,Z1579,Z1579⟩,(R (R Z2458 u16 16) u64 64),Z3317⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3690,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1122,(R (R Z5758 u60 60) u124 124),Z1122,Z1122⟩,⟨Z1886,Z7024,Z1886,Z1886⟩,(R u113 Z2713 113)⟩,⟨⟨Z455,(R (R Z4774 u8 8) u72 72),Z455,Z455⟩,⟨Z1286,(R (R Z6066 u30 30) u94 94),Z1286,Z1286⟩,⟨Z2077,(R (R Z7503 u30 30) u94 94),Z2077,Z2077⟩,(R Z2862 u64 64)⟩,⟨⟨(R u109 Z659 109),Z5015,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1415,(R (R Z6414 u30 30) u94 94),Z1415,Z1415⟩,⟨(R u107 Z2275 107),Z7754,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u109 Z3141 109)⟩,⟨⟨Z995,Z5391,Z995,Z995⟩,⟨Z1602,Z6779,Z1602,Z1602⟩,(R u113 Z2512 113),Z3433⟩⟩,⟨⟨⟨Z181,Z3762,Z181,Z181⟩,⟨(R u23 Z1150 23),Z5828,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1959,(R (R Z7143 u30 30) u94 94),Z1959,Z1959⟩,Z2759⟩,⟨⟨Z501,(R (R Z4844 u8 8) u72 72),Z501,Z501⟩,⟨Z1317,Z6112,Z1317,Z1317⟩,⟨Z2155,(R (R Z7588 u30 30) u94 94),Z2155,Z2155⟩,(R u128 Z2886 128)⟩,⟨⟨Z776,Z5201,Z776,Z776⟩,⟨Z1447,Z6478,Z1447,Z1447⟩,⟨(R u109 Z2322 109),(R (R Z7791 u30 30) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 Z3198 128)⟩,⟨⟨Z1016,(R (R Z5470 u60 60) u124 124),Z1016,Z1016⟩,⟨(R (R Z1650 u16 16) u64 64),Z6842,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u113 Z2552 113),Z3493⟩⟩⟩,⟨⟨⟨⟨Z35,Z3561,Z35,Z35⟩,⟨Z1038,(R (R Z5650 u60 60) u124 124),Z1038,Z1038⟩,⟨(R Z1778 u97 97),Z6957,(R Z1778 u97 97),(R Z1778 u97 97)⟩,(R u113 Z2617 113)⟩,⟨⟨(R u14 Z267 14),Z3861,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u23 Z1172 23),(R (R Z5872 u60 60) u124 124),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z2017,Z7399,Z2017,Z2017⟩,Z2786⟩,⟨⟨(R u107 Z556 107),(R (R Z4879 u8 8) u72 72),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1360,Z6218,Z1360,Z1360⟩,⟨(R u43 Z2224 43),(R (R Z7652 u30 30) u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2991⟩,⟨⟨Z924,Z5275,Z924,Z924⟩,⟨(R Z1513 u94 94),(R (R Z6586 u30 30) u94 94),(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R Z2381 u78 78),(R u128 Z3298 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3619,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1094 u81 81) u87 87),(R (R Z5706 u60 60) u124 124),(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,⟨Z1856,Z6996,Z1856,Z1856⟩,(R Z2675 u124 124)⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R Z4734 u8 8) u72 72),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R (R Z1250 u72 72) u87 87),Z6020,(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨Z2049,Z7449,Z2049,Z2049⟩,(R Z2839 u87 87)⟩,⟨⟨Z605,Z4926,Z605,Z605⟩,⟨Z1395,Z6352,Z1395,Z1395⟩,⟨(R u107 Z2241 107),(R (R Z7688 u30 30) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u107 Z3045 107)⟩,⟨⟨Z982,Z5312,Z982,Z982⟩,⟨(R u23 Z1583 23),Z6676,(R u23 Z1583 23),(R u23 Z1583 23)⟩,(R u128 (R u80 Z2480 80) 128),Z3325⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3713,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1128,Z5777,Z1128,Z1128⟩,⟨(R u45 Z1892 45),(R (R Z7044 u30 30) u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2720 113)⟩,⟨⟨(R u14 Z471 14),(R (R Z4794 u8 8) u72 72),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1299,Z6074,Z1299,Z1299⟩,⟨Z2083,(R (R Z7531 u30 30) u94 94),Z2083,Z2083⟩,(R u128 Z2868 128)⟩,⟨⟨(R Z665 u78 78),Z5032,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1421,Z6436,Z1421,Z1421⟩,⟨(R u45 Z2309 45),(R (R Z7770 u30 30) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u109 Z3150 109)⟩,⟨⟨Z999,(R (R Z5405 u60 60) u124 124),Z999,Z999⟩,⟨Z1610,Z6789,Z1610,Z1610⟩,(R u49 Z2523 49),Z3454⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3773,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u23 Z1154 23),(R (R Z5835 u60 60) u124 124),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1975,Z7217,Z1975,Z1975⟩,Z2769⟩,⟨⟨(R Z508 u78 78),(R (R (R (R Z4856 u8 8) u60 60) u72 72) u124 124),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1327,Z6132,Z1327,Z1327⟩,⟨Z2178,(R (R Z7599 u30 30) u94 94),Z2178,Z2178⟩,(R u113 Z2924 113)⟩,⟨⟨(R u80 Z822 80),Z5207,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1460,(R (R Z6498 u30 30) u94 94),Z1460,Z1460⟩,⟨(R u109 Z2326 109),Z7809,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3234 u64 64)⟩,⟨⟨Z1020,(R (R Z5478 u60 60) u124 124),Z1020,Z1020⟩,⟨(R u128 Z1660 128),(R (R Z6850 u30 30) u94 94),(R u128 Z1660 128),(R u128 Z1660 128)⟩,(R u113 Z2556 113),Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3522,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1025,Z5499,Z1025,Z1025⟩,⟨Z1742,Z6905,Z1742,Z1742⟩,(R u49 Z2576 49)⟩,⟨⟨(R u65 Z225 65),Z3800,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1159 23),Z5852,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1983,(R (R Z7229 u30 30) u94 94),Z1983,Z1983⟩,Z2775⟩,⟨⟨(R u43 Z519 43),(R (R Z4863 u8 8) u72 72),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1343,Z6152,Z1343,Z1343⟩,⟨Z2202,Z7616,Z2202,Z2202⟩,Z2946⟩,⟨⟨(R u80 (R (R Z829 u72 72) u78 78) 80),Z5248,(R u80 (R (R Z829 u72 72) u78 78) 80),(R u80 (R (R Z829 u72 72) u78 78) 80)⟩,⟨(R Z1487 u30 30),Z6552,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z7835,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,(R u128 Z3239 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3581,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u23 Z1044 23),(R (R Z5669 u60 60) u124 124),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨(R u43 Z1789 43),Z6972,(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2651⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3875,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u23 Z1206 23),Z5980,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2028,(R (R Z7414 u30 30) u94 94),Z2028,Z2028⟩,Z2815⟩,⟨⟨Z579,(R (R (R (R Z4886 u8 8) u60 60) u72 72) u124 124),Z579,Z579⟩,⟨Z1381,Z6304,Z1381,Z1381⟩,⟨(R u107 Z2229 107),(R (R Z7657 u30 30) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z2996 u124 124)⟩,⟨⟨(R Z932 u81 81),(R (R Z5289 u60 60) u124 124),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1572,(R (R Z6596 u30 30) u94 94),Z1572,Z1572⟩,(R u109 (R u107 Z2409 107) 109),(R u128 Z3306 128)⟩⟩,⟨⟨⟨Z88,Z3637,Z88,Z88⟩,⟨Z1101,(R (R Z5740 u60 60) u124 124),Z1101,Z1101⟩,⟨Z1873,(R (R Z7002 u30 30) u94 94),Z1873,Z1873⟩,Z2681⟩,⟨⟨(R u1 Z414 1),(R (R Z4746 u8 8) u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1275 u17 17),Z6044,(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨Z2057,(R (R Z7457 u30 30) u94 94),Z2057,Z2057⟩,Z2846⟩,⟨⟨Z618,(R (R Z4988 u60 60) u124 124),Z618,Z618⟩,⟨Z1408,(R (R Z6368 u30 30) u94 94),Z1408,Z1408⟩,⟨(R u43 Z2247 43),(R (R Z7733 u30 30) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u45 Z3119 45)⟩,⟨⟨(R (R Z988 u81 81) u87 87),Z5362,(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z1588,Z6694,Z1588,Z1588⟩,(R u49 Z2496 49),Z3353⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3737,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1140,(R (R Z5786 u60 60) u124 124),Z1140,Z1140⟩,⟨(R u109 Z1931 109),(R (R Z7119 u30 30) u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2742⟩,⟨⟨(R u14 Z478 14),(R (R (R (R Z4810 u8 8) u60 60) u72 72) u124 124),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R Z1306 u81 81),Z6086,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R Z2099 u72 72),Z7552,(R Z2099 u72 72),(R Z2099 u72 72)⟩,(R u128 Z2875 128)⟩,⟨⟨(R Z746 u16 16),Z5049,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1434,(R (R Z6458 u30 30) u94 94),Z1434,Z1434⟩,⟨(R u109 Z2314 109),(R (R Z7778 u30 30) u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z1004,(R (R Z5415 u60 60) u124 124),Z1004,Z1004⟩,⟨(R Z1622 u87 87),Z6802,(R Z1622 u87 87),(R Z1622 u87 87)⟩,(R u49 Z2529 49),Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3542,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1029,(R (R Z5595 u60 60) u124 124),Z1029,Z1029⟩,⟨Z1768,Z6915,Z1768,Z1768⟩,(R u113 Z2602 113)⟩,⟨⟨(R u65 Z232 65),Z3816,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1163 23),(R (R Z5861 u60 60) u124 124),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1989,(R (R Z7248 u30 30) u94 94),Z1989,Z1989⟩,Z2779⟩,⟨⟨(R u43 Z531 43),(R (R Z4868 u8 8) u72 72),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1353,Z6186,Z1353,Z1353⟩,⟨Z2206,Z7633,Z2206,Z2206⟩,(R Z2968 u60 60)⟩,⟨⟨(R Z906 u17 17),Z5257,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R Z1491 u30 30),(R (R Z6570 u30 30) u94 94),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z7849,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3595,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1076,Z5692,Z1076,Z1076⟩,⟨(R u107 Z1827 107),Z6979,(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2660⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3880,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1219,Z5992,Z1219,Z1219⟩,⟨Z2038,Z7434,Z2038,Z2038⟩,Z2821⟩,⟨⟨(R Z590 u16 16),(R (R Z4894 u8 8) u72 72),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1385,(R (R Z6316 u30 30) u94 94),Z1385,Z1385⟩,⟨(R u107 Z2234 107),Z7664,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u43 Z3011 43)⟩,⟨⟨(R u23 Z941 23),Z5302,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1576,Z6620,Z1576,Z1576⟩,Z2435,(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3672,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1108,(R (R Z5747 u60 60) u124 124),Z1108,Z1108⟩,⟨Z1880,(R (R Z7006 u30 30) u94 94),Z1880,Z1880⟩,(R u49 Z2693 49)⟩,⟨⟨(R u65 Z440 65),(R (R Z4768 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1281,Z6054,Z1281,Z1281⟩,⟨Z2066,Z7477,Z2066,Z2066⟩,Z2853⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R (R Z5009 u60 60) u124 124),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1412,Z6386,Z1412,Z1412⟩,⟨(R u107 Z2270 107),(R (R Z7737 u30 30) u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u109 Z3134 109)⟩,⟨⟨Z992,Z5372,Z992,Z992⟩,⟨(R u23 Z1592 23),(R (R Z6722 u30 30) u94 94),(R u23 Z1592 23),(R u23 Z1592 23)⟩,(R u113 Z2507 113),Z3378⟩⟩,⟨⟨⟨Z175,Z3759,Z175,Z175⟩,⟨(R Z1146 u94 94),(R (R Z5815 u60 60) u124 124),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1953,(R (R Z7139 u30 30) u94 94),Z1953,Z1953⟩,Z2754⟩,⟨⟨Z495,(R (R (R (R Z4835 u8 8) u60 60) u72 72) u124 124),Z495,Z495⟩,⟨Z1311,Z6096,Z1311,Z1311⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7578,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u128 Z2881 128)⟩,⟨⟨(R u80 Z752 80),(R (R Z5055 u60 60) u124 124),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1442,Z6470,Z1442,Z1442⟩,⟨(R u109 Z2319 109),(R (R Z7785 u30 30) u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u128 Z3186 128)⟩,⟨⟨Z1008,(R (R Z5451 u60 60) u124 124),Z1008,Z1008⟩,⟨(R (R Z1646 u16 16) u30 30),Z6824,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,(R u113 Z2549 113),Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3557,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1034,(R (R Z5644 u60 60) u124 124),Z1034,Z1034⟩,⟨Z1774,Z6940,Z1774,Z1774⟩,(R u113 Z2613 113)⟩,⟨⟨Z244,Z3830,Z244,Z244⟩,⟨(R u23 Z1167 23),(R (R Z5867 u60 60) u124 124),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1993,(R (R Z7261 u30 30) u94 94),Z1993,Z1993⟩,Z2783⟩,⟨⟨(R u107 Z548 107),(R (R Z4874 u8 8) u72 72),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1357,Z6202,Z1357,Z1357⟩,⟨(R u43 Z2217 43),(R (R Z7643 u30 30) u94 94),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z2982⟩,⟨⟨Z921,Z5266,Z921,Z921⟩,⟨Z1507,(R (R Z6578 u30 30) u94 94),Z1507,Z1507⟩,(R u109 Z2360 109),(R u128 Z3292 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3616,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1090 u81 81) u87 87),Z5701,(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,⟨Z1837,Z6990,Z1837,Z1837⟩,Z2667⟩,⟨⟨(R u23 Z320 23),Z3884,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1242,Z6000,Z1242,Z1242⟩,⟨Z2046,(R (R Z7444 u30 30) u94 94),Z2046,Z2046⟩,(R Z2836 u87 87)⟩,⟨⟨(R u80 Z602 80),(R (R Z4899 u8 8) u72 72),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1391,Z6334,Z1391,Z1391⟩,⟨(R u107 Z2238 107),Z7678,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u107 Z3041 107)⟩,⟨⟨Z970,(R (R Z5307 u60 60) u124 124),Z970,Z970⟩,⟨(R u23 Z1580 23),Z6662,(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R (R Z2459 u16 16) u64 64),Z3321⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3707,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1124,(R (R Z5765 u60 60) u124 124),Z1124,Z1124⟩,⟨Z1887,Z7025,Z1887,Z1887⟩,(R u113 Z2714 113)⟩,⟨⟨Z459,(R (R (R (R Z4781 u8 8) u60 60) u72 72) u124 124),Z459,Z459⟩,⟨Z1287,(R (R Z6068 u30 30) u94 94),Z1287,Z1287⟩,⟨Z2078,Z7504,Z2078,Z2078⟩,(R Z2864 u64 64)⟩,⟨⟨(R u109 Z660 109),(R (R Z5018 u60 60) u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1416,(R (R Z6416 u30 30) u94 94),Z1416,Z1416⟩,⟨(R u107 Z2277 107),Z7756,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u109 Z3143 109)⟩,⟨⟨Z996,(R (R Z5394 u60 60) u124 124),Z996,Z996⟩,⟨Z1604,Z6781,Z1604,Z1604⟩,(R u113 Z2515 113),Z3434⟩⟩,⟨⟨⟨Z183,Z3763,Z183,Z183⟩,⟨(R u23 Z1151 23),(R (R Z5829 u60 60) u124 124),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1962,(R (R Z7193 u30 30) u94 94),Z1962,Z1962⟩,Z2763⟩,⟨⟨Z505,(R (R (R (R Z4846 u8 8) u60 60) u72 72) u124 124),Z505,Z505⟩,⟨Z1321,Z6116,Z1321,Z1321⟩,⟨Z2175,Z7595,Z2175,Z2175⟩,Z2889⟩,⟨⟨(R u80 Z809 80),Z5203,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1450,Z6482,Z1450,Z1450⟩,⟨(R u109 Z2323 109),(R (R Z7792 u30 30) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3209 u94 94)⟩,⟨⟨Z1017,Z5473,Z1017,Z1017⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z6843,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u113 Z2553 113),Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3564,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1039,(R (R Z5651 u60 60) u124 124),Z1039,Z1039⟩,⟨(R Z1779 u97 97),Z6959,(R Z1779 u97 97),(R Z1779 u97 97)⟩,Z2626⟩,⟨⟨(R Z270 u8 8),Z3866,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u23 Z1173 23),Z5956,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z2018,Z7400,Z2018,Z2018⟩,Z2787⟩,⟨⟨(R u107 Z557 107),(R (R (R (R Z4880 u8 8) u60 60) u72 72) u124 124),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1361,Z6220,Z1361,Z1361⟩,⟨(R u43 Z2225 43),(R (R Z7653 u30 30) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2992⟩,⟨⟨Z926,Z5276,Z926,Z926⟩,⟨(R Z1514 u94 94),(R (R Z6588 u30 30) u94 94),(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u45 (R u43 Z2383 43) 45),(R u128 Z3299 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1095,Z5709,Z1095,Z1095⟩,⟨Z1861,Z6997,Z1861,Z1861⟩,(R Z2676 u124 124)⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4735 u8 8) u72 72),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R (R Z1251 u72 72) u87 87),Z6030,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2050,(R (R Z7453 u30 30) u94 94),Z2050,Z2050⟩,Z2840⟩,⟨⟨(R u80 Z608 80),(R (R Z4934 u60 60) u124 124),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1397,Z6354,Z1397,Z1397⟩,⟨Z2242,Z7693,Z2242,Z2242⟩,(R Z3047 u124 124)⟩,⟨⟨(R (R Z983 u81 81) u87 87),(R (R Z5324 u60 60) u124 124),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨Z1584,Z6678,Z1584,Z1584⟩,(R u128 (R u80 Z2481 80) 128),Z3326⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3715,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1131,(R (R Z5780 u60 60) u124 124),Z1131,Z1131⟩,⟨(R u109 Z1918 109),(R (R Z7086 u30 30) u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2725 113)⟩,⟨⟨(R u14 Z472 14),(R (R Z4795 u8 8) u72 72),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R Z1301 u81 81),Z6076,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z2086,(R (R Z7532 u30 30) u94 94),Z2086,Z2086⟩,Z2869⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),Z5034,(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,⟨Z1424,Z6440,Z1424,Z1424⟩,⟨(R u45 Z2310 45),(R (R Z7771 u30 30) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u109 Z3151 109)⟩,⟨⟨Z1000,(R (R Z5409 u60 60) u124 124),Z1000,Z1000⟩,⟨Z1611,Z6794,Z1611,Z1611⟩,(R u49 Z2524 49),Z3456⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3793,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u23 Z1155 23),(R (R Z5836 u60 60) u124 124),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1979,(R (R Z7218 u30 30) u94 94),Z1979,Z1979⟩,Z2770⟩,⟨⟨Z509,(R (R Z4857 u8 8) u72 72),Z509,Z509⟩,⟨(R Z1329 u30 30),(R (R Z6134 u30 30) u94 94),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2194,(R (R Z7600 u30 30) u94 94),Z2194,Z2194⟩,(R u113 Z2928 113)⟩,⟨⟨(R u80 (R (R Z824 u72 72) u78 78) 80),(R (R Z5219 u60 60) u124 124),(R u80 (R (R Z824 u72 72) u78 78) 80),(R u80 (R (R Z824 u72 72) u78 78) 80)⟩,⟨(R Z1461 u124 124),Z6518,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2327 109),Z7812,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3235 u64 64)⟩,⟨⟨Z1021,Z5481,Z1021,Z1021⟩,⟨(R u128 (R u80 Z1661 80) 128),(R (R Z6851 u30 30) u94 94),(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,(R u113 Z2557 113),Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3525,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1026,(R (R Z5500 u60 60) u124 124),Z1026,Z1026⟩,⟨(R Z1754 u33 33),Z6906,(R Z1754 u33 33),(R Z1754 u33 33)⟩,(R u49 Z2579 49)⟩,⟨⟨(R u65 Z226 65),Z3810,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1160 23),(R (R Z5854 u60 60) u124 124),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1985,Z7234,Z1985,Z1985⟩,Z2776⟩,⟨⟨(R u43 Z522 43),(R (R Z4864 u8 8) u72 72),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1347,Z6160,Z1347,Z1347⟩,⟨Z2203,Z7621,Z2203,Z2203⟩,Z2953⟩,⟨⟨Z883,Z5251,Z883,Z883⟩,⟨(R Z1488 u30 30),Z6554,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u45 Z2335 45),Z7837,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u128 Z3241 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3585,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u23 Z1056 23),Z5670,(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨(R u107 Z1815 107),(R (R Z6973 u30 30) u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R Z2652 u60 60)⟩,⟨⟨(R Z296 u72 72),Z3876,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u23 Z1208 23),Z5982,(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z2032,Z7424,Z2032,Z2032⟩,Z2816⟩,⟨⟨(R Z586 u16 16),(R (R Z4887 u8 8) u72 72),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1382,Z6310,Z1382,Z1382⟩,⟨(R u107 Z2230 107),(R (R Z7658 u30 30) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2997⟩,⟨⟨(R Z933 u81 81),Z5291,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1573,Z6612,Z1573,Z1573⟩,(R u109 (R u107 Z2419 107) 109),(R u128 Z3310 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3639,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1102,(R (R Z5744 u60 60) u124 124),Z1102,Z1102⟩,⟨Z1875,(R (R Z7003 u30 30) u94 94),Z1875,Z1875⟩,(R u49 Z2682 49)⟩,⟨⟨(R u1 Z423 1),(R (R (R (R Z4748 u8 8) u60 60) u72 72) u124 124),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1276 u17 17),Z6046,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨Z2060,(R (R Z7459 u30 30) u94 94),Z2060,Z2060⟩,Z2847⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z4991,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1409,Z6370,Z1409,Z1409⟩,⟨(R u43 Z2249 43),(R (R Z7734 u30 30) u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u45 Z3121 45)⟩,⟨⟨Z989,Z5366,Z989,Z989⟩,⟨(R u23 Z1589 23),Z6696,(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R u49 Z2499 49),Z3357⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3741,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1142 u94 94),(R (R Z5787 u60 60) u124 124),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R Z1939 u97 97),(R (R Z7128 u30 30) u94 94),(R Z1939 u97 97),(R Z1939 u97 97)⟩,Z2748⟩,⟨⟨Z483,(R (R Z4827 u8 8) u72 72),Z483,Z483⟩,⟨Z1307,Z6088,Z1307,Z1307⟩,⟨(R Z2100 u72 72),Z7554,(R Z2100 u72 72),(R Z2100 u72 72)⟩,(R u128 Z2877 128)⟩,⟨⟨(R Z747 u16 16),(R (R Z5051 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1437 u60 60),(R (R Z6460 u30 30) u94 94),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2315 109),(R (R Z7782 u30 30) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z1005,(R (R Z5416 u60 60) u124 124),Z1005,Z1005⟩,⟨(R Z1623 u87 87),Z6816,(R Z1623 u87 87),(R Z1623 u87 87)⟩,(R u49 Z2530 49),Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3546,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1030,(R (R Z5605 u60 60) u124 124),Z1030,Z1030⟩,⟨Z1769,Z6934,Z1769,Z1769⟩,(R u113 Z2603 113)⟩,⟨⟨(R u65 Z233 65),Z3817,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1164 23),(R (R Z5863 u60 60) u124 124),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1990,Z7249,Z1990,Z1990⟩,Z2780⟩,⟨⟨(R u107 Z542 107),(R (R Z4871 u8 8) u72 72),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1354 u94 94),Z6194,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u43 Z2210 43),(R (R Z7634 u30 30) u94 94),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R Z2970 u60 60)⟩,⟨⟨(R Z907 u17 17),Z5258,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1503,(R (R Z6572 u30 30) u94 94),Z1503,Z1503⟩,(R u45 (R u14 Z2339 14) 45),Z3252⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1077,(R (R Z5695 u60 60) u124 124),Z1077,Z1077⟩,⟨(R u107 Z1828 107),Z6982,(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2661⟩,⟨⟨Z300,Z3881,Z300,Z300⟩,⟨(R Z1227 u8 8),(R (R Z5994 u30 30) u94 94),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2041,(R (R Z7435 u30 30) u94 94),Z2041,Z2041⟩,Z2827⟩,⟨⟨(R Z591 u16 16),(R (R (R (R Z4895 u8 8) u60 60) u72 72) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1386,Z6318,Z1386,Z1386⟩,⟨(R u107 Z2235 107),Z7673,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u43 Z3016 43)⟩,⟨⟨(R u23 Z953 23),(R (R Z5304 u60 60) u124 124),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨(R u23 Z1577 23),Z6640,(R u23 Z1577 23),(R u23 Z1577 23)⟩,(R Z2456 u64 64),(R u128 (R Z3315 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3680,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1111,(R (R Z5750 u60 60) u124 124),Z1111,Z1111⟩,⟨Z1884,(R (R Z7007 u30 30) u94 94),Z1884,Z1884⟩,(R u113 Z2708 113)⟩,⟨⟨(R u65 Z446 65),(R (R Z4771 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1283,Z6056,Z1283,Z1283⟩,⟨(R Z2075 u8 8),(R (R Z7492 u30 30) u94 94),(R Z2075 u8 8),(R Z2075 u8 8)⟩,Z2856⟩,⟨⟨(R u45 Z634 45),Z5010,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1413,Z6404,Z1413,Z1413⟩,⟨(R u107 Z2272 107),(R (R Z7738 u30 30) u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u109 Z3137 109)⟩,⟨⟨Z993,Z5377,Z993,Z993⟩,⟨Z1599,Z6725,Z1599,Z1599⟩,(R u113 Z2508 113),Z3418⟩⟩,⟨⟨⟨Z176,Z3760,Z176,Z176⟩,⟨(R Z1147 u94 94),(R (R Z5820 u60 60) u124 124),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1955,(R (R Z7141 u30 30) u94 94),Z1955,Z1955⟩,Z2756⟩,⟨⟨Z499,(R (R Z4836 u8 8) u72 72),Z499,Z499⟩,⟨Z1315,Z6102,Z1315,Z1315⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7579 u30 30) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u128 Z2883 128)⟩,⟨⟨(R u80 Z758 80),Z5196,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1444,Z6474,Z1444,Z1444⟩,⟨(R u109 Z2320 109),(R (R Z7787 u30 30) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u128 Z3195 128)⟩,⟨⟨Z1009,Z5460,Z1009,Z1009⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z6835,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u113 Z2550 113),Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3559,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1036,Z5645,Z1036,Z1036⟩,⟨Z1775,Z6947,Z1775,Z1775⟩,(R u113 Z2614 113)⟩,⟨⟨Z247,Z3842,Z247,Z247⟩,⟨(R u23 Z1168 23),(R (R Z5869 u60 60) u124 124),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1994,(R (R Z7262 u30 30) u94 94),Z1994,Z1994⟩,Z2784⟩,⟨⟨(R u107 Z551 107),(R (R Z4876 u8 8) u72 72),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1358 u94 94),Z6206,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u43 Z2221 43),Z7647,(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z2989⟩,⟨⟨Z922,Z5267,Z922,Z922⟩,⟨Z1509,(R (R Z6582 u30 30) u94 94),Z1509,Z1509⟩,(R u109 Z2361 109),(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3617,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1091 u81 81) u87 87),(R (R Z5702 u60 60) u124 124),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨Z1850,(R (R Z6992 u30 30) u94 94),Z1850,Z1850⟩,Z2670⟩,⟨⟨Z341,Z3885,Z341,Z341⟩,⟨Z1245,Z6016,Z1245,Z1245⟩,⟨Z2047,Z7447,Z2047,Z2047⟩,(R Z2837 u87 87)⟩,⟨⟨(R u80 Z603 80),(R (R (R (R Z4901 u8 8) u60 60) u72 72) u124 124),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1393,Z6338,Z1393,Z1393⟩,⟨(R u107 Z2239 107),Z7679,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u107 Z3042 107)⟩,⟨⟨Z971,(R (R Z5310 u60 60) u124 124),Z971,Z971⟩,⟨(R u23 Z1581 23),Z6666,(R u23 Z1581 23),(R u23 Z1581 23)⟩,(R u80 Z2476 80),Z3322⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3708,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1125,Z5767,Z1125,Z1125⟩,⟨Z1888,Z7029,Z1888,Z1888⟩,(R u113 Z2718 113)⟩,⟨⟨(R u14 Z465 14),(R (R Z4782 u8 8) u72 72),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1292,Z6070,Z1292,Z1292⟩,⟨Z2080,Z7507,Z2080,Z2080⟩,(R Z2865 u64 64)⟩,⟨⟨(R u109 Z663 109),Z5019,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1418,Z6420,Z1418,Z1418⟩,⟨(R u45 Z2300 45),Z7759,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 Z3145 109)⟩,⟨⟨Z997,Z5398,Z997,Z997⟩,⟨Z1605,Z6782,Z1605,Z1605⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3451⟩⟩,⟨⟨⟨Z187,Z3764,Z187,Z187⟩,⟨(R u23 Z1152 23),Z5830,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1964,(R (R Z7206 u30 30) u94 94),Z1964,Z1964⟩,Z2764⟩,⟨⟨(R Z506 u78 78),(R (R Z4847 u8 8) u72 72),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1322,Z6120,Z1322,Z1322⟩,⟨Z2176,(R (R Z7597 u30 30) u94 94),Z2176,Z2176⟩,(R u49 Z2902 49)⟩,⟨⟨(R u80 Z810 80),(R (R Z5205 u60 60) u124 124),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1451,Z6484,Z1451,Z1451⟩,⟨(R u109 Z2324 109),(R (R Z7794 u30 30) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3211⟩,⟨⟨Z1018,Z5474,Z1018,Z1018⟩,⟨(R u128 Z1658 128),Z6844,(R u128 Z1658 128),(R u128 Z1658 128)⟩,(R u113 Z2554 113),Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3572,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1040,Z5658,Z1040,Z1040⟩,⟨(R Z1780 u97 97),(R (R Z6962 u30 30) u94 94),(R Z1780 u97 97),(R Z1780 u97 97)⟩,Z2628⟩,⟨⟨Z283,Z3868,Z283,Z283⟩,⟨Z1201,Z5960,Z1201,Z1201⟩,⟨Z2020,Z7401,Z2020,Z2020⟩,(R u23 Z2796 23)⟩,⟨⟨(R u107 Z558 107),(R (R Z4881 u8 8) u72 72),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1362,Z6222,Z1362,Z1362⟩,⟨(R u107 Z2226 107),(R (R Z7654 u30 30) u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z2993 u124 124)⟩,⟨⟨Z927,(R (R Z5282 u60 60) u124 124),Z927,Z927⟩,⟨(R Z1515 u94 94),(R (R Z6590 u30 30) u94 94),(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u45 (R u43 Z2393 43) 45),(R u128 Z3300 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3632,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1096,Z5715,Z1096,Z1096⟩,⟨Z1867,Z6998,Z1867,Z1867⟩,(R Z2678 u124 124)⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (R Z4736 u8 8) u72 72),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R (R Z1252 u72 72) u87 87),Z6032,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2051,(R (R Z7454 u30 30) u94 94),Z2051,Z2051⟩,Z2841⟩,⟨⟨(R u80 Z609 80),(R (R Z4949 u60 60) u124 124),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1399,Z6356,Z1399,Z1399⟩,⟨(R u43 Z2243 43),(R (R Z7697 u30 30) u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3105⟩,⟨⟨(R (R Z984 u81 81) u87 87),(R (R Z5349 u60 60) u124 124),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨Z1585,Z6680,Z1585,Z1585⟩,(R u49 Z2490 49),Z3328⟩⟩,⟨⟨⟨Z141,Z3716,Z141,Z141⟩,⟨Z1133,Z5781,Z1133,Z1133⟩,⟨(R u109 Z1924 109),(R (R Z7098 u30 30) u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2726 113)⟩,⟨⟨Z475,(R (R (R (R Z4796 u8 8) u60 60) u72 72) u124 124),Z475,Z475⟩,⟨(R Z1302 u81 81),Z6080,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2087,(R (R Z7536 u30 30) u94 94),Z2087,Z2087⟩,(R u128 Z2871 128)⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),(R (R Z5044 u60 60) u124 124),(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,⟨Z1425,Z6450,Z1425,Z1425⟩,⟨(R u45 Z2311 45),(R (R Z7772 u30 30) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3153⟩,⟨⟨Z1001,Z5410,Z1001,Z1001⟩,⟨Z1614,Z6795,Z1614,Z1614⟩,(R u49 Z2526 49),Z3458⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3794,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1156 23),(R (R Z5844 u60 60) u124 124),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1980,Z7225,Z1980,Z1980⟩,Z2772⟩,⟨⟨(R Z510 u78 78),(R (R Z4858 u8 8) u72 72),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1335,(R (R Z6136 u30 30) u94 94),Z1335,Z1335⟩,⟨Z2197,(R (R Z7601 u30 30) u94 94),Z2197,Z2197⟩,(R u113 Z2934 113)⟩,⟨⟨(R u80 (R (R Z825 u72 72) u78 78) 80),Z5242,(R u80 (R (R Z825 u72 72) u78 78) 80),(R u80 (R (R Z825 u72 72) u78 78) 80)⟩,⟨(R Z1465 u124 124),(R (R Z6534 u30 30) u94 94),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2328 109),Z7830,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3236 u64 64)⟩,⟨⟨Z1022,Z5483,Z1022,Z1022⟩,⟨(R u128 (R u80 Z1670 80) 128),(R (R Z6852 u30 30) u94 94),(R u128 (R u80 Z1670 80) 128),(R u128 (R u80 Z1670 80) 128)⟩,(R u113 Z2558 113),Z3515⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3536,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1027,(R (R Z5503 u60 60) u124 124),Z1027,Z1027⟩,⟨(R Z1755 u33 33),Z6907,(R Z1755 u33 33),(R Z1755 u33 33)⟩,(R u49 Z2588 49)⟩,⟨⟨(R u65 Z227 65),Z3811,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1161 23),(R (R Z5857 u60 60) u124 124),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1986,Z7236,Z1986,Z1986⟩,Z2777⟩,⟨⟨(R u43 Z525 43),(R (R (R (R Z4865 u8 8) u60 60) u72 72) u124 124),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1348,Z6174,Z1348,Z1348⟩,⟨Z2204,Z7628,Z2204,Z2204⟩,Z2964⟩,⟨⟨(R Z904 u17 17),Z5253,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R Z1489 u30 30),Z6558,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z7840,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,(R u128 Z3242 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3589,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u23 Z1057 23),Z5671,(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨(R u107 Z1818 107),Z6974,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R Z2653 u60 60)⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3878,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u23 Z1210 23),Z5984,(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z2034,(R (R Z7425 u30 30) u94 94),Z2034,Z2034⟩,Z2818⟩,⟨⟨(R Z587 u16 16),(R (R (R (R Z4891 u8 8) u60 60) u72 72) u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1383,Z6312,Z1383,Z1383⟩,⟨(R u107 Z2232 107),Z7662,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z2998 u124 124)⟩,⟨⟨(R Z934 u81 81),(R (R Z5295 u60 60) u124 124),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u23 Z1574 23),Z6616,(R u23 Z1574 23),(R u23 Z1574 23)⟩,(R u109 (R u107 Z2420 107) 109),(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3641,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1105,Z5745,Z1105,Z1105⟩,⟨Z1876,(R (R Z7004 u30 30) u94 94),Z1876,Z1876⟩,(R u49 Z2687 49)⟩,⟨⟨(R u65 Z434 65),(R (R Z4749 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1278 u17 17),Z6048,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2061,Z7474,Z2061,Z2061⟩,Z2850⟩,⟨⟨(R u45 (R u14 Z625 14) 45),(R (R Z4999 u60 60) u124 124),(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨Z1410,Z6372,Z1410,Z1410⟩,⟨(R u43 Z2251 43),(R (R Z7735 u30 30) u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u45 Z3124 45)⟩,⟨⟨Z990,(R (R Z5370 u60 60) u124 124),Z990,Z990⟩,⟨(R u23 Z1590 23),Z6719,(R u23 Z1590 23),(R u23 Z1590 23)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3359⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3756,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1143 u94 94),(R (R Z5808 u60 60) u124 124),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1943,(R (R Z7137 u30 30) u94 94),Z1943,Z1943⟩,Z2749⟩,⟨⟨Z488,(R (R Z4828 u8 8) u72 72),Z488,Z488⟩,⟨Z1309,Z6092,Z1309,Z1309⟩,⟨(R Z2101 u72 72),Z7562,(R Z2101 u72 72),(R Z2101 u72 72)⟩,Z2878⟩,⟨⟨(R Z748 u16 16),Z5052,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1440,Z6464,Z1440,Z1440⟩,⟨(R u109 Z2316 109),(R (R Z7783 u30 30) u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z1006,Z5417,Z1006,Z1006⟩,⟨Z1625,Z6819,Z1625,Z1625⟩,(R u49 Z2531 49),Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3553,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1031,(R (R Z5614 u60 60) u124 124),Z1031,Z1031⟩,⟨Z1771,Z6936,Z1771,Z1771⟩,(R u113 Z2604 113)⟩,⟨⟨(R u65 Z237 65),Z3823,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1165 23),Z5864,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1991,(R (R Z7257 u30 30) u94 94),Z1991,Z1991⟩,Z2781⟩,⟨⟨(R u107 Z545 107),(R (R Z4872 u8 8) u72 72),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1355 u94 94),(R (R Z6198 u30 30) u94 94),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u43 Z2213 43),Z7639,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2978⟩,⟨⟨(R Z908 u17 17),Z5263,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1505,(R (R Z6574 u30 30) u94 94),Z1505,Z1505⟩,(R u109 Z2356 109),Z3255⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3614,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1088,(R (R Z5699 u60 60) u124 124),Z1088,Z1088⟩,⟨(R u107 Z1830 107),(R (R Z6983 u30 30) u94 94),(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2664⟩,⟨⟨(R u23 Z314 23),Z3882,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1238,(R (R Z5996 u30 30) u94 94),Z1238,Z1238⟩,⟨Z2043,Z7438,Z2043,Z2043⟩,Z2830⟩,⟨⟨(R u80 Z592 80),(R (R Z4896 u8 8) u72 72),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1387,Z6330,Z1387,Z1387⟩,⟨(R u107 Z2236 107),Z7674,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u23 Z954 23),Z5305,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1578,Z6654,Z1578,Z1578⟩,(R Z2457 u16 16),(R u128 (R Z3316 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3684,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1114,(R (R Z5751 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1885,Z7023,Z1885,Z1885⟩,(R u113 Z2712 113)⟩,⟨⟨(R u65 Z449 65),(R (R Z4772 u8 8) u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1284,Z6062,Z1284,Z1284⟩,⟨Z2076,Z7502,Z2076,Z2076⟩,Z2859⟩,⟨⟨(R u109 Z657 109),Z5011,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1414,Z6412,Z1414,Z1414⟩,⟨(R u107 Z2273 107),(R (R Z7739 u30 30) u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u109 Z3139 109)⟩,⟨⟨Z994,(R (R Z5379 u60 60) u124 124),Z994,Z994⟩,⟨Z1601,Z6729,Z1601,Z1601⟩,(R u113 Z2511 113),Z3432⟩⟩,⟨⟨⟨Z177,Z3761,Z177,Z177⟩,⟨(R u23 Z1149 23),(R (R Z5825 u60 60) u124 124),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1956,(R (R Z7142 u30 30) u94 94),Z1956,Z1956⟩,Z2757⟩,⟨⟨Z500,(R (R Z4837 u8 8) u72 72),Z500,Z500⟩,⟨Z1316,Z6110,Z1316,Z1316⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7586,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u128 Z2884 128)⟩,⟨⟨Z764,Z5197,Z764,Z764⟩,⟨Z1445,Z6476,Z1445,Z1445⟩,⟨(R u109 Z2321 109),(R (R Z7788 u30 30) u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u128 Z3196 128)⟩,⟨⟨Z1014,(R (R Z5461 u60 60) u124 124),Z1014,Z1014⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z6839 u30 30) u94 94),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u113 Z2551 113),Z3491⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3560,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1037,(R (R Z5647 u60 60) u124 124),Z1037,Z1037⟩,⟨Z1777,Z6955,Z1777,Z1777⟩,(R u113 Z2616 113)⟩,⟨⟨(R u14 Z265 14),Z3854,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u23 Z1171 23),Z5871,(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨Z1995,(R (R Z7263 u30 30) u94 94),Z1995,Z1995⟩,Z2785⟩,⟨⟨(R u107 Z554 107),(R (R Z4878 u8 8) u72 72),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1359 u94 94),Z6214,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u43 Z2222 43),Z7650,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2990⟩,⟨⟨Z923,(R (R Z5274 u60 60) u124 124),Z923,Z923⟩,⟨Z1510,(R (R Z6584 u30 30) u94 94),Z1510,Z1510⟩,(R u109 Z2363 109),(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3618,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1093 u81 81),(R (R Z5705 u60 60) u124 124),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1853,Z6995,Z1853,Z1853⟩,Z2673⟩,⟨⟨Z344,Z3886,Z344,Z344⟩,⟨(R (R Z1248 u72 72) u87 87),Z6018,(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨Z2048,Z7448,Z2048,Z2048⟩,(R Z2838 u87 87)⟩,⟨⟨(R u80 Z604 80),(R (R (R (R Z4902 u8 8) u60 60) u72 72) u124 124),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1394,Z6340,Z1394,Z1394⟩,⟨(R u107 Z2240 107),Z7682,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u107 Z3044 107)⟩,⟨⟨Z972,(R (R Z5311 u60 60) u124 124),Z972,Z972⟩,⟨Z1582,Z6674,Z1582,Z1582⟩,(R u128 (R u80 Z2477 80) 128),Z3324⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3710,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1127,(R (R Z5776 u60 60) u124 124),Z1127,Z1127⟩,⟨Z1889,Z7034,Z1889,Z1889⟩,(R u113 Z2719 113)⟩,⟨⟨(R u14 Z466 14),(R (R Z4783 u8 8) u72 72),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1293,Z6072,Z1293,Z1293⟩,⟨Z2081,Z7526,Z2081,Z2081⟩,Z2867⟩,⟨⟨(R u109 Z664 109),(R (R Z5026 u60 60) u124 124),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1419,Z6432,Z1419,Z1419⟩,⟨(R u45 Z2301 45),Z7763,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u109 Z3147 109)⟩,⟨⟨Z998,Z5402,Z998,Z998⟩,⟨Z1608,(R (R Z6784 u30 30) u94 94),Z1608,Z1608⟩,Z2522,Z3452⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3765,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u23 Z1153 23),(R (R Z5832 u60 60) u124 124),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1972,Z7216,Z1972,Z1972⟩,Z2768⟩,⟨⟨(R Z507 u78 78),(R (R Z4848 u8 8) u72 72),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1323,Z6124,Z1323,Z1323⟩,⟨Z2177,(R (R Z7598 u30 30) u94 94),Z2177,Z2177⟩,(R u113 Z2921 113)⟩,⟨⟨(R u80 Z813 80),Z5206,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1453,Z6486,Z1453,Z1453⟩,⟨(R u109 Z2325 109),Z7808,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3232 u64 64)⟩,⟨⟨Z1019,Z5476,Z1019,Z1019⟩,⟨(R u80 Z1659 80),(R (R Z6848 u30 30) u94 94),(R u80 Z1659 80),(R u80 Z1659 80)⟩,(R u113 Z2555 113),Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3575,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1041,(R (R Z5660 u60 60) u124 124),Z1041,Z1041⟩,⟨(R Z1781 u97 97),Z6969,(R Z1781 u97 97),(R Z1781 u97 97)⟩,Z2647⟩,⟨⟨Z292,Z3873,Z292,Z292⟩,⟨(R u23 Z1203 23),Z5962,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2021,Z7405,Z2021,Z2021⟩,(R u23 Z2797 23)⟩,⟨⟨Z559,(R (R Z4884 u8 8) u72 72),Z559,Z559⟩,⟨Z1365,Z6296,Z1365,Z1365⟩,⟨(R u107 Z2227 107),(R (R Z7655 u30 30) u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z2994 u124 124)⟩,⟨⟨(R Z930 u81 81),Z5284,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1516 u94 94),(R (R Z6592 u30 30) u94 94),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u45 (R u43 Z2394 43) 45),(R u128 Z3304 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3633,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1098,Z5716,Z1098,Z1098⟩,⟨Z1869,Z6999,Z1869,Z1869⟩,(R Z2679 u124 124)⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R Z4740 u8 8) u72 72),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1254,Z6034,Z1254,Z1254⟩,⟨Z2052,(R (R Z7455 u30 30) u94 94),Z2052,Z2052⟩,Z2843⟩,⟨⟨(R u80 Z610 80),Z4950,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨Z1401,Z6364,Z1401,Z1401⟩,⟨(R u43 Z2244 43),(R (R Z7702 u30 30) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u45 Z3108 45)⟩,⟨⟨(R (R Z985 u81 81) u87 87),Z5358,(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨(R u23 Z1586 23),Z6682,(R u23 Z1586 23),(R u23 Z1586 23)⟩,(R u49 Z2491 49),Z3351⟩⟩,⟨⟨⟨Z150,Z3733,Z150,Z150⟩,⟨Z1134,(R (R Z5783 u60 60) u124 124),Z1134,Z1134⟩,⟨(R u109 Z1925 109),(R (R Z7109 u30 30) u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2731⟩,⟨⟨(R u14 Z476 14),(R (R Z4804 u8 8) u72 72),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R Z1304 u81 81),Z6082,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2089,(R (R Z7537 u30 30) u94 94),Z2089,Z2089⟩,Z2872⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),Z5045,(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨Z1427,Z6454,Z1427,Z1427⟩,⟨(R u45 Z2312 45),(R (R Z7773 u30 30) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3158⟩,⟨⟨Z1002,Z5411,Z1002,Z1002⟩,⟨Z1617,Z6796,Z1617,Z1617⟩,(R u49 Z2527 49),Z3460⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3797,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 Z1157 23),Z5846,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1981,Z7227,Z1981,Z1981⟩,Z2773⟩,⟨⟨(R Z511 u78 78),(R (R Z4859 u8 8) u72 72),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1341,Z6138,Z1341,Z1341⟩,⟨Z2200,(R (R Z7602 u30 30) u94 94),Z2200,Z2200⟩,(R u113 Z2937 113)⟩,⟨⟨(R u80 (R Z826 u78 78) 80),(R (R Z5244 u60 60) u124 124),(R u80 (R Z826 u78 78) 80),(R u80 (R Z826 u78 78) 80)⟩,⟨Z1466,(R (R Z6536 u30 30) u94 94),Z1466,Z1466⟩,⟨(R u45 Z2330 45),Z7833,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3237⟩,⟨⟨Z1023,Z5489,Z1023,Z1023⟩,⟨(R u128 (R u80 Z1671 80) 128),Z6869,(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,Z2574,Z3517⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24441 ok24441)
