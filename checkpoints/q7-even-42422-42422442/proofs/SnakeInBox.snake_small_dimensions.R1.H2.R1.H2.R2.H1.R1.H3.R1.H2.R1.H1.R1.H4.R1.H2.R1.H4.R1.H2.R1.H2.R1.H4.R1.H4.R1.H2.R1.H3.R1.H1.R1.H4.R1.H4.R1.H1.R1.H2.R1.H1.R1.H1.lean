import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s35621 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 3391789) (lf 134151828045866) (lf 548871)) (node (lf 7315267597) (lf 136352529088632) (lf 7315267597) (lf 7315267597)) (node (lf 59928551710789) (lf 131949717749800) (lf 59928551710789) (lf 59928551710789)) (node (lf 66527500738633) (lf 828737102253850632) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 83572078723204) (lf 3195235) (lf 1044939574134423612) (lf 83572078723204)) (node (lf 134152768077972) (lf 113262583201856) (lf 134152768077972) (lf 134152768077972)) (node (lf 123709085573321) (lf 7822320312737077985344) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203907735759) (lf 7674674273965792755724) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 3691192343) (lf 12214362166) (lf 3691192343) (lf 3691192343)) (node (lf 1126004372998013082) (lf 8855256894083166552088) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8120967257) (lf 122604942229516) (lf 8120967257) (lf 8120967257)) (node (lf 16712114389) (lf 8781478922788425629716) (lf 16712114389) (lf 16712114389))) (node (node (lf 1843353) (lf 1144021518340046878) (lf 1843353) (lf 1843353)) (node (lf 117111747322053) (lf 7379562407478526738462) (lf 117111747322053) (lf 117111747322053)) (node (lf 12986944728738600517712) (lf 14161526846) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14093884494345342271550) (lf 6494019617145101828134) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1335443) (lf 3375425) (lf 8707718983484380266544) (lf 1335443)) (node (lf 12819194023) (lf 10603528222) (lf 12819194023) (lf 12819194023)) (node (lf 114912724033677) (lf 864791192335286326) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052579048063176) (lf 114358336749576) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11476885643) (lf 3342703) (lf 1071986461069115452) (lf 11476885643)) (node (lf 105015777091735) (lf 116561923440716) (lf 105015777091735) (lf 105015777091735)) (node (lf 1745107) (lf 954868682440998976) (lf 1745107) (lf 1745107)) (node (lf 62129856913457) (lf 8707745985290935238668) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10330573011789929414664) (lf 13825064995) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823216705567) (lf 7822320290746845429784) (lf 69823216705567) (lf 69823216705567)) (node (lf 761939) (lf 950356289404665892) (lf 761939) (lf 761939)) (node (lf 16712130743) (lf 6494001601647080685604) (lf 16712130743) (lf 16712130743))) (node (node (lf 1368103) (lf 878307492936286266) (lf 1368103) (lf 1368103)) (node (lf 13490512007) (lf 954849990743326750) (lf 13490512007) (lf 13490512007)) (node (lf 1892547) (lf 15973736558) (lf 1892547) (lf 1892547)) (node (lf 3318163) (lf 1062940778772791334) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 3375437) (lf 11945869362) (lf 10000375941)) (node (lf 7583703081) (lf 13422362664) (lf 7583703081) (lf 7583703081)) (node (lf 61028197556295) (lf 1116992771468492854) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846250155) (lf 6272631652368769122316) (lf 16846250155) (lf 16846250155))) (node (node (lf 113810124955783) (lf 3473785) (lf 8781713136357328388164) (lf 113810124955783)) (node (lf 35737953443865) (lf 139652204838996) (lf 35737953443865) (lf 35737953443865)) (node (lf 729159) (lf 9150593976835685220424) (lf 729159) (lf 729159)) (node (lf 132507057856689) (lf 7231871352502177021966) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 2080595979) (lf 1335420) (lf 2080595979) (lf 2080595979)) (node (lf 17114325175) (lf 9150666008041444212760) (lf 17114325175) (lf 17114325175)) (node (lf 2056415) (lf 14161362986) (lf 2056415) (lf 2056415)) (node (lf 136905641238745) (lf 792723698397610020) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 57728185999399) (lf 107215269625920) (lf 57728185999399) (lf 57728185999399)) (node (lf 99135754527527676485877828) (lf 864793387331960872) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7852564549) (lf 6125057697579801018376) (lf 7852564549) (lf 7852564549)) (node (lf 3326223) (lf 129753513033766) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13355786375) (lf 3424599) (lf 8781532985775163473976) (lf 13355786375)) (node (lf 102816619585683) (lf 131953610063926) (lf 102816619585683) (lf 102816619585683)) (node (lf 8781650092016033906830) (lf 8855355991966666555450) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 131957302051020) (lf 6789167508031340363788) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 1243039678253408260) (lf 3473791) (lf 130857722298476) (lf 1243039678253408260)) (node (lf 1531963) (lf 9371657641756916432920) (lf 1531963) (lf 1531963)) (node (lf 1728711) (lf 1117015861212676192) (lf 1728711) (lf 1728711)) (node (lf 9224480056519836713138) (lf 738671706776043540) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1810573) (lf 1080971123154092056) (lf 1810573) (lf 1810573)) (node (lf 12953575601) (lf 6863008537417445982238) (lf 12953575601) (lf 12953575601)) (node (lf 15101305045) (lf 1062965522885083192) (lf 15101305045) (lf 15101305045)) (node (lf 17114816747) (lf 1062939679261163556) (lf 17114816747) (lf 17114816747))) (node (node (lf 1053944578863022218) (lf 112163273277516) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8560262138234951729288) (lf 1117002666804314152) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047274567) (lf 91268592222216) (lf 7047274567) (lf 7047274567)) (node (lf 3490079) (lf 855777391849996330) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1106053) (lf 3277107) (lf 8560118009296671146032) (lf 1106053)) (node (lf 7315365901) (lf 100065759117336) (lf 7315365901) (lf 7315365901)) (node (lf 59928551661581) (lf 7084387493895012302902) (lf 59928551661581) (lf 59928551661581)) (node (lf 66527500509225) (lf 101164197019656) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 109961364447366) (lf 3211625) (lf 12751192124) (lf 109961364447366)) (node (lf 1499191) (lf 136352327729216) (lf 1499191) (lf 1499191)) (node (lf 132505178579145) (lf 9371846814931498893376) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114718443) (lf 101164465455116) (lf 17114718443) (lf 17114718443))) (node (node (lf 10671562903) (lf 12482797626) (lf 10671562903) (lf 10671562903)) (node (lf 68723839311931) (lf 7084387477402337886232) (lf 68723839311931) (lf 68723839311931)) (node (lf 8120901657) (lf 1062965519932293132) (lf 8120901657) (lf 8120901657)) (node (lf 8121147507) (lf 1044916484390223892) (lf 8121147507) (lf 8121147507))) (node (node (lf 319523) (lf 116561319460904) (lf 319523) (lf 319523)) (node (lf 117111747289221) (lf 864777998195752990) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101272273) (lf 14161576004) (lf 15101272273) (lf 15101272273)) (node (lf 1148555360443678942) (lf 93469628776486) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1409359877) (lf 3522881) (lf 8707746005082144538672) (lf 1409359877)) (node (lf 16040583339) (lf 109961766567966) (lf 16040583339) (lf 16040583339)) (node (lf 130305886822541) (lf 900819989354315830) (lf 130305886822541) (lf 130305886822541)) (node (lf 1117024664621465800) (lf 129751499767816) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1207006482449645572) (lf 3482023) (lf 16375513148) (lf 1207006482449645572)) (node (lf 9076653869361651925158) (lf 13691224140) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1744981) (lf 1008911877969543232) (lf 1744981) (lf 1744981)) (node (lf 62129454063665) (lf 8707908114877520871436) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10268893321) (lf 14228414548) (lf 10268893321) (lf 10268893321)) (node (lf 106115691405471) (lf 7822338305145354944536) (lf 106115691405471) (lf 106115691405471)) (node (lf 680011) (lf 1004407181514620964) (lf 680011) (lf 680011)) (node (lf 17114783927) (lf 8560036937906308562980) (lf 17114783927) (lf 17114783927))) (node (node (lf 15503646887) (lf 1080966176089964602) (lf 15503646887) (lf 15503646887)) (node (lf 8486430125394151096454) (lf 9371954882630858309662) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925283) (lf 6789032397843495747592) (lf 1925283) (lf 1925283)) (node (lf 3178761) (lf 7674728331454972461094) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221666949) (lf 3490125) (lf 882806686598266936) (lf 13221666949)) (node (lf 16174817457) (lf 15033172008) (lf 16174817457) (lf 16174817457)) (node (lf 100949364644900102929465414) (lf 7822284280641524072506) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68726792478797) (lf 7010501415318493364236) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 3422724115) (lf 3219847) (lf 8707908152260916215888) (lf 3422724115)) (node (lf 11511056563710617518104) (lf 139653010145376) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 974931) (lf 1008918475039309900) (lf 974931) (lf 974931)) (node (lf 1085498367919587504) (lf 8707628892800135020558) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1269899) (lf 17046683715) (lf 1269899) (lf 1269899)) (node (lf 1581121) (lf 1143997876692549656) (lf 1581121) (lf 1581121)) (node (lf 1728667) (lf 122607358148656) (lf 1728667) (lf 1728667)) (node (lf 1121531563521933496) (lf 96768029491236) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 57727649128485) (lf 954873085252239432) (lf 57727649128485) (lf 57727649128485)) (node (lf 110514274869385) (lf 1008908577555300392) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443580645) (lf 738665109706276872) (lf 16443580645) (lf 16443580645)) (node (lf 3293461) (lf 7010555475006696325162) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208417415) (lf 3391835) (lf 8707800052675719594040) (lf 11208417415)) (node (lf 12416606373) (lf 105565599039546) (lf 12416606373) (lf 12416606373)) (node (lf 62127843434573) (lf 8265096210403906191418) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856929871) (lf 8560054939110678544396) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14295408787) (lf 1335363) (lf 14295408787) (lf 14295408787)) (node (lf 34638576115755) (lf 900803493189976088) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023647) (lf 1144046255204171888) (lf 2023647) (lf 2023647)) (node (lf 68727329415253) (lf 8560036929110215540756) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 34636696870927) (lf 1144021517937393688) (lf 34636696870927) (lf 34636696870927)) (node (lf 565315) (lf 8264961087021922041886) (lf 565315) (lf 565315)) (node (lf 1810645) (lf 116011630624828) (lf 1810645) (lf 1810645)) (node (lf 1144052310303654074) (lf 104464611000356) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 7315267627) (lf 1117009268907638868) (lf 7315267627) (lf 7315267627)) (node (lf 5302231115) (lf 1117004865827602472) (lf 5302231115) (lf 5302231115)) (node (lf 16040927463) (lf 765686707470549000) (lf 16040927463) (lf 16040927463)) (node (lf 3260709) (lf 1062942977796046890) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 855780690384879664) (lf 1597573)) (node (lf 11879669903) (lf 112160387203096) (lf 11879669903) (lf 11879669903)) (node (lf 100344827939109294114947084) (lf 837769594571014198) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 108807751456828358694338600) (lf 1062924286098374664) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 2885787659) (lf 3178861) (lf 1098986069003108412) (lf 2885787659)) (node (lf 34638307581975) (lf 113263120072776) (lf 34638307581975) (lf 34638307581975)) (node (lf 1080978823360118984) (lf 9150503900445091135552) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16040911055) (lf 1044912086343712780) (lf 16040911055) (lf 16040911055))) (node (node (lf 12282159251) (lf 12885450816) (lf 12282159251) (lf 12282159251)) (node (lf 35738356244535) (lf 8264979098121896673304) (lf 35738356244535) (lf 35738356244535)) (node (lf 14564368537) (lf 1062965520066510862) (lf 14564368537) (lf 14564368537)) (node (lf 8523800691) (lf 104463537258516) (lf 8523800691) (lf 8523800691))) (node (node (lf 1368227) (lf 131954482479144) (lf 1368227) (lf 1368227)) (node (lf 8412634141899923931268) (lf 8855337962174994251806) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 106994141370981130044981282) (lf 1099005866588143720) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9408965512754617893054) (lf 96768163708966) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630618117) (lf 3227973) (lf 8707908134668730171440) (lf 4630618117)) (node (lf 16040583311) (lf 123155906297886) (lf 16040583311) (lf 16040583311)) (node (lf 8707800064226900869260) (lf 927841587118587958) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449960491) (lf 639588116927201292) (lf 7449960491) (lf 7449960491))) (node (node (lf 1171471) (lf 3277173) (lf 114361960628286) (lf 1171471)) (node (lf 9076653868811560468630) (lf 131955220676686) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762974726248130400632852) (lf 9372062987713613070400) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312604388730732592) (lf 129751768203276) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 101715094446217) (lf 15033983072) (lf 101715094446217) (lf 101715094446217)) (node (lf 17114341567) (lf 8265096191712208519192) (lf 17114341567) (lf 17114341567)) (node (lf 614427) (lf 14966620196) (lf 614427) (lf 614427)) (node (lf 66528440393785) (lf 6494019616045590200356) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 26940786663461) (lf 900825489529700416) (lf 26940786663461) (lf 26940786663461)) (node (lf 40136939708425) (lf 1116979577328959518) (lf 40136939708425) (lf 40136939708425)) (node (lf 8929278100447367282850) (lf 6051171642093026263048) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326217) (lf 9002893904764476096550) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1006706695) (lf 3244369) (lf 1071957873766400056) (lf 1006706695)) (node (lf 11289920815357227327522) (lf 17046683688) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 114912858300559) (lf 864793391358541882) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584194637) (lf 8781388846397831544844) (lf 7584194637) (lf 7584194637))) (node (node (lf 7748434236364146507923) (lf 3441021) (lf 129756331606096) (lf 7748434236364146507923)) (node (lf 16711622839) (lf 16644014200) (lf 16711622839) (lf 16711622839)) (node (lf 581655) (lf 9150593983432754987092) (lf 581655) (lf 581655)) (node (lf 1085497268139327664) (lf 101164599672846) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12550660251) (lf 878301993096364056) (lf 12550660251) (lf 12550660251)) (node (lf 35738222010417) (lf 900806791724859422) (lf 35738222010417) (lf 35738222010417)) (node (lf 9224371956932425629850) (lf 1062972119417978928) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1121530463204868280) (lf 7674674287159932289060) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 31339370061833) (lf 1117002671837872200) (lf 31339370061833) (lf 31339370061833)) (node (lf 114912455598217) (lf 954868679756480552) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676933) (lf 90169080578056) (lf 15906676933) (lf 15906676933)) (node (lf 3424537) (lf 96768432144426) (lf 3424537) (lf 3424537)))) (node (node (node (lf 22541666164741) (lf 3375457) (lf 9003056044246666379320) (lf 22541666164741)) (node (lf 16443138213) (lf 116560715481146) (lf 16443138213) (lf 16443138213)) (node (lf 53331750395977) (lf 1008908579434659898) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503584177088541573222) (lf 792710504258076684) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 117108257235077) (lf 13087473688) (lf 117108257235077) (lf 117108257235077)) (node (lf 138001528610995) (lf 1116976278524985368) (lf 138001528610995) (lf 138001528610995)) (node (lf 2023575) (lf 14966390792) (lf 2023575) (lf 2023575)) (node (lf 68727329300565) (lf 792714902304587796) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10551960982613777367054) (lf 837759151492251678) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1630403) (lf 7084387480700872769566) (lf 1630403) (lf 1630403)) (node (lf 1040479) (lf 129757338239036) (lf 1040479) (lf 1040479)) (node (lf 14020088513050675216444) (lf 114360215797796) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 4093992973) (lf 1117015865977405536) (lf 4093992973) (lf 4093992973)) (node (lf 13893214411) (lf 1080980466318344232) (lf 13893214411) (lf 13893214411)) (node (lf 16040911015) (lf 8781415865796572561416) (lf 16040911015) (lf 16040911015)) (node (lf 3211559) (lf 104465013653546) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597575) (lf 3211577) (lf 1062946276330930224) (lf 1597575)) (node (lf 16040468647) (lf 131951596797976) (lf 16040468647) (lf 16040468647)) (node (lf 130305886871749) (lf 7822284278442500816950) (lf 130305886871749) (lf 130305886871749)) (node (lf 136905372803301) (lf 8707718961494147710984) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11476770955) (lf 3162479) (lf 13959299132) (lf 11476770955)) (node (lf 93696104730989123407855638) (lf 136352864600136) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 696403) (lf 9150512907644345892928) (lf 696403) (lf 696403)) (node (lf 62129856946281) (lf 9395732492) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 6715326495144419672198) (lf 13422362691) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 69823350956087) (lf 9371783742546483036184) (lf 69823350956087) (lf 69823350956087)) (node (lf 16711885001) (lf 1062965520469164052) (lf 16711885001) (lf 16711885001)) (node (lf 7986798647) (lf 127553281785876) (lf 7986798647) (lf 7986798647))) (node (node (lf 2751766533) (lf 1008913531129298998) (lf 2751766533) (lf 2751766533)) (node (lf 5302198343) (lf 9371864810638310735902) (lf 5302198343) (lf 5302198343)) (node (lf 1876163) (lf 1099008065611399276) (lf 1876163) (lf 1876163)) (node (lf 3252619) (lf 101166210285606) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9463472261) (lf 3408201) (lf 129754184122416) (lf 9463472261)) (node (lf 1071961176731336846) (lf 139648580960286) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1695823) (lf 9150593966940080570422) (lf 1695823) (lf 1695823)) (node (lf 15906726059) (lf 666609714691473420) (lf 15906726059) (lf 15906726059))) (node (node (lf 9961593097067773902854) (lf 3375481) (lf 8707800059272789360708) (lf 9961593097067773902854)) (node (lf 66524816023607) (lf 123159530176596) (lf 66524816023607) (lf 66524816023607)) (node (lf 9003002018649834406036) (lf 8855392028460266979400) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192074449) (lf 6272631653468280750094) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 119309428007049) (lf 16644333688) (lf 119309428007049) (lf 119309428007049)) (node (lf 12819325087) (lf 8855446045267516456984) (lf 12819325087) (lf 12819325087)) (node (lf 1810643) (lf 1004399485335765034) (lf 1810643) (lf 1810643)) (node (lf 13872496543863466033208) (lf 7674611236765148987428) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 31339370061863) (lf 954870336271843392) (lf 31339370061863) (lf 31339370061863)) (node (lf 44535120437257) (lf 954863182198259752) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258181) (lf 8707502788712033533960) (lf 7047258181) (lf 7047258181)) (node (lf 3162383) (lf 9002947947960004640806) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4765048839) (lf 3473749) (lf 8707718987882426777656) (lf 4765048839)) (node (lf 12282388627) (lf 112162400469046) (lf 12282388627) (lf 12282388627)) (node (lf 8781650092566125297862) (lf 900822188377571386) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057823949) (lf 747674507984289804) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1243006692703223812) (lf 3359103) (lf 129757942218856) (lf 1243006692703223812)) (node (lf 16711688377) (lf 7084261376612771282968) (lf 16711688377) (lf 16711688377)) (node (lf 1827033) (lf 1144030862041382996) (lf 1827033) (lf 1827033)) (node (lf 16577896691) (lf 114358739402766) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269901) (lf 918841536568459288) (lf 1269901) (lf 1269901)) (node (lf 1441187619047669808) (lf 1080950779504033822) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8389402717) (lf 14966718512) (lf 8389402717) (lf 8389402717)) (node (lf 8389615723) (lf 855774093315112996) (lf 8389615723) (lf 8389615723))) (node (node (lf 1400875) (lf 954875284275494988) (lf 1400875) (lf 1400875)) (node (lf 128107668906121) (lf 105561438289960) (lf 128107668906121) (lf 128107668906121)) (node (lf 15369543845) (lf 747672308961034248) (lf 15369543845) (lf 15369543845)) (node (lf 3359007) (lf 8560118005998136262698) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9740205152082650513412) (lf 3490145) (lf 9003083065844430651448) (lf 9740205152082650513412)) (node (lf 16443187349) (lf 12483264570) (lf 16443187349) (lf 16443187349)) (node (lf 12396716465226540220488) (lf 9372026955618059157562) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16175194347) (lf 9002803818478277361676) (lf 16175194347) (lf 16175194347))) (node (node (lf 1745045) (lf 548904) (lf 1745045) (lf 1745045)) (node (lf 138001260109995) (lf 7379517368183718068248) (lf 138001260109995) (lf 138001260109995)) (node (lf 5973385289) (lf 1004399483322499084) (lf 5973385289) (lf 5973385289)) (node (lf 16712114419) (lf 828743699323617300) (lf 16712114419) (lf 16712114419))) (node (node (lf 1581215) (lf 954870333990141982) (lf 1581215) (lf 1581215)) (node (lf 55531042054213) (lf 8264979101420431556638) (lf 55531042054213) (lf 55531042054213)) (node (lf 2089183) (lf 778300) (lf 2089183) (lf 2089183)) (node (lf 69826975227967) (lf 8781713118765142343716) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 3288637453) (lf 123158389555296) (lf 3288637453) (lf 3288637453)) (node (lf 13893197963) (lf 1117015860944044072) (lf 13893197963) (lf 13893197963)) (node (lf 1908841) (lf 792708305234821128) (lf 1908841) (lf 1908841)) (node (lf 3326247) (lf 8707908131370195288106) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 548875) (lf 3178801) (lf 828759092486406192) (lf 548875)) (node (lf 4093943821) (lf 139651063988348) (lf 4093943821) (lf 4093943821)) (node (lf 59928820162629) (lf 136347764326440) (lf 59928820162629) (lf 59928820162629)) (node (lf 66528037642313) (lf 7674674271766769500168) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 900803497552822404) (lf 3228003) (lf 1062953972912341052) (lf 900803497552822404)) (node (lf 1098979476094877844) (lf 116561118134336) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 132505178595529) (lf 8265042170506912530496) (lf 132505178595529) (lf 132505178595529)) (node (lf 17114734831) (lf 8560117989505461846028) (lf 17114734831) (lf 17114734831))) (node (node (lf 2080563219) (lf 13087719478) (lf 2080563219) (lf 2080563219)) (node (lf 1126002723126591642) (lf 9150404799263056248856) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510288921) (lf 950367282910494732) (lf 6510288921) (lf 6510288921)) (node (lf 16443547861) (lf 101165002326036) (lf 16443547861) (lf 16443547861))) (node (node (lf 1843393) (lf 100066497314856) (lf 1843393) (lf 1843393)) (node (lf 125907840344261) (lf 7527136360068471586846) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401457348696) (lf 14966833214) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 115457101795695841518534718) (lf 765703200144965670) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1597587) (lf 3408193) (lf 9002866888664269963312) (lf 1597587)) (node (lf 11476983951) (lf 100066161770526) (lf 11476983951) (lf 11476983951)) (node (lf 121510062301325) (lf 9371810780636921724982) (lf 121510062301325) (lf 121510062301325)) (node (lf 1117024664621465828) (lf 8707908112678497615880) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 13624500363) (lf 3375473) (lf 1099008059235991612) (lf 13624500363)) (node (lf 135802505339063) (lf 123158993305676) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728707) (lf 9371900858127027437632) (lf 1728707) (lf 1728707)) (node (lf 62129722695761) (lf 107761535320076) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10330573028832560988180) (lf 13825065027) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 69823216672799) (lf 9150485864056349065240) (lf 69823216672799) (lf 69823216672799)) (node (lf 761931) (lf 1004399484933111844) (lf 761931) (lf 761931)) (node (lf 17114783987) (lf 6789149506826970382372) (lf 17114783987) (lf 17114783987))) (node (node (lf 10847144904496058220550) (lf 900822190994817082) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15503843527) (lf 9371900839435329765406) (lf 15503843527) (lf 15503843527)) (node (lf 1892515) (lf 16376291444) (lf 1892515) (lf 1892515)) (node (lf 3326211) (lf 1098969576328626214) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074117765) (lf 3391821) (lf 127555295051826) (lf 11074117765)) (node (lf 7583834161) (lf 13690830888) (lf 7583834161) (lf 7583834161)) (node (lf 43435743043599) (lf 1144014369366966326) (lf 43435743043599) (lf 43435743043599)) (node (lf 15772246187) (lf 6493992581253686394892) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892706439) (lf 3506553) (lf 129755526299716) (lf 13892706439)) (node (lf 66524816023593) (lf 131956428636256) (lf 66524816023593) (lf 66524816023593)) (node (lf 974937) (lf 1117002667073142856) (lf 974937) (lf 974937)) (node (lf 132507057660081) (lf 8707610878401625505806) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3959676955) (lf 1015875) (lf 3959676955) (lf 3959676955)) (node (lf 140200551833759) (lf 1080947481775046680) (lf 140200551833759) (lf 140200551833759)) (node (lf 1826971) (lf 14966669354) (lf 1826971) (lf 1826971)) (node (lf 136905641238713) (lf 7010555471708161441828) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 57727112241161) (lf 1144019869408149568) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135164195684672269221896) (lf 900822184887795752) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852564517) (lf 6272631650169745866760) (lf 7852564517) (lf 7852564517)) (node (lf 3178773) (lf 134151559610406) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10134610055) (lf 3490135) (lf 9002893914660080746552) (lf 10134610055)) (node (lf 133603213631667) (lf 136351656640566) (lf 133603213631667) (lf 133603213631667)) (node (lf 1712209) (lf 9371864826031473524794) (lf 1712209) (lf 1712209)) (node (lf 130307833233612) (lf 765688906493804556) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 10268876947) (lf 3506559) (lf 134156257230956) (lf 10268876947)) (node (lf 34638710399027) (lf 819738698689347608) (lf 34638710399027) (lf 34638710399027)) (node (lf 2023635) (lf 9372063005305799114848) (lf 2023635) (lf 2023635)) (node (lf 2007157) (lf 90169885884436) (lf 2007157) (lf 2007157))) (node (node (lf 14832279693) (lf 1116999920173121560) (lf 14832279693) (lf 14832279693)) (node (lf 12953526449) (lf 7084369466302363254814) (lf 12953526449) (lf 12953526449)) (node (lf 15101305037) (lf 14161477688) (lf 15101305037) (lf 15101305037)) (node (lf 17114816699) (lf 1071946878650122276) (lf 17114816699) (lf 17114816699))) (node (node (lf 3288686629) (lf 1144026468625399884) (lf 3288686629) (lf 3288686629)) (node (lf 8560262142083443769480) (lf 109959484866600) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047274535) (lf 6494019600652427411464) (lf 7047274535) (lf 7047274535)) (node (lf 3522847) (lf 882798990016872490) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138821) (lf 3309875) (lf 8707691961886615994416) (lf 1138821)) (node (lf 11068532859376584917004) (lf 102264782405656) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 100344827939109294114947140) (lf 7379535399074901999670) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 108807751488355205487820872) (lf 855758700152324104) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 109961364447364) (lf 3228009) (lf 936856480001851452) (lf 109961364447364)) (node (lf 31339772796967) (lf 12885917760) (lf 31339772796967) (lf 31339772796967)) (node (lf 132506252353741) (lf 7822338327135587500096) (lf 132506252353741) (lf 132506252353741)) (node (lf 16040943823) (lf 855760899175579660) (lf 16040943823) (lf 16040943823))) (node (node (lf 10268893319) (lf 13087752250) (lf 10268893319) (lf 10268893319)) (node (lf 8389107771) (lf 7379535382582227583000) (lf 8389107771) (lf 8389107771)) (node (lf 15101272277) (lf 1098994316951322636) (lf 15101272277) (lf 15101272277)) (node (lf 8523817079) (lf 1062930883168141332) (lf 8523817079) (lf 8523817079))) (node (node (lf 352291) (lf 123151745089571) (lf 352291) (lf 352291)) (node (lf 125907840311429) (lf 9371810767442782191646) (lf 125907840311429) (lf 125907840311429)) (node (lf 1013431976714764496) (lf 14966980688) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1148555360443547838) (lf 6789194543922755797030) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 107763951239216) (lf 2483101701)) (node (lf 16040419471) (lf 112160789856286) (lf 16040419471) (lf 16040419471)) (node (lf 130306960629901) (lf 8265060179407863906358) (lf 130306960629901) (lf 130306960629901)) (node (lf 1117024664621449416) (lf 134149546344456) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 13758472331) (lf 3506545) (lf 8560172060188781084734) (lf 13758472331)) (node (lf 9076653869361651925142) (lf 139651667968076) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327135043605) (lf 9371954901322555981888) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488510992464) (lf 127552744914956) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12416393367) (lf 14227767363) (lf 12416393367) (lf 12416393367)) (node (lf 140200686117051) (lf 8265060162915189489688) (lf 140200686117051) (lf 140200686117051)) (node (lf 1007699) (lf 1062965521542905892) (lf 1007699) (lf 1007699)) (node (lf 16577781943) (lf 8707610890496253411364) (lf 16577781943) (lf 16577781943))) (node (node (lf 15503515783) (lf 1080971125435793466) (lf 15503515783) (lf 15503515783)) (node (lf 1646665) (lf 9150666011339979096094) (lf 1646665) (lf 1646665)) (node (lf 1990851) (lf 630578718649188360) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 8560172046994641551398) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221798021) (lf 3359055) (lf 936849882932019256) (lf 13221798021)) (node (lf 16107700401) (lf 16107044904) (lf 16107700401) (lf 16107700401)) (node (lf 100948774286038799349235726) (lf 8265006138411358617658) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8389501035) (lf 7674584201973245181964) (lf 8389501035) (lf 8389501035))) (node (node (lf 12013707411) (lf 3375485) (lf 9003056057440805912656) (lf 12013707411)) (node (lf 11511308765289750265880) (lf 136355548954736) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 679959) (lf 9371954907919625748556) (lf 679959) (lf 679959)) (node (lf 8892402629997261095088) (lf 828740400788733966) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1532059) (lf 17047249022) (lf 1532059) (lf 1532059)) (node (lf 35738356260921) (lf 819741997224230942) (lf 35738356260921) (lf 35738356260921)) (node (lf 2056395) (lf 950367285326413872) (lf 2056395) (lf 2056395)) (node (lf 1121531563521802424) (lf 97867541135396) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 31338833158153) (lf 1008916280780783688) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107132035271) (lf 102262903357480) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241477) (lf 8560027915313891016712) (lf 15638241477) (lf 15638241477)) (node (lf 3326229) (lf 8560081977201117233194) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13356032135) (lf 3440987) (lf 9002947957855609290808) (lf 13356032135)) (node (lf 12416606357) (lf 109963645616186) (lf 12416606357) (lf 12416606357)) (node (lf 53331750412361) (lf 9150539925943575281722) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856897103) (lf 8707628891700623392780) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10268876933) (lf 10200834072) (lf 10268876933) (lf 10268876933)) (node (lf 94905178124558541550665754) (lf 918817891967893528) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826967) (lf 1144050653250683000) (lf 1826967) (lf 1826967)) (node (lf 68727597867109) (lf 765693304540315668) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10551960965571011592206) (lf 107212987236382) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 581699) (lf 8855256897381701435422) (lf 581699) (lf 581699)) (node (lf 1810637) (lf 114354779979836) (lf 1810637) (lf 1810637)) (node (lf 68727329366077) (lf 107763145932836) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 4093992997) (lf 116561319788628) (lf 4093992997) (lf 4093992997)) (node (lf 7181279307) (lf 112158508154920) (lf 7181279307) (lf 7181279307)) (node (lf 16577798375) (lf 7231889363602151653384) (lf 16577798375) (lf 16577798375)) (node (lf 3309861) (lf 1098971775351881770) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138823) (lf 3506487) (lf 882802288551755824) (lf 1138823)) (node (lf 16040468651) (lf 113259898847256) (lf 16040468651) (lf 16040468651)) (node (lf 100344827939107644646129676) (lf 9371783759039157452854) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136905372803303) (lf 1071931485487333384) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 2885804043) (lf 3195245) (lf 13153894460) (lf 2885804043)) (node (lf 65425170161703) (lf 116561655005256) (lf 65425170161703) (lf 65425170161703)) (node (lf 1080987069898670284) (lf 918839885421969472) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 17114718415) (lf 1062926485121630220) (lf 17114718415) (lf 17114718415))) (node (node (lf 10671546503) (lf 13087801408) (lf 10671546503) (lf 10671546503)) (node (lf 35738356244511) (lf 8855274908481676066840) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101272265) (lf 950356288330924052) (lf 15101272265) (lf 15101272265)) (node (lf 7986896951) (lf 107762072190996) (lf 7986896951) (lf 7986896951))) (node (node (lf 1400995) (lf 13087244328) (lf 1400995) (lf 1400995)) (node (lf 8412670170696942895236) (lf 9150485867354883948574) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892581) (lf 15570985064) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 828753594928267302) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483200005) (lf 3260741) (lf 9003056039848619868208) (lf 2483200005)) (node (lf 1071961176731369638) (lf 131951999451166) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 8707854109071898132620) (lf 8265096208204882935862) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040960235) (lf 8707502790911056789516) (lf 16040960235) (lf 16040960235))) (node (node (lf 43432789794827) (lf 3309941) (lf 9003056047545201262654) (lf 43432789794827)) (node (lf 1515577) (lf 136353267253326) (lf 1515577) (lf 1515577)) (node (lf 134704470204565) (lf 1144019866925105216) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107241) (lf 130851279847436) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12416393353) (lf 16107044899) (lf 12416393353) (lf 12416393353)) (node (lf 12819325111) (lf 8855392002071987912728) (lf 12819325111) (lf 12819325111)) (node (lf 1007643) (lf 116009617293350) (lf 1007643) (lf 1007643)) (node (lf 66528306077753) (lf 6789167521225479897124) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 31338833174565) (lf 918841539252813888) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874311) (lf 1144001175227432990) (lf 57729796874311) (lf 57729796874311)) (node (lf 1876069) (lf 6124958618387998687240) (lf 1876069) (lf 1876069)) (node (lf 3178765) (lf 107763280150566) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617319431) (lf 3375445) (lf 1098979471933276216) (lf 2617319431)) (node (lf 11289920813158002606098) (lf 102266795671606) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 131405666967695) (lf 9371810782835944980538) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389501005) (lf 90169349013516) (lf 8389501005) (lf 8389501005))) (node (node (lf 1220629) (lf 3473789) (lf 9003083079038570184784) (lf 1220629)) (node (lf 136902151184567) (lf 139654620758136) (lf 136902151184567) (lf 136902151184567)) (node (lf 974871) (lf 1008922873085821012) (lf 974871) (lf 974871)) (node (lf 1990771) (lf 1044913185855340558) (lf 1990771) (lf 1990771))) (node (node (lf 12550627475) (lf 837759151089598488) (lf 12550627475) (lf 12550627475)) (node (lf 11806208975238779568176) (lf 927828389891735582) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1810525) (lf 1098994319367241776) (lf 1810525) (lf 1810525)) (node (lf 2056315) (lf 8560118002699601379364) (lf 2056315) (lf 2056315))) (node (node (lf 57728186064937) (lf 109964250021960) (lf 57728186064937) (lf 57728186064937)) (node (lf 128106595131529) (lf 1008911876090232872) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676901) (lf 6272640657369000624136) (lf 15906676901) (lf 15906676901)) (node (lf 3473689) (lf 828755793951522858) (lf 3473689) (lf 3473689)))) (node (node (node (lf 40133852209157) (lf 3408225) (lf 127555697705016) (lf 40133852209157)) (node (lf 16443138197) (lf 123157785346106) (lf 16443138197) (lf 16443138197)) (node (lf 62127843418185) (lf 9371954898024021098554) (lf 62127843418185) (lf 62127843418185)) (node (lf 13503521126143666995278) (lf 7231916387398939181068) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 14295441557) (lf 10940039198) (lf 14295441557) (lf 14295441557)) (node (lf 105015911211163) (lf 1143997876691861528) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076798002143725928598) (lf 1004392886252634124) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 13724918087124272316500) (lf 8560081965106489327636) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10671546511) (lf 878304192522305566) (lf 10671546511) (lf 10671546511)) (node (lf 1663171) (lf 7379535385880762466334) (lf 1663171) (lf 1663171)) (node (lf 778271) (lf 134154579509308) (lf 778271) (lf 778271)) (node (lf 14020088513050138345532) (lf 8707908128071660404772) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 7315365931) (lf 123153624596515) (lf 7315365931) (lf 7315365931)) (node (lf 15772262603) (lf 1117009263874179112) (lf 15772262603) (lf 15772262603)) (node (lf 16577781927) (lf 9002776794681489833992) (lf 16577781927) (lf 16577781927)) (node (lf 3227943) (lf 8707746001783609655338) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204363) (lf 3359035) (lf 1098975073886765104) (lf 1204363)) (node (lf 12819243151) (lf 136349643374616) (lf 12819243151) (lf 12819243151)) (node (lf 112713566560397) (lf 8265006136212335362102) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789388489) (lf 104462731952136) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13624254603) (lf 3211631) (lf 1062977062656868412) (lf 13624254603)) (node (lf 93696104703966975552176150) (lf 13422788680) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 680003) (lf 927847084676726848) (lf 680003) (lf 680003)) (node (lf 62129856946257) (lf 7674701295563557027852) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1253401) (lf 13423370312) (lf 1253401) (lf 1253401)) (node (lf 69823350956063) (lf 8265006119719660945432) (lf 69823350956063) (lf 69823350956063)) (node (lf 14564270233) (lf 14161182740) (lf 14564270233) (lf 14564270233)) (node (lf 16712130803) (lf 129752305074196) (lf 16712130803) (lf 16712130803))) (node (node (lf 10773348921001831055364) (lf 107214598537270) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6912860231) (lf 927828392979054622) (lf 6912860231) (lf 6912860231)) (node (lf 1876131) (lf 1099008066416705644) (lf 1876131) (lf 1876131)) (node (lf 3260675) (lf 855775192826740774) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10000343173) (lf 3424585) (lf 130853695766576) (lf 10000343173)) (node (lf 1071961176328683662) (lf 12214255656) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 61028331806791) (lf 1008906380411404342) (lf 61028331806791) (lf 61028331806791)) (node (lf 16846282987) (lf 8707529812508821061644) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671480971) (lf 3408249) (lf 114362363281476) (lf 10671480971)) (node (lf 31339772715033) (lf 131955623329876) (lf 31339772715033) (lf 31339772715033)) (node (lf 9002984002601856041108) (lf 954873080487510088) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192074417) (lf 738668408241160206) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7969822186296669536392) (lf 16643981379) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 17114325179) (lf 9150593950447406153752) (lf 17114325179) (lf 17114325179)) (node (lf 1810635) (lf 122606955495466) (lf 1810635) (lf 1810635)) (node (lf 13872496543862660726840) (lf 8560054952304818077732) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 26940786663433) (lf 1008911880586788928) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259970569) (lf 1008906378532012072) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258149) (lf 6272559592575707807752) (lf 7047258149) (lf 7047258149)) (node (lf 3211535) (lf 114360350015526) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9597689991) (lf 3490133) (lf 104465953177656) (lf 9597689991)) (node (lf 16308953267) (lf 113261912113206) (lf 16308953267) (lf 16308953267)) (node (lf 8191291231262545068174) (lf 9371846811632964010042) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1080994218402152652) (lf 8707610877302113878028) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1243039678253408274) (lf 3383707) (lf 9003083092232709718120) (lf 1243039678253408274)) (node (lf 16711622809) (lf 7379409281792660979736) (lf 16711622809) (lf 16711622809)) (node (lf 1777863) (lf 9150666047623862812768) (lf 1777863) (lf 1777863)) (node (lf 16846332147) (lf 8707908115977032499214) (lf 16846332147) (lf 16846332147))) (node (node (lf 10403094669) (lf 954870333587488792) (lf 10403094669) (lf 10403094669)) (node (lf 1441187618913452080) (lf 1116979577059868702) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 6241820749) (lf 116010422599730) (lf 6241820749) (lf 6241820749)) (node (lf 8389615675) (lf 882795691481989156) (lf 8389615675) (lf 8389615675))) (node (node (lf 10994736881380117200906) (lf 1008918479804039244) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8560262142083443769540) (lf 1144019866924613672) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9003074085041038983332) (lf 8560036922513145774088) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408159) (lf 8707691958588081111082) (lf 3408159) (lf 3408159)))) (node (node (node (lf 79791760605869319544422404) (lf 3514795) (lf 130854232637496) (lf 79791760605869319544422404)) (node (lf 16443023509) (lf 139650460008506) (lf 16443023509) (lf 16443023509)) (node (lf 114912858317001) (lf 1116994970491748410) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203907735783) (lf 96766418878476) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14295408773) (lf 1597480) (lf 14295408773) (lf 14295408773)) (node (lf 855786745484361882) (lf 7527091320773662916632) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8120901717) (lf 950357387305697292) (lf 8120901717) (lf 8120901717)) (node (lf 16443662549) (lf 7674674278363839266836) (lf 16443662549) (lf 16443662549))) (node (node (lf 1843359) (lf 1008913529518686238) (lf 1843359) (lf 1843359)) (node (lf 97926681079912863791333380) (lf 8855274911780210950174) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1826975) (lf 1826876) (lf 1826975) (lf 1826975)) (node (lf 14093884496544902529118) (lf 129753378816036) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 7315267621) (lf 1144037463741677664) (lf 7315267621) (lf 7315267621)) (node (lf 8634004080183119200394) (lf 123153624596520) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66528037642343) (lf 8560081958509419560968) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195179) (lf 127554758180906) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 286739) (lf 3162419) (lf 7010591507102250238000) (lf 286739)) (node (lf 7315365925) (lf 86871619387416) (lf 7315365925) (lf 7315365925)) (node (lf 44535388872717) (lf 1144050653250650152) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642281) (lf 8560117987306438590472) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 109960357789828) (lf 3309923) (lf 1071961172301299772) (lf 109960357789828)) (node (lf 134152365310100) (lf 123158187999296) (lf 134152365310100) (lf 134152365310100)) (node (lf 132506252353743) (lf 9150485886046581620800) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194319) (lf 8707691942095406694412) (lf 16175194319) (lf 16175194319))) (node (node (lf 3691241495) (lf 12482723875) (lf 3691241495) (lf 3691241495)) (node (lf 9224227823600260169882) (lf 819738703387082776) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8120901705) (lf 950373879980359692) (lf 8120901705) (lf 8120901705)) (node (lf 1117027414004498644) (lf 882786895388966932) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 123158188507288) (lf 107215269134376) (lf 123158188507288) (lf 123158188507288)) (node (lf 117111478853765) (lf 8265006123018195828766) (lf 117111478853765) (lf 117111478853765)) (node (lf 1585320401457348688) (lf 1062965523690389572) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 140204578824383) (lf 8560054953404329705510) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 7158066364012550996100) (lf 3440961) (lf 104465416306736) (lf 7158066364012550996100)) (node (lf 16040419495) (lf 102265185058846) (lf 16040419495) (lf 16040419495)) (node (lf 130306155323533) (lf 7527172402059630149686) (lf 130306155323533) (lf 130306155323533)) (node (lf 1080992019110461640) (lf 8781695088973470040072) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7453250302387237781643) (lf 3441009) (lf 15838576700) (lf 7453250302387237781643)) (node (lf 135802102669479) (lf 131955086458956) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990867) (lf 8855446067257749012544) (lf 1990867) (lf 1990867)) (node (lf 62129722695729) (lf 8707800028486463782924) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10330573028832560988168) (lf 13826023502) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115691405495) (lf 900803496679899160) (lf 106115691405495) (lf 106115691405495)) (node (lf 1007709) (lf 116009483075620) (lf 1007709) (lf 1007709)) (node (lf 16577880247) (lf 747687702123823140) (lf 16577880247) (lf 16577880247))) (node (node (lf 10847144912192639614982) (lf 954870335869190202) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13893165191) (lf 9150593953745941037086) (lf 13893165191) (lf 13893165191)) (node (lf 1990891) (lf 16376389748) (lf 1990891) (lf 1990891)) (node (lf 3350935) (lf 11140562982) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3440973) (lf 129754318340146) (lf 13221601413)) (node (lf 62126769446953) (lf 13825065000) (lf 62126769446953) (lf 62126769446953)) (node (lf 61028197556239) (lf 7379562422871689527354) (lf 61028197556239) (lf 61028197556239)) (node (lf 9224444023324234301610) (lf 6789140486433576091660) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13892837519) (lf 3539321) (lf 130855037943876) (lf 13892837519)) (node (lf 66524816023577) (lf 136354475212896) (lf 66524816023577) (lf 66524816023577)) (node (lf 729111) (lf 1144024264971616328) (lf 729111) (lf 729111)) (node (lf 132506789224625) (lf 765690006005432334) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1302683) (lf 1597564) (lf 1302683) (lf 1302683)) (node (lf 17114325151) (lf 9372026936926361485336) (lf 17114325151) (lf 17114325151)) (node (lf 1728715) (lf 950360688256548912) (lf 1728715) (lf 1728715)) (node (lf 136904835801273) (lf 8560081973902582349860) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 31339370061861) (lf 1144021520621748288) (lf 31339370061861) (lf 31339370061861)) (node (lf 99135754527523827993837576) (lf 918836583665713192) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 6778560549) (lf 6493992579054663139336) (lf 6778560549) (lf 6778560549)) (node (lf 3227925) (lf 6789194546121779052586) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11208351879) (lf 3539287) (lf 107764488110136) (lf 11208351879)) (node (lf 133602945163411) (lf 12214829110) (lf 133602945163411) (lf 133602945163411)) (node (lf 44535523156041) (lf 927843786141843514) (lf 44535523156041) (lf 44535523156041)) (node (lf 131957302001868) (lf 7010528436916257636364) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 10268876947) (lf 3539327) (lf 134156391448686) (lf 10268876947)) (node (lf 34638710399019) (lf 837753097467265048) (lf 34638710399019) (lf 34638710399019)) (node (lf 1728663) (lf 1144037459111149664) (lf 1728663) (lf 1728663)) (node (lf 68727597867123) (lf 747678906030800916) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 120956615032972) (lf 89620399226904) (lf 120956615032972) (lf 120956615032972)) (node (lf 106115624272048) (lf 7379517371482252951582) (lf 106115624272048) (lf 106115624272048)) (node (lf 1843421) (lf 14966784056) (lf 1843421) (lf 1843421)) (node (lf 16846315707) (lf 11006345252) (lf 16846315707) (lf 16846315707))) (node (node (lf 4094042155) (lf 1008922877850550356) (lf 4094042155) (lf 4094042155)) (node (lf 8560262142083443753096) (lf 1144024264971190312) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449927719) (lf 6567806576947399835656) (lf 7449927719) (lf 7449927719)) (node (lf 3178789) (lf 936842186350624810) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204357) (lf 3326259) (lf 9002839867066505691184) (lf 1204357)) (node (lf 11879669927) (lf 105563317338136) (lf 11879669927) (lf 11879669927)) (node (lf 100344237589254090412032012) (lf 7527109351664846848054) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 108807751488355205487820840) (lf 882780298319200264) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1138699) (lf 3309929) (lf 1044942872669356092) (lf 1138699)) (node (lf 34638441930791) (lf 139650862661696) (lf 34638441930791) (lf 34638441930791)) (node (lf 132506252353737) (lf 8265060184905422045248) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203773452495) (lf 882782497342455820) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12282175639) (lf 12885426211) (lf 12282175639) (lf 12282175639)) (node (lf 8389140541) (lf 7527109335172172431384) (lf 8389140541) (lf 8389140541)) (node (lf 14564368585) (lf 14966423564) (lf 14564368585) (lf 14564368585)) (node (lf 8121147495) (lf 9932603412) (lf 8121147495) (lf 8121147495))) (node (node (lf 417827) (lf 123156241842216) (lf 417827) (lf 417827)) (node (lf 8412670172896167502018) (lf 7527172388865490616350) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 843843) (lf 1062977069569114216) (lf 843843) (lf 843843)) (node (lf 1148555359906676926) (lf 792724797909237798) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 4630585349) (lf 3178821) (lf 8707800048277673082928) (lf 4630585349)) (node (lf 16040583335) (lf 113260301500446) (lf 16040583335) (lf 16040583335)) (node (lf 8707854109071898132676) (lf 918834387863830582) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449976939) (lf 6051171644292049518604) (lf 7449976939) (lf 7449976939))) (node (node (lf 13758472325) (lf 3391859) (lf 107764890763326) (lf 13758472325)) (node (lf 9076626847213796245654) (lf 116562057658446) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762974726248130400632900) (lf 1080969472007602240) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488510795824) (lf 8781713105571002810380) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 101715094462601) (lf 14228676692) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953575607) (lf 918817895189413912) (lf 12953575607) (lf 12953575607)) (node (lf 679963) (lf 1062972118612672548) (lf 679963) (lf 679963)) (node (lf 9372063017957968363702) (lf 8781397866791225835556) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 127005875298439) (lf 107214866972730) (lf 127005875298439) (lf 127005875298439)) (node (lf 44535120453701) (lf 1080950780309930014) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990819) (lf 7010393326728413020168) (lf 1990819) (lf 1990819)) (node (lf 3227913) (lf 8707745999584586399782) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7231862348606289805445) (lf 3440975) (lf 1044936275599523896) (lf 7231862348606289805445)) (node (lf 1466419) (lf 16643981352) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465358) (lf 8855301948771138011194) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930637) (lf 8560027917512914272268) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12013723795) (lf 3391869) (lf 127557308317776) (lf 12013723795)) (node (lf 12953526455) (lf 16107143280) (lf 12953526455) (lf 12953526455)) (node (lf 778263) (lf 9372026965513663807564) (lf 778263) (lf 778263)) (node (lf 1085498367919390896) (lf 7231952417295469838350) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10671579283) (lf 878288798956634136) (lf 10671579283) (lf 10671579283)) (node (lf 35738356260913) (lf 837756396002148382) (lf 35738356260913) (lf 35738356260913)) (node (lf 1663131) (lf 1004410480854859824) (lf 1663131) (lf 1663131)) (node (lf 9187586568371679461560) (lf 828752495416639524) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 57728185999397) (lf 1080973872671359048) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912455614601) (lf 1144016568389681192) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241445) (lf 8707601867903835865096) (lf 15638241445) (lf 15638241445)) (node (lf 3375385) (lf 8707655929791062081578) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7305658333200028598407) (lf 3490139) (lf 114361557975096) (lf 7305658333200028598407)) (node (lf 16443187379) (lf 112162668904506) (lf 16443187379) (lf 16443187379)) (node (lf 62127843434569) (lf 8855446063959214129210) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826572574799) (lf 93467883945996) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1253525) (lf 10939990040) (lf 1253525) (lf 1253525)) (node (lf 94905178124558541550600218) (lf 954846689523728408) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2023623) (lf 116007604027400) (lf 2023623) (lf 2023623)) (node (lf 68727597867093) (lf 93468420816916) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10551960982613777399830) (lf 819744752982736926) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 614467) (lf 819742001921966110) (lf 614467) (lf 614467)) (node (lf 794719) (lf 127557509644348) (lf 794719) (lf 794719)) (node (lf 14020088513050675347548) (lf 8560226089090658467876) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 2885984269) (lf 1144030866671910996) (lf 2885984269) (lf 2885984269)) (node (lf 5167996939) (lf 1144027563506122792) (lf 5167996939) (lf 5167996939)) (node (lf 15638257863) (lf 8560054936911655288840) (lf 15638257863) (lf 15638257863)) (node (lf 3326245) (lf 11408998442) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204359) (lf 3522871) (lf 936845484885508144) (lf 1204359)) (node (lf 12819243175) (lf 116558433779736) (lf 12819243175) (lf 12819243175)) (node (lf 100344827939109294114897932) (lf 7527136373262611120182) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789404873) (lf 1098953083654209544) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9597722763) (lf 3244397) (lf 1062963868517138492) (lf 9597722763)) (node (lf 93694038668630720082395158) (lf 123158724870216) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1080987069898670280) (lf 9371864829330008408128) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 9372026984762366017742) (lf 1071933684510588940) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12282224791) (lf 13422362659) (lf 12282224791) (lf 12282224791)) (node (lf 69823350956091) (lf 9150422813661565763608) (lf 69823350956091) (lf 69823350956091)) (node (lf 16711950553) (lf 1004399483859370004) (lf 16711950553) (lf 16711950553)) (node (lf 8523800679) (lf 8560226080294565445652) (lf 8523800679) (lf 8523800679))) (node (node (lf 1466531) (lf 954870335600754742) (lf 1466531) (lf 1466531)) (node (lf 8412670172895966150788) (lf 900806795214782494) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925349) (lf 15571083368) (lf 1925349) (lf 1925349)) (node (lf 3195139) (lf 8560118003799113007142) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630683653) (lf 3293509) (lf 127555160834096) (lf 4630683653)) (node (lf 1071953479747289230) (lf 136350046027806) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 8707854107422429315212) (lf 954863184882860086) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16846266603) (lf 78074720927756) (lf 16846266603) (lf 16846266603))) (node (node (lf 43432789794823) (lf 3342709) (lf 129755123646526) (lf 43432789794823)) (node (lf 35737953558569) (lf 13825441870) (lf 35737953558569) (lf 35737953558569)) (node (lf 9003002018649834406084) (lf 927851482723237960) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107217) (lf 134149814779916) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14563877001) (lf 16107044931) (lf 14563877001) (lf 14563877001)) (node (lf 105015911309471) (lf 9150539907251877609496) (lf 105015911309471) (lf 105015911309471)) (node (lf 104576584825608356753915930) (lf 1062965521677123622) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13872496543863466164312) (lf 765702100633337892) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 22542605918217) (lf 927847087293972544) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259986953) (lf 864791188308672552) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315726437) (lf 6272532570977943535624) (lf 7315726437) (lf 7315726437)) (node (lf 3195149) (lf 8560226090190170095654) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2617368583) (lf 3391829) (lf 12348522552) (lf 2617368583)) (node (lf 11289920815357025861650) (lf 105565330604086) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 131405532717199) (lf 8855337977568157040698) (lf 131405532717199) (lf 131405532717199)) (node (lf 110016824881924623630630988) (lf 6272640659568023879692) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 46730922074131) (lf 3506557) (lf 130855843250256) (lf 46730922074131)) (node (lf 136901614297241) (lf 17046683772) (lf 136901614297241) (lf 136901614297241)) (node (lf 103367511432038938879508502) (lf 9371954912317672259668) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 7852679219) (lf 1062927584633257998) (lf 7852679219) (lf 7852679219))) (node (node (lf 12550627467) (lf 878304192119652376) (lf 12550627467) (lf 12550627467)) (node (lf 1441187619047702584) (lf 954849988058611742) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510321749) (lf 1099000916437008432) (lf 6510321749) (lf 6510321749)) (node (lf 8523849851) (lf 8707691955289546227748) (lf 8523849851) (lf 8523849851))) (node (node (lf 57727649128457) (lf 1144024264971190307) (lf 57727649128457) (lf 57727649128457)) (node (lf 119311039013001) (lf 1080969471201902632) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443547845) (lf 6494001586253917896712) (lf 16443547845) (lf 16443547845)) (node (lf 3490073) (lf 7231952432688632627242) (lf 3490073) (lf 3490073)))) (node (node (node (lf 40134926082057) (lf 3440993) (lf 9003074058645175894072) (lf 40134926082057)) (node (lf 12416491669) (lf 131953878499386) (lf 12416491669) (lf 12416491669)) (node (lf 62128917192781) (lf 9150666026733141884986) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735787) (lf 7674638245168773726220) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1220741) (lf 10603749406) (lf 1220741) (lf 1220741)) (node (lf 138001528610987) (lf 6863008534118911098904) (lf 138001528610987) (lf 138001528610987)) (node (lf 1777753) (lf 950350790235832332) (lf 1777753) (lf 1777753)) (node (lf 13724936101522781798484) (lf 8707655917696434176020) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 8191210140077751713934) (lf 900809546275553310) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1613893) (lf 7527109338470707314718) (lf 1613893) (lf 1613893)) (node (lf 1843423) (lf 679996) (lf 1843423) (lf 1843423)) (node (lf 14020088509751603462204) (lf 8781695104366632828964) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 7315218445) (lf 123156242071648) (lf 7315218445) (lf 7315218445)) (node (lf 13758980235) (lf 116556554731560) (lf 13758980235) (lf 13758980235)) (node (lf 15503777959) (lf 93467615510536) (lf 15503777959) (lf 15503777959)) (node (lf 3260711) (lf 107763548586026) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1335435) (lf 3391803) (lf 11811651632) (lf 1335435)) (node (lf 16040583345) (lf 10201563160) (lf 16040583345) (lf 16040583345)) (node (lf 130305886871693) (lf 8855301946572114755638) (lf 130305886871693) (lf 130305886871693)) (node (lf 136904835899593) (lf 107761266884616) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11476787339) (lf 3244399) (lf 1099005860212703292) (lf 11476787339)) (node (lf 93696104730989123407757334) (lf 139651399532616) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 942163) (lf 8855392024062220468288) (lf 942163) (lf 942163)) (node (lf 62129856946225) (lf 8707718963693170966540) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 31337759285257) (lf 13690830915) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638576148511) (lf 9150449835259330035736) (lf 34638576148511) (lf 34638576148511)) (node (lf 16711884953) (lf 950352990869733412) (lf 16711884953) (lf 16711884953)) (node (lf 17114800375) (lf 130851816718356) (lf 17114800375) (lf 17114800375))) (node (node (lf 15369281669) (lf 1144021519950659638) (lf 15369281669) (lf 15369281669)) (node (lf 13893181639) (lf 8265096195010743402526) (lf 13893181639) (lf 13893181639)) (node (lf 1925351) (lf 15839420524) (lf 1925351) (lf 1925351)) (node (lf 3285391) (lf 882796790993616934) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074084997) (lf 3457353) (lf 134152230699056) (lf 11074084997)) (node (lf 1450033) (lf 12482723880) (lf 1450033) (lf 1450033)) (node (lf 44535523106831) (lf 9371954895824997842998) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040943819) (lf 81373255860236) (lf 16040943819) (lf 16040943819))) (node (node (lf 113810124955787) (lf 3424633) (lf 8707908145663846449220) (lf 113810124955787)) (node (lf 66524279136297) (lf 136353669906516) (lf 66524279136297) (lf 66524279136297)) (node (lf 9003002017000365523092) (lf 9371900862525073948744) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507191877809) (lf 8707601871202370748430) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1269787) (lf 16644595832) (lf 1269787) (lf 1269787)) (node (lf 140200551866527) (lf 1008889887736987672) (lf 140200551866527) (lf 140200551866527)) (node (lf 2056413) (lf 1004407181917274154) (lf 2056413) (lf 2056413)) (node (lf 13872496542763149099064) (lf 8707628904894762926116) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 57727649128487) (lf 1008913531800387648) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729796874249) (lf 1116992771199516712) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693637) (lf 666607515668217864) (lf 7315693637) (lf 7315693637)) (node (lf 3244303) (lf 8707908129171172032550) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10134560903) (lf 3359063) (lf 7674728341350577111096) (lf 10134560903)) (node (lf 12550824083) (lf 116560447045686) (lf 12550824083) (lf 12550824083)) (node (lf 8781650092566125297806) (lf 7822338323837052616762) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 131957302051044) (lf 91268860657676) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 10182981044251920580612) (lf 3408255) (lf 130857453863016) (lf 10182981044251920580612)) (node (lf 136902151184537) (lf 8264852997332330070040) (lf 136902151184537) (lf 136902151184537)) (node (lf 2023641) (lf 1080987064193646688) (lf 2023641) (lf 2023641)) (node (lf 16443662515) (lf 9003056021156922195982) (lf 16443662515) (lf 16443662515))) (node (node (lf 1220749) (lf 1008895936929988632) (lf 1220749) (lf 1220749)) (node (lf 106115691389105) (lf 86869740421150) (lf 106115691389105) (lf 106115691389105)) (node (lf 8389369941) (lf 1062965522482430002) (lf 8389369941) (lf 8389369941)) (node (lf 8523833403) (lf 936838887815741476) (lf 8523833403) (lf 8523833403))) (node (node (lf 12550758539) (lf 1080976073842098252) (lf 12550758539) (lf 12550758539)) (node (lf 7969930299079227113608) (lf 918844280247222312) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1892455) (lf 8707610875103090622472) (lf 1892455) (lf 1892455)) (node (lf 3440927) (lf 8781478934883053535274) (lf 3440927) (lf 3440927)))) (node (node (node (lf 110511187370119) (lf 3539297) (lf 134152767569976) (lf 110511187370119)) (node (lf 101167016476820) (lf 109964048269376) (lf 101167016476820) (lf 101167016476820)) (node (lf 123709085573325) (lf 1144016568390221882) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192058063) (lf 828739301277106188) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1237015) (lf 12214255651) (lf 1237015) (lf 1237015)) (node (lf 1126004372998078634) (lf 7822239225953552613400) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 5973385241) (lf 950360685840629772) (lf 5973385241) (lf 5973385241)) (node (lf 136905641205973) (lf 8560117993903508357140) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12953313433) (lf 89620801880094) (lf 12953313433) (lf 12953313433)) (node (lf 97926681115941660810297348) (lf 837756400431480862) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843297) (lf 1062965523287736382) (lf 1843297) (lf 1843297)) (node (lf 14093884496544902398014) (lf 130852890460196) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 4094042125) (lf 1117024662070427760) (lf 4094042125) (lf 4094042125)) (node (lf 1679437) (lf 1144037459110920232) (lf 1679437) (lf 1679437)) (node (lf 66527500755017) (lf 96766150443016) (lf 66527500755017) (lf 66527500755017)) (node (lf 3260715) (lf 9003074050948594499626) (lf 3260715) (lf 3260715)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195187) (lf 7231952435987167510576) (lf 77978150488493595035746308)) (node (lf 7315169293) (lf 10200875032) (lf 7315169293) (lf 7315169293)) (node (lf 59928820162573) (lf 139646433460264) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129453998121) (lf 8707691939896383438856) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 900803497552822404) (lf 3178857) (lf 1098982770468175932) (lf 900803497552822404)) (node (lf 134152767963284) (lf 131954281152576) (lf 134152767963284) (lf 134152767963284)) (node (lf 123709085556937) (lf 900825486912454720) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203773485263) (lf 8781478918390379118604) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10268893331) (lf 12483584058) (lf 10268893331) (lf 10268893331)) (node (lf 4362575931) (lf 9371765728147973521432) (lf 4362575931) (lf 4362575931)) (node (lf 5973286937) (lf 1044951121422778380) (lf 5973286937) (lf 5973286937)) (node (lf 2023543) (lf 936830091722719252) (lf 2023543) (lf 2023543))) (node (node (lf 303139) (lf 112163272884264) (lf 303139) (lf 303139)) (node (lf 125908377247941) (lf 8855301933377975222302) (lf 125908377247941) (lf 125908377247941)) (node (lf 1585320401457315920) (lf 1099000917779185732) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 140204310388927) (lf 8707628905994274553894) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 872488965) (lf 3506497) (lf 8560172052492199690288) (lf 872488965)) (node (lf 12819193999) (lf 105563719991326) (lf 12819193999) (lf 12819193999)) (node (lf 130306960629957) (lf 7822320307239519846454) (lf 130306960629957) (lf 130306960629957)) (node (lf 1117020816129425608) (lf 127552476479496) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1155085) (lf 3457393) (lf 15972810812) (lf 1155085)) (node (lf 7010591510958326464662) (lf 136353133035596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728659) (lf 9150593972437638709312) (lf 1728659) (lf 1728659)) (node (lf 62129722499121) (lf 114358605185036) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10330573028832560971784) (lf 14227767331) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953575611) (lf 9371846792941266337816) (lf 12953575611) (lf 12953575611)) (node (lf 761883) (lf 122606552842276) (lf 761883) (lf 761883)) (node (lf 17114783975) (lf 7674593222366639472676) (lf 17114783975) (lf 17114783975))) (node (node (lf 12282290311) (lf 1008913531397734458) (lf 12282290311) (lf 12282290311)) (node (lf 15503777927) (lf 1008893186271871006) (lf 15503777927) (lf 15503777927)) (node (lf 1925315) (lf 6051162634893771505672) (lf 1925315) (lf 1925315)) (node (lf 3547567) (lf 7231979452087373643814) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 3457357) (lf 855785088431390776) (lf 11074183301)) (node (lf 1369155863667154984) (lf 14227767336) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 61028197523471) (lf 7527136375461634375738) (lf 61028197523471) (lf 61028197523471)) (node (lf 1941613) (lf 738667308729532428) (lf 1941613) (lf 1941613))) (node (node (lf 927828394254614662) (lf 3187075) (lf 134153572876356) (lf 927828394254614662)) (node (lf 66524279021593) (lf 15033401440) (lf 66524279021593) (lf 66524279021593)) (node (lf 680007) (lf 8855446073854818779212) (lf 680007) (lf 680007)) (node (lf 1085498367919587536) (lf 8560054940210190172174) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1269907) (lf 17046986878) (lf 1269907) (lf 1269907)) (node (lf 9371810785588751548574) (lf 1116976278794076184) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 2056403) (lf 116010288382000) (lf 2056403) (lf 2056403)) (node (lf 1121531563521933528) (lf 8707655926492527198244) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 26940786647049) (lf 918844280247222307) (lf 26940786647049) (lf 26940786647049)) (node (lf 99135754527527676485861384) (lf 954865381221548072) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906709733) (lf 6789140484234552836104) (lf 15906709733) (lf 15906709733)) (node (lf 3277077) (lf 792726996932493354) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355835527) (lf 3359067) (lf 8560226100085774745656) (lf 13355835527)) (node (lf 8929061901273685835922) (lf 139650191573046) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750412365) (lf 9371873833230728282170) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 7674611223571009454092) (lf 1957999) (lf 1957999))) (node (node (lf 1220755) (lf 1597475) (lf 1220755) (lf 1220755)) (node (lf 34638710399003) (lf 864774695634141208) (lf 34638710399003) (lf 34638710399003)) (node (lf 1827015) (lf 9372063014101892137072) (lf 1827015) (lf 1827015)) (node (lf 66528306159701) (lf 7674593213570546450452) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1302559) (lf 107212585271320) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 7600878300367170224158) (lf 1597507) (lf 1597507)) (node (lf 14832804045) (lf 122608297689148) (lf 14832804045) (lf 14832804045)) (node (lf 16846250171) (lf 8707718976887310499876) (lf 16846250171) (lf 16846250171))) (node (node (lf 3288686605) (lf 1080980471888609364) (lf 3288686605) (lf 3288686605)) (node (lf 1663051) (lf 1008918473160097832) (lf 1663051) (lf 1663051)) (node (lf 6912794663) (lf 6789167505832317108232) (lf 6912794663) (lf 6912794663)) (node (lf 3195173) (lf 1044928579018129450) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 101166881374256) (lf 1335429)) (node (lf 12819243179) (lf 109961363914776) (lf 12819243179) (lf 12819243179)) (node (lf 100344827885064449117683724) (lf 8264979114614571089974) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 108807456308923179341512744) (lf 1044909887320457224) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1006739467) (lf 3342697) (lf 1062957271447273532) (lf 1006739467)) (node (lf 34638307680295) (lf 112163608428616) (lf 34638307680295) (lf 34638307680295)) (node (lf 1008921229322191048) (lf 8855355995265201438784) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 17114718439) (lf 936825693676208140) (lf 17114718439) (lf 17114718439))) (node (node (lf 10671546515) (lf 12886237248) (lf 10671546515) (lf 10671546515)) (node (lf 1564735) (lf 7822257240352062128152) (lf 1564735) (lf 1564735)) (node (lf 16711885013) (lf 116008006680590) (lf 16711885013) (lf 16711885013)) (node (lf 8121147447) (lf 8560145015501272629268) (lf 8121147447) (lf 8121147447))) (node (node (lf 1351843) (lf 123158389325864) (lf 1351843) (lf 1351843)) (node (lf 7822338331541218279556) (lf 7822320294045380313118) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 876611) (lf 1062977070374420584) (lf 876611) (lf 876611)) (node (lf 1148553160883421374) (lf 8560081975002093977638) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 2483134469) (lf 3195205) (lf 114361021104176) (lf 2483134469)) (node (lf 16040386703) (lf 116558836432926) (lf 16040386703) (lf 16040386703)) (node (lf 8117504253868195217548) (lf 9371864823832450269238) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315742763) (lf 6789041407241773760524) (lf 7315742763) (lf 7315742763))) (node (node (lf 112159649513604) (lf 3195253) (lf 8707800055974254477374) (lf 112159649513604)) (node (lf 9076653869361651826838) (lf 123159127523406) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762089264516544363790356) (lf 9372026958916594040896) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488242360368) (lf 9003074034455920082956) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10268876937) (lf 15033172035) (lf 10268876937) (lf 10268876937)) (node (lf 140200686117047) (lf 9371864807339775852568) (lf 140200686117047) (lf 140200686117047)) (node (lf 1007691) (lf 14161313828) (lf 1007691) (lf 1007691)) (node (lf 2039929) (lf 91270471270436) (lf 2039929) (lf 2039929))) (node (node (lf 1035927981061849222) (lf 1144021520219095098) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259987013) (lf 9372026940224896368670) (lf 57729259987013) (lf 57729259987013)) (node (lf 1597603) (lf 76974940848136) (lf 1597603) (lf 1597603)) (node (lf 3293449) (lf 8781532975879558823974) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1105927) (lf 3457359) (lf 1062950674377441336) (lf 1105927)) (node (lf 11289668611578869858322) (lf 1015848) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 100949364644900102929432590) (lf 9150449853951027707962) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389533805) (lf 8707601870102859120652) (lf 8389533805) (lf 8389533805))) (node (node (lf 12013756563) (lf 3416479) (lf 9003074071839315427408) (lf 12013756563)) (node (lf 12416639129) (lf 139654083887216) (lf 12416639129) (lf 12416639129)) (node (lf 974919) (lf 1144027563506499662) (lf 974919) (lf 974919)) (node (lf 1085498367650955440) (lf 9002839848374808018958) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10671579275) (lf 89620398538776) (lf 10671579275) (lf 10671579275)) (node (lf 35738356228145) (lf 864777994169024542) (lf 35738356228145) (lf 35738356228145)) (node (lf 2056347) (lf 1062965522348212272) (lf 2056347) (lf 2056347)) (node (lf 1121531562716496056) (lf 7010591500505180471332) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 57727112224777) (lf 1080973874818842696) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147913) (lf 900825483422728232) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443613413) (lf 8781388844198808289288) (lf 16443613413) (lf 16443613413)) (node (lf 3408153) (lf 9002803834970951778346) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1122313) (lf 3318163) (lf 8707908139066776682552) (lf 1122313)) (node (lf 12013838485) (lf 113262180548666) (lf 12013838485) (lf 12013838485)) (node (lf 62128917192783) (lf 9150593969139103825978) (lf 62128917192783) (lf 62128917192783)) (node (lf 110621361578709332567834702) (lf 6789194529629104635916) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 14295441557) (lf 10201096216) (lf 14295441557) (lf 14295441557)) (node (lf 105015911276715) (lf 1008889885857480728) (lf 105015911276715) (lf 105015911276715)) (node (lf 1630359) (lf 1062965519663857672) (lf 1630359) (lf 1630359)) (node (lf 66528306045013) (lf 6789194534027151147028) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10551960982613777399822) (lf 878301993499017246) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1614019) (lf 9371765731446508404766) (lf 1614019) (lf 1614019)) (node (lf 778319) (lf 129756532932668) (lf 778319) (lf 778319)) (node (lf 14020088513050675347516) (lf 8707800041680603316260) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 7315218469) (lf 1080987068958376032) (lf 7315218469) (lf 7315218469)) (node (lf 7181295691) (lf 1008922871206674472) (lf 7181295691) (lf 7181295691)) (node (lf 15638257831) (lf 8707628889501600137224) (lf 15638257831) (lf 15638257831)) (node (lf 3162407) (lf 8707718980185845383210) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335431) (lf 3178809) (lf 1044931877553012784) (lf 1335431)) (node (lf 11879637135) (lf 123155503644696) (lf 11879637135) (lf 11879637135)) (node (lf 114912724082829) (lf 7600923349557583544374) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835915977) (lf 9127297032) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10403029131) (lf 3309933) (lf 1098992666072973372) (lf 10403029131)) (node (lf 93696104730989123407855654) (lf 131954818023496) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1080987069898653896) (lf 8265069192104676802624) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1974385) (lf 1098955282677465100) (lf 1974385) (lf 1974385))) (node (node (lf 12282159239) (lf 13423108168) (lf 12282159239) (lf 12282159239)) (node (lf 35738356211743) (lf 837753101896597528) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101272217) (lf 116008409333780) (lf 15101272217) (lf 15101272217)) (node (lf 8523800631) (lf 8707908119275567382548) (lf 8523800631) (lf 8523800631))) (node (node (lf 1351717) (lf 1008906383028650038) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 8855355976573503766558) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 1071986467847127148) (lf 1990885) (lf 1990885)) (node (lf 3227907) (lf 8707691956389057855526) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630814725) (lf 3342661) (lf 9003074054247129382960) (lf 4630814725)) (node (lf 1071961176731369614) (lf 10604216350) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 8707854109071898083468) (lf 9371900852629469298742) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726091) (lf 6493920523659648335884) (lf 15906726091) (lf 15906726091))) (node (node (lf 1216014781350232070) (lf 3252619) (lf 134153170223166) (lf 1216014781350232070)) (node (lf 35737953558553) (lf 139651802185806) (lf 35737953558553) (lf 35737953558553)) (node (lf 8117540287063797563540) (lf 8265096218100487585864) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192107185) (lf 6789068429939049660430) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14564139161) (lf 16107724912) (lf 14564139161) (lf 14564139161)) (node (lf 140200551866551) (lf 9371900836136794882072) (lf 140200551866551) (lf 140200551866551)) (node (lf 1827037) (lf 14966636582) (lf 1827037) (lf 1827037)) (node (lf 13872496543863466164280) (lf 7010528450110397169700) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 57727112241189) (lf 954868685058244672) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874309) (lf 927841584031383592) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852597349) (lf 8559928836122088685576) (lf 7852597349) (lf 7852597349)) (node (lf 3244301) (lf 8707800042780114944038) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764852231) (lf 3424597) (lf 7231979461982978293816) (lf 4764852231)) (node (lf 12550856883) (lf 109963377180726) (lf 12550856883) (lf 12550856883)) (node (lf 131405532684431) (lf 9150485882748046737466) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057873101) (lf 6789149493632830849036) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 46730922074117) (lf 3539325) (lf 134154378182736) (lf 46730922074117)) (node (lf 12953526425) (lf 711652306692849688) (lf 12953526425) (lf 12953526425)) (node (lf 1777875) (lf 1117009264142909524) (lf 1777875) (lf 1777875)) (node (lf 111830139851395719213236274) (lf 9529950222) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1269909) (lf 900827138058944536) (lf 1269909) (lf 1269909)) (node (lf 1441187619047702576) (lf 1008893184392364062) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6510321741) (lf 14161412144) (lf 6510321741) (lf 6510321741)) (node (lf 8389615731) (lf 101166076067876) (lf 8389615731) (lf 8389615731))) (node (node (lf 57728185999369) (lf 1144024264971190339) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035209) (lf 1116998268757737512) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443547813) (lf 6789149491433807593480) (lf 16443547813) (lf 16443547813)) (node (lf 3522841) (lf 7674674290458467172394) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9740205143286557491204) (lf 3473761) (lf 129754720993336) (lf 9740205143286557491204)) (node (lf 16443187365) (lf 136351925076026) (lf 16443187365) (lf 16443187365)) (node (lf 62128917192777) (lf 1080966173472718906) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192090831) (lf 8707655913298387664908) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14295408773) (lf 13087522846) (lf 14295408773) (lf 14295408773)) (node (lf 102816351084699) (lf 7084369463003828371480) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510288981) (lf 950356287794053132) (lf 6510288981) (lf 6510288981)) (node (lf 13724936103172250566740) (lf 96766955749396) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1302681) (lf 918841536971112478) (lf 1302681) (lf 1302681)) (node (lf 46734412161093) (lf 7822257243650597011486) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827023) (lf 1728572) (lf 1827023) (lf 1827023)) (node (lf 2089087) (lf 127554355527716) (lf 2089087) (lf 2089087))) (node (node (lf 4094042149) (lf 123153624596547) (lf 4094042149) (lf 4094042149)) (node (lf 15772278987) (lf 1144030862041055272) (lf 15772278987) (lf 15772278987)) (node (lf 9076870068535266164902) (lf 6789194527430081380360) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309863) (lf 114360618450986) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597579) (lf 3350935) (lf 8560145030894435418160) (lf 1597579)) (node (lf 16040468623) (lf 139648178307096) (lf 16040468623) (lf 16040468623)) (node (lf 130306155323589) (lf 9150449851752004452406) (lf 130306155323589) (lf 130306155323589)) (node (lf 136905372803273) (lf 8560226073697495678984) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13624270987) (lf 3285391) (lf 15570108476) (lf 13624270987)) (node (lf 93696104730988573316399126) (lf 113263388508236) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 679955) (lf 9150539929242110165056) (lf 679955) (lf 679955)) (node (lf 62129856913489) (lf 104463000387596) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10330428896601853558792) (lf 13691805772) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 69823216705591) (lf 9371810764144247308312) (lf 69823216705591) (lf 69823216705591)) (node (lf 9150593986187708924056) (lf 1004396186398179364) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16712130791) (lf 6272640672762163413028) (lf 16712130791) (lf 16712130791))) (node (node (lf 125355399856260) (lf 864793393975787578) (lf 125355399856260) (lf 125355399856260)) (node (lf 15503794375) (lf 8855392005370522796062) (lf 15503794375) (lf 15503794375)) (node (lf 1990887) (lf 15839518828) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 1044926379994873894) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221568645) (lf 3539273) (lf 936846584397135922) (lf 13221568645)) (node (lf 4362477609) (lf 12885426216) (lf 4362477609) (lf 4362477609)) (node (lf 61028331806735) (lf 9372026953419035902006) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943787) (lf 6125057699778824273932) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671480967) (lf 3449251) (lf 127556503011396) (lf 10671480967)) (node (lf 66524279136281) (lf 14228095060) (lf 66524279136281) (lf 66524279136281)) (node (lf 729171) (lf 8855446071655795523656) (lf 729171) (lf 729171)) (node (lf 132507057856721) (lf 90169483231246) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2080595987) (lf 1015843) (lf 2080595987) (lf 2080595987)) (node (lf 12819292319) (lf 9371954879332323426328) (lf 12819292319) (lf 12819292319)) (node (lf 1810587) (lf 1062965521945559082) (lf 1810587) (lf 1810587)) (node (lf 136905775456441) (lf 93469494558756) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 31338833174537) (lf 105564056027200) (lf 31338833174537) (lf 31338833174537)) (node (lf 57730333745161) (lf 100063880069160) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693605) (lf 81372987424776) (lf 7315693605) (lf 7315693605)) (node (lf 3293455) (lf 8781695105466144456742) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11208302727) (lf 3408215) (lf 8707746009480191049784) (lf 11208302727)) (node (lf 16308986035) (lf 123157516910646) (lf 16308986035) (lf 16308986035)) (node (lf 8781650092566125265038) (lf 8265060181606887161914) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1080994218402152652) (lf 6494019602851450667020) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1243039678052057092) (lf 3441023) (lf 134155988795496) (lf 1243039678052057092)) (node (lf 1116998273120780440) (lf 711652312329994264) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1777815) (lf 9372026976508780085344) (lf 1777815) (lf 1777815)) (node (lf 16846315699) (lf 129751902421006) (lf 16846315699) (lf 16846315699))) (node (node (lf 1810581) (lf 1008913529116033048) (lf 1810581) (lf 1810581)) (node (lf 12953575609) (lf 1144001175226744862) (lf 12953575609) (lf 12953575609)) (node (lf 8389369933) (lf 116010825252920) (lf 8389369933) (lf 8389369933)) (node (lf 17114816755) (lf 1044925280483246116) (lf 17114816755) (lf 17114816755))) (node (node (lf 15772115115) (lf 1117004870861127756) (lf 15772115115) (lf 15772115115)) (node (lf 8560226109437932765320) (lf 954873077803057192) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449944167) (lf 8781397851398063046664) (lf 7449944167) (lf 7449944167)) (node (lf 3473695) (lf 101166478721066) (lf 3473695) (lf 3473695)))) (node (node (node (lf 110511187370117) (lf 3162467) (lf 882809985133166652) (lf 110511187370117)) (node (lf 134152768077988) (lf 112163071557696) (lf 134152768077988) (lf 134152768077988)) (node (lf 132505178595533) (lf 7600959383852160712768) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175194343) (lf 7231952416195958210572) (lf 16175194343) (lf 16175194343))) (node (node (lf 2080579607) (lf 12215148598) (lf 2080579607) (lf 2080579607)) (node (lf 1126004372998078618) (lf 8264961083723387158552) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510288969) (lf 116007872462860) (lf 6510288969) (lf 6510288969)) (node (lf 16712114405) (lf 8707691946493453205524) (lf 16712114405) (lf 16712114405))) (node (node (lf 1581209) (lf 107212987924510) (lf 1581209) (lf 1581209)) (node (lf 97926681115943859833552900) (lf 9371783745845017919518) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 12986944728738600517712) (lf 1062972120357503038) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14093884496544365527102) (lf 134151425392676) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 7315365937) (lf 131954482577520) (lf 7315365937) (lf 7315365937)) (node (lf 59928820162635) (lf 1117024657037197352) (lf 59928820162635) (lf 59928820162635)) (node (lf 66528037642341) (lf 801715504489578504) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309867) (lf 129753781469226) (lf 3309867) (lf 3309867)))))))
set_option maxRecDepth 524288 in
private def p35621 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xddc2565231807202ba407c8db101d48be45d8738a45b1a24914522ba38622e242ec8db10ba1352914c7230e4e16c2415c317105647c289ac4a12269489e29991bca44b1b8c39c51b18aea1234289858a90571f6418491b0905320ac41451cb90f20c248e5522391c2213e454884ea40b15cc1919204a4431df48e28582a3770f948dd457f89fe11dc2bf521f8666464290ec4a50aa146ee19982ff0602098c8dd521b8bde189290cc7210e95485e3aa91bca42b158c245858aa40b1d5490290e6a3c7208441388db10f61f6443c91e302d9484e8db80ff10fa05b43f1c82b0fc5484612b872106660aaa907c299102322fc408520d90ea482e45f87d0a4131c7c38d85b0a40f15948fa520585fa46f28c4d18902d9472e8e58354a407233c4668772a403208441388db10f61f6443c816d0a4e160a8d9c319236646fa8c2d18511b147fe3408458a3a7474c3ec51fd8ec21d7c2d851fb894a1d7c37047e18fc2472c1ab51f98af21d8c19e8790a3ef12842b384b8a3eb128425c51f3870212d28f8c10523511a9e2ac856d104221c446583570b0a1a9c3b951ef8b8e19728f6c3e7086947ae25084b4a3d321ec43c51e7a1ea048a8f2c0ff2351022e2bc83450d061e3a044c0890012022a8cac61923291e962f485c70f49478e2628582a3c31a2434785b0a3bf1be437f85b0a3bb1a0c3c451db84ae0bea8ecc75b06121dc28ebc25705fd475633a867b0b61467e2b8919ea3a7236c438519f8b0621c446d87d911b2467a075c57101d5474619982fea34313f424c91a0902b20ac40a51cfa1d20d548e6c879239721ec41351c98a32187c3a751a3a34621528e3c75521d246f48e2c8712387236c46c51c18e42045412b82d1055546fe2b8871706321df28dec5710e2e0c8c3be51bb83be16c28dcc1a9056146de2818582a36b1df48d9c8d92363236c4108354a34b0c6c2b980eb8ab246048d288cd0986233c439858281c703ac0718024a35f0e741f151ada2161dc28d5c8cf119946a62b98313028605b28d3c85b10f623543b8483990aa233c41c4857917e215a8d2c5710eaa46043be88cd2347233c46e51a18962048c42a88cf0f9d467e0b684d30ef9467619d878aa3371d8c38e857906561e2a8ccc5e90f11465e3b885832217442c46651958e3a15e430985b10ec219d43c45193866e464612b82aaa31f21ec3f0518d8e72462e43c887b118546261aa91878fb2461646d8820a307043439482aaa3031d543b8517f8a1a15a425b517d8ace0e0425b517b858a142409247ef80f21fbc46387a88beb17d42f984f2a2f31d8c8bbc7290f1501ae0c885f500d545d6461917390f61f528b8c5c70c4545be2e3865ea2db064c8b6419b830e066a8b6c09903c102860508550a2d7146427951698c6a458a8b3c4f10275459636085c70bde188a88bc4db09ba445a41ac86f10691f963f987e4a2c710742158550a2c3106c2a847c981321f228afc3a1004945761b484ab06f9456e28684f2916b172431247a58d661892035c06b035d1d463d288b48e931d2426e8750911722dc445415582aa054c01247b591921ed23c9c793000d45660a982fe84a3062414582508f2b1e5400351578ba61972457c6410aa1200e45788c91111091e4018246a2ab202433151538c6a198a1cac36f08520e52213c3690b8212ac1bf4419884e10642a847d7824a1e9e3d387d6a2a31bd406f88b38f4222ca033c06709e5453e1b78394a29b01ac279514b8bd21892458c833113e22c23f9c8c70fdd1e663cc87f2901318d431b855090071fbc4638802835b16c401281ad0b6200943958117055d1fee46487fa849f0324127479d8f3a20228a4c14b05fd451e2eb9145831e010c0cf4805900a231c40b514386de012c2ec8390a2830dbc02585d907251f2631c81e08f431e843e4513f8c72197289ec6390cbd44ee3f888079192201a21bc4df055d10c621b853b086144e60a48164a26f143489ac569097144ce3db8831916e20c2898c18f009617640cf512f8c86028c0f0488380860592332c79911061642330c6610b2a1992896c18b00aa068a895c8db0fb144a626a87dd117e2182891d129224611cc2328ab0a253448c54b846915212b8e16182b9058a2b8a893c2bd058e2bda88fd11f21bd449686e873320f5448e54f8aa508da2a3a890c0530bc6068a600cc0117fe1bb45f8511fa1c61a64872511d8dba1724382511b8e161cec1ac9119917a22fc41251178aea16243c4854b08b118ae3158b51172618145c8462b8c562d6c3018b588c57181c3048baa8c5318ac2c98628a22b06f40d88dca88b715d423e83f108b5444e2bb91048c7b18f435486a720dd18f680486a320150f963b387650b61053e8778175029e00921efc3e509b60f7a31dc63d0c761542888c51b027505260a381490049443e439910d919e2152885c8cf10e544261f4840c87f30fe423044cd89a613343be51078aee0e741f8847b08b544161ce845ea2070e742ba848108b544063b1878ca1ff15d424385630b1543f61f8842ca1f715e439487630f2243e61158300a1ef37546fb81c11bf543d63ec88db0f9943ce3be82fd8fc221ec47142fb85fa153c17d50f18bbe18c433950ef821e05340ba50ed8a120afc39c50eb862e439a874c56d09ee15542c150e7820a05b204dc5030afd025e04b809b0aa1) (ReplayFast.packedGroup 6 0xfa4224520184ae0a9a8f1c4ed0e99449e383874ca243191c21951158052035403c87950f5543ee15d92b29b9f00ec01f84b691b7045c467c06109e523262e785d10e8e13b41ed48c78ac2162a460c111004922fe326840a917b0aec93048b78ade4ada3e9c51d0fa522b62b69200915315b48f1414f8af6053a450c1431181227e0a1928091330ccc87d48938906373a447c2c3224d22160dd9114849f0634127487b838644820b7c57302dd161e2b6858684a706341294255831a09520d1c189034506960c481a483b7062c0ed437b86d20dea1bec36906f90dfe1b4837e889715bc22544b1893212c2256c499095916162b685848efb15c43be416b8ae605aa0b8c57302e11dfe2b8877e8ef715c43bd47838ae21e0a227c56f089d11262b78448889b15bc226486790f6219a42fc87b10bd1e5e45b87968f8b22dc3e247ad916e1eb2434c8c910d11e564648794905f232441747e791921f9a440c8c91125211e454884690c322fc430487f917e22f236bc8cf0dad218e46788629087233c4214801919e2002432c8db10c9206e46d881a903f207c450486f903e223a41bc81f106d1efe43787be8f5f21bc3d747c7913e1f1a2c8c8c70b211e4e463879290db231c44c47b9918e1ee236bc8ad0dad164643f859090d722142c848699102164229ac86b0a69219e436853490cb219c29a486390d214d226ac86509a9218643084d490bf218c26a47a390be1352003c7a3000d1e6e3cd80068f2f1e5c00352c58e1649763ae814324b915fe2b6857ea58704140b6c57302d94b0628185818ada16028f9c50d0ace47ca3c0c5710f0143b638790eca1d715cc87551998af24662942c51d250944162419104a2ff12848bf4427806a109a880c57922010fe62bb83f8871b0dbc1c6439386de0e4a370c4a50dc1034625380d0833f063c0cf41af832206ba2c5c5750b1512f625084bc896f128425b44bb894212ea1fdc37307f50e3e1b7838e87230dbc1c843a986e20ea20f0c19303c111762bb845c88b315dc22c445f8aee117a230c57708c11e462bc87908f1315e43c4478d8af21e32133c19504cd1e2e2bc878a8f1f15e43c75255866a49528fdc72323f51f260c987c8a25f064c89750ff8a2643fa877c57b21dd4afe28c861f0e994af608a833f02eb15ec0ba44b98a1e15a425080f909714aee1cf84f2a57311d432690d0a56f05ac298844aa56b0fa420544b98e0212e2959c1010137140c2b68125241a026a958c50321d21f5c43e52af8c3e1d1a956d22b0e714aae01c8080a5531724382859f0c4546663939198823f182408f52a78bd6189a952c6e30e994a8e0e18f24a54320743ed529f80de48561ba83dca42312ac6a951b78bf20f6a424c87b1091467642d88d490f315d490a483d8e3a12d23eac2db021a48423e9c71d05b61f463a5874f0df2465225ac5790ec646721e2c56d236e21e443a887b117e230c3e89278823f128403a8509058e047c26984cf024a1f4c3ea88a910f620f446183c50e7a0dd437184b4a4f3142416380750c1249e22c1c56d0b05491e15e870f0e71230607f9246823f128428482c70c124a7439d84d11182230c454887b107a1f541e2811f06ea034c25b529d8a120b1c03a8609024a45d439d529b8ac611f421652998ae603fc0b65185a30a0d6294bc0d323e91f6626287d8a52b20841ab483b917e20ea949c507024949e693c8124a20b1a14882523f8ae21d7491f52918e7622e446cc8db0ae223643be51dd8af24772947d18b0e754a36159874aa517187c36352898eba15c418f87170ef9467e8cf9287898a130c87952858e420b543a7528385b61d228f6c64723d94a06280875d0642467a93fc2bd24fb1c3c39d527b89121b1a8bbc57b068645da882c57b018a4412257c499095d48f62b9923c8fb315cc1ac8821104a236c45f87d9117a05b493cc4d30e75229635888bd117e229293bc18f04fd49d63a785ed09e5499638e874a9bbf09fc6ef8280a4970c6c38582c30ae603fc284926524951e7e003886f0f3d49ae19b926aa42715cc909527381fe048a873c5730646439a8ffc1d71ba1377e023819e9b9f0e748ff485b90f6216a425ce251b9e06dc6ef412791b6212a08fc127098a047a938d1c3114547ce25091f2a2fb12848be526f90520d6a453c8a9114d49b626f84f10e9549ae12b9182a4d320841ac50f79f1e075c87b526780de0f8a932c8db104222e43e683590e76075409252638906444a930c1010536070c09252478eb61c2c92e51898ae646228c1c2cf2305233692388cca30f0c4c07f8355230e46a292fd1ab1045497619090f38ae243ca924c5092491496e91a8738a36b15c48da5259844a0a9a92bc0f5004949562bd811502a205d2929c4ef09da0aaa8bcc57922f149461f88550a49f0dd41cc8603078149360568164a44315b42ac87552441492e3ec88d902da14cc3be48558aba2152924c12322ea1ce2923c8cf11750aa617d820d054f0a9c27882a890ab1d54385849909f61bb442a50f3a1e605b2922c53d0a7e0bfa921c4990dda12c2920c30906a945e619b9178a47f1c2c18a91b4a47b05b48c38358a47746141ab523984ae0b3c14048558962215442d88cf10f622ec46e88d50e6a1dec91bc6990ed948d688688baa32f15b42808559232d44de2509136903b233c40e52338932)) (q (ReplayFast.packedGroup 6 0x4bae38b9220a59b1554975414d829a4b32a25c739119a1dd28c6d18d0b0551263078079288f1ebc446445388a6124aa22c323216d510e2a5878ca5c7044c9714b2189f614145905441a70e1cea92dc6ed24b550fe34186c8a87b19343ad8772a87701bc1ee525ba4b612b2433c86711a950e60a1831d23cf04148f392c2a86f157437691a7096150d6387940aa8671d843c854318ca61dcaa17c70f0e16310aa14d429286250bc7e382031cbd50c60f181f903ee398aa17c1eb03da39c2a14d4291e82390c0f88f30a85350a472081fd1e6950b60f181fb03ee3fa2a15c1eb03de4062a14c1e703ca391a668c50119a1509e07f91e725315096292858299a313ec2848b308bd717b42f584f2966b2cd42818cd0a84707ac0fb8fd0a8431c5ca01d4030b01507e385870f14cd33660808122986b30d45d0832319b150766cf876b1b494ab63aa92ad0ef9506e385870f186d50668f48580a82f1ce4a0ad18b0b01504e385870f160d5046385870f18794cfe376933ea81f142443f920b0e76134c091540d8a4e1494879540b89f61bb42ae933ea41f1c5c90788dea8130c5c08288ad06a94e7e0a5939ea74f4e9c2c140f7870a03dc8bf540788be136c2c5540585a61c848e4540391b221c2a00c6ed0e714ffe28c861f07b54ff68d587daa7f70b4c90c4007906e001a9fcc0c508c14fde2c8882ca7eb18e48ab53f38e420b4c8c882570e9a0a0413f80470b9a067a9f8c4850d0a1b3a9f7c72927b54fb6341878ca7d714ec2c553e9a1d24f9e9888870a7cb11fc22e53e380be4aaa9f0c3730aa14f7e13e876527bb175c38253db8d061e3a9ecc32b27af1a0c88053d5a58e462c87453d385a6092477b53d185b20d929e7c249279b0c9c1b253cb8dfe1d229e4c5550b014f1e3408458a78b474c87453c185a64f028bac6ed22e94f0e19886930f1d4f063909265065e4efe3a7878b0f1e1bfc9dec5e923f94eee0ee81a700494e769ce8024a74b0b349d253b9a3fa1e229dbd0e9276b0c740a1887122564b0a8c8c4df09ba0c948c853b38dda4e6a9d8d0ed261222e4299912b21cd4ebe4098811231e4eb646f9226a757050c190875d233d4ea63858738a74f462c87653a5864a0aa612b82a906c94e8e435883506f54e86005939ca73f1d8c17f539d8ad602ac89c539b8eaa1c2c3b687350d321dea9ccc2c70c0a1cf29cbc0a702c94e560ef8300a72715ac2a853918ea6475a99dc143267545a61f9856b085e10b40ac91689def0cb41b2468da05612ac77b46878d1a1a1c2d8538f8ba20e429c6c3a909e54b4e08292d2a5d3232c3b651098ab6442497484aca717212447153898eb621929c3c85f11854e1608292170e2e218446f40c3874a030c22d53838baa0e329c0c7e311894dfe461937da3d2160a9bdc87f0e714de63b18790a6ef4ce40b25375873a1162959c56723ee12dc371837525654dce2978410a6e321fc41d92b2a60b1934982840aa6df0fa4432536d8e361b829b5c5db26d301141c75367815a00929b2c5d507254d8e2aa84f708e20ddc97352eba5d612c29b0c3930ba210ca9afc17526bb02ec05f8024a6b711fc1f892eea1fb11fc87e5359866e1e429abc71d0e9d1f4638e87d0a6ab474c2c053538e3a1e22131c2630dc14d4626d84ef027517662ec914ea69f09f488e8286a69b213c43b534b88ce49829a4c31d02864b0a9a3c39d09254d168e181270eaa19b43bd84cf089d4d0e319865ea68313b4230533fa4b612c299ec6670ef54cee1909298a67301141c8519da33a1db299bc57102021c5c42f88e30ef5488e22492230ef54cd641d83c2a6671044982c52f0ed90f1e28386e3097a0dd41e3930507854cc62a58434a65f01bc1f0532d816205d2912d22523e94b4e0a192d2a6570d14994c7630f154c9e46f810110c14c963aa877aa647143407c917ca6430f8498fc4ed0e9d4c761f985b0a6371c9412d86e0a63314bc3bd51b786ea46da98bc5330ef94c560ee8300a627025c0575311a256470c913d22721cd231e28588c68cef0fdc33b8458a61f026417d530d8cee16c2985c7550e161dea984d1bd245643b2983c15102e900ee01d80829073167c3824259907212b2088c11104b14bf605592fc909b1f7442688b6a2eb4bec8ba90eca42b13f424c80ff0ae61c3c87688b9117621748868397242a12b2979c32325e646f2982c4d10e660492981c75d26031c2c3be52978dc64a5a22ac63b08aa0fea93ec2bf24f94bfe1bb910ea5fb0fd421752fb82020afc09252f98e16488297bc39908954a96952876ca5eb173c32e48c187e6154208bc11711814bce471918f02e14bc628a858aa5df1a1422e510f8aaa1bb4874910f09594bb68e28582a5d744344398582a5d3211c42c52e7895e44344398580a5cb03e438252e3821e0092970c70b25bf1d543be52dd8a06161a8f1d1e307c1096612c80d0a5b717541c852d9a46a12b296bc3f108b14b560588399089d48be27e86ed0aba12c48d0910d09a648ba969c75d063a43ca1d8c70f09fa1264376855d21da22e445d885d221a0ec425652d18aaa1bb4967c581221e12c2966c10f01a14b2e25e9143050d4b263cf886aa56f0ed442e52b3a56e1cd2940c87f25024acc1ba86e309791f0e3c987c2a58f1bb487652b7899e0f02959c6030e794a0641d887f0c060f04267873aa4c3) (q (ReplayFast.packedGroup 6 0x15ec26c818529b604ec68083492a5a092c2e194f9041e21ec6bd8d431b4a07ac3608d9b1a6121ee2e194f9042a359a3f2c18910f5170ea9094fd1a0254041a4853709b2544412594db2a56548ca96952704da47d469b8d3119e236540c4802b0b8621ec3f2819aaa5b150c2a09502aa57150c2a082692a07540c17f5529861a2f8aa93c6c12a4b34c46cf82051af5548e69b8d31036a33c2a90d4fd1a02150c2a08215041a0c02a8fc3bd148153f6a7e951f1ab154762a185412a39547e68085430a8209a4a8ec2ff04420c0a6accd591a6207dc6bd551b915a0d62a7ed4fd1af6544e1868a4ea9fb34dc6ac81b1037606f46bfcd3119e2541c6ca4d29832607842d380249a0315ec2bc83491a520d1c6bf82cf069234026bfcd7f06a135c66b88d4903f6349aa69c15d050d35fe694820f1b4a35fc1a494fc9aff0d2469494d3041e35fc6cd950d9af6350c0f58d309b4b35ec6a181f31b3d366ea8084e909b2010c0cf82710ba61d346ca941d1aca36943998c029aff0d442bd83491a5215d427584d9042a0614a6d813b1acf359ca83950c9acf359469b81c11b2934a669494f89a7b175c0cf4d299ace54046cd95131afe1f2469e81eb1a5254660219488aa2707cc1028d3d1a52537e04c81e1008616540cf4d9b8692544ca6f4d67869215d42bd8d6729be53e416781849b0f13dc9f345c38b6617142e185bf1b0e366c0228394aa2f477c3a655158b9a4512a89c2cf1a0315d42bd818499f31b5412a4cf3aa2633e468081f719e5544ea898d2303fa349aa89c1f904063522a88c5750af6543e0998184aa1b359469881b31a6d542ea83813aa9eb53d46ac550982864a62a83c5cd2a0b00f40cf5503841e0c0aa69c4e90af213ac2bd94d2a8af1834a2b819a96eb0c545ba550186925372a7cd4f91b0553fe362824aa9fb1b0412554fb887e2a02a7ccd65069635eaa7bc3e90eaa2382a7acd6503a636520d5c5a103560092a78c5ef035d0d461a88d7aa9bf15e42bd94df29e25364a79d4d5171553c6a6f85790af62d8c61194ef86423022a76c5ef29d7017c0d754c389d213aca6154e9887e43c2a73c5430a82475aa0ed41d1af553960288078a5a71c5c96954e38fca53326d0c66d1b4153862ac93aaa9bf15eca6f8b6186360c6418a8b60a9bf15e42bd94df18260c4c5b754df8af215ec188831716fd53762a1853729b605921a8cd6506a23562a6dc5750af62d7e0768184969f15549d54b4d8af215ec5a685790af62d7c5a7832117b52d7e2bc857b06260c545af54d986460c7c5b854d780a65322a6ac31d18a5534e1a382150559534635094cf8bbe183aa66c05529911e8e36b87a2969b2f045a68bcd86362f32a65c055034553262f281a2a98f025406354c580aa178c0d154c3859a0abaa60c27502c952fe2a1853702c952f69d58ae4a97716142c385230982112aa5cc74f0e96184c8ef53c989ee4f22a5bd1d302e14d562ab9354a96b068ca59c60f296321bc3fc429f820a0c8c9d7829e852f14743a74295852e134c14a54af8392073c6fb54ad84fe12cc13e513380620dec89980a8a957174c33154a980f220dc3d854a7873211ac225467d8cfa0e8c22c54a587a6172c01f8392a3c714648f154a38b8e173c3a354a189fe11ac2c0549f89fe51d2a4ec4ff0b0d4d36282860326e12386237866d11c21dec26184cf0b024d3422448e191c2238c42791e9089213042c0549b89fe11dca0154999ce23d04103901884a31b541284391807e172c1e98390a92f03bc25b54958d6e197a6e5d4951ea63ca40df8dcaa92b52540d981cb1bb5525670281b51f29375645388769b8b37140e481bd03aa37026e2cdc5039e06dc6ea4f21a92a525c80e4dc59e423712a4bcf49040639eaa4ad4951eca07e474c549583ee07f47295483a9063cfc73682031fd9520e7f281f103d6394a7f2d4831ec93ce679c8f5d03da3a3a79cc1f103d6392a733cfe51cce080c79c5493850e032e0658266a903524ca408e6303de391aa40c1f52901524e7498f6103da3fa2a48d49103e2080c79e54919cd607ac727548fa13e3fec0f58f76a2e31acc8b84e65a91e39947f781f11d3939960f982091cc9523e8418fe103ea3a2aa46c9f10c06272aa45c42509253d0e7e48f4303d64042a44c5d3033d4b3e27b92cea90f0af4947548588fa162aa41ce9903da3fb2a40c2071e695056a0a873a9e43070c790528f8a0218149478582a8ff286423a8a10a8fb1e343c7872723f951ee2ab85808183155c23a8580817b030405e8024a8f3011c02584b6a8ef15a48f5540d820a1c3c2808323281a4f9e9f385828f87052c0b240df80524a640b8852d028204fc028886101be0dac3e1529790fe482c94b418d8312063414d54758ab21602a39c7c701bd51c62848122a52f1424876929702454e2e1f4866d08224e2c3bd546f8a7a14fc18052258e1e14249a481430fba479c43f80d3244951b63aa873924561deaa35c6830f1e1e3426e87270a7a12dc8fa85d523f951a624a917d0925519e22f845d09de15340ba517d8a1a45f2a32c50d07c5518e0208045096d22be0f0912f115d5186914878ea8bf1d6c3b8545da3fa48b63c5922d0f19516e2818582a8b3066c307945790de1fb2a2ac75d2805514e3ed9348a8a3152c216544f89be13bc1f053c5a78a4b0aa26c22b02e9) (ReplayFast.packedGroup 6 0x54c2abdc3bb082955e669d877caaef155ca2d5575959e5034530545586425152ab9d273241a516aab8c245149d55be4668736aa6b1bb4a9a556d84860d6292ec0ff24b955ae301860514812dbe18b831318252d865b08b6f16fd55a61849186aacf497c3b751af8a2612048d7523d848a281a88dc31b11b2131488d47d982860c4c3ec923caacb229439d5563a3c21e42aafd12b2386557a8f3c31b231214cc8da51bd8202048c8f387cd0a66470c8de5561860e461a91ec143062648f29b9c52526e52366385831b06b248f4410853311b1557e18d955da60214cc94c50f5862603fca8490f522f5556e89591c302de14cc980555986664802aabc65318ed530e2b2850b2985555628482c50e7553d60a18313060e53d2aa9c8cd0ed955467a3942b1f99553e387870b18453b2676a8ebd03d63b22aa6cfdb0e663ff2aa5c371094613caaa4c6510d594b6627d92d8aa8f40d435f9038aa8b3efc28892db2a61550e107820d055d39e612e81069c6f39e42558e36820f041c068410b821601b2809c19503220ab2778d013203612ac77855419e1a424ca9fc4ab21513c0e83e8f0309564192a9ec3a100d92dbe1898b6eaa77016c01c8084955f11d42348aaeaa7312642ad886284b309641e047378e6e130c39e55378d0a4dd2a9ac55b09f6180c1bb92d9a5b21cf29c4c143271135fe27d8d7eaa670a1c13e86dd04cd25b64b6896f004954c60779134aa5f157c1bb925aaa5b0774057552b8dc654862b29520aa4f159437186ed1582548628580f923e9547633684690d592dbe188831516dd521e3879486a8db1c2ca36543d8abe50f297fc4ff25fd4e662849398a5e7041497948c98b8e23220d5c1910355536618c94d8a95f0734a5752cf8aaa4b3aa88c639295550ae0f1942a966b334459a510f89ee443a93ec50924f94bee28492fa8daf127436b54bf8af252fa259c5d5096554363aa91bea2e317a48b854858ac65212590c509164146461669190a5fb15ac97e52658a2a4992449c579112535962858d64aa031d7418a9300a9fb097c8fd54f98eaa0c6c8cf54f58fc205baa73c7270e4647f48ea878ca2b712848ad4455a25615cc3ad91a90286132c432409f8aa2027c22a51938e52464aa6ec28704fa1b7438254db86de15a4a61c0f9096d52fe25183710a3a1c742795497861250f2a46d04f1cfa1024824548b8a0613f44f249dd93ba278432889fea833506446a543789ee50da4eec6530c9e277294dc8dd23561db27dfc56925a13dd61b7837325353cb6285856123d5389637690de9097389442581c3039e3cb27a2c36f25a13ce63b485509aff1bb46bf4f2985ba1474932496392c6180c4ab4e259c4a3efc0da8f749b8b52344f748859b8a3d144428f29038e376a733cf391ccd507619093ff8efa134e269816ca77f065ca40820529210bce17985509b371ca46cd52d18a22525a912c84710ed3e3e28d83dc9e8b37146fd8f45036a3e3a8cec36f06e24ffa6d0c51d09460dc43908d9b821a13ca6cac2c528e1360e9a1865b0c6a1e226bfc55d233a12c26b8c27105f535962b084b6896712cc1c947758a2a1c749df92648edf1dbc29287749aa3193c3564d498a024b426a1c31d057e489269dc5250a66484a69cc7e311ca1dfa69bc393085934b63318d2782ba173c1434d23864e1f2268fc87b1ab133ce13582fe96cf002400980ae910735c444181f7040a3542441cd2303fe34b2275c3510af22a342758a550aea2a142bd8a27281a2a2425c8a83238e2a2a1cac0450ba20e52275c87b09d633cc5b38d491a4607ac1028d39110635425b3c87b09d633cc5b38d2703ca07fc68f88831a592d9e43d84eb19e607dc0f18d711a76220e3e4833329cd150e33f86790b6114de21f8c1689d7063c5b38d3704d209d429b819f0b2a1664a8884eb0a8603444418099297d220e2a1854109ce13ac01281e105fe5474113806c8a6f14dc69b82750a86220a69bc35110f6350c69b819e9a87174c2eb85cd283a53d45ec4b679a6e2d9c0cf4d378086011ca5f4d0d97ae2f443768bd896cf174c6d2487b96ce0d842bd835110f63434a6e8043033e174c2eb941d171121ee43d8b670aea0d445428d371a860ccc5344d43a75615645454d3786a215d45428d0d16ce083c43d85430a8213a42bc857b09b20d1c52a83032a565034138874b151134365b3820f2a192d9e5b38d8290f72d9c6c1836106a221ea5b3c35116ce21ec6868d7f16ce34dc2bd8351144d34de5b3830f06a213a42ba84eb0a6e13641908d3729ce0abc1588c4b05662d34167826904d609b458491f501fe3124958806f2a4534de1918a5496cf34341878d371aca35fca618b6716d70c841918a5296cf0c3c6bf94c30492350c1098d950aee15ec5b38da116d5359669b8d0d1aca35fe1068d429acb0c3c2bc94c31aca359e53d831d14cd35962bc857b147134de2a18541061e0c0410694e706c6359c69b8d65147606fc0d981c11afd36561b18d679aca0a3469b4d0d861e150c2a0857503b20c046bd82e514e635ec2a18541061e07641808d6704920b940f881f30aee29bc53a846f0aee15d46c58d9f291634326b3c3510a86150418781d9060229a41728d7a90f715e454645c384de0bfa1a8c5c310f60d42680c19503260c0a678c30d23490a7e38b829e90f7170c1a4857509d6)))) (q (q (ReplayFast.packedGroup 6 0x567e1989088ab3b29ccacf92d32b39567e198831d06164222acec31d020a0afc284855f0e1e0ff4329830b2b56512c46586e30dda203c66a82990ad244dc25e824d22860a12587c18d161e28c2acac5690aa12c3e0c68b0f142d4e469f78b3ea5971c2c92e4b0f831a2ccc9c892ca95cb2c3c57253a78c12156c1bb92d8a723297c9c888a127de2b229c8c3fd2b4a29ca965cc3b059a0ff4ad28b0f15ca2dfe63880ff258a3392587c2c717f52b96197872916fe1e3c82a82130d6e254e7ef81f320ed22f63aa87392b2a22ea297c55f2b5506362978b3315ca06345028501117a51ec2388a28917b21d443f927d14521824510418d917a0634280855712a6160443895b12b3a567a4aac569097922f60c685010aae4f644a9858110e222f48959349162d254e2388a0e917b06349ec887122564d244aa8953161e0cc4a35418d831a55dc43a887f21da49f4438912b2692155c28093e714f61b8c15f81050a0221d490581250e1e15b445e84990dda21841da8cc4917b052c2fc83fd272215a496584bd02ca4ce41b185d10da21b24342848e831b55dc43a887f21da140438782bf24fa0414905812510e244ac9a4880f0ada063424c86ed14f22184195939f076a093445e8be2831b55dc43a887f21da1b8c15f81050a02482c09292730e1e21c4407818d2256155c9f3856d01be4e44187913509ba4f6a572c52f16662b949d38a04ab170cac88053a7946e14042ab93a70dc61bb489b8a2e95cb562c5728a1cab6344ac9f395a8ab3f14042ab93d927ce2d22572d58b15ca1b8c376913714292b96acf958b15c956a69a48b1895cb14042ab85830a0221c443a912b10fe491c9a48ae4ab3f562c280855727b2160cacec8712386485c50f558b8a02155cabb93e710ea21fc87686e3226e21c4895934927221bb453c93d915a94e4628082bf10ea482c93992fb0e1e0414438880f031a44ac9a4856d01be0c3c56093d714e12c3e58792ff16154756a31952c9747562c465489f8aae565c44f8b0e92fb0c849c84971873e17da47fd4e727b514be599852f11fe2e8c511897d146e0ff42b482cd25961b8c38186fb2b3a25c24bec3fd2b4a28924b8c3fd2b4a25c4ad48bb312fa25fc8ea4b7f865e0d924b8cb7f12e225cc8eac32f23a923fe5d1917f226e1bec38186e30a1a536c1fe8a232b4a56c447f8a25146e56763ae957891ff0ff4ad28b7f2b522eca297cb33174656cc47f852ea3ab1ca48ea878e91ff0cb4166824906c910de26e84368a5f155c47f93ab14a61c2c28085572b3e1604439884310e2470c2b483fd02960594053852f267212f438585010aae567c2c0887510fe1b8cace530fa61e02ba297c3fd0e064b2c25e836306ea17442e5840d0d9214bc99e48ff94ce0cc447f890328d556ce5d1850d226e45fca6d87030df656ccad895b907fa56942ab93ab14161c2c28086e30aae160c43a887f0e724eac1fe95a5058e28f2adcc5570a02160c43991ab07fa569453d8ad52b571d6cad555b7828e0442ad8c2cd065e56c2ad9cba322fe44dc37d87030dc61434a6d85010aae160c43a887f2b661c2cace55b38aae14042c1887510fe1b8c53395b305661ce438395b586624f6a241c4830d9556ce19895b1a26209f40ca91d529ce1e3aad7c213060156b61bb8c28ab3f11c452b4ba39746567aad4c75b2af30c2c8cb554daa9a3fe2a39d30125c21d745be53918e164c0497095790eba2c5a981c32126052e8e9c883fd2b4a4fbc2ab85010b0621cc8d595a917462ddc3ae95ab17411e6ea39879aab570c2ca1855a98aae2b049d58a70ab4b0b341929598a7234fbc9c893ef0aae14042c18873235628e4ac88a36a72356942ab83fd27220cb416695992b4f2c5c44f8b48ab4b09242ab85010b0621c48e1912b059a4e941b2830f1a7654249808a7aab33052c12b924505f609f40b29589813256629c8c5570a02160c43991ab0dda5624329959114f61db40a5832527214fbe19793eeab4342647fb81f321a156463769590ab2f1bb4acb559fab422974383941f2b46567c53255a386564ca2ad0ca5d2b422992a9bc4832a6d56862ab85010b0621d443f86ed2b3b567439c559f94465624529559d94120b1c51d559b86560d92accc043015d2cce5998179150d56463aa9590a68f0f849a383de96672ccc54355978eaa14042ab858310e656568d59590aaf7155c238957a966705fc5994401a35644342af84fb0dda12b4200953896672ccc519518d8e164632599cb331585564e34987910a9650ce22e8461073a125a9a1d3432866196aac7c1650ec6052c25085790ad2154432183fb015e518c34984dd26f1562e8e192e0ab0f194c3b74bf1a4f22a5a599d587159a14042af858310e621d4886920b2b16034c07c9243166649cc1638bf0ab13157c28085830932443c3769588ab17157cac7958b274a29d49d58aceab170ff416685692b0a1b8c2af85010b0621cc8d5958b0eb65646329876cab0b56148fa558f9576157c28085830932443c37695892b1b4e9453a558ba2f229d2ac4c873235621c42b9855f02861d6c432840188021db2ac3cacd0abe14042c1887510fe21c489583fd143255d453093d521da4d2455d86e314ea15a407c84bd02961d8c195816506020114a9655858a1a4b2aac1d143097956060c7827caaff11c454b557d8a22) (ReplayFast.packedGroup 6 0x105659e8ce5276230ea207c40f0a461052679ccf306420c7461e4cf398e60c8c607418d831a2b1a634d0ed17734e049a4418d8306063257ecafd058e0afc5dc4bf78c0a1ac20c6d2492aa6060c0c6489f89f6490a0c6d249113e063432680d30abe055c9c487530eb631a45fb835f19e52fde2af80d30c9a4e243ad8c690eaa1d4c0ab869707fa48d483e8bf70cc241d25fbd17917ed41f65fe8b3f058e41f291ac27305fe0d849e64c6999a231a45888bc9248648d49cc53899afe1db45988bef11a221fc9cc529b82961d8c180524981f2227a0c6c34902ce063257ecaed057a2bf26cfc4dd09be0aaa6b3c2bf249132de36d876896d72dac6b34ba380b602025bfc7552535227e0c1889e966f16542d28704913f367c44f834902ce0ff429a864d166e1984aa990e2966f0d240b385350c9a367c668889f07fa1cbc3718b7f166e0acc1af836304da429495490b520724e249cf90d90c0a1a84a368bfc966f1cbc6cf83fd113e2dfc371834902ce14d4326855f20ee2e8c1b090b5196e052cad28b3722021d8cad74cb78e5e0ff45bf8cb6974741dc1b293cd1745565eadb8729022e00940d382aeab071a4c24955538dda2ae2a39c0391325514e2ea8045229d2dfe5bf95b29b3f060c44f834902ce0ff429a864d1b3e19848528363207250dca1cc1f71ef54e261369389208950de2b482772b05367e1a481670a6a19342b484a1113e0ff4ac287030cc2367c83b8cb702964e949e68361216a2cdcac58763273e4ca431d8551032a0dcc9144b37966e2cfc1918afe996f193465b90a4a7231ca43c74ba3861e2e8c19793910eb61db4465912b2a124d2457f539196220afc60752e98eb60ffc9744ba3a72214cc0a1876d174631ca9c8d39111961db43ad875518e54e4689591c325324b8459f529ba5364b829c4c2e314e533562bc912f013215443b081e0996f0c2c5394bf7966e2bfc15e8aee973b173c2e884bc96ff165c2d2865a966f0afc1638bba913f0d240b38697031b060c0c643ff8ae64e22173c4fb0a0a32da0c6cb33031a14d444f8a3705ce281438780d3057e502c1ff42e785ce2cdc3aa80d301f228bc6a48d7f0806443a59bca3922f2288a173cb37144a1d5428085570ada034c17383ff81f228ba173d243286e0ffc42982e7238651ca59bca3927de288a44fcadd113e2e9c15f870f01a6502c07c8b9c913f2e9c5b480d3166e45e45d48755113d2cde0698b790eb6227e07c8b7f173914d60c68535113e2cdc069896514392f1e233947a966f034c4b2870f01f22854a0582bd140d25960829577057e4834a38489f8a6a0634599889f167a2ccc0c68535113e034c28482bf12ca4f644ae8ce492cb14d4599818d113e034c15f810528e21f34895934918e1227e069855f113e25949ec8b3f242e237488680f9131333449218b3092cb15cc58881430eb603e4598840128a5227e082870f01a60afca05889f01f251c490593ad27b233524aec3232379227e38780d3057e502c28480f9287231a229ac18d1666257429a898914110ffe280855707fd14d6599818d12ba262429a889f059a0c9407380f504ae0bec153896712ca4eea44fc2cd113d2c3eaa98738913f227c19280f901ce03d412b82fb054e064cacb8ae592b64eea4c9c099015d227e8bc8a1e8a6b262429a93ef0aae569a29ac98901a603e49f7889f0a02155c2b98b19166e050c3ad83ff893235249218d7f07fe215c29a498995ca2624532850101a655dc43a920b24e60b1c159832501ce03d412b82fb054e064c4c993ba93132b9428080d32aee21cc88685572486262407c8a5c931355dc439910d0a02155c069924310ea482c93982c705660c9407c80e701ea095c17d82a7032626249dd4ae58a02034cabb8875241649cc5728b0f058e2efa587c0ff0a02034cabb8875241649cc1638b0f258a2f2a587d3ef15a92b9628080d32aee21d49059273058e21cc886855724862b9407c8bb895cb55dc439910d0a02155c069924301fe21d49059273058e2b9496280f9178d2b96abb8873221a14042ab80d3248621d49059273058e03e49f78bf692bb0634599895d15fe4e440698ae51622052c19280f904ae2cc417f8b3d0ea62dfa572c57302860c843ae930111ba03e45988401167925760c68b3312ba4f64599818d12ba039c07a8ae518760b3412b832505f60a9c4fc89f527752b960c68b3301ea039c07c895d0a12034c2af8b0f159250446198257064a0bec57282a6a8231d545bfc6531afd2b960c989e5277525764ae8b7f18760b345724b7f96fe257606980f912ba4fbc619922f06620924159836492bb03e40698a7312ba0c84564495d8abe14244ae88a10eb6050c2b98cd508021f6ca844b0f85660b34a08933f186525766398c6925c2468c921418d831a28c4587818d1666257450b95b927b20afc28481050e1e339419193af275a0a7443f920b24fa56c409255b9a7b20afc082870f07fa2b2419192170eaa237c98488110dc61bb414c824d050a2ae42b49583a26e560aad9c5cf0e0925764ae8b3d2b6631c29d6c7dd275956ce18e82bf0a12041438793490fba21fc905881124fa049414e95b183862feaacec2bf0e1e21fc40890ed05321b8c1268280a8d73fb47e881f71e7d2576ace8b1125a62cfc19881430eb625744af857326921f6ca3584011661)) (q (ReplayFast.packedGroup 6 0x1f3e0a58565181e05923d3c857023e334c541855b0932144c07f85090ae61e9caa787cf220632b4610848d275a21fc9058ce510c1440e28980ff0ae61bb43aa86012612123460e47cf8a2632bc659848d0dda18023d3c5130aca2a0c2ad83fd151a1e9c2468a868f4f1c2c24c80ff0a1215cc30086e32206034ca3887cd0f9e1e9c42e910d118a0e5c25791b70e75440e12b814b02ca0a144fbc04313ed180624c85090c021ce41cb938699cb0e5c39d81250bf2499a669c857023e1424a9086e319a6553c39c887f151a4eb452a4cd38296159407c816501ee303e1fe8b0f84ae27de199930e917b156c32686ed267e1ce458780d31176059442180a726e5215e08f885722f222f415f8a54917b0ff408f814b120a215c8bc8a8314fa142452a870f2a5e2a2a42aca8d10aa2a2a42bc8bd058e2f3c08f814b07fa241445e82c717a22a3454583770ab6142437684ad10ae2344ac848bd823e0ff40a58905151614242af8a830dda27dc644870b117927de28489f72a5d241607c856502ca2296285946325b5216e38591e68e1317442e383da8c03142439c88bb118644348b984ad253e04921f5c2c501fe303a08fc11f07d6105453c411f87d60b14ab4811f10b6180438488a50dda29c2452c2c52ad224143268cd3114a0b14ab48a3c914b091430288a52731334e2348a6e920b0b14ab48a7490b3090c358484788ca0fa42568859108e194c20547098e12144c2408904981f1c3c18b87ef104a0d62482c2c52ad2157c2848a710dda1a4c9ba854b109a294c8ba806f2429213639483410f211c2630082c52ad229c4535953514e918062b291b116621802324c72906824f6a300c2c52ad2157c07f850914e224244828a6b14de1bb4917837708ca54bc1cc83e901aa035c25692d90e1a1c2442c88570c02211c426840b016602d432492c8908b0b14284870b0636569a08fc85b29860dd41b795210df61c0c371850b058a55a42af80ff0a12159408f91b1120e29d43268b3f14de0fa4234840b108a211c43f929711a61ce4529876d0e0e0d043a99562967f142c588411f8a160b14ab4856514d6047c51e485b858a55a453d89052b8d0fae54583eb10b629a42b291b101fe050c2af8a83150e126437684010c9a1f6c974816b07ce0fa405891031501216e42d8a6896631a0424291170b15216e284852f11aa216c2af8a8314fa1bb49194665908a234498243eb87d60b1c51f43ed8c9a1db21f5d5210dc629a4329855f01fe14240a1875b0a5e2c3c46588d511a213243868709225645cc43f83ff02d6049439b836d07d20fac1f6806f00a217e44868a81016e46bc3de8a7d0c021992588c56515ff12042c549f78e162a324fac72906821e3a4c5c1e31ec926263aa875b18a50ed61da8b3d0abe262c0c683b516360c34329898915fe0ae418b81052b95262612b9179167e1c2c18d875516fe46d44c486e305660a024f9c70f05721ce24cbc5c70c41262606980f91662262437691a693170ed40c68b1b1622571459e852f11ae20a44c582c315dd262e1838353047e2bba40ac3e92a711fbe162887f2416204493e90ed1b2a45ec14c829d0daa0324aee472386360c5c61e44d58fca014c3f74415858a55821dad5cf058a03fc28485731316265c60789f913ee27cc4fa8c3b0e1e4624170814b082a1d8c19d84b5273e0c0426e87230e4e09340ef85b10532204c407881522e6463c41088b91b2a45ec875817106b249f4069852d02820144ae884d519a607541da441598761c3c16280ff0a12339420a92612b5e4ebc8de88b90f9a1b54064829d24fa45ecaeec25522761f928c4c98b0a12573c16289972311303e28495cf058a262caef8997861e0c4c18d8317181e30f44cb89991876052c3b184b50abe0c0426e87070e461c9c0ef830d0ca6512c2d886ed1866576607c95d09317573caf095d905c2262caee55d9abb2573c1629188abc35764ae782c52bbf03fcae555d9ab9e0c4c18d95d92bbb31c48bc8ce4ab8714f4ae155d98abe0c6c18782c5031a57640a5825722f20bfc18687530ca61dcc46b8bfd1052576e11f835aabb3157c189830f058a31cc18687290ca61e2c3a9877311ae20a41ad823f1791575e14385cf29b90ed61da9114ab9b1bb43b855cb8abe0c34ae6518981fe575c8c38355231231c441185272b95575e186956118e1262e9258bfb1316571a901c8230a66480aae6c3552b9a4622aeac1670309574e2a68164aba31c0c89a55cf831a2a12ae6c8232b9714cc3299202ab931e7c3fb55c7858a03fc28485730e160c6c3aa877d24c2237c47188b90f9a463c39c917b02461bb406f555d874e17da930d12b23865572432c3e9024e2194263926098e7571c625831b18e5571e18983211955571658d83131621570e2a78164ab830b14ab4418d82fe0632adfc5f5035d3ce62d585a706e63ce2adec5990b421882200c57302861d6c20055658a122a6c53286030ca21c3c15f9564ab7711cc54d45d980961762adcc6b50f1156c61d28024ab5f4ebc1918298ab4f1ce445c912b23864c5c94c55a587ae18a2aa9c4ab1ddd524ea49827ea8db16542cb8768a76301140b253778ad212f489b8b9d26ed4e267ab8fdf03d641529c0c56901f256120c6c18303194b6e285920725b63592924d075201a1a94838523582b6154283ec63903c1) (q (ReplayFast.packedGroup 6 0x4c162af9304a9871414a974b0581fe04145825479a84a4c02a38cbbf281a2fea73cc1531cf1512e563940d14c94d8616182b9177d460e9b0842e90071bd4401860ea2770d04a1891830ea6093417547a1860e0d52127c2552276068a06dc24f0192202c3d080db01b200d488754318e520d043c55417861a2342a08c30d2bb54e5e280923310fa20a443991ab10e2206c2ac814306260c249cb53fd8ec645d29ebc24306ad4ec623b9280a74f034ca075103a20621ca9cbc75b05da0d5c9c5c1e90ee54e1e11f82431495373e0c68a1087f70d04acb404d8712373c0264097812e0fea9bdc3851b9e518c026d47900991f863f0816c96632cc434084850a7614f422c84ed0f1121368f0884ca67f47849bc52398a020c6c38580ff2abe34ec438923921e54cd62809232a6670e047df530f89c21542984c55d23b14ba619d939ea5b70b148c351cda39a48ca96cc3871e594a7e99a887485331c3c0828298a49716c432b881387e6077c32242998532204c8f4918f249549be29390eaa4cf27cc45c88c3225647a4925d0eb2473149c2c152338ab2160a90ac55923471404a0b51758d062132462d26f1189456e1218d5099cb034c9394b7f816208da588c24506b5234628082b928110ed63408336831b0ed40c0818c917b0c8ca7747d9aba248a239ecfbf2a8a15a407793b08e6f0cccacc44bf81da48e21e4c0ed07923efa234c5690a2255146e7813a866f1ca419b937886a7091430282c30fb106360c68a85158e157c1a98ab909f61bb452482c308d22c4452f4469831a2a1452482c3158e0d4c55c86ed0abe0ed445e926b097e29ca1a9cac70abe0ed439e851b031a2a1445e857907fa12847df856901de54c407b86e314920f2452f8317020a0d4c2348a7286a71c3c161830923b2232c46888d7101e21fc414829d0e6e06f41a943c98af2043439482cf22b60f2488848558ba20e3239eca95031a2a141da8ac714920b0c304873d15721bb49d3473d952a14141fe85690a2203bca9895450dc6518c39e88bb2356216442a4b21847e0d4a588c30d0ca61c3ca254aff86361c2c8f38355098a4dec41248bd831a2a145638ac906364b843aa88dd2356216e2af830d286121662af91d890ab1f0c5394455821a0b3c09d43b5831a11541da48498f321eda22ac11f08aa28723e7c51315fd19963028736897f0c2418991d924be0d5224ec64307f511a60a587630f9d115622a855f10b6047c2b288ef11d612fc50a84fb0dda212450988d314321934234849d0cca282c50f814b22f22164504484988aa144c58844bf88aa216c08f88bd142654ac4698a190c9a2c8450f80f7094223ac47785650aea0ff424e8a0b02961d8c42a449d88d219341f4855f0ae6050c3ad91d925d2232c46a88d1097e131c264849d093e049c432884910fe1cd4225866b0cd2102c20885ff016602d459fc86b00621e7a590c55f2a561992469c565236122f659f845490b31c3c15c88bc908f0c6c970466586362dfa22ac11f08aa211c590855f142a283c1bb86ed0c0611cc9b88664908f115442d811f0c9a157c1fe8a0f08e6211ca4b86011415211e507860311a6229c42c445588aa047c50c44558abe047c8ba8455164228545078a1306ee1bb44234455a2ea157c42d811f19ca284c1f48455236e282a22ac455119654ac8ec51758abe216c08f8565166233945908a15143e283c1bb86ed06364b848d184aca2bf1bb45bf4ce58abe216c08f83fd143e0c6c97088dd2356548430086e323b2282a240c06f090124169fe934890b7047c50646018296241208fc56510b645d408f87630c020b140a582e107fa33948bc833b0602077490a8cd314ca297412186ed22bd48563b1814b060203e4ac74ce58aca46c416280ff159a45e46728a60a2eb216c300811f22ea45e490a95bb0486559290ac69707fa19843269207861a42928dec60324f945d608f885b01fe15cc8bc83fd0296241428491b715762b3454b8a61076245d28dbc33b27ad46be2859206a34f35cc6a981ff1b31334e12183ea8903144c1ce848107b9216e669860110b6047a8afc30d0ca6559c1ad511786e2457a881d1ab0edd216e162814b01fe1594881870b11b2211442d955f0dc622e43e688412aaa45ec6ca85f900de034c8d78165226e029c88b5189948e1bb45275117861a07fc55f8ab50ab612ac1f48412a2072b54a9382c501fe0c34329876f11aa234446b917310fe20a48bd873706b607545284ce5862e572a669c601023e334c6728ad52496293a672c3fd029624143769527124e571a669c84515aa0ff40a58905058a157c5608a9d06ee4b6442bc60914a11e9e18695868c03334c08f88570f4e15948d88513029603fc2b991790c022a1a4fbc84323564cca300c50915162954541855f0e1e0afc37689f70c01334e08f88570f4e159407b83fd02961d8c2ba84a110ab03e43e7d31302c91e9e42b811f0f4e334c16387cf151a144c0a585650ae62f442c584630902156c3858a8b10aa2a04326875501a64e5c9c547cf99a60afc42b811f01ee03e43e78a5499a71e9c42b811f029614246698a8d0e16144c2b2858b13ef118c54188bd15151e9e42b811f0f4e0b1c15f89f71769303ea29828693ef159416382b3057e303c5e88a8d1516095c0a583fd2822034c0b289f704f9303e07b80f9176a) (ReplayFast.packedGroup 6 0x27dc3b7876d0bf617fc299852b0eb21d5c434816b10ba1eec0478057016e07f42238d508cd305fc50c86e30dda19ac50a44c78e1e1404919887510fe111439a86030bf617fc50784c726462852263c3fd11d623bc280923310e646ac88685592486443c01a837b106a193c3b687590eae21aa222c6e30dda110c50a440187820cbc0bf83490afa059c1e384450cd20f041e38501246621d443f8401098d1a1e2b4945488030cbc1e083c7088a140491988750ab20cac0a5876306021b8c37684010cd715a40bf85010e5e4e0407c82b306c650dc9d891370f1a08940448629110a2902222c501246621d443f87630af2111453092c721da2aec3718442888b1404919887510fe15e43b18445098f43b49cc8a3a888b156437186ed0802110e2b5814b0942515407c91610979100652e9487148d0f1e8bc832e822f045c15743c1865e2b348bc8a6507822aa42ab9487149d0f0628086eb10ea21fc93f8a4e865f05fc280832f1416286450e855924661d6c4388873225646ac9a48a0907822844200864d2bca28521e0c501143a48cc438912b269228242ac887323560b3443a883b0eb6050c50c95270ad6156447688f10a0215cc37186ed142a47cc07c8a0f23ee12f4140860308ee136c1ba838704b60f0426884c7073205ac4318a1301620f9c3438460865f0f1c566866b065e29e42808a6515524d2423a9354865f0f1c566866b01fe14042be8729065e29e4554814308ea51ec438887310ea44ac093887f02d602c4ac98ab508861112373c271212d110e3718aa90aae0b349c08443157d19ae53c866b0a021bac9da8a648cd729e40a180ff0a021bac438887310ea19ac895812710fe482c371816b016222dc55f86e70aaa110c55a46e7a20e2192221c499127e250c19787290a0215cc237844310c61d4c3c886670892133c52782c7251d110e05a80b30dce1bbc24c920b01fe15cc22183ef10c21c34398886b24e6035406b879e916f47cc432ca9b24f2293a375d0e90b0e563c55f846308de2a6c55a83f12b9519ae43a887f088b4e6452743c782fe0d242be8167078e1114334c535154911161e38501246621cc8d58871225621d42ac817f088a1d6c9a4866914b210043268a5d0eda15a407c86e32b0a44dc15993b114ad19a6280923310e244ac07f814302d602c4a84830f0ab221cc8d5875b108615f439495e10dc61bb437286eb2bc62a84493892b08ea19a4ac98aac8cd319343ad81430ae602cc05a83e910ca0ffc208840b0cd619a424f8b3e888b1404919887510fe29b42228a53258e43b493e896514e21b8c30180d3226e29aa222ca6d088a1b8c37695e314e1111619787290c9a11d4280923310ee229c43991ab0ab20d242be89f70eda1dbc3a987910cce07f435643c78a0248cc43a920b10fe21cc8d58559116e0f1ca9786e30dda2aec8f98bf114950f1e280923310e244ac07f88b7028605ac0589509061e156443991ab26921d6c43a883b10fe0f1c1f891072b9e295c34995e10c0611dc23086ed09b6297407c92b2878f1564280923310e646ac45b887122564d243ad856b10ea20ec1e38a5b08de578437186ed14ba47cc07c84bd249e295a1e3c8b714de1bb43718501246621c489580ff028605ac2ac8877114e21d4905887f0e5e0b341e382c70c0a49e4939873b01a613241ff8f15155a11bc22282410d5d3c562be91f328d22a44314846f20cd0f1e371856b241620ec280872f0afa29148c4846f23e603e424a8a412ad618a41e39281023a3c52537c5012466156443991ab0eb6578245bc501246621d4905883b10fe29d445b80b1294e29bc8839236a94f140423794a7273228f2a53c56b0dc61bb453891f301f229ac92784bc916f1404919887501fe22dc537920b10fe1a4c9ba923794d649e451e48b78a0248cc438912b02d614cc298887510fe21cc8d581270ab211bc45b94a7089a133c53592370dc61bb48f98a70abcb1db437195e2ab6f039cadb55e3859a4e02af0c64f0ed948de91b8734abbf181432786b0a6eb0fc423d9374abbb122436644b38a9610cc244854f0a9612cc0b255cf8d264e4290ec5b107ca4872ae5c56b070245f40ae842ea78f0fc423f93c6ab8f13b427184dd0ad615e40ac855107e6106c914861b07b5515607c87c2960f15ac25684b106ea034cae9842e95eb2c1ca2a8af4a53f54549a74fb584c203427b6c46b253e528270fce1f1eda06d47da531582aa4c54012527f8c0a49faae2cc1d269231328dcc33323712cce5998c8eab77052c68054d5917a535461155af805616fc0cd53598e524d62259c435009212caad3c30727ad565e4548356ab1f11dc2c35479917251e44615587903e1fe25e6c31317994d2e1cc949d10e2049c9a54be7831a2f9a9bfd37d104d4a4638592910e7614949bf52918e164a4273cc881113503960728e78aae71404410882728f3470c8f49478aacf1f9c0cd5565832a06441584b6f86362dba88dc2450c0a446a62dc3130636316aab1c1bb29ad557e0ca819305f555561cc84650785553e19d9100aa8b077411d55398ba2173c8f555358a120afc3879440aa630c7490951218b3a19724fbc5590a02059c29a864d08ea16044fb88729aff0c2c3b94d499a9235fc2319120a4271564909552f8eb6549e1858770a9df1564ab952a1a5420bb2a00c4fb2801))))) (q (q (q (ReplayFast.packedGroup 6 0x21fc439910d0ab20ff4161844502062974921910f0dda1b9c06d80350e6a105c06c85b90f8e1fa40cd830d232e1d4c2a88d5b1ae609c469246e785861404919887510fe21cc88685592486443c37680db006a1cd406c85b90f961f1c41b87e906f6066c1db830d207e1b9c7ae444585861a5c1fe857314ba1404919887510fe21cc88688710dda11124a3c14b0ad612847df957d08361b8c2a8892b8ea61eee18691968a6b015c0b3857d030a1a5c1fe857314aa0414a06852b1506052c07684eb0ad61f0c280923310ea21fc25085111f7e55f47a295d10842106c21486e30aa21cd43b187670bf2270c90e867f0d8d131e037813a875f015c2be81670717046c0c2416b8dda2c1a02bc57d02ce0d240bf80570d2e14d40b5838b075e2cb42be834902ce14d4a068afb0e1614042ac923324424eac439830f161a4434166892b2b322ca40699242875f0e2c0b5877702fe0ebc50e855912f90ebe0bf816b07161eec192955f029615ac0bf82cd2b6e095c2fd82ff05f60a9c3a9854b10ca034c0ae80f515ca35244b393ba871705ac0bf8057075e03fc3bb857d0692059c34b853514de15f41a481670d2e14d426380ff0e1615cc554838b154224ae19282cd01f25662263d40d14b10ebe0b5857d02fe0d240b380570d2e14d41d780ff281a1c2c3bb86970afa15cca25838b15ea03e48be8b6b253a28ea1d7c17f00ae05ac1d780ff0e1615f41a481670d2e14d42b984c7071617ec1928929125a0b34adb82572ab2069c17d8865116f077492b44c782fe015c0b583af098e17ee16680f910c9131e0bf805702d60ebc2808abf059a43a443a8a4f10ca482c1638ce4875f15f41a481670d2e14d41d7440187e24f921d7c0ff258a1c2c3bb86970a0215cc263923310ea482c1c5840101fe24ac8be8a6b253a17ea1c5c501246621d443f8873221a21c437687350e720b1c1d7416b82d615f40bf834902ce015c34b85350a020e2c5978b2d246621c489593ef15f64d24341958b16190e2e0b5817f0716287a295c501246621d443f8873221a21c4376852a914315dc928486584ae15ac3e1827d050202b469e47318dda55e21c5c17f0716015a295d247088b0ebc39a438b8af2140450e923310e221d4895887f27de28249a48a0b0ec611149238a06870f254c82a42a98aee0fc423f867d21fa196432b921c82d715f40bf834902ce015c34b853502d62aac124850115aa48cc43a887f10e215ac4a5894701fe0aa45338965057e4f54876927d29de2bd437185f901a6515494b84bd09b21084214838708861b2c3b285428553140456a923310ea482c2ac894b128e03fc19682cd2b6e0aa453d814b04ae4644aac82fb24a629440d381a903ba0b1c1e280252376049454e838b0c364cba154c50115aa48cc43a920b10e644342ac80ff0e5e0b844958a51058e0f140928a9d00de12248be8ac1221e1bb45838375253e0f7a0b5c2a900ae15f40bf834902ce1a5c29a85010d060cc412493db2b160d9426e82b302d6294c53c890b120e4f54a7794e714e2034cae8416b828605ac52c9531155105ae341878d0a9e14f49ed87270e0e138c07f85010a5648cca77887101a644ac0b2816b19aa2dfa295c941128a293c8fe929d0cb2577454d42a9a7de015e398852b02fe015c5a2940d16021c2c28082cd168a2d0c2ac922127560c3c1548b128e6314ac02b95750a56015c3988acf11425632398c52b15990136056804c8cd31404301958f08ee21d49d392808a57015c0bf852b0cd24e9443246698a56052c02b817f069214042be8669116e1cc42ac923310e221cc43a91c3235621fc59f856928aa03e40538bf1273643b44fb8c2e97e315f43719377226e125c5f88b48916f19a429580570a0215ac398923310ea21fc59f945501f245f45f888b717ef1b8c25e842908422d225f8c47716d7295ca068a9c969342643b590d0967f1404919887510fe21cc8d588712386156459f939b21da299a59fc6ed15eb2974a068ac0916f43b4a0f8a570c061cd2398c66900ae15f4386d44b15a91bbe212841d08b119a69d2852b80ae05fc28086ef0a5651fc2c38871225622dc334941315f6155c57a46698a021bbc0bf852b28fe161c43891c300ae1cc4386452b80ae1404334923310e214ac4b24b1786ea4c12295c66900ae1bbc1668501246621dc453887101fe29bc29584750c9a0c3c1b2823d17ee17ea537ca6d258a2aaa495c0ff0a02034c93982c70bf51bbe02b817f0dde1564495897c8e6314049198877114e1564166832d06ca1cc411e95de92fb287c9d58a0a92571404377923310e2015c495896596d614aa495c6ef00ae0b3407f8501246621d443f872f0bf60b1c302939929de41cc37680d30c5245f420048b7a81a56a2432ca1f0f77503450446ef8cd21bba398d4bd15e51c365a4897d162d1bbe0bf8a1c8cd3015c33446eba0aa19ae83b82051ead17fe2b585fe8cd303fc26345ff8a9a056421a45fb94a24b1451e452ba2564984a848a7a898f29e49628ad488032b049628a70878f06a411c43af8ab2140424c9243221e217401a85b90bc20ebc1e0c60f06f60cbe417888880af0cbc0a5876306560c042bc817f069214042be857307821564919887110e621d443b912b235621fc453840111de23ac50c83c71412041438784c7142251fc32686690e6a) (ReplayFast.packedGroup 6 0xfea1c4c4c710ea20ec0028b01266655f47df836f075e100454e83890a0205640558421078613442bb84452b6e1bec3b485a92b6219da268cc67272e333a1fdc8750a0211ac42b83fa898f2c0426883ae87873efc1ba80ef0a220434235839907860b3c26344d181de0b3c43244019f7e0dd41b7957d0baa1b8c0778511021a1404385831b24421f2c26885830b0e149c292846308d61df44a08ab511c60fc433e918f02de02c420086fb26191346280870b244221c443a912b2386556c43f883b26021e0405887390a66199c159816d080204ec268806f078611ac55a47cb8a021c2c18d92210f8f4ccc54d45fd8bfa29f236bd0a31fd607a480d464b88d62a022fec477150d17862ac918084c3328c9818c48820f098408345918bfe0592002c0570a0200149198a8a800b001402b8a8a81b7069caac400596020ebc02b80db00090fee41d887f0a224aca06dc56b10e2470c98180db10220b3c08680ed2b6e0b242bc87292026244c54184a10a223efc1bcc13b0712236c9ce42c990e2470c9818a8c81b71d6c16780ed015602b418591970dc61bb4abe89b9136e0fec65140d9848228fa002cb0101da15ac02b800501b101fe37186ed2afa3122002c005075e2c0416780ed00ae01fc06d81ad832a560206dc0ad01560b3c08680ed01b6464c4d083fa81b70b3c0768c53097e095c69e827c80ff13ac0ac82cf01da046c14485010e16488418780db0f9601fcaaf899e81b71d54385855910ea21fc43991ab221a140444f86ed221e036c3b687350e720da41bc86d70c9617f430482c9102e24342c8407f8a021c2c910830f015a02ac43a887f059e03b4adb856b2afa1444ae88f45088a1bec37181ad0e6a1d9c3048a3c800b2c0407680570a02001491990e9190e45f4650400580ae001403f8a8b02d721cc8d5852080ff001443a887f10e646ac43891c316020ebc02b85010bc205ac2ac807e8bc303b42b580d98f8629a203fc2cf021a03b4adb80ab015a200c8bc84bf00fe1b8c9cd400590e2470c1d78b01059e03b4adb8057000a4c0c06c85e080ff1f1c644807f2221178665686491965036643891c3260615ac06c85e1102232743248ca290231d6c2ac8873235621c424c86ed221e0ffc3b6837523d91786086856b094214447df917d1e8a04ec1c489b1191215e439488db227103663ad810d015602b43e3830b0e52465c80986e30dda55f44dc80d9190100161d78b0101da15ac02b800502d61f0c628416b859e043407695b7015602b464389c1137e0362002c87301da15ac2f080050f8631246268c45091205aa002c5e1059e0434076811b2b6e02ac05680050f8e464c401c9a1133e036462247c79912270c4e280d9a22201f401240058ab221d443f88732356443443891c305120ff4280870b0eaa1dec3e5889f0dda443c06d87350eda0da401a85bd0dae177c325837b105a20cc2c887c7000a03623e5c8651891178616780ed1f7e45f4622852b84ae44c4a5645218ab2251a1d9c3f108b905ae2aa910d0a0205aa1d7c7cb075e04fe09f824f857214040828317115a55b209fc50124ce0ae418b82990daa04144568359282e1c3c2b9813f0b0643a42c385270a4243ac3ee887f1022218439d829d076616dc2f081bd100504fe15c831706b21c3c082887110ea44ac407887f269243ac0b8829d0e7604fc02a823f0bc6093a1d7c7cb075e015c580852b160e2614589d0e915052616295850110e221d4895887f269249fc5e080ed029615ac3e180ad01560394280887510fe49fc43991ab10e22c1c38781050ae62c4c53e8bd1093221741cb8bd90aaa146c28086ed221e193c39a83750eda17e41f0875300fa34044c28024962721d443f85010c061cd454186ed15152c1e076940d0a0245f458392332b1e321a583d57d0dc603b48be870f0ad621c443a912b10fe4d2439a8603188a32240a587c30ec615e4222452ba81a1c3c08283fd0a0215cc6578b07193a14ac6564b078af203b42b58cad246621c489595c502961f0c3b184449603015c2be95d495f703fc6ca4af58ab248cc572d10b0ee529be3e38832895b155425649f7894e1294133496587e24c3c23047cb875e015c0b3857d030a1f2c4b2897d94ca4e5c52949658a02308460e8c090ab248cc4a9c8732356251e3ad864f1afd2346680933e8f971f2c371957d0dce29923e5c0ed0ad61f0c52a87cb09d6052c28088d10ec611144a38da30aa20fc420b90d714c211bc52d494794aa1cbc59b92f514c22994186864f214923466218c3f24660c3432791028f971404385831b244229921d7c057075e1c3c532870f0f964e5c529870f0e161c1c25a8a668f971c3c52a43af80ae0ebc3e58a8b14ca23443f4c30714f11f2e1d781670afa015c0c280ed0ad614043e184eb0f96299408282b9062e22b41ac823f149d1f2e0a581670afa015c0c2856b0a0215cc61089bf13820414a068cb30ec61114650849921d221c442e8397278e12d464d84e30732154464384172b8d11162b584a122c23efa1d7c1670afa015c0c283af088a14d69cb941714a51116280923310e244ac222934914d11116604875b088a1cc460c44458eb655f43719578875f1404919887510fe059c2be8057030a03b41d7856b05c2052c3e184eb0a6a505c4a384450e721b9e3768a5c888b505c280923310ea)) (q (ReplayFast.packedGroup 6 0x15f40c2832b22f2052c3b1919b0ad600149f6824f07de21d490581d902ca034c9398a63057629320ecc0a703b1082e2ac855519ad07660b3857d030a140c1f78873100221c440780ff22f2052c3b1832b060207649cf824d2336001455e8acb14c62b44526864f05760904958820b036a0a6c38395a2849f052c3b1832b0602077c9cf825f1a0215ac2bc838901f2093c221870311a11cc68f4918f0e23516c29392988d23140c07f83230e2e4f9c69d852721e51a2e38b90f28c7b187c1ef407182ce15f40c293a5000a200c25c8071143e287450a91c7141101c600288030972140c03883ee8bf701d487d43efa4660f0a038c1670afa0614193955f000a200c25c82d90bf6052c2b5887110e621dc40788012356229c0388a6712962b3c1f7846308ee11bc54e883b0a32441c9ba839d0aee0fc4348868b043e294490e82bb0c3a1c2431e43ef95aa2b3c002880314ce059c2be8185064e29442ac850301fe059c2be818505b2052c2b582bb21f653bc03a80d3153a1f0c28c80a70482193c35885f9039e070c10581d906020bec3a9824d0eda0a6c371912680e321c48e1912b064e557c16c814b0ad6489c5308a6512061d54038847708de295c52d851926ea15dc1f8889e80e312e4438912b2386489c52e890111fa298443b88a707fa28ec0388a5b0482193c6a886b10cce181c9ba8a5680e31d542ac8875241621c48e188730a0603fc9a2866d11c202cc05a877b07de1c5438880710242035c06a873111b501c62ac910d0a0601d403888db0de22044964883501aa0dec25748db8ab246ac8868503259e12b43b680d50b7a4b2244fc6670d221a2c3bd921d23be1c1c30e874c90d7034c05387c290231ba4378886a8bf717ec40848658baa10b242bc2d3279d17ee0b3857d030a0c940a5825705fe1d9417d82cd054e56dcaaf8249034e07749e888650bf603d401285990e0a377a408c1670afa0614002881090772ad455b8a5b238e2ab2419c0ff02e12046124832727a2200e50d87cb95a22b4c3e58a628fb3140c91947cb8ab2140c9f347378aee0fc423f930f25ad1cc637892c88e1b1404a3c43c786660f1c8dd46e783ee3dc229ac4ef055d14ae07a816487db08fc1ac43c9a0ca0eec83942c988ea4dca14cc51b289e04ea002c057000a15f40b38b5e84c3137c158424f89ba536c3ec407f85660aaa002c1670afa015c0c2800500fe093c189814305c2140413082990aae160c438912b10364d24295897c85334e5c5544261849e4e5c554855727562b52127c501100621c48958873049e2a2c9a491ab0ab256ac3ad8c1507921cc4645424f8a020b24401407f82ce15f402b8185000a098403f870d07da093c8bc8a78849f0a6463b824f18210a6619d939f049a0a621f6c07f0e1a1404919941710ea21fc1f6866108d3194c90343ed94b245e41e48bc518c2317437684c680ff15f42808803166621cc8d583ed1516156453f85350c9a11a4a18807f0ea61db229ac501100621d443f857d166629fc2348c0924fe2f02234c57d0ec60cec330878d2b064ae21f6c501100621cc8d584690e6e314403f8c47131215641f644698a02200c43a887f10e646ac4218871238620cc41d847508d2215cabe8fbf0dc62c5a234c5570a021bb49cd8a8c84c3059c2be8057030a0014130870d0a6a45e453c91750ea6140491988732356216c37343c9859e04341e484688dcf45e453645358e1a1b9c29a8a788dcf12d419d84dd273e204412686e70533299428082b9062e0a62373c5012466505c43991ab14b2194c18686e70edd1c36386873714f2140491988712386211c53d470d8afa1c342809233282e21c48e1884714cd098602b82610f9645e453447cb80ae00140b3857d030a1f2c02b800515161404401887510fe2a0c3768a55248e28fa130c057000a059c2be81850f9614044018873235621c48e1889f18a209846298c470ab2564244fc057000a059c2be81850f961404401887323561cdc419883b10ae155cac88a8c8e6f0b3c39b485798325034651483b996650346104833992a503460a48178ca610423e5c5110f9629a4408c56902961d8c3e1833b23aa0c023e5c5010f96200e91985830aae324a3e5ca690a2215a43e19463161e55f4371850110ea21fc52a940d248e2f6a1d7c46f15590e2625193e086f307c47e84005871200141d787cb02860c4c9cb8b0106f22afc8748871103614aa3e5c389075e45e40028b0106f229e453886ed125650c2332c5590ee514ae183913a86f3043439482cf202603b4adb85790ad612842888fbf1e8a0de2263c2c30cc90e261c483af000a2c04263872f07f62b549cb8a7a87f70b3c07683fb097e095c9ef44d1a7ba09f2263c5010e160c6c91083c3063621c48e193012a021d4c53c83fb8296095c8e843c3a1d22afa1c4c3af160200141c4957d0dc64ccc28083c307f6131c919958f19d1131e999957d0dc63efc1ba83c310ea131c6749397080231e2263c47726991006167852b1f7d0fee999957d0dc62a741e1c5010e160c6c91083c31536563c56643c38a021c2c18d922110ea21fc39c873505862f8c3018acc87132c0400283af0a0210041c4923315a90e260028b0101de4cccabe8fbf06de0ebc2008a9d0baa15ac2638389078613441f8847f0cfa10cc32b82cf0df606b42d843c381de) (q (ReplayFast.packedGroup 6 0x12ac7bf4f05806600dc7894ee19dc200cc01b8f049dc33b8401a8f5a97472e8c02d8177018d04e609c83d90111094e36a82528fff02dc3df87fe9e2b002c0cf4ef78a9e05d2721c3450d260314a334d7f856e2cfa66cc2b719b1352608281709a7b172c3134d018a36445c012807d07b922ce08a80c50deb05140ba40dd819212ac36a80dd11661bd2678c0dd14de0dfa672c1b5038e3e42650cca1268e125a667ce170776424a657c39f07c132b600f8011015d328e00e800f015d328628c8515092d32761fb846099271a8435290e099171404a0a4c89867a0544994910109e251322bfc5010c0615fc8c58734990f0144640c02700f1319e2da85e3077a1a8c3074c5d8b721f94629c37b189320bc3f84c45826602024c4c5c52acd07e60fc8988988705443b190f923f130fe286937a986f19040f04c2f8af605141c44c2198424714a80407f90e221f440d882905d60d54126807e984314042c3444d824e470c2264c1d86361d543bf82fd2531306637688448e7314241628738982b1454604c5650b152fc628e874a810f017c04341f997e230240fb81f91d2530265f88e77040652625f8c205040e07ec738498997e226247218209293126260ff898897e33d1c72781fd1ec12f462fa938c915708fc52345238e2e0a72260c8a31156049c8f485850b0e148c2608448889f1ca43c8444d889e11342679318978b1b3c3668bc18b8e189a5bfc8712386540443a870b02020c643f74b6f804e16d42048b6b87760dea5b0c3192476543259fc31124812cce9a491d3266913462688280965f48aca86416f82860c4c0b74b0786362c1a58bc10d0e422c5a596d10726ea08bc11882ae96531c749e14b1785aa404a426d1fd10992c4e30e861723f92c3e0a1875d250e161a583d1c322562c1a580c5590b0923265b78b6082a71464464410782a6041a256c4f70959098e392826285cf14041734aad857e4a5a1d8c1010761299e2ac94f88a0b14149b849c38ae24e124d8c55f292d261638e95b487034d043c740e9870203dc8be850d25fa034c0749117287604824b2d0e90aaa254a401c16b0b0d1abe1cb84cf267a1182345c4db263d1a2612493d0888b0b4c77b44018286470c895875d28390fee18d866d09a50f0e082868a81b30c5c18d8c3680e301c40bf814b0ad600141e183fb08021c7406c8a8b0d121a4c3b188a109422afc2aa9359088a04145324689959a090c38e851d0ad6052c2bc876307122ad423789bf0d5e1a243e3d17914c91abe874949d0f8e2afa344c3170cce11bc4a0871d10fa21dc41488a706b21abc3478689056617e4a8b43af8b0a43a41d740d981b245e41e140d981b20f0c002807102fe0fec200871d0e6e1c743b1833b0f22200c333855912ca1614874846f09722ab24b2c87d10ee20a44538965062e20424b2c9b714b5200e2ac8ab114c20c34401831710fa20a49c38356900743a4a508abb26662a5a06cc3c322f201c40bf83fb150e15641e1800508021c742b5814b14aa041406c8a810d2611163b1857926f20c3c22240d98ab21c743b1846f0b0a21dc453833b0f22193c33380d90d59111645084e112ca4b5c058846308891cde34989be888f03b43e14445a96e1612200cad122f22b2c5318a89020a0c5c200880315790fee1e1800507f620f456843fb878620f41fd83c30ec601c400291750ad6052c3b184450ae6298c5598105062e100455e849909ee43a4438912b02e20cec34184b50e0e0c3442e844721091116340873688031d8c2bc814b0ad603bc22287c287f70f0c41e800500e205fc54443c380e205fc002840107862b54038800502fe10041fd83c30faa01c40bf8a8d0972299c5678ac1020a0c5c401c4f7115a20421fdcad30787200c1fd89850faa12e41e149858faa14744c2831b097226c43aa855914ba2aec556871725e6526c05891071525261625c8a55238e2a0a1fdcad107f62a244c28b2921d22af24c2d57d0dc633c2470d3111309200e4e188e10faa2a2c566880314c923863ea87550ab212e458094f90a62238453091c715752c0625c8b1293872b441fd8b16880310040028ad100e210043ea8b0e880301c44e1810d07f61c8416a921e87f710041fd49c380e205fc00289c315a62a3425c8b0114cd270e038817f000a270a4d8c4f7061a26c2594c8712622298a4e1c56b162e147425c8b1301ca03b416d81ad13861f0a589cb1310e24c4452a4b178ab2298c8e393e709fe2af49998a98961f12e41e18ad4960f05bc0b8853309990f0e583887107852c1e9888a6496030c5c0828ac109ee22b41868355056a29424e1c0ab015a2c0438b89c30912187c8ce9117004a01f41f14b018636297427b89a1061a0d5c11f8a3a93870c6c91084ff09ee2a4a4e0c6590da126fe19d9378936f11bc8ad47818d064d4a269d12b23861dfc3c0853309a526c68d286e3063648844d08707251a0d524d0c31b1042209c45691c323d25094266499f85661d324c4c2011c8d2616438858492fb474c2c2492b8c2e1d3a47ecf5706c63d2246dc37306de10d2468c7550ee5227e6758691188120ee371918090230c349eb48038e2e0c6c336846f0f02238c8f4918f24de1612400d1e924651c4628182b72811093e2be8349030907663e6920b225621d4388407180e2059c2be81852336001450d850302ce) (ReplayFast.packedGroup 6 0x4c362f183bb005a16f462e87e50ca252ca8aec03522b94c162138035095629ba096c05d025a0202981c1b70bc60154a5a43d3a94a0f4cabe8088a5f3178c02a921e99f3032467c407b906e1ec403d516f8d8245ba4c4c98911114b3e2f1921ea59b00fc9c752c9880a2a3a963c6c10cc14b163f987e4a5731b0c33052b38b4a198a537ca6f01c14ab62558926a1f312ac01a90f88fdf1c3c3f752a5a26212ea88cc4fb0dda2cfc88c89f2955b040455650f38636134a265c4cb099243ca266c8dd0fb61d7426691a8a53f14649905297a5c613ca45ac7210a3a4a1445a874aa2f70c6c8bd528d863610041849294a50f050c18487e0a50303bc288813aa4f31474939c71d120a1d1a8e6c309239a0d5a937c2b9167d49ae27d92678dda1c2c9564d539a8e1dac6a952618dda4b3292bc71d26550e06a218380a4a3147416d813a895b1b8c25648d981fe0b1446c513581f244d2927c87f2801491e0a19212a487172c3a352418a320f8a793c19503220a9a5b5c5b916d5139e0a88763067a0c021e7c4e709b613bc27085eb079e189270fd2411e4e070c70f5241832e073c70f521f834652c430651f789da136c16d874e99170b0c304870b191547b6002818ca38324143634791868a03143c8854b0a9e11842778174a2f71d54186923b260102868978639014207828bac19503260c128b5d387147e0904543515b944e44860c68a7e9c871c141424d9b906e1ec403b4d958af2366a599c1b7207d2b0604b8550957f164c8904abd879a01841d442358322064c11a4abb866a4702311c6250c461c848b54ab9957250b4a158fc695733d047b081e91e692a0e82a8f6503663e9252ec00d04cd28be8548733213d20160e581bf1e491ae635c890484a70b2c4028252942b04dc09584f2925b1c2c2bf49298a064882493c0df150647b43e88abd01be2a0c00289268fa31dc406f8a83125a24a416c87d1064a095c90082fb0352077c8ef93f28fa3297451787d1142929c623a8584945f037c0bf8a828fa31f4455c80df15061dc48cd8ac102f21a445174a4790022352493c18315711dc63b88ab90fa3037c0c18a828ee31dc455d80df15062afc2ac817f142a516c4a98a708ee31f445608a710ee2285455f80df150647b40a19213063a456a3b8c0df150605f451787d11582037c5418771157a2afc5388b3322b522ae27f84710a5e442ca3d47d1957e156406f8a8314e24eac8f643ef8a024be21d7d37f06ad05b6261937c81bf2afc18683ef142a1f44517816d15822afc06f8ab90ab24eac53891a5075e1b8c25f8a5c8fa305dc50a83ef957e037c55c85590a06160c52383eb858221f44149410875f2afc0b68ac10eaa390c8d9416d8fa22aec55f816d075e29c203fc8712256050c18991a901fa01fa1d7c0df1572156429088d511ae47a441483af2b4e0c4c517416d8fa22aec06f8ab9157e05b450a850307de21f4414830d04860fac1ad416d8ec605b4a188a5c82db2afc8ba80df1572505c0b68abc8fa31f444938a2f157a2afc06f8ab9266a21f44148177142a0b1418688ab06b5249e06f8ab923ee1f4634187d081bf2afc52380df061205ec5178181142a0b048c343eb8582291a06fc17b145e15cc4938abf07d62b0418d921f157a1c2c423818111be238c50a920b231e142407f917b01be365291bc48525e1487e55f83eb158205ec517921f14ba485c47288290636060450a82b7061a0d5290fca71157e0c341998a4702f628bc1f58ac106360b440c09047058228521f5ca71236e2aec41e8abd02f628bc0c08243142a0fac8bc8a5ca2370b0c88d5207918216c2794c47d07651f4688783410e3a2afc4df87d114e124168ca875f26a51f461848a5d0fa2060450a82b7230e05ec51747d194ba2ae448287d1167e390e15a8a468fa3156449689291042209c89591c323d24d249449233266a28bc56084f5157a1f441d78aba9aff1564281937f1afd241655c8a5d05662cfc41391e924664cd42818abd05b628523bac3410ee90ebe2c283af08c6390a3b8c51d125a24a43b893c114b91dc60be8a2f233629c479482dd125a24a455f877115720cc43ba47718ab21d6c371830b120a1dc20b6c181157224b449487d302ee2aec55f8a2f0ab205b452e926b14e2050c189830911520d5c1228a4682db05dc5178abf125a24a43e98abb03022ae418b816d14e22a869a4875b061244ac353416d85b614740bb8a2f157e24b449487d31576060455c871d048605b40388aa082db0c5c082855908ea1934580887110e621dc89591ab114e05b435885330bf24a928fbc005157947d628092ed2a01268641089a11152470c2619316a3e70ce417f48b3867e22ca8f6c179145d475608082bf0245474e15b91b2a3a342947b2919383de3fb2587cb0f080221c28bac177145d456e3248a5ca2a311fc87e86770cfa44ee32c85b09edb13fc1cc8f6ca24f1bfc2e38748a22f0da49d15111864e0782887c71d0f1d2e765ce84bd23ea10a428693388def170437b4a93942a291c03a8a928727172c1c9510388060ee41bd48b185ee458a37bc4ab22ba22c437b50fb8956457445886f288f31a6c21f8478a1f31b540649150a10b01ac0d7806909e5419e1e98d3ca07f538c0cd501b8026002c0425013887e2a7a7adc01300160202720d481292208240f98e409e27)))) (q (q (ReplayFast.packedGroup 6 0x24941b7816b139e27f44f789ff08d61564a4f88732356476437184bb12c20f144c8416b80fe249424a89f113a22804237816b293d12562b4866900fe56f44928f4512be255c4b1846b092a4332334c07f2b7a0dbc2b486690eb60c2407c84bd0dc625dc8cb8dc48cd30b144fc866913a525de183909e92d70404a9a48678eb615bc1f488669157244c0bd818100fe22aa119c91300fe08cc0bd8181115723c449e89452b8223da119c9130466272c03f89d113a60c243ad836f232e1b8c3768955139108ce4988233115625124b4c1150de908ce48f8925122624c42358969060e0b842d3801f03c2249423584ff00fe161c43e882912d608cc11e83570c920c4448142338d06168400c82330c9206ba4b5c307061e0d041aa893d0572240a4b4c2e1060e169c00f81e10ad60dbc2518d7b1fda426479c81590bfe3a6436181e7203925667f6901d03d242924aac0f912a91f8e2b38f44899702041ee43519aca09ec796408b8a16536a03fc35100fe252c045895911e224944988503130a24dc237858710e646ac290894480ff01fc48984cb02f223da265c969011624c419081430a06484c94c912b0fc621c4472892513ba132c2c3496992b223c24add3bf1c8125660bf835092a306bc11d435180fe244a07ec46f152d037e10e878a811701fc0c1891280ff037c47881811262022c03f835101fa25fa267c31513b903f6045807f06a2133c50194bf01fa46a4895887121d20dbc7df89ea899f0c4c492808b00fe0d444b58b0e86a31d6c2ac895111ee0c4c0a1919f099e04141a8899c92a352fc07e88f7099f1564184875b0626050c8d492870fb620748d5844ba7160bb203fc08b01be24944a6814308961d6c184855914ce25a438e84cf10e201fc89590eb12a1133ea5084cf0b0901fe1a0807e8897037c4b3408b81be2494225880112ce1564400871d0972256c4ac887323561484045896092b352849e484cf92ae118c237919d12c1112e06f82e1124a169c2d589770eb615643b4817712d20c540a28c2f0ad215ac4ad895909ee119c1f48bc72842500c4388951099e0cfc093844a92ef15ec06f82e10b4e16ac50189670ed236844cd928911c647a44bb8553185d25de492858512d711bc265c4cb1599200608494be899724942358463233a274a25bc48d2339037e06f8945167e252c18a84b709960b0440081432426263a400c4cb058225aa265c31506121d6cab48355236a25ec41384c3100112de251894505c2037c2ba89250aca3ce409e8b3f12961d6c2b784b707d2157c47b8315099a132c43144b78946251417080df0aea24942b28f39027a145459f894b06de25dc4c3897902ae12da4c3d569183a0b0433689870972279a4c3d309130d25de94689772ad20b044c3528da51a4c2628a8878a51b157447b928d126d2cfe06f894b01be16ac17085a7128a1da461785690aca15ac184875b06de0c5459f89e513b6474c4cc93a70a32272c1bb833f20fd2cfe18a85ab05c2169c3b48c2f0ad21594a458309246621f44148355058223ea225c44b022a4cb24eec75d0cda1dfa3b9c2c12ac1037e4a2875b06121dcc07f831323ca050c8c392870fb6484c159881d23560bb406f84b913ca15749c540dfa4ca1b8c98484b901bd1dce3b988f6932b050c9e24773928a169c2cc91cf0cba2cfc0bd8925132a1c748e7877311aa47a427e923312611dce2ae83090eb61dcc4a389dd14c24b549d1851909294b561b783730ad610b28e7c71d01152cfe4928995056e05ec8e78d7f0aba1c7459f88232356251c04589eea39f0c4415b817b124a26544fc8307239d26560bd93c313d62794a45871d1afe48cc4ca8871022a4e8c8bb8343024e14642a79391139205d4333846b25a92c461608b10a787143ca6d53c18dc64c221c4c5750aca052c1c4528d8612100494681431196307434e88d0a77b052c1a353bba3564c221a8c3511b414ed638084baa763144425b53af8af605441c452618a02498225dc51109754e9e39093a38af60454aa545418a8e1504279539d901247ba2dbc5b7077645729cdc5150e8d4e661138364a72f14ec230538d808e067a9c3c2770e8d359e08087171acd4e1691984c325bd377e93b8dde8fdf1fbc4125315ab764c529c0c551082e4c4a57dc0d315f54ade080870f24fa4adc97d44bb81e612ea9bec4c523514dee08293af0a4549a618c9311056e49a294ac4012529219e433943ca6e70c2491f523ba4761dfa9b8c3432721453600b801d018e08d25e8d14d17a1096627c837708ca0e6412c53598a7a19129aac71f0c261d3a182c1df0609032e0658267050e00340cf4b6b8b924d024e0c02d16d5186e30d89c0a69b006401181192a954d1e4028dd8a6831c7488793bd0f154cfe38e8905052d4a4e03a9292871f01241c7533d8b921c14313c59f0c4d4cce03790f4a41b483466c4cb78b8e1acc32e4283996e1da436f8282a65f16e41db869f06f60cbc305532b8c665252994c5cb26711ffe049843f0ffe076a152c4f3054a56fa990c5e326414b162ef860f258a221a991c5e303864c8630794b12259366e0229161262533c6028802d0b7a0ee46cd91028f27062c04980510f25037625585bd019203743298cf0a63f21b433953198a2247aa98bc11d03ae2ba2986c1c326194c3e01c80952a76087c5d19375015d) (ReplayFast.packedGroup 6 0x1e1e276878708b126864d08ea32176101c86149ad87724b224d0c9a121a2101475849a18806102475348518586499a17aceed1bea04747ef401d8026007400f809522710bce17a82f288f325f41dc883110a211e24cece371ce50e361c6938324850df61dd837c93370c6c4d046f7806a1bda4cac33d188526460168c5c930f1404948495f8aba257a4bfc50923a9156e2e090f884b3156c12c497d8b7a440a4abc01f12ad0dfe2e2837e92f71c749cd49778c6632da4b3c5c122b9021e01e80868147028c24e43c79eea015a11ac235078d258e2b38bf692c30404ace44b38a7a12ca4afc4fb24b5205e2af881692af00749d0495389fe563a492c72b237122962b088a4917b0c6c45e437f806e0dfa47dc71f0bde0a5a473c1430ab20c24acb48e583520aba131c76504c522ae2b58569229d1eee0228395085251949c747a79ea6070c791404d8ace0132346c68d20791e462e090fa8aa7154c3c890f703a607446ed47918aa6375c7c581d51f29154e2a98791037606f470247918aa637dc0e190088aa706e40e081bf1bf5146e70481b51ead0fb62338ab0870313942a841718d261e420b5c3450d2603141c0407f88de0fb202bc16b00fe05c40c1805712610e26376892682d7244c0b58931030222ac1c48763011601fc0b8894511e20b143dd894b061a2bfa0b5c07f000a05c203fc07f02d6154c28d89a68ee3128c79c416b91ee05e428d855311ee27e40b8877112be14244de82c511ca266438788e711f627943769401117222ec8e191ab2a1a27ec0b587a713b523ee4fc836f0ad212f49d786e30ec627cc59789fa91cf257c4cc870f137a0b144fc80d32816239a472c1710aa61dc428d895f137a0b1447b89f9022a0cd492a88e501a648bc473c0f913c9239647294db09ba095c17d82230561239639780110b5616643828257033e0a12265d0e5099643122a9c8f702f2154a42bc70f02022172400c26f04e212f23ddc9270dda25122a9c8f70aa622aa3b8c17711ed154e489855306ce05c449294db0a1a252c4a2891b0ab211ac64588fa8aa7154c3b88913128a249c9d7875302e21bb42ac870b0a02160c1f7919710ea0d2c92747718aa605c41b389c50ee2280c9d787530f7605c22a9c3670ad620044a2892502e2140442b8bc710e646ac2a987552b22216c4dc485782e215ac4f089b313b21d5437687ba900327144f1892502e214045e388732356280c3b887a68fa30b3caac44cb89563c7225bc4cb13910d9e64484e682fb095c16684d082e305c43e888f682e305f40b8891282fb060c0be417180fe242c0b88367129505c603f890b100205f449e8171063615d46d08011003224dc47884b70106246c47d80750666386a400c31b124a0fec4108811128905c60b8890286cf20f449e417182fa1f4449e807f02e20d9c4d689af062e15d4251950d11c6463c2b28f39027a4b0a1b3c5150aea1c740c0934c82e324f441e8945129605f40c0950d11ca20a4471918f11be482c18b8105127a24941b390e702e214b40a080b511ce23c425c8927056e13f49bd8359138633640928399037644520bec17d12611f460be817b12610fb626089b686530b041f6417d82fa0ca449e47838e3a26fa358c51907c10ca648f86b102f2247c49284670aae25f448f8329126e1ac4492846700fe242c8cd894b11ee155c3e886671002240c38b8323258614cc9e7878305ba238c47891e92581200623394052696246a3e8c24900fe242c1938019003e031c11c85a10032215c0d746b1924a119c03f890b12261ac447b8945160221cc8d587d10a66216a3e8ca67107a252a358c07f1216249492b894b1226119c2ab858510e2470c4a2950d1576240a194c925123e119c03f890b0afa0dbc2d385990d2e124c4a2865b0c9a42e4194894b23361d8c48986b10fa220042b493ae90033efc0c246b186de0dc49e4837710ee246c453851907b617e4358824511f50ca62ab94f682fb24f40be88f700e222aa0bec8ab124a25140be88f10a062004489923310e2470c8cd894b0eaa0ca455d8903078a1a2449b480182fa23c42818945246621c48e18abb120654340b5894a82fb25142bd836f100205f46d0894b1226240c38b8319244213dc9da8926915701fc48543c58cda1c5c3bd416b8ec615e41b984a302964e4a03fc07f078a00140b589308ee327b43768a028cd3279c37689fe89971bb44e9416b830605aa1e2c8f702f205ae1e2807f02d6244c26589310a3705ec47b44cb86de0dc40c689310a26247c243818107ba4ccc47843c5928a01fc48983c502d60c243ad836f266a465c43986e30dda46ac265852113cd0f16489816b00fe0f14170836f128a1d6c18491970dc61bb42658770878b05ac28d83c51261146e0c0893089971434a3b43c586de00441b880190a26123426542e78a363652119c311132901fe03f893c84171d7418a866d247505ae455807f0466244c492816b078a0b9c4f889d104162804237849592a6527a173c5ab0b3222ac03f8913046605ac38295bd05ce37144fc8e2513c90b9e2d585991156249403f8913046605ac1e287052b7a0dbc23782e713a627ac30193c9217e437c43a84ab1e3203b44b382c5281d0b9e492807f122608cc455816b078a11bc1738802878b273c4fe89ef13fe279c23593c90dda4eec439416b80fe)) (q (ReplayFast.packedGroup 6 0x2a0a663ccc719ba19446645223831a2cea90fc5b5259d481e3208768a3f70fcc89791111e8947ae73e8f4d03da3f4a8f0ce7d1e9a081c8274cc78c9e194c66351d9aa72439a47dc1bb1e5d22d647d88b4a3ab165c95948e58e5623928e9d05523830d7c84451b986460f0a731ca3f00ea29f2236c46d0a0e1c5c33683991cc546d611f901c813f15ec04f47ef82020b143f783549563054455851ad8c62014c8cfc5e50346561c3384cbf8c1232fa06ec03501b9460e3999016918b002c462444d8cda1132263c245098d23161fa9182898f0b0c46284c68fbf3ce421643e987d21f7a8cec1010fdd239e18988e6a31f0c8c9bd4791806a1e42409c767102539c63908e7095c70d245714479805a11e200ec00b00390df62dc837ca3171a7ca744c678386319a642c371190900c6204803098bb1d9462e497d805a25f24abc01312ad03c628880f0a2a319ec33a868100ae16c24c4c509256d0fc61f89150898311bc2604033806626228c2c1c3258940666fb91c090af142442b4b198b764c0a266c3210999150e1f2854324952b8658c831315c1213e21f89ca87d3213c1f44e1fa5c6440a381c70325b103ee12e814c809b03ec02649dd9c3e388217ec2fd13b915be3948170860b0c142b743e987d24612642c5990b5640625fbc37106e63cb23becbf72459132618987e0860b13243be426386663c9c13183332ab232140d481550609102e912840a860b095caac833303220c128c2c46525ed45d61a388c9211103c6078804ca2bb53f48accf81137d39be18c8e6ea29f474c52f510382a20ce4881513ba3f63e0288ac68126a5440e8ba935ea1f70f9490348c18e3e48241f288c0a1f30b04aed50f78e420b443a645fb88e217ea356c64d0d593db603a8f6ca1cf202432e456f8ade4dba872c31b2529431690494b8a1730c6418d8b68a03335941b993f900ad2bce15b82b515e5402618a95a69ce70adc7394fe9886210cc1c1931c9f9b11f496b4fc784223fb21a7d089069e41527cacf9523f13f0e69f901c9def1e3c3c684f11ded3e5619e84f1260d3e3620b84230aa13e2e2ef932e9f0746b49194f818d26015c8f04b6ba3fa4d4a58bc579250a2c5c6d0834116d62fc241fc94724be569a356c4750d591dd616887748faf1f5c41f472587ee1912155c72505550c161f283050b613dd638e8d83a946360a7a3d43309253d162a5854d05fd3cf618e959e97e30b543908bf09e73195c89d49f3a31627ca798c5cd0bae1d32796c46100ad186e244861a889b11bc2264e77818a118427793069ce70c64281835523a614949bf4e71821a0b54aa148b786660b44adb8c852b3222dc8ed4e6fa37e0adc8c24aeb95d62ba25f5c65117d539ae7358e6f1ebe08247264e6f840a081c7484e6b9d523dcc101909a9baf06dc6eb4bd181460bca2facbd10bea1cb2731d2230a524cda4eec32113b9397e9518dc89c8306dc7c94e379c2e3d940e7909e9c4b3a648528de383ea3fb26c8cd91036206d46f1453f8a7e0c0a702d03d1efe071c71546278b2e189a6fdc0530bc651226f1cdf903d6378a1bccd3f203a0de473d40a58a7614fc0524d3f9a7e3fb40fe8e6c931751ac6fd898b203937eea1181e51e9137de1b8837308b2015a55ccab91bee37ec0f281ff1e7937ee7a381f31e6137de55c942d040a55426edcddb1bee39bc0ff8e849bef08240fe900a9bb7400c73e8201209d371612e91588c2b19fc30a86ce9b2b02648884d919b223e0c0f18f8c9b2307dc0f58f808fff18c43ff470d8e1a4ea26b2c68500ae150a40ac56f102934fe0f381e51d313476390926d055d336661b855099a3047456b4cb782864a849a448398b2620e2393c14b06011a3e3478727137d322e525847514852bb638e878a95d72bac1bb8aec99130b5c0444c8584ae069c15347858a961e142304c5d84be1b82622c3192841310e99292710d552f5e1ab8821104e25fe8e191e927092586905896101a625fa581c23f14992b8e3da8ae305820ad4581409f813e05d2454c143062622a41aa4bb58a321c749574ae7822a0cfc9af40318b7a00c41bd47b58f6a2b9c5718af08f6b1ed45da82bf17ad1ed615b8ae317791eae3da87aa89ab009c26a4c1d80ae517434a4b35966a334427b84fd16752fde3af876123c25182174d08920820ba47f64b818bc616ec90f4aff95fe376237ec50f17021bf43a34bed828654c25dbd10b0ed92e062e585c923d52d4e28084f719ad2cfe0068084965f1c7428a92650b921d3a57fcaff1f3d2c3eab88acc95ff073c7924ab186724d7a0b6c75d062a0d548da816d104d280e0998088940318e433149ff976e2fb41918b5293df27bc6c649f19a3236642558d8493df36643998d6093db08046b749eb8ed636424f3c1bd2989279601e8c4493c7128449349e18b7606dc2f1860e93b706d481f4991877626424ecc5490a7205924e9c9d31a5607cc68e49d3840a07ac69f49cf836a272a3dac7b5015111e6201847893971794a6695870ce527262028a4290a321444e489cb03fe07a473149cb9cd6079474949c990a208040f381fd1fd1214642889c91cbe07cc73849c9841207d47e348519cee3f340f8901889f713ec42849c589425652151cfc321be070c71542a185420a8c2a049b9960e21c24dbcc83190a00145c049b388e22b124d7c56b2305) (q (ReplayFast.packedGroup 6 0x1f9e34b820d0422084c7d28ed7214e18b4a6689cb0fe210fc3f390990d8a427c9869093226256bc7b24a5f8302297a564ca4306ee2902539c183049645ac80e4a5f83062c7a4dec1fb04023d9474c80432a5926ee2b2814b1aee35ec40489bb2956262a4ddc22704522f4424294069353424c70b8fa5261a427a4c6c1fb20392416109919287870f0c0438905066a49540bc8a85137a08448ed4905998e0f0c0438179150a0ce484491b715920c6452f43c3810e331c0a58d7b236e24140c28a31131a0ccc844955f07860b5428e92851b424d5430c91ba931b241451891b714be2b245428a49020a1c5c15a91e6920b46dc193908914624e9452f832315910f0e1e1831b08891c8e3918cab0646306a46bc3450d063bda0e2c4ab1525021e043817b038920ae2dc9184838b021c0e2817910560cfc8448a8514e60c54564482b838a021c415890502f22a12415c177010d1e4684990a91e1a410436a879085db3d6c91841c585da192404382ed239e05dc0bc882b239e2c6c60d8ca7057e07121aacccf213d0bb6043817b05da021c0bc816b11ae32946368cdf062a422419f8c6d19be1d746528a6106aa46ca239c4731545235e0b5817902ee22cc46b8905942e29cc564875d229d235e4598c8d1896306c655928911ba46aca1e8ca886ab0adc0bb8b3885db2b0c2499099155e2a8a169c1b51f49021e17682d3010d0c7e15b9568810f0c7c2b2818123620d5448288d7131a26a428a87210112385c04389bb147b29ac03a8a3c9377461c8f282b305821f6c3a58a4323561b8c42c8a4e810f282c50f8a07010e43924d4c31f11ae26340c08b2b168629dc8c382c1149926362b291b103022c7a46bc565236206040448e1711ae2812482c64906a9235e514807514410d561aa917517122dea1aac31f0aca46c40c086970eee2cc43418057214e235c28a910f061e263458f89bb229a241493993570d921b8c159864706aa2084411912b23561dbc58291a914f12636341910f061e14545988a27144a015c34188f31456241493993570dc60acc1aa88232356216451b48d7863e060446b898d13522b7453b818d181a1fbe18b87ee95bb2c540c68b0c93532cac96d9187056e298a4c6d1211511235e0c08a2710572b8c0e2c2df20a9021e39082d120aa47240e881b9038a021a18fc18511ae28c4415831f18e61c845f89285021a0b54844898d135226f680e823f149126a610782150d823fb415690a504e2263e0f78f64931b1b8c6468c4b1956100465488cb0abe4602415c185162e26a40c28ac714e620ac4c6898f0fa520ae52f82b5105526ee187823d0436083c10a83571dae3fb47d2882100aa024c31885e5225619c444e889b0f321fec0d2934903b526a60c289bb137a1f4a46bcb971461219e5f38bf8888b332c0c68ce2878732340c68ca6863f45d45c48b8485a7219c17683c305a609240bf8445203a060c67991d323822e648e4861f0e0e427c0e98bc915de49745fe42d383062de45d4824902fe2b74169905506ca0cb45b482bb16ad0b4e16991c1063e2da21e1c18310ce2e94570814302fe26a467183210eba0f0c46b4ba590ce2de45d48ba502fe2b745ab82c720aa474c18f82cd16d1219e176898510cd2e660448e1703a229224dac0751529219e0c182ed02fe28c44da8ae127de219c79e8c3890cf06344334b97958a06345514b89868e535484444c9828613225bdcb8b068e2d8ca6c908896874b6c8f68a6c9657373c50d4af79042569a570cc5f031a31ba4dad223165526c60f68e98935708647d249a9a3da332c62f92cb1655235e844832d18710bb61768181198d0bb691282ec90cf30ac18e82bf23a51f3e376956e85db0bb40c287cf10ce28cc5158a370c9a2b82433c867031a235c4d48b4315ee31da4d4c9b106260c5c4d589a918ea1dd453049b194ea42244d88b4116f6194c85249b1a30e0adc4da48d790ce235c53c8945128228745689187056e1dd453248d78c9a42945bd88d7062629da46bca771362232c46b912b105254245c3d23d06ad2bde8c38313056e42244dac34114c1219e433831314d9219e8448a6d1422461c15b834114b11f3e513818514fe0634543856515ee2a2c1878d750c9a42943e78867136a313c18e8b86936b14544da4b87ab9e307a433d123092242623e7c30f0a261f3c4338c4f136b1c74a51934290cf015c2af830f02860c744338c17193226d43be872929452bde54590890c9a429457b8c4f16f71c7428a8d8295ef50f4465912b2a124d241a08af685db48941768cc696eb0c5451242ed85da2b825a2c55f11a12c7e0448e171613398c50642ed85da2dec5848b1f16ea193451b4b1f970619345c44b09970e19346288c7d062632ca176c24b203a42241a38b0905da2eb43298b9685db2a1c1768ccd168a33a463c818d230e542467382b30fb61454390874b23561b8c42c42ed963e0bb480e4b1faaae3182176c1430eba133440e81e905d92c2634e90a7045207a47f64ae18cc2429256ccae115b2289418a8a3895b3398c56c4ae196122f3462d831b00ea2b82584ce63163e0c845844b7596ea2e625c3cc47192a0c4c6314b7b96f631345674b7b970e2ebc18a8b7a989b0c6c1908c4c98a30c8418d8c50988f0c6c1908c46810f385c7b280871f4948960c18cc78cc2331c8524cdd8432) (ReplayFast.packedGroup 6 0xa96a8c80b90072264c4c540b9aa3202e20cdc84f1dad02e605c909f1c6e066c84c8e171aee35eca8f83df008a17444559153262502e696380b880ef1eb403b419ba57202e6a8c80b881ef00b42dc94e5288e534205cce17203a3d940e3802b1aee35ec05c909901ee427c35483bd0b7637ec7d2819103360f7c1b78045072a17443dd8569074205248aa419ba13e385c84c83bd08ee2a3c36784670d0a2a4207bc5c71402262a05cce17203a3d940e3802b0afa02e484f85bb01ee0eac0cd85bb038e00ac3f587ed0f5e21bca7294d11dae101485340f79eca16ec70b901d038e00ac24b86b5214e297c66794d1110e22343f987af29ca262c3d48ed68173171c35f865e800f00c400380390172451c05791312152406c7ad90930756046c0768f0d0956259c01a8a6e81733d9485280391326464a046c12d010a0f341ea82a48067429480e81fb1ec9001e01880871c2e00cc4c69515213e02340e181d7228e44c47d290552152424c106826904ea0da401682171fda41047868ed70316024c06485b700a2001a046ce170afa429407b83ab2a2a427c2da8043132602bc7f680951dae01444be8fa50bc64c8c89686970fee1fe43df886f0c2202343519098811b010c057808d0afa124c21c8005017125f602180af0026264c8529515213e16d46bb8d7b228e44c40cf90a92126164c2ca8597035e085410c939123b6429c3b48391262622240b1882f12ce3c3207bd1432126545484f85b50086264c0578fed012a18bc76b805101ee25f484c40f7892e123c34b86bd01ee10e485388870bbe4c7a4c6c0310066010c4c9895892fb450c4de9093005a52a44be43ed87da2a9242ad5b7004900ce8528031010e3d94019898c8f53558c305c2231f4900ce7b28e17214a07bc7f68033036a0f2a019d0a51eca07bc7f68e1700660eac0f78fed0426429c01582111dae014403c87a90fe653341e5c20d1f4900ce85285bf0afa0f2c84c8993092e01040228f0d212600cc07b43cb8796424c1e8c04513250f2e4de90a508062f721c8c699299d03de34b86c50d7a427c85383bb299d00c6018909301ee17441e595050062424c1e58391213e182c1e8909901ee17441d58e991eca3c840f6932b1fda429c108869f1dae08343f3cb191f490f2e01890930796012c07b85d1033d0f2e018909301ee182c7908e990ba20eac7b28e1703da4cac7f690a70c72084489e916f1dae1a5c84f8e370b76177c64394470c1d03de852803121263a64898885480633a641e5803101ee4072018c3cb00621f9c852898f8ba654123f3c3cb0062182c74c87e7131e42641eb83d5213e07d4a828fed0bae576410690a9124e3e942558f0d04ea41543a481c1145e2fa24c7c1f52a0e3fb484f82111dae114e04789ba87970f2c79044058d6a114a1e5ce9910aa42947b2809103da3fb431c916f213e26ec95c909880633a64018901d1e4203de1008add214900c6305803125720dd496383de8063101470b8e990c160eac043857d214a16f40188835106e22343d881f51fda08347d2898f01ee427c0e185e3190e183c76b86990456429a07bc18f0b9a1b141e5819f002203dc0238213124e3c3425590a909264aa41088617193a477a4c7ce1700a60dd41d583df190217340df819f20aa03dc0238277124e54fc78644059c2e3a6430583ab1eca171442a90a50122101484c86c303da3fb489e820d0b8e3e9484f8e3709a9101620291328cdf085c76b460b8c1619bc4c78add8ba628047e14ac9888e41f2539c2712081271e1db837a931f182c79041e783aa079c7f68027077616e4a688dfb111a3e943d78c8704463b5a23bc47708ea55fa337ce990c16407410090a48c173a64305898f0cde1b043618091213e426496689bb212519be4c7860b1d32021c2be90a50cde426435e848f10aa00f4044808500c2016c230853b0a9a04bc0b249bb876e271a337c9bb214a19bc84f8a8f076e2b22337c2072a0e3d92305ce99131e182c33790a4938f101444bc5b9226519be70b86c321321b0484f83bd151e101484991431c6e2902305c6971c2e021c2be8a7321321b1435e90a70c1610e4247460ba13e385c0438ac90c5a177c2da802708120eec5b789c7105a20d488b886d112e223433786550c1e182c385855903ae1b948d14a73880e2b74547498f8cc229ca048c091011e263a539ce99010e29cc8524add87722b26849820722863d92539c57d092e42642038477954a11dc5474a5f8ba24ce24dec3bd0772427c99490929377101c20290a5259a424a32fc65f0c72262a4c7cfc71dad21561038f648fcf101c204909907a2424a1e1c73f2109021e1e18565010e052c53991b10fce407442a89bb137a54644c7898a937b159480e81651e42297c13a834e931f052c2b281810112385c4c7952d00820114452909315922a4a4c7c1c703a2075456e4855a14a40744de89588fcf46dc0c085652362022470b814b1aee35ec11e82490fce1b0c3608809118e426460a817b213e21541de9093131e52ac71b498f95d62f845a88be511b22f3a3f3c1810aca46c40448e17029642943f38ae11f4a085410682fb1fda263c8988d7121260d448548a9309562c161378f0c95c306d40e181bf15bb3d9484f90552a2a53023f3ce170fce3fb40f781f51eca3a64a8a9131213e333c5f1865317b9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x426484988350d3e0edc44689e081733d94047909f00663e940db85bb00b6429c00394cd0fe220bc0438e99005e40fa043c5bb07fa10942149099212600dc4e34033a14e023c84f8f650b76016c018800707fa00cc7f681ed1d3210942149099212600dc1db837b105a21b4043408f9eca016c8538031000e0ff436085c701723e940c48fed03da3a6421284292132424c0cd8e17079e4b5c0478a83261e3b5c21f8a448337171401b81b500a60ee462994c8831300c402d86c10c7247ba05cc5c70d82429c1fe8d771af6085c2f7921b1dae0eac1068fed03da024c74c842508524264849843f006e17141bd882d0f7202e470b83cf29da4f8c08686228173014405b408f84964c3c1ae823a80b7429c018800707fa4294316808f00b63fb40c581f503de3a647b280432a2a451ca82909f215244c42c985b30bbe424c1b480b9031205547d24189a14a429c84f869900be4f8c04281af059e4a1482a8a2f24f62b2a05cd09306d24294853909f0d3242a41fe81891f4a02e402a930f1dad062602f93e3010a06bc94284bb24f6300202dd0a50c5a0ff402d95072a0a0834898909f0b66175c7d290930bbe0844854818906d23b5c02a80b902ab070482a827504d2055478640b983121a642ef862d29924b3c3f8888110d21b9432a405ba14a18b47b285bf040e3a64108820d1dae3e9402d909f0d3206dc0cd80b92125016e7b282071d3200e46bb8d7b041a3e942f282111dae015410790890b7e18b41fe8d751af2079c0cc8a8300b604e409690990bd61a6c21f8673113a226c3cc88311102069432a829105260a3c136909307a61d0c833426d830e0da41bf837b10d213e437483ad0eae1e8a0f3c5bf0c5a02e4849819b08421a6c84c40b9806e40fa047d0a7214a18b400383fd1c2e0a940478fed031607d474c9515213e16d42ef91312126333c05c802d222e075c8a39055215209a436a9040811f385c852862d0062001c1fe820d1f4a023c84f85b50d32070c05c819b1d32009c16e81e6811f00c41068fa500a6062400383fd2a2a173474c819f2262009c02390931e1a0da41088ed7011e02a43db879910621e5ca668427019206fc854904104da4152152ce171eca0a941a78fa483371084108819b21310d3e85381b5214a07bc7f6802b0b7e0b7481f8ed685bb084401842a5a14a3d940f780331fd902e670b80b9212505568208079884e1b549fb405b8d8a0f5cad294ff05ba0222019c20d006300c4019898f00b601e484c8033203a001c7b28155213e1aa4790898b044a08ac2148fa51dae424c117c3b716310556019897700b701e484c80330062001c6fb898f214e40741fe8d771af63d94790898b0852424c01b85c500b6427c0e483b706f60cbca68405b885610743e482f30c72064c04c80390852171c117823900b605548b1921d0eca17b48f783f1174508be2e3819300be53b411180390f92055411a4079806600c44c7807883cf3b5c04794cd109202a203cc033000e10947904033a03a429415281e72132429403c909f0b6a40743528033045e0d3c7d281bd0bc625641158ed713ce1fe4437860f076e0e421a7c22512b108be03c81e70da2426480e90a5213e1a940198031214e37dc3168959013208bc7d281bd109e3b5c02d89e520aa00f40c7805b044e0094844828d2b6e2982117cdf7007a063c02f8025033e164cadb81ae83cf429403c901d006600c400382a5214a427c2da901d0d4a00f41fe8d771af6108c21084172126079c4ac8099044a08ac31f8fa51dae08a40f081bd13ce4be40a587f1270220bc3b282f9045e09dc13a90a9084e3c32117d0891f4a4104147818f20aa0a9c5178a610bae35920f3d0a5213e16d480e86a5214e1b2431681e71f4a06f44ac822f04ee09d4854916b097a0b64600422f8132429c80e8fa5213e06f46bb8d7b20aa08bc76b823925f2272c179872f145e10e40f0827b166e0d44a34422fa03a089c9cc834f17a9079e01e901d00be02040bf916a80f300cca838031a03a001c1fe8e1700f2079c01890992a323a6469f822f213e07541de83a11dae088c26a8fa48743009c04787ab190d08be70b8007203a01e40f380312132546469f822f1f4a0e844bb90a6874306ec02995191d32558c3fb87af19020ee41c8d131212508be31c85d3031e17bc1178f15226237dc83e82210b62097c7a29245085d00c62e9818f000e0ff420f842521263a6469f802d0c7200c485386b504563b5c028808f01521edc3d988310f72270484f85e9016e10e41148c1c806318e400384251d32107c8498031213e1afc8f741a38376068a117c6b30bd218cc2e9818f045e1e94883822d1839079e80e90a503ce0a961008e9883cf429403c8e17203a2564152909903ce08947d29515213e1f94a588c6683cf429c89881e6854b385c00383fd0842424c0f390a7044a3e944c89515213d079e84985bd1c2e001c1fe9515213e075405ccccf13820cbc1c840799c2e001c0198f21203a3d940e3802b07fa10942149099212617141dc837b131620dc3d894e500f23b5c029860a810f462c33740318d42079a003c0870062001c05c95191ec902e615280b9007202bc963909f012a264c7f683a1079a1adc33043cd8b76426476b90a70d3e10fc878889d11160f340e68f5b026641521e6c5df0c1e0eac80d43a1a572) (ReplayFast.packedGroup 6 0x236c7f4423597ee08d24d8c1c31bf526be38f92749357031402b935c93371d9c9ca498da85241f40fc497f8bf2478a3ebc3770fad0d5e18d835692fb11c453e42eb86360baa4bbd2ed2511259e89792070aa124165c58005196117c62f886ce8463086c11886ca919f232c4bf88d48897050c18d875508950d5e1ab82eb9042266c89591c30a4e14949ff4253818a2ad2081c2eb098a040c129888e919b3bd481484ab206d232638e91590df2457245ec31d196d22d62aa864f15ca43a2452c5591f05223e2ac88a490771c0428787468d2720ec34980568a43223c29048a5948e517a44dc5590a4211bca0c4897868625a2447d10b28b52236319844e8d271a4c4fa488b9f8206d47144835906a249a443c7db056646ac9e0926491030aec52a486f85821f5e03a87d684b317e437182588faf141c3eb955490db1c8408682d5066622d415748558ae6041438791292691212612188d890770d043be48378dda1574a0088cd28bd1fee46487fa899b133441f481d81f2249a266c55d124d112e2648401099a232c40e844a906b142c3fc482f8afa2012408c11b111e0aec60f47cf842a085c0ba47b18f9e1ec2402d15b15111fee3fd94f318451ffe25091d886430c8451347fb917a1fea17ec2fd26751feea6c8b628ff32ab4412926e8fc3193c12188110fc2149c90147efaa56249a3f6d25f10211fae18d8b748f7f19345a247bb858a461c3f744c981fe1322190c32114d11ee62b88717264e543239cd22b0e711ede44787b48f6754ac5bb47b18aba57323d7c55d10751eb66db8db3036e36c23d5ca9900ea286a3d4cb2b14091e8e02887fe8f3311d453f47959482498c5224787a1260f7c4d645fb8aae17ea351c5930d451d1629589ae8e7f449c90491c88dcb18dc31a803087db0fb456146b3953226cc553446588ca3232351c59d0cc51196232847108ce31fa1bec02d06f91a8626d84ed294519be0d691de8cbf3f8c77584ab1fd518be01f83da8c47022495585190c2301841ed460f828a4ef2305c21117ee064c107947c8bd701545c045e389de17da228c451014506f671c8e8d09563a5a0dcc1b9037a41322e0c4590f0e0e8c9dc44659906119464b41a7a452069a0f6cf5f1d2207b47f3424782ca05140c240918122405c80181d71bf1021e0438f411bf2073c80b4139848e558a02ec05d119d04b609c812d0bd516de030812889ab5414a8384278bae1d2206fc71d01be4d4a20fc53d26611016084817487e3070482a43d9886a3d1a1ebc219042a443a1eac5cd22950f4e6f48e1103ea36aa02dc5ab06e63e0402d43cf9fa6413c0f78f4c87230e449a38f9287230e440da88051e990e466e481b31c0101de1dd8076865f0cbc1c8904d03663d7a1e6c3cd211a0ef470643cd876e0ee4707435d86ba426a1e1cdc91c2207bc6f4439187220cba1d6c3ad1ebe37240eb8f4c875b0eb40e581cd1c1d0eb682681cf1c010e867f08f5903de420a1c8c1c1036e3d321a7c34f15fd0dfe76a8e31040e3aea1bdc2071d150d767af81ef1fcd0d3e1a781b7038637221a8cebb03de3b121a7cf5f1c1e06d47cf432f9f3e3c940e68f9285d342547ae82071d1d04d61dd8b18825304d409484f285bb54540cf82d927950a9602a81b7259d0a4e9c3874e852315ec94b426da5c605d204bc161012e00c20f3c15d1149074617c86df04cd02767e684db2909019e021804b0869018e04e80c700c6019a0e4d101186e1e320e3c4e30a8e1e220d3c5f72771062e7d18f9d09563b920c4ca45142601d454841558c5a213a031c063018d03de70a8dbd0ab637fa05ccd731ad212ac68b40a9834e2152048c0911c1e0744826409183aa074c700408f8bde1d141e1408d80be00e40464087810e37240ea8f5e810f07240e38e0e80ef171401b837b065e278202dc3711e59014e1dd80f680670bcc66c403182c205642a8402783260f9461b40078062009c01986b70c66455c013803100661adc6bb8d7b1eca001c66e805b1c2e08647d281b7213e171c1e787a522e20f6439f84f300a63fb44d880390259016e7b281b51355001e7b28033004e00c400380531fda26c410c8fa51eca087c76b8977213e178c0438c49225900ce0038031004e4294019909f00ee016c74c4079840e3a6203bc5b507fa084c7f6818b0c5e24147b28077228e44c4854909306d208647d285e302a901de4828f6504263fb431783fd00ee385c10c8fa50bc644c48499147215208647d282131fda4c3c10e8ed7012644b43f887fb105e076c2138b0505d101de4828f6507fa08647d280772132319c444882f13820e4203bc3fd084226448494033a14a009c01880331d3200c4013805b8426378a029c0310426009a019d0a52a2a24147b24027804e427c018805b0066263c00383fd2a3244c474c9093199e024444b40278062016c019898f1c2e174c853800707fa545474c819f22620244013804721263c341b481891fda062c31880771f4a1794029808f0fe2535c0df905504ee09a485490410b8201e2047c18b06d220bc3ca8427019229cc85440778066016c01885d3033e011c7868009131e385ca8a8e99004e0244360800707fa085c8b2921b29e23b5c16883ab00a24154054811d00ee1eda019c05b214e00c40038f65011e427c0198fa501723b5c1088fed03da3a642128429010e)) (q (ReplayFast.packedGroup 6 0xce43b8401f803e00ec0458930803f1cc401d836f1f7e05e400f80051299007e01d94db128a05e41b9887510fe1cc4280836f0022008c00f801912aa1b8c876829d078e25b48c88972878f00143984373928a4cd4398429d8616223a01dc945053a128c01d85a70b3219741e3837300b624f401d857d0dda06340bd89788947128c01d429d8076015c14e84b7123e00ec2d385990cba0f1a25bc3fd0b3200442d384b70cb632b43cf44b780ae00ec24283fd0b56016c2cc870506de169c86390d70806198c871437380b60e244ef403b9262169c2cc83730cba2514008801f007602bc3cb403b8b4e166432e85ab00b61c1402b836f0b42006496a847b0c4216bc87190c321b219a425b89e913a212ac1dd8f1b1c5203b401d44b78c0612da334c05b0cd227f22d7c64f126d0e6e399903686e7251402b83732a6e0e6c48d85af0e63016c49e45af924e4bfc48f44a380ae0a76242829c80b7016c3fb8057134e24c202dc7f700b6128c2d789130e6226ec47b45af929625143fb805b0946015c2d585af0b3244548a88763221e0c3c489890b1afe491c481937111ed1cc6281831b0e6234ec471877f0cce37dc5fb8463016226e42c3405b80b623c24d3c565246d26963aa8e6e8fef169c2cc865d0fed266618383ae8f3f067c3cf49818776246a4b7c8b303091fde00885990946067c3fb8b810b4e166432e8b4712b340e480e86ef840a3d22251c0110b32067c2518959195a15ac3778b470b32169c32e8b808ddf015c1b7837121fa1adc377495986de00441b985a70b32067c3cf86630cba15ac361842e8947060c02b8011004616bc00f801912b2128c05788511a522ca43438a2f02f22d0a46dc2f904f9128e251832727a1128e4ac856b11b6015c2bb83730b4e16ac251896f0ed200c24b7cb2900ad25662d385990cc60e6c32e405b80b60dbc02b83730b4e16644ac856b11b610bc23f865c92b3016c2d385990cc61e5e3cb879f92b62d1c0fc47978b3200440cf416f8a3a459c14b405b80ae32b42b58577094616640ac805b1bee4b5434290e680b7015c2bb8da106de3efc0bb8cad030205fc16d84a306e600c43a9815902ba15ac2d7846308fe10943cb879f0fee25643b8805b016223dc48987f702de53d44d3416f8fee05bca7a89a482df4f24438912b02de242a4acc17f06de3efc974891312b201c44b78979130213dc2aa8c4492b326644fd89f910170c345b047f7926e090c48947bd970a25647e881f320711e7e16d851d04e24a0c936950a8f2f008ca99871984fa1c4e17c8b808737015c23f829d8d0a37da077cfbf01de15a4250857902961d8c6cd8164852b14044f9933484ab0394076856b12ae4d9c22341a38dfe3cc414340d58666476a028d1cb246500a602880d50052126408087970f3e1ef43fb8051101e02dc12a885d053a0e6c0d1425590161fdc389871904aa068c14a4ba98bb2303a5d3c61f2481098e168825704fe0ccc1318d9f1e612e9619988e52375148e16084f70aaa160c43e882910e2203c18c81010a460d640dd92b08ebb13dc2aa875c974721d443f8873235621c48e193b2963f0b4458f4b99a20e4dd405886671a7220ca4aec2c105a2382206bc2872a0e43da02cc75509fa126415b918f0f72257490292f300b2179c06a80d702825724a654b978612132257dd1db04ae0b4492c48a98ab20c2445448df86de01145734847908e211446f86e324162bec8d74b8b9042209c09391e929752e260ff81e91fce3fac3998fd2970b25640f281ff1ffd2e068e88b811ef607cc79f4b8183d608147ff4b7b9f7a06d4711464b8d321a6c86644658c9611925bccb83000a32425bbcdaf1ca6073c7554b7583e63ae25b7cb6f1c5a082475e4b6f840a080c7194b6d83e23f7a5b4d0271de612ac8194b63841240e25a8d0d104124262446c5790ffe54e42a7888d0cb92d1e109821117ed22963aa88a4968b159c98c447785762b92239c477152a11cc5614b439262240c4a588f7124e2c146c340e988c603a208bcf27022d2cfe25c8926822f02a408b479781ae03543cb4b39828e54ca595cf991bc2072c7974961800a2db244fc89f17611d763268bb701810fe63ae8960874b368c6c484ab1a35053e1fc84ef074a053a1fcc3f908c215341364961a602258446f4b1f84ae476c90092530446089422f4b1b858e0aec53142ab8a320aaa495c71f0a3224aa58cd53b04712c5e0d98dd0962b3ddc83981cb1c4d11162228ba8960b155449348fb974e063466441b183622c1467288fa961b38ac70e84ab1b7d06c65828dd103623782582cdfd19ca3d22258c4fd09612bfe5d38cc9031a3382433c86716ad2bae758876b1d692b960828323241e485a570ce050b9a0a8a56ec555251d2a961b19034913f227c5a34a8f81e61444539c701050e0a0413792a494df291c09d45058c06141443a4a5f84024052523c015167d016e2cc805a945f0c9c16c920123b606a411293f30446077c5fb91de93eb181415e907293cf067414349e592261f4c544464b8c9629f24f0c19524ed272e0ca859b031e16b4382827e85571c7c95d425b84b60aaa4e3ceab1d121ccc75a4811945e4152400d13110010c863f5832087eb0fd48fd42dd80860b720eac2c11021014e0ea8052898319b426049bd8852297a4ddc5af1909230627188c09367) (q (ReplayFast.packedGroup 6 0x60c2b1930909161a0c8db86490f120b7c2a5854f0ebe1d14a4989cb015a20e49b287de8bdf17bc2f8452b97862f8c1848bce885f44c4218842f291215342954c0f84ae303a60dc4ab0ed630d21e7c3cf18363ccc1028fda983707ac0f98f5498330be49034c178aee2112607c3331e89303660687e915153036186830b14d1300606a82de974b2e946908d2b03fe34925d2cba503ee08146a74ba59ade07ec6a341ef93a635046b781ef1a4927ae2a38545174a27ac6b64bf79c2e38ac3b58e2897e3196c62e4be7831a2aaa5f0ca39023f047c5694bd581ea039c01241dbab6e0b7a04ec09d090a1a140ed45779b9615dc5ea81cb0386075c7914bdd84ae0b7a5eac1cb1b96371c0e08dc0908f095c7a2409d842202749f84845949e28fc5038a21149a29444239189108902763428211090a1b3431c85c7013a198a5e8c5c70cc52f3616d89309793424c84c8e99135a385a5dbd0b1215a386c4d68e9e8d973a940ff8e7488bb174c36541db88be117426d93ea812718c404981da80cb02540328024975f00b41e04ba59b1e36342a8426189ba098212ac5e904a92e1618690f896e3095c167827c96d7313c625800516e118ee2bc863b26a52d864938a7d06ee29fa5a3c3bb076e380a4bec97d15092cae5a18b2b096d2d0e5428475150d2cae5958b4126ea1e646474b4190b22a1a595cac3191a4dd442cca8508de2a0203bcdf51f123fec03b8ff4860b1d6c2af830511962162594c6c125092c5e40485d10cc52c56449854b22291f8e34187e2914b1404452496d962a25b481081e51fdd25b60ff896c962b420c7f081e920212c4e0f0815104d92b9e114885088a73b5c84c909f2126114c74c4acfa912067c365c5cd0d9516e636087488097152c29e8043009610ba0a6c27504d205321e0c5b9076e177c1e049b18b720eec4d84aa39e621bfc13f4a738eaa233c42d450f8a1e29ca131c2d10e42098a525cb7f21d1098e12b828104fe011c13141bb955e2b0c0dd8ae6860b470c1824933832a063c07682db04f906ee0c08a19154624d45678933150e12e44938acd02f628cc02c8a610376034c07a8b130582292a589c72101fe15748d086e304c506ee5438933126a286425c8927159a28cc02c8a6102961594589816480b303fc3aa84fd056e4c448c78e6f00b21f340dd4b138a2a1c8412b82d104fa068c8a24aa394ea2a8c577c18114312a8e5438acf159a12e44938aa308971574184844a95cf2abc5618acd150e2b3c5658181143205ec5198ab19832211c4934aaf83062b0a551c17b14650c9619291da837706ec0924a5da5ea0a1a426c0ed0346096c42649fd860e43924fdcf9b1c1641fc840930d210527e67f983bb1bdd27ce020815b22c64c4a4f4c25704fd0af65778bbb057e2fe215dc2bd05762d024efd09f20aa3c34667931693a3385c6fa81f11b5d26ee6d78ea31cba264475549b98f5629324ced04f0e66426a4b6c1f31f9123364b688cd03fa07fc7508eaf095638ea466c8cd041226724c0c39b130207cc36b9183200526067e78fc50e663f2a4bcc209215d25ce7ad80ae819f033c17b953292db3bc40de82011e16423c25590a2929b058c91a42558c7e16c2008c01104a9098e0088262929700445d249458022387a08bc011022d053e008814e817b004405e484d802221320d3c011034d1cfe008873e8b8300442e0466f802219ba054c011015124f6008947c804f0044013429180220a42136c01104d924de0088b6a92630044862491f802243ea3efc0110fbd150e00885429237004488148c1802223023bac0110ee9244e0088f38916f004445b490b80224822481c01115cd23fe008935e91ef004455848f1802223fa3bec0110ef91fde00893408fc7004499f47d380224b8a3cfc01124f11ae600886b88f2f004498a4785802234023b8c01116250aa600882a88e63004490e466980221f4a32dc01123bd038e00880e28ca300448ca4633802248a2310c01123f9181e0089138829300440a443e580220f922d8c0110b61009600880248bfb15748af45af83ca55321cdd0310736402a2d5cdc31e3e06fc79941cb840a072c70381b31bb9072e0e581b51f2d169e798938c8b4316847b981eb1ff1168610281f31e7515de2bb81cd1c8115de79281c11e990d0e2bb86070c0a3302174c34305d116668648fb7038241a22bbccbf19b50d0e1a182050412392a28dcb150a3607340e78e088a3747fc7ab44c5840a082472244b78bfa2a12251c4e309d2458a249cd4b2422344a1f6d0011dda12ac7fa43c789b213a43a543af9656146c0df8b1686e715dc24981d91b150dc60088abf0cba16a43198b6a86df01e47b28e5304123dea03cc36f00f242921b7c20504063ac21a1cf6f04063a9214eca610ca2193c61641d987da2abc0ec846f154507665578a9e82eb15643f08243098a0eba045c729032206541a181150561020e3b195ba80b7057402bc193031e50a201dc53d28a1008e1018f3a803f524c6ef8a5d033d006628180ff062e0adc0ec8124802300444dd801f00760dbc7df808b0309004601d836f1f7e00ec04580230076536c01d805b06de00442d085990032143404184730c42125c86690bb13023882011c01f0076015c3f1808b030a031401d856700ae007c3f1808b030a30bc0a294db09be15dc1b881750f0a) (ReplayFast.packedGroup 6 0x17f647d84450bfa249a26cd51909b2534a395c3ed124d14d639585350bed13662e7866309b22cdc31a86372a32128468f803089b318d431b86390cc22c7401884d909d2347ca8a874e963b135c2718d771a821d3c0f281eb0d82546469048dd91ba39f257dcf671d3a080c8414ad9a09e07d473e407b9bba37640f98dd2805b0eec4e0802d00f52b3e1de8b4720b91ee601a83c08d3f1a7c5d74473a10e1ee482341d988c607648898472954f322c5244a7181da575a42dcd61038234d22d5c1e10b2a169400f411789ca138425381168743216c1d043519d920d441028a7087230f3c1c881cb151e16ac0df81f31e552a3e6e181f31b9929c65ba8ec894b751b49894a45806e07341e04a2b849219824f8c5d32719272e0e78de6937b26f473482091ff126f60f981f11d51257605c81f313e113167ec904d03e207ac74195191ea507b626291e0804707b401181f112b926c67998e6104063f4a4c6ce4f0366396a4b6cead2142080c7bc495d83d639321aec5a106b924f68ea95b2924341d482f84ab1dfd11e67428e871c5e39fc6d484791d0113162628e8504063d5248bce6d122b07cc75848dd9cc207ac72248c18c9e2faa2bbc20d0aed008e0118e6890f318e4888437f96de0dfa057c01b001a02ba432c1eb1fe1216e42d81f303d63d9a42dcf37040a3fba423d01d16c639ea35fc6c50d7e07e2422c4672569209e18c83591042209c8e191e9284a46fa241c61f09052096281920d0fb11f8616092928fbf1c742b2851525e21ae43a746a184224c1a245d1150a961a0480c84590d42122a2b1c3110ac51ee6399908087e70fcc2d845578aae29c23dbc5ad17e118ee3b0863a87831a7c1e045a784ea169a3dac02d13611ece1998afa8e731b7c60c40658322019212ac19304a9180616d8a8e8b83065436e85b089f30c343f0448b8b8224f2225c4e9118102a60c880a887d3174c2e686c684630fa4419405980b2060450e823100b20c160bd8a368463016452780ff063601642b291b1058208fc1ac882524164a4c54d40598896159418291b10e5e08c428a89a702f6060402c8a05145a141c1cc848b04b2288a245c7b909322cfa02cc44b0aca0c148d8872f046214544d3818100b2284c1cc82591412481429684b9138613e449340598896159418291b10e5e08c428a89a70302016424582598e4212e416889270e9609643a7448b811229140c4895c80b3122c490892314b6016459f448b8a0e03fc1cc848b0972249c1bb886f1475112e2b2830523621cbc11889a702f606040438a2b14222a7c18d85070732112c52c848ba40a14b43dc444b9422022452182c100ea55a470d833314d90c1622588c7090a15948d8808703ce1ce418d848b2a42180407c86e302ca04f45538ab3060a29da3cbc6c306dd112e3cb87170e720c6c245817b0302021c2be87a9124e298c2258a7706660c348444797810e1ce418d848b0eaa4b7c46e91ab0e8b216c553473989161b4e0bd8a34891715948d8817b0302021c2be870b0f520b145588a2b1452530c49386010fd6122a2f8ca37031a2b42245c57d031a0b142459373146d122e162857d031a2df4245926b0f6514fe29e853e8ac70c24844448b8e161ce49704433860e2c82118c17b010e060454c8a29141e245c48a89190972249c02c844b14ae22dc53540878302021a0eac7b715c607543da422d9a8208b40f281f31a9d08b66a381e91add07560ea8b1c83c7211c89741878b5a390a08bc06d0049021e24593090ac6060c43c85130112021c285914125fa061c26d84df09ba10bc05695192a2a00ec0f193db02f6045c11682310e4e37143cb806d04561b1a118cc0d0ff627ea116c48b02f621e426e93db0a16144c04391410ac610bca8c842d0a9a00eca8a80ad030608b410c86c6845b2b3c11283010ff625b20f1c50b0a2645042458563085e546401d91450b2e545405692fd031e137c26d823102f6078c036822d042a2b3a0f1c50b09ba060c9848bd5004a1344adb825d23ba0d1a0c3c18f09be136c0ed82df04d210bc05695192a2a0094054806d04620982043c8790a16144c26f84dd0306158c984848b02f6021c0a58187032607740f182df17ba0ccc7a282b10e8a02b405441e389164c240bd8087030e07740c9887909b6144c04484df03c610cc07a80e717aa01b4112820d03562f12219c50b2612122caeb934f0da2084c36341e390f2122c9848187042208ac28586cf269e0574790418789164c240c1817b010e21e428980890a16137c26d85631802272c0c3942902960594462874517aa152c2198300830f4c2443c850b0306122c0bd80871802158c0ae81e3030d10ce10a821b00d9078eaeb934f1572087436341878e4e152caeb94dd10ca0a1a043c8790a26142c2b1848b086602b40438b8122da44bc2ca8d36810f10cc055818310f2144c60685f10112135c24583fd0aea195c4de841d20fa021c7108dc91c1a37a40c380370b8a078c6fc86c10d6e0f347078e130062177c31887690da6445a043c433015641f443c85132612060c60685f101122c2456c87df108a08fc0438f411e862f046c881a9068d1f7e0c188790a264c2460685f101121f7a219d309030621e42898c0d0be202242858563091623144c684330fbf1b0471b8844886710cc897895a8be321e4289850b09ba)))) (q (q (ReplayFast.packedGroup 6 0x443425684be816f0944002807c8007094403e8003000a24ea001c07d04a20004474836906da000c48489430ab201c4334891d126a155c32684750815000e1288003122201f424d836d1286050c2b6855907fe1d6c438886324661f6c9be400382fe00064a18003120200044a4807d04a223bc281856d09360dac9198bed10e2242442b893b233624441868710800700044a4807d04a223bc281849b06da250c2ac923310e20ffc156400180fa23bc0748923024e02c40009577123a4d6c883893512a62462000c8ef01d2000c0008127016e1f0440f80b104a201f42be856d0b1e16341b4849b06da21c44398401108624244a185590eaa218c0b484d30cce19cc34b8071123a076445f412784a201f4348890111d2126c1b5828b05261c2c49d812710e22c1c2008911145e2422093c07d0a06049a149c0ff0a0615b442f885d11c621c43bd852528b50a2e128807d0a0615b424d836b051621c4093d233128503a612880ff00fa140c1b5856d093603a442e870b127644ac348890106d2049c3bc866d115a4a6449a852711f23db448c940506522442074c07d0a0621c4074858708d62462093c25100fa1a4448080ff0a0615b424d836b06da049c879885d08922444385846f12764f4c49a40e984a203fc03e850311d21f34438957721d2161c48e80e9124d0a2e07f912b10ba1de4419425180fa09444888943051623bc3ec887d10522e1447c428b82ee23d2128c17911e901f6497828b12860a4c49a892f00fa244412889490636060447780ff09f1094603e891104a224ec49788e9030223bc41e89092ad20acc15b8b2f0d262402149c251127624bc03e89110aca0da40438181134e46c40bd891d11de248c48c88f501fe21bc47c4251925e094449a808702f624740c688f484a30a7438789010526252412888ef00fa24444a1892f02f623d4ae082ada2f2242214ec92f00fa24444a1825111de0b141b4895f124e142424d836b118e05ec47a857301fe0634a20891d0c06121c48c429380fa244412888ef128624bc558828b82f623d2128c181125d01f60c1892e80cb278c032951900f9074e25284a1163a1c1203ec9d913e20196032826f00ca09c403e41a583be16c203ec4a100fa45041d240c98bae252a032c1d31aba14e406485491ade1bdc6a08165041a34d40328d6104f6100c14582130422365c68885e500aa06943f8880704a2083c1718d7c83a703240e9820d0dee35020e9c2930f26138c2728065055a151429c84a100fa450406484350a920ac41be874d04f60a2c0e982091ad233b42048c25185a0eec42d89ea83a7128403e91411a06074cad68c2c85271e4c27184e500ca0ab42a28539094201f48a080c9086a135c13d95070e9a169c149840304121dac14e4793819227623a6ccfd0412357a1becd5b041233ea158cd33041233d2064c15d00ca02e68a3828080cb128403e91410e9a010ca8c9147033e09d4134859511ba45b46a0895d0e9a0d8c134804311ba151c0c784a709c6139405c8065043626ac158878b0ff6360205cc07d0e9a09d45018043033e165413488dd22da3504a8a95190942450405c8d851a3235746c68d1119de03241be40b98e9a010c0cf859504d223748b68d4104ea451ca8a84a100fa45040f980b91ae6356c68b8d6d1a1e03246b480dd06fa046c0448cec86fb0da401a837d0f2620b246ec5490a8e540a3a6c5490a72530203ed13100f91bde46e8d6f03ea33fa201cd0b0412366214ecd0b19f6341c14e8cf487c303b40ea429d85161ccc620429389c6135c3a68d691ae6357c6b68cff1a66102439981c117d101f637b826f04f609d427084d710b60f844c7891b09ae1bdc13a827b04de216c271874d00fa0a74149820903ea35a46b98d5f1ada35042048733041a2fa40e08d3285271bdc13a827b04de246c42d82931ade100c46e820d1a81216e2e68dde88071bdc13a8d6104de357469a828b09c61394156827b09ae1d344f78d8d10b62ef214ec6f704f6246c149826f04ea01f427184e51a1633fc67d8cfd1a06342446e876b1a8208341568cf505160a7461692bf0806310468287330d8a341a48dc2930dee27c448d8cff1a1207fc67b491b923627b46a3491b83fa08246a748dd83e607c468446f793b20a4e1498d4109c2135ca8a83e1131e35dc0f98d9c852701f4ac441d399fe1dac685407d8a9214e451581652a2a237421280431456121c24483ab031e15242a384a1094e138427184e509ae0f84149822d0132009403e91450b2a175c8b691a71236061488882ff04d2095c3a68af10dee02e46a38d5f1ada2bf40e98bf295e3138c26b874d1a9e35844f78d8d03a6293237bc4a103fe354c2498d131a96351457e86f68527138c26b914704960a4c6bb8363094236746b18d931b460e94399876b19ad28ae2a2853913e2057421a48dd89c2135c1ee950707b5198646e81f11361025e3308249012d23ee5788c0510ce2d6c3488bbc812f23ec04b8f2091f7544404b8a2b06f11a166978d310aa1171e40889c704063d5c7bf87331eed136680f90230e66401204bca2b02ba23ec3e4814b0c72348c26c95190d46198433193d90b8e173c0b08285000e2d9c39c80970d9e0b3468f81af047211444b98550812f1ce400386851ab2025c4b9cd2f03ee355a01cc03902fe25ca47dd5191315) (ReplayFast.packedGroup 6 0x842bc939d024e0b8429e85470a9e093c4bd926504ea5454ae1424f83f2335455c4127a4ca00841b1824a81bf25ec02d877101be00844bd861d0c2e016c3fb89370452499428a90ff1eea2ae4134913a80b705ec0c1890f128212e404181810222249c4798127120d008638e8515166206042b2817b182a46c412780170b4600841d4805b0d7a1b149a9878f26ae1504150811880b7064c0c78021002e1c7455c805b2b7206b42a082d10231093e1278c15010e1c743ef86b923ba25ec3af87610dfe09dc13c915111e2570c128828b05261b0c10d83508527198c364428b982a1ae438e91dd12f61bfc3b080870516198c1278c150d721c740c191dd0ebe25ec37f915111e21f7c13c95c304a2029c13b86e30aca46c40c080890972118c0438b310d2e1ddc364835d07ae0a4c72f8a8f16120c343f4429381120a4c79a8f631b9246b4792429381122a3c2958b091526290c1dd83bf061a0c1c8848c648517093c60a86b90a2a1c748ee875f12f61bfc8a888f10fbe09e4ae182510ec2196c2ee82770aca46c40c08089010e12e41c686970e5e0a2c33186c90b4208140f583d70b760a947c3428b9dc2198c34b835d078616ec0e7945684a3083c3e486c8849f1d8cadd871d0f0619ec33a865b0f6e19444bd4171822247943ee920b2b8203fc2b084b9159646c454c87e11499049e8f288872ad1047e08f817b024e05c4127830921120c4c4798774849f25043ba417182f615f40b88a3715aa0c4c02c840115ee06ea0b8c11f02f615f40b88a3900b206ec18a84b9099905c618483132111049e088817b024e28dc3b98a4e824f0c242b190890626288a08fc111023e049c15b9560824f0adc0bd8565146e28d4184870f106e20d208fc111023e299453195c102f6288a08fc11102f6047c51b8a350eb60c2416281270c9228cc0b886e3098e28820b8d521124e1ec43028a20824f28dc1848a39062a422208fc349022205c40938059010e047c555417182221924093c307024e4b6c5684127a3ca44ac41083132b82569c5654111827a28340b48a1b02da286405b8a0b0222285c0bd8a0506a6281a05bc169027a283405b8a1f067605c40bd929b140a093c10983371412041418b8126849f04f45068a1d02e202dc50f817b140a052c19d856502da2864121830d0ec615e48088d47062e15446078a0882e304f450680b7143e0cec0b68a19143a285c0c2910102d6093a0b6c169143605b405b8a1f0d0604f45068a1d266a044443a8a0b10fe12d419b84dd0e0e282415c829528021b8c89a892682db05a450b808702f61ea2088c13d141a2874184875b02d2286c476857d000a4cd48cb8a0510fa1b8c37681451052249c937856912aa03e450482470222237a0b4c13d016e287c0b4816d239e06120b6c16d1412286450e813d141a05a450b80b7143e1c741288a0b0eb60c2418886a7225647c45028171142611bc580887d10522e1a128ca19143a04f45068169142e02dc50f871d067609420b6ca19143a04f45068169142e02dc50f871d068205b45058251a2021cdc127c66700fe284a0b6c13d141a05a450c8a1d142e1d6c18484b9116a249a0b4c0b7143e20f4505813d141a05ec5028143062628743ad88ed09721dd44938a090aba43ac3ed816914322cc40438a13102a28420b4c13d141a20fc50e413d849e02dc50f8331143a23b40c18a17000a286c38e919b130a1e2c505877d143214f43a9830b116a1bf449340b7816e28340b48a05027a09420b4c0b702f2283209ec0b7141a28740b4830b14160c9c03880051422286c344813d143221c42ab4169816e283450e81690ca6193c5088a19010e285c0b6817900e228120b6c0b7141a093c50e81690c9e28643298a11010e285ca708a0a82d305a4465816d141602dc5068401049f05e4502416d82d205b4509824f0516285c50e855911aa47a446591c3016e28343aa92330b0a130c27f877b141e199c9ba809728fe0924241428b816e060c506424f816e283450d824f04a3060c50b424f91aa47a499a8a1c82db02dc506816911aa47a446591c3143a05b450d8183266a285a0b6c0b7141a0c9c50e875511da1a2450c8a2f078a28220b4ca1d0eaa1994468876f02d2285a05bca1d00fa285c02c8a19016e281418d830d0c9e090c8bd8a1b0972249c2ae87ed11a105a62ae87ee827b23b42009311141622dc50441278692281450e8a1b030a001427c87a9010e2862074c24313f902de05b817b142d02de50e807d80fa02dc064c30d0192156406b831b2756469453986e32afa249c8e38a5900e2294a06bca2306324bac1f784f7167e28d2064c0c905aa147407488cf021a03b425c9251124e0c343d780d681d7147416a872103460434928950516e1032607483ef021a156451a89392756299c07682cf14ee04f45b880c9097d03a63f5831b097e1f54371830d114a28d205bc24f00fb01f40bb8a0906324bac1f784f7167e286a03ec07d016e05dc50d40b78ab202dc8fa8177141502de92a833502ee476c108830d236a281a03ecabb0e5e0a242ac8755000205dc50588eb06120c540b684b901d6233c5eb89270dd21bc433284f721d24884438871523861dfc3168869103208fc16540038c7e1b22000c07d00062524128800106d202dc49d84b9124e155427b90e927ce4eac43989011212)) (q (ReplayFast.packedGroup 6 0x15940bd89a70a2a1f0c9788119018e0d1c35e95bf047503c6079819f008e4514ae1818f01420e0435d838d06d6191407895d2871b0e0435d8015228a54140cf804701e644c414b8299031e028412482470a7603c449884db08b2049e0938328870300548a29505033e011c0799131052e0a640c780a106f50df63fd8e6486f71b1c3a486f91ac90a6612486bd0d8a123c345816f030a091c0629396852f187c94f40f3833e011ca8291452262028412481d5030205dc9a882731f1e09240509131228a54140cf804703aa06040bb82731f7e03cc35d933d0c4e007c17087c328de56844e8821b124e0fb426587a31dae07cc76f427383aa1b1414c80f39c4a26f4079830d13a24d840eb8c0281e726f44db8917041207c44fc40f18a764d62066cafb019a08241028e48819b0dec7ac4015814203c406680f302b2028407880cd01e602ac056856b0276451437c887b049209cc8e7815d035a1f4c14b8015094e03ec955896706e21f3c1c84371824e28fa14bc1ad11ee54ca139c13b010e09240c2413b81e6451437c887b049215ac0768177015a02ac0d6827d0cd2056409d87fb068e0e84897920713ee154209dcd650ad609742a18011089606ac1b840f390f603cc4ad813b028f15ac076827d019e059209dc95b0422083c0438249096615ac123827302ae061417f86f5225e0e02079c087049244c4a82827b08621b140b7856b048d033607880a1049203341b7913104f60a5a066c1d510f6451406683e129ba09f42508567276203cc0a58d9a81e709cc4fb94dd2a66159c9d8814722c1033629e86db0e0a03cc288917d276252b43898267019a29ba078c13b01e10dc6309955c81e303c41b680a1086244c41b7436d8d8a1d2209dd14529a503c6050824903aa04ec0788ddf12b644c413782978ad6164209dc9e101e20dbc0cf8009001600442d540f1a28a03b414340a184921adc14b8193041e083431c836d03aa21ec09d84db09de13b4270878f06fa198c05080f10b3e20e46ef801f06e21ce4458437d84920a5c0c9820d0c720db41be81d48277092414b8193041a18e41b681d502760df62e785d10ba612ec538413b84920a5c0c9820d0c720db443d81d50d6e1b0430586630142167c2fb84dd09e2138c07888391bbe007c1b8873905ee128a078c0f322fa03c42b3813b033e4ec4523827d019e074420c43718142167c14b86390cc61adc3058249032608341b6887b03aa1b0c6ef801f0e720bdc20c8b4506e1028614b81930c72198c43d8913094a0df46ef825f0dbe15ac050437d852e064c31c86631226129443d85c10db61bec1be9519085627cc13e437d84920a5c0c9820d0c720db433181d50d860dc62b5842f14e10db635b86c10b72449c1b4c68b121617dc32d42978d861b041b68371224e1a2c14b866306d2490426a948286d31b0c360868b0cee30542dc8249290644c426a89f104e205bc123853f0652274412a830713bd0a5e3618371182a1b0434591270b720db41b486b70492195c2b5873f12160a5c41d865b048e23142fb80e701ea06aa1b8c24903aa0db436180ed06e215ac3e18165085e2ce21b8c24903aa05dc076836d0d861adc36091d5290644c44c785d31f7e4d44331819f127a19dc004800b003e031c170845313a21cac0f88eb31d4e1e8c71a436d8492546443d836d03aa29c425085112bb23efc2b4842906e2198a1b6c24906d221ec1b68b1d06fa094451f437da24e1b941b5436d86d20db435180af2a3221ec1c680ed050e09f4a9985cf03a617041f2837c871b21ec1b4836d0d462b8c2dc91270cb6074c372437d8c6e00c21b8c635015e20244f9814b2a650db6a8c86b70d82092404386570cb210ac214836d15c6242c2dc89310d16196c26f85f7042e085437a818486db4b44538836b8a3a2f321b4c6c30d8209242cd818f0b5216b40d689e10cc60da421480ed25ca188c487851b13060adc4a74369831e520a1a9c66123d50d4618c831714710d2685c8c3c8663411c82c82051e9d0ca623282ca85c72c2470442cb81122c2471042b9841a0ac67bb8f2f03863742150d30f047501ee44286b704260d7415081cf036e01ea150c2a10562070c5478dc885633c7c0f982a4855b07040eb8dc0854b397c0e781b71bb10a867958f730386373214ec905195507d614e82a103ea08247e942a19cc207cc56c429d9fb63a140f8904e8393026410781c885270574a99428b84262e02116cedb1da607cc7634229902207e40f98ffa83f30e1c02dd0e30e664362010c18300b60084125412782220b0415b8a3a80b7159406f805b024e1be437f8f80824f049c1148ab903f2026438e89bf186e4d4a114c51501be1c7411482770e9d08a606f85d700b61fdc3a182290a2a162c09380210e021be411685b1233217a42f6892b0a964504145822708c21244a8a84348517037c2eb8127228a214212aca3d141508b62bc859d0ec218ec49b854d04aa00c44284229824e037c25281c70452172412a822c8453037c38e85150e9e09dc0e381271572151c1148aec84a32204088424f822203fc0808a22824f145438e94a300420dc206fc181024e037c4bd82510a7a1d8c2a78547049e037c4bd80210af24e740448a0b147a2fdc53c424f824e037c4bd824f04a3008457693530f4a0f541148ab8849f14f42a7854712f6) (q (ReplayFast.packedGroup 6 0x61458980ad0cc50ae610281eb0112146430f82b90d6e0b4c1aa8193041a18e4485837b8e8e25c432d4355832e520a169c2ed0852188a15cc6c704263ffa14cc205053208345bd81cf036e377214cc20503d6065c1ae81cf1bdd0a5e006887b002a06f482a41c5841a4f8c9df41bd832e1a5c6bb81bd01120eac30f909f038a06dc1e59482838b4c3c9f187e71dad06f60cb8e371c2e023c169400f801a065c00a8515001e05bc18681c5037a0b6c60a81970d861b142468089069e08341e181cf06b906f604381bc838b008402c8a50801f092451f8515010e00340cb8015001e06f60de81ed079e3024a39838c837b1b0c604400f801a09ac16d8515032e003c0de93bf042608340e28089091a4a2a0e2c2a51cd61b1460a41bd810e092460482ed0d8a123458483c31c1e0834152400f8a2a09240f5820511a62c240448def181208343628ddd036e388a006c0150492003c28a800d037a07144698297031e4514a82818116120a6413b826b17ee2a2a14cc9311b5208240f88e070c72379a14bc249038a234c0438297053208240f882b905b607b4500835285732c240448dcd1402370a14cc2491c8a0b6c4698b090112369a14bc515010e09246048b6703021b0c362848d25562c2415c8a8e838b0a5c0e28a8a852f0b6c82a41c5838a234c58480891b9107168989505038a2c24700827717ee09ae3618c14838b123431e41bd801a003c00a80590042021c25c8181182a269c0bd848d124e05a455b824f153a1f5c555416f8042016456a400d801e0084124800d147e016400bcbdb061a301a006c00f04923d9428a802110f644c403291452a0a067c004800d008e005c36186c502de15940bd87c3068e1fec08c95bf13f5005e043863d1791003e00780170d821b140de8f65213244c48a290930862272474c41bd801e00540ab4017801e005400b8157821204be25c823d060e0c345fa8bfb177e2f2c27b883d104e301a00bcf6509721cbc89891452a0a067c0238127052e09a416d827706aa0f7c0e28299079a06f45ef400f825e003c00b819302ba520a00bc017001e03b409781572906057400741578d8218e448582b90112146439f82790e8d005e00a812f1702064c7ab800f04d609e407a8015025e005c30f84b90726184c36281570ad600ec216936d07e5055e097800f01da039c07a824902ae00941b780991701055e0098b6712b606140ab820f042209b200bc017072201ec363401781ea03b443d80890102146400b818904f22ed43a384e30e36242c6b286c709120bb44ad815f02ae077c4b3418981120dec0f6848905d9003e00a812f001e0e4403d82491ee237447be8f5705b60efc75f843f030a0624107821507590626a3386f5031213bc5d343bf8422085c1d6cb810d820ac203dc2190d7601ea1d2c97d1f1505be16d816e87231b0c36282b917010e3636286c308c615dc079413b81e607b409d9472801f0054097800f05b63d5a01fc51d0c3e47dc1ed400f801e022430f812f1eca12e443d8249072200fc1c64391811212241768796871b188c12382e91cce15ac500400f8112187c28c812f1eca12e443d8463007e188c1ed84ed00c20e7c3a380810df2003c6b285b10d8e0e0631c9482807f022430f8519049200fc4558081048e005c1ca86c7042619e44e9890b00b90dc610782110de904be25c80150e5e44c48a29505033e011c093812f052e09a416d827706aa18f414c8dab037a2a4a14cd131053207121aac6c506aa1e4214cd093135a38549568dbc838b38848458f07038a425a14bce7d052e38048248299135a412a097c4b9025e570c3c08249047a2a2c149cac714ca2b5449384f7104d04be09395c3226212e4124830d061604bc14b829914fe2d844be905c825f09a416d8185028a47cc5344127a26215ac0b2842f0d8617fa084c249147d015634b8213042208348288ecb1f26015442792cf0c5a4134360904e81e70f3c361904b1ea207ac7eb40cf9cb23a540aa8e92802b033c0c0801481e30acc05080f112b5005615980a107020acc07982b3002a033c28a80a106de328c057815d02b224c44cd9532819f0acc00a887b01420924067818501e605148e78109024e256c10890ef0dea137c272812f225e54cc0af89670aa21be436f8dde825f064c4cd8930824f0acc05080150492033c0c280f30212051425c8ca3015e05745d482ed050e54cc14b86f913363594485865b0c26049c108820d0bc61bd2093c2b301420e84393854b1cee0acc1248371091e0ca41a583ac8213083c19c895b015e0a4a067c2b30142033c10780f10722256a067c2b3014209240849505025e0e440d6827d12b6033433480cf0422101409387fa821318041598015014209241d2818f226245140cf80f10cd20a5c023821304224d449288109071a0a643fd845f21121fec1df89791d350efe2328927060e0c346388b7d18224fa463e43a5856602841b7839185660054057815d2a660e3615980ed0142052c0938381841e03c45c04127856606b44cd836a81e700548a29505033e011c898829704920284078820f041a063c47880f305320844109818528ce092409340f3830215940bd87c325e21fec36289fb01e62c246d682091c3103ce02c830715e6304a078c19f008e00340058009228a019443d82492b8603cc3c080f10302) (ReplayFast.packedGroup 6 0x61c2a5867d0c41061e3c587250c6504b6977845f0a960fdc27683a30dc216c203bc023228a2e0410981c9041a08441078193002a0034124869702ee01e43fd814b03be01dc362803b008a264c455935b0836061c8528d772132429c7b28ed71f4a35ec316843f0e62213c4e78a83025a385a0c3c7fb031208147be8f711e5e3afc342843f0e263d2c540828f030d06268708edf21a210fc5408351030f0c34618403b9702046c01d9473027704dc09d8f7b1c52438476f8fc1218643441dc843f036a1e5209dc2051ed63dc475f8cf11ba104de852909921263b5c6788e1680773efc0a5811b0d2e0ff401d82ff223a04dc8529099214e424c76b8fa50c5a33c44278e1702662a0a09bc697026e08147be8f6b1ee23cbc75f8f7f0c5a16f42f2843f0ed619cc73c8654826f046c86190e3260a03b478d4077804645145c08213041a084434b86c7021604d4a3983fd00ed04d603d808f040a38a476f8fc121b204d4861410b88420f42047c9a9214901ee7bb8f6b1e5e37449868f7a80f33da48448205216901de00a8fbf01da21ec0bb8023228a2e0410981c9041a0844107811b001a092403b85a510261c143fd90b71e224c148564077882e108c0768181032645b40a580110e625374a87810a8047005400686c10d6e1b0c03c91450046072403d83fd0cae10ac21492d1015a03b4047948f0d2e23c431982150f12069c310839f074e021403b4023802a01e48a28249001a008c36186b70d821a5c09b8657085210ac20e83fd10f605dc05580ad01da04ec072814b0266061c0a3819304220094398810b874e042a0c3c19103561cc20a3d48f00ef051c78280772132429c8498e370781051e7718f7d1ed63dc415887b880ef07ac03b413782ee03b409b813b8f920d1c3fd8f6910ca422209bc87b0296198c31c86350c6e2714097c395127a249c395812b03d65502095cee31e263daa079cf71219a435484c85bb03d63c147fb8211041a51cc76c8fbb13ba40fa047c195030d01ee35b81c710f61b943314079802a03b403c94830c72198c2b58957159101e636086b70d86008c00a80ed026601e4095813710f61a5c8988065033e049c00486632b7e18e41ef89d100f63acc7538ea31cba3aac1de882a80f707c47fb89ad1fe901e684f9099214e3a6470b802f2262049c3c3402f9d32520c7b28211041a00bc2dd8ed716663e92011c0150302003400a80a100461b0c360824920aa023c331863906a61314898950500f20f7c56781771f7e26dc49e830d00f6330a047c0a1002a008c361856b085e051c1a940238d8245140799388802b003412481d505be4154124800d03aa0b7c0479145002a008c07981099fbe07ac7ab40f3a28a1b0c34b8211041a18e4331842920ca41b47688f9920e608bc7ab408f80461b0c35b80150492415404782110c72198c9ad906d20f63b4421f8a81061a2ad2047c353098a44c4a8283df00f22b3c584830d153501ee5b689c680f336a40f88de68047005434b800f041a008c0f691312a0a017e03c805f1f264134a468e011322412203ccf9720de381c3da905e80bf08246d48e571d064c3473f403fa0aa41dc1048e88802b1b0435d86c5001e084400a8023a28a1baa00ac1ed2262541423c907704124152007c3cf228a07d2006c01510f6003403c807b001e00fc0de80f300461b0430f8089011d008e10281eb032e008c35b821906ba06dc7c34023840607ac1248023042e01ac02f82990d86117c9208b09059637c4a7d8db480bf02240e2805f0a321b0c317808080470e4c044802305da122416986c68047065c01181b71ca903ce0cb82490326084c108820d01e61b04361863912160424584808905961eb4425843f15020ecc33141098a320dea079c20d0426080c1028197049203cc3638299011212241768e6b036e396a079c61f16120224714403f832e41540f5803f0326084c106818901e61b1c0e5861f011103ce0c986c10c720da42dc403f832e03cc1e789b108c61b0416989cb0989003e006807b033201e40078197002a1cbc12482db0c0204ec82a81eb021203cc1e789b10d821adc1ca84c51fba00fc1d28fd48213005416d800d032e09240c9820f06d61f8c0ef8639066205dc3fd407b821201e6007800d002a01e403d82db025e415203dc1ef032e01ec0978fe51702055639786970d821adc853909f0bbe16ec169860d1c2e2224015956680f71cbc34b8211041a01ec360812f1dae427c2f58fa480f7084c107910f041a08440f782490d2e01ec84c90a5214e3b5c0aa8fa483df065c39782490d2e1b0c35e86c50f2e2e040e4820f0422083403d90a51dae427c7d285bf25f101ee1028017061a42d418c8bbe80f300340cb887b002a01ec36186c5027601e41e781ef277e0d740de81b703d6081414c808d1f0d01e603d813b0d8a1b0c006819710f600540c98189037a0a64044848905da01e20c4c6c50d8606241c6413b8d8a1b0c231800d032e005416d928302760e3203dc00d002a01ec16d905503d608147ef82db03260dac31c907680f7003c006819710f6005414b8205057201ec1aa86c7011e0834445408f840a07ac0cb83cf13a637bc04781b51f0d0d560f582490d820d541c8439387263e140da8dec8727073c0db8dd287233fec0e78df486ab080c0cb8193041e084431c8b770132))))) (q (q (q (ReplayFast.packedGroup 6 0x15ac0a58b5f02c901ae01d836f0076004c00b800d04921a5c36086c30b9e1744a418211041a01ac0c284bb01da29c4229813307be2edc03b82031efe04ac1588d0d01b22d5203bcdaf1d5639743da8ea280d7092400680130d82173c03b403b8076003436085cf002609240358077a5060612035c03b0d8600342e886c1002e1adc32c859316ce06bc02a83df0026166c34b806b042202540968bd510ce03cc0a38471148101ae1248013001a00ec2e886590b9e255436186c1002e1adc2c98b67035e01541ef86470b3608f411d809917aa0a1c07982b30d6601dc035897d170501de00287230bf901ae518829301ae28e202ad473054100ee006859b0b2e16542c98697007617242ea865b0e5a01545c080a10422083406781348077005c124803b074201ac0ae87fb0e260a1201dc00d0b2a45b41068211042601dc00b82490076172c08580548077176c362861900760b7a03bd4d3010a2e0400685d50b92165c2c986970422083403b872d026a0284067d473091211fc55e808910f604a2050cd771a5e08146ce4085801a172402a406b87421c9c3fd405585161b1a009c00d0b260924043801300d6021402a818116ce0bb40d7856525e2075469383cf1326010414385c9182d0156042806b00aa256c050835280ab02140358013010e005c00685b304921a5c1098211041a027406786c1224e173c05085c700aa04be544830d15a10156106904b065e0152067c1ed05d203341bf812f02de064472c8e470366033a0c8c207080e404c7b1416f92da3e847b0843f036627fa097c34b025e0824a7d896c825f0d2c097820512da263421f89fe825f38fc728828d0a6d021600685cd0bae174c035801304920fa43a48213030207541c3406b8026092402ec1811812145416f401384920174009818105bd004e02e84850d8a1af43618087002e00341248077010a09d42cd85950b2615940ce801316ce264c03540138c0e1f0c00981e1018d021624680870bb6159425c9369071e03343e187fa80ef00342cd85950b26196a02ec6c50d86021c006859b0b2a164c124805d0bae0644106865b06de51cc0c08c1680bb121424686c50d7a1b0c0438017001a165c2c982490d2e0db4396812f0aea164c03b820d02de07b4898806500be00f404280890a2e01720b7c10b2b12176a03bc1f516ce01aea638950802f00342cb85930492083c10e801700d601dc2ba808702de1234242819106da1cb409783cf03ea01940578b6703020ea408c858909e506462cd85950b26175c1e781810cb607520b7c00d04921b1c30c85cd079e04be0c081d480ef083c00b806b0492087410d8077001902960e0921e812711ac542407781261b1403b87490bae2e0203bc59b0b2e164c3968b810bae06741a3838703aa03945c0913100ca369430780ed05020bc407b8077014a09cc2db802481ef05849c0409387d22e02035c00d0ba602849c440178492005c16f806b04d6092400b82df00d612e4043800d0dfe186410e820f0d8e1234049936b12b5024e00b806b001a092416f8619043a1b1c246808909721bfc107913104ea09a404980f716122a4c0b7830d0cbd03de6dd8bf71bd637cc2ad8de48127083c0068249002e0b7c37f861900d6086c10a821d0d8e12340448269068e09d489882e10b66024c0f9812f17ee03dc706412f891a021c1248b0902de01643298aaa81271cbc8228f1b21c633e4049879d045a3b0c6dc87f50fc9024e36a8cf9101a1e743a887fd0de6024c25590c080d709240c2801785b6003400b85d100d619647df85d3041e03b4097412da91e0a9415881eb0721005e0358249043a0854107830f001a16cc0c89131228e545413a826909760b6c0c0811b0d2e04b400b81972a1e0a8c06e8199218638a41dd8194833307cc3b583ed19ad065ea8782a3032e037678c90bf21b2037482141978c1206540f98ff51bea4c347c44195a1c23f048c28e28802f005c0ca8199061a065c5ae419997b20fbc5e94197861a51c20cacbf916b62ef49f48bf28323083c5c040778c1e0592035c249068e083c00782690a7e111a007c20f29050036035818f001e1af403b802304920034aa788f1041e30347124015860e0c346388b7d000a31ea006c06b033e011c898800f08c601dc0118015001a092411e818102ee3efc093813701922aac2228469031333ac0028bb2819303244058aff16a62c14470882716ba0b0c5d840c98192219c1a48aff124e13ec61c40c98192061e4b08c40826f0a745428a55160a2384513412da14a4104854909301ba3c32078ca8b06162daa007c00f226201ae011807706dd003e03b8023001e4e341b7400f804601dc1b7800d002a008c03b800f042201ac10986c72a0a09dc9a88fbf1f1e4cf2035c11b06de54144d0813700d638f475193051d6901ae10490c31e364c14871400f80ee008c00a811b12b644c4a82819f01e2011c00782770976268449383ed00d6086410f86bb137607c409b406b804601dc4ad913104920034078800f2a0a067c023818704d2005409681772b8601ac063860f0605061e34186c7030e570c3c4418789ba13b41ee92a6818f0d1c1be406b804601dc4ad80f1001e067c005800910f6019400a80c7047601ac0d785f3142904b6011807712b603c4007826904ee063c124812d0436031417d8e650ff6) (ReplayFast.packedGroup 6 0x2b405580a8801f00f4012800f002e043459482cf25020b3c5384017807a03b400b400f804a1adc02a800f001a004c2cb85cf2a9e524a007c03d01da21ec02a828704fa1b7401285cf007a2ca4007870509423efc2b4842902b22c5a02ac03d02620b3c00bc0250d6e003c00680130b2e19642e7954f002d00960128b80802f02bc00b4025807a046c00782490326084c1078211041a026402a808501261b140e48013021a39c405080790276172c02288ab00da05240718025020e028c068826512cd028ea918b4c80db54f403685ed1a79024e0428055001e083410882130d2e1b1c0858134807709244db897d00764d6c0498a80810b003c01e8213041a072400987d10f91015601e800f0132083c106821300aa15ac042810d059e550c27184e902b21f440f18cd8810b003c10981c9002500f601e8249030a003c12480a3001a004c01786830392473c0ea80848147051408a8371170215ec08a833f049200f41b886f50146003c0b0815d261e087c10b88b30c921b0436180c905a2031a064c6c1050e14d415385cf03a620242e040c7856630040ed89ab008a02b41ef8329018e37d470b81eb1ba1031e12a89b9060e48fc71b8a508147003c32485a90b5a328caaf956509c62e043b4916280bb05ec043857d00b900f6063800f010e06045b392ab0aca09248d8803d0d86028c06480759612016403a8a9c81930f0c547820503d637ba03aca5100ea0442051c03d0d8a1b0c043800f0aca46c40f39369018e06045b392ab0492083403d809d161201645288299069d027670b82051c5100f60638013001e021c0c085650aea0924978858b09ae137426f803d041e083404c809d0146550c130803117ba30da01ecb81010e1594978817b0afa0924064803d100903262ba800f010e15940ac858b09ae202469640c7801e060412486830c92008400682df03aa0724042cd27079d003e00785652906083c04293db09ba1e5c2c54085801e06042b280850f2e4bc2042c00f010305ec043857d04920176088880500b22f84555403d80b206040888c1502f6092402e8c010c9229ec5288773147100ee5bc8c8c805f092400991cf05bd003e017800f028a235c95e8012801f09240c2803b06de1adc07695c3001e1e34009810d059e0a1c12d88e50b9e0e042d8403b8326520a017c211290500b67558e53036e397200bc2670509004e00b817b002500ae16f81d500bd006e01e8089010212342898610802f00ac0168017002600342c9802f00361b0436186590076449c0a982b301120dc40ab9483025a2d9c0d7403b801a006c2e7802f005600b400b80130b2e092416f81d5021200eca49401b805e00ac01680170492006c16f81d50cd500ee10786a08037003430c80130b361bfc00d85da805f00b400b8013005e13942bd800d0b26137c27890850226166c124869706de2e04955809904221f4c0228041026a18642e482df050d00be27884ef09be00ac0168017001a092436086c30ba21c24a51808905be075428d8e0905c60f24a94402b805a005c009857b001a16cc2cd8593049235dc017803b09be13c40878113210a3e9401586b70b9e1744a51808512aa0b7c07a95d680573d941b78b812556084c1088e17214e3b5c01589da805f00342ca802f06de45b45c0402f9eca00342cb82490d821adc36185cf213e429ca49802f05be06f40aa403b801a166c19c8151260e084405d80bf05f61c9c5c08bd50076174432c937700933c3485492ad2125006e00d8339260e084417d895b04ba011447b401b802605142bd800d0b2e1654a36801b04ce031c02482848037006c25381e112b605846cd40c7828a00342cd859704ce23fc142820f02ba256a042c151067226acaa2826c8077173c38940178492003400980170b9a175c0a2803b043605cc3a4859b029a067447f403b801a175c1248013002e173401d820f010900ee124800d0026005c2e685d70076021637a84df09e21d1a01dc013028a00342e980650af60ce4a36803b033a021407b8e24810b08741f4800c80770924606402d82ee004a00bc5d30b3605dc16f81d5007e0e1c0a28043041e084404c826c80270034124823d002e004c01d85d30bae02140c2811b2afa00b407695c3024e0374064846307d2084c39380c681bb44c40a340c9830a04dc1868aff01920622016c249002602140c2800d0076175c2ca80170ba655f408d85cd00ca44c42d9859b0b2e1a5c021815902ba21ec09480e5028e03cc109820d03ba5624363802507fa03dc02781d109a204cc01680dd21864c1478d402d854638ac863802d21bd03761fe80dd0ed6249c2658b0d0c5a195444888950fe620c43f289c11f6503ce17d80f304d20e1a0a3d0891e1a424c85490a5260a12ac3298c3481e703cc1a5812b21863c6c871805b0956327a095c1f320023fec399819882531fec8b6908901e742d40f98ff0810b004c12480850309036606c8129217a42ac0798faa81b30364865412987fa4c1478b8f0f1dd203ce3b5828d14c9036685990db1dba0d2ca7d40d79f724c1477340cf80ee3eb47d88faf1f4e3b043b5834b193610fc7d440a59e16029477240cda0a641249828ef8812b4274846811b01da4c147844085801a00ec2e685d7250501de0e092ce80d7570c8a4403b8026005c0068249007601ac32c80cd0ff6)) (q (ReplayFast.packedGroup 6 0x11b499b8a7d072e10f402e8a7f090e193c3aa876d18861b8c2fc83db07c60e0c037844b133e049202ec8cb1146210432687bf082207f4a8e404f830200ba025c90f2b6e01b4545817b150a43a44398abb14d246ac0a280f5007a14bc53f403d8ad6493201dc03d14d22a2c2ae8a8d005e0b4451393ab00762a1201ec263005f00f4546811115121c2c513802f01fe00542be880521fe29f494e8a3e807b2a2c54481110a122a340bd8145150a005401183ef246621c44398875238646ac43f930b0cce013c493856902ca012c52a90ed24fa1b8c2fc8b9d0079012e0a2856902ca04441878a850ab2243c08a95b700961b8c4aa804511fd012e54687550a121c2c025404f95162a345448509246621d443f887123864c2c3338873235615643aa870b0dda012e3b687350c8e17e401ec00f0d9100ee28a9218805f1cbc02e8184805705dc0c08a27000a2a12012ca8d150a4eac0bb8a2680372d0c882897c802b2a1c00d8a6915162a1400a8965124d00560118a870036005453f8a69150a2a2c280917d096e200a011ca8b150a034c930881c80372a145458a870036249c2ac8501005643a200dca85003605dc0028a26803715a400d86e302962a1c5428a8b0ab21404487811101f2008c52a9179151a24b40c28a7d0b06045492a917d187e21c47da80b1017a1e649a28a808047156438782bf0afe485453e917d0f31006e00d89272afa008a00dc01b150e2a1454585590a0200ac0128580805721d45d1887f151a45e452a927f147d00965438a8510b212dc5958799220e08ac10f9001207a079485440238036044428480f90ad22a1c5458a85226e12f425b8a7d06ea1414a3a401b95161bb4493868701f215a489b8b9d096e2d244b18496802b2a2c2af864d07fa1cbc534875b0d2e02140bd8145150a2d0c2ab887323561db437186ed124e03e489b9377092e2d22008ca4108e22922007c249001e00342e9802300220054331863900490056006800f002727c4a8c81268023003c898800d0d861b044c783df2a322f2400886e3001e00342e9819f0046263c36186c12262063c1fe804b213e4c6c8498e171322244c0d48fa48023003c008827721510046007800d131e1b0c35b86c1226200441fe9055213e429c84990991c2e075c34f4011801e44c400686c30d82263c1ef95191791003600780652262063c34b8015041e0834006811b003645148a380432a2a562404c85950b6621ec07683fd0ad607840a587d101ca0044009804f0ec64e7c9c082690f0a00ac04a8093019a00bc8488fa3076e0704520402f8e6601dc05293051f3900ae006800f003645142ca8015013207840728043031e44c4032814b2b1215ac43d820d0fa2004c3b193810f0a083c9cf82690426451c3cf8011009e03b40bb821126b6021c1fe85b32a2a046c1248697005600bc01d830d2a26299415a803d1d9a418482b843f062e2e6a01ed3051e023bf475b843f076e32d2017c3fd005e036439980cf00ee035a017cefb260a4172015c00f003600548a2859501320784107820d001a1f44009939f04d201940a595890ad6010c43d876327021ddc0c78011009e54548a382130d2e00bc01590ce805f0034007801b228a165400a809903c20394021818f226201940a595890ad621ec10687d100261d8c9c08785041e4e7c1348213228e1e7c0bb821126b6021ca8a803b061a2994a8982b520f241c4767843f196a0edc831402ba0d6434c8658fb90c5a07048cf401b801a0054107821301da570c00d878d0025006e007800d01da060408d8015041a083c898801b059e028c15390a521263c3474c827108124c14854401b801a005410687d0801b00f40078015005e021cac4801b041a44c41248697001a004c2eb85cd01be00aa01ec015041a083c01e82a705a200bc3248080807b00bc3248015001e0834107824904e209a468e805c805f0054124802f007a0612017c249030a003c00685cd0b2a004c00a820d0422084c89882490d2e00bc8e78f9503aa45b40f08f5b00bd00f608a8370802b092401e8683043e0874009801500ea25a40c24075807a1a0c00986bd043a086400785650b1610dc1348260802b060401e86bb0d06004c94286bd043a087c10c800f2262092434b807523b605dc00a40759fda429484f90931f4a3b5cad085b5076e4c8416783f0803744c4a83801a807b003c03c8065049221ec02a803d0c92023c05580870aca06048d88089018e01d41e940c7a28a010c52d40aba26242947129093228e54544aa90a9030a046c07682cf1e1a204425593050ca64a0c66b408f807a56dc03c800f031e01b40218e24807b01e4124808f007a05dc01781d520a9023e007800d0b9a175c0099131031e19a45da83d70112023a01ec0ab001e00342e685d700f244c4124803d030246c400d82df03aa20444dc8e00807b003c898800d0bae004c3bb85cd00f2092434b8fed2152427c01e90a7212618c42ef8f0d006a19c4255889d0f8a0e2c07040ab80f2058471240a381da05dc12495c30146005600a80f08147003c3c0851d05b6135422a80128127425c7839305211500f612480ed01ce03d401e8184810b289c8f68a8880f30924606805581aa0154009403d801e03b40c7824900da057401e406d828a240a02ac33b253500f60ea82df03e9009606a8c0c802f) (q (ReplayFast.packedGroup 6 0x427c85380531c2d00be69781eb1aed00460088a42804f2e944418030801b00343a4401f9efa0814870400d878e007ca8a8287001a2ae45d28099004e056c0b189e9115d009e00f9515001a2ae430986190132009c5d283c7050e27842d5827f04be024c2d8401f801a007c01780cd0d99007e01786190d8a1afc428819f008e0a04177801e819b1aec573402f805e00341b240cb88622f244938f03161a06fc064ce5d04123f02017c61906de067c0178047050100be30c89e10c26067c023802f003e097c0d2402f805e2142051c007019a3ffc1048e6c803f032400682810b9a007c90d80a30196033c1968d1c819f00bc06440cd83e2245200fc0c90b9a146401793fb0e961c6c00f40c9a26223342878926818b0c340ba405d80ba0312063c00f287d03166e580c51bae371a062c1cf0f4d02fe05f90dd21b21a7481a40bf992640e434c86a5207502ee78d8f1d0d323c62055c09902b200c47c6849c8007000c42840a78b9e44fa052c6c3118d013e02788468147165c2cf8624813f1964478409b957221448a295150bae02564c08095171216bc4ce40958dae07fc0f28ffc8127190c4a6408f9a2a35542558d4c810b26d450b408197fa2eec5728bfa80f329240388a2080ef01c451440758f920be48b1406da8361bb4a174063913e338202fc4630862076202ecdcb039a0ab202ac53b0ad63d1a027c04f1d6207fc74c404f840207f4852404b813244bc61b803080771f4c47f402f801e092a015c2430035008e0128a8514aa00ec53f802f1512008c99a887310ea210c43f920b0096249c2b4802b0222091c876927d25f62ab4053876b2af6143453e404b94aa4f540158110805f29fc2ac8a550036243c25c8669124e0444080802f009e29f45da804b0df21bfcae1915126a5013e00d890f0cd2044452a85fb147d012e00d890f0cd2044438e8a7f176a146430f8b1523921be437f945315020acc8a88467126e026c0378cae8077006c487804b028a00ec534876324ae0cf45448dc50046255c01e894480972a1400d890f144e061400289e480770c2c012402f80361c74069936314fa2ed413c91c8804b2a140128a890972249c27b801b0e3a2954487923310e244ac01782db0a3a03b40bb81a3144e4d244648a68805f2a140128a89003600bc5349257030900be52a8111020212e449384f7246621d4905801b0eb6223c3718a3f04a24a4c53e8bb5116a2a1a012ca850ab215b452a80230a0200945349335111e21c443988750dc61bb4421887f2416249c2b4957d097a44dc123811106ea29f4053927d25f626241de85291ad610342108a7e804b052c00d8763150a29542bc933510ea21fc0158111030a43b49ea833d0dc6249c89a84a10ad2110c26e84df013e47e200dc01b124e12e4544802b005d006e01d8a8509ee1554546802514aa4f9c513817700762a1427b8a8d0aaa009452a93e7144e05144bb8a690e2e43a4439884310e2470c43a84990ae204440178101151621849759325072e0c3c333804b01ea00f453f804f05664ac40378b0900362a0402e861f0d620dd432988448037051407a803d14fe2a343aa8873108621c48e1803b018a006a027c03b150a13dc5468555004a29549f38a27028a25dc5348a8b25d60c3c38b90e910e2470c9928667009603d401e8a7f0222266c3aa8875093215c4080886110e6210c02a805f1502006e00d86af0a760f9c027405f804a2954546803b150a13dc017855527ce289c54592eb061e25dc53490e910e6210c43a8717093215c4088810110c221c48e19325028a266c333804b00aa4c1c278805d0732472453e4055828a03d401e8a7f072e00bc275803b121e05cc0628a81087611041cc8a7d0a32013c29c84f30556242c32d89e6809f03d412380a7102d012e487804b017602fc4d58bd501f5012e0a2890f029e09b454081dd00ba015411b402580760094017804b0309009601d8a850aaa013c0128a68809f03b4075802b151100ee545804f00da269c5438515007629540bd8062807701d4493804f00da269c543805f14fe19342af8a8d0eaa243c0bd8a27030200ec371876d1196100445b8a6880eb12e4027406d95022cfc28a805f14fe15945468499151601740bd8181144e46c40888a7d09fa0e644e1825914a9017e043805f00ba2a0202fc087150e11f40c08111005e1454545817b00da289c0318a5500ea4a643ed91ab167e2a3454587550aba017c3b686e3007501d6546830f163e0c82036c08700ba2a04027851502f6289c0a18a69150e018c52a806d05a20354111955880db050c534808700ba2a043d98f2880c706040888a27151a1d54902832325e614b405880631732116c53e83970a0e270a031ca27151a481429885272622232c42988410f9a4b4c5348181022203fc2b2875514fe19343b686e3226a249c27e8063082621ac2574063924e13f41ba84ab16c21204090405d80da10e45438a8d009e01740bd818100c6289a02ec4b9124e10e40bd805c80c7044417e8a6902960ccc2ba818101aa095c017824b2292145439082d10f66151c0318aa3046901b65468a8b150e19b421c8a8510b21304543916b1aa1017e543864f1515017652a8a27151a2a2c90285310a5a149c3aa92f325a629a40a585650a2a4c4446593ad2416041438b890f150219b40c0811109fa) (ReplayFast.packedGroup 6 0x11c034800f007101a6192920103ba02a201cc1830026566c017805d226225540bf803900d21f0c0698a3b140e294452691891acd01a601c81830026566c0178047033e174c898895502fe05e40ae8281049a01a409e8a4d00e6023c0388080811f2d2c5aa8b5d27aa2d5a039c2bd00e20afc5a5406991f6264c04d4039830600bc023819f0b9a174c2c9817f00d2023c2a9803900e5023e0d78b6700e7376c58d813c80d300c40c180132b3600bc023819f0b9a174c2c9805d226225540a5817f02f2063c1548099034253ac048808f050201a412680a300e5023e0a5815d083e170a034c5cd0b2653ac04881a122622554140824d00d201ce51a807119c60a7c61c40698b2606bc03485cd0ba6165c898809b0736089403980a708ba2bf42448493011e147c2fa4099830644c4017805d031e011c0cf85cd0ba6165c2c9895502fe154c04484891366057404f80a501323bc457e9002814b44c405180a4814f401c8068c1b1ddd029609e8927058e401caa9900c814707fc09e8927058e248204fc18302f205fc009959b027a2b143e58a34813306e40c5892680e711cc0ff84d880bb004c0b0815f001201ac1af8280805f060c009814b0bae09c413d9145033e00bc01e8097009d011e021804700120a0202dc36106f10156095805680a721448888364807f20440fc8387007e01ca024ca9d15362a549758a56807f1ccc1144037817e2aba018c3270306004a006d2dd00e22c0456f4009801a00c4004827104d209bc0098257009e028c10682f705de00fc343817902ca05fc2b580530bb2061c0248037051a0322006c26904de004c02a800d06c251bc3e1405584d24f32018c01304e209bc0a5868702ca15ac04b85d900922bac1048f1b21c64ab4861400da79e4fd2004c269006209a4138800d0026095c3a485cd033e0024a78913104de143ca83825f031e052c0b2803d0a760d8404b946f0422077c1098f470b62268449580cb148500363a486c1001900c69e68012805f0d84035402783f64292009c03106c600bc0138031131e05fc09e8007012e54644f8801327ea0bd44e881f11c7a04747444031804e00bc04b951913e2255c83e8378805f00c4017898a8063009c3e48f21005f009c01786390f9241f4106817f001e3d6c1b1913f014e47bc02e91270b8e2932017cd1f004e025c017948308521074212836106c605748b48031009606b404f8282809710942148d1f02ba45a452e402780962e0402a80272a2a05740b0836306c2012c1c3809904e21d24898880100b604ac003405ba14a016c7ff90b521c63c6c86182e5095631aa04cc055004e05741b180b88097009c02a916d0b2a083c8a2820d10f60d8c0ae804b04fa139427182af13ed009e3de8055225e45b4a6f8641004d015602780a304260844897836f2262003c02f805501272d4475340678ad6019a02ac05507b10236046809314be3a3a049c2090d950236852902d03fa3a92043c2dd014501ce0f9900080a730ec59e82bf19c101060ff86ee806f42d41048e9e805f00bc6a040119e42262c3e48073006e35640199473132606c402080870b9e0a1417782f900221ad411c8451016600c2008cf211316264c022805307be00040084087931618e4019866280e7262c31c803317a1014e0399098806f262c31c803317a2262c11182251e4200cc36794730216024c0198f2113160894367947304461a5c32380532056551c7a4903b011a37f42e28037295e177c043408d931608947908d590d2e191c81595471aae3d2481d85c5006e02342ef8dfd039e021e1dd945880a707dc7b58dd11eee3df40298ebe806700cc790898b0f9210ac212841d0cb2195c790898b0326356405982f3010e19fc30a85ef163100ce790898b0f92107421584250852196432b80a5015a347c0a5898b03263c8404c83fd0d2e1cc433f85ef0066031c05a90991eca385c84990a703363e92063d02b1bfa3d248178f91033640ea05ac1f71ba23da47be8f2f069a04e2059c9731aed00ce0c98033044e045a052cf2113161f240c9842b084a107432c86571a3e06c42f7808782961cc2039c6e7205d015e71490d903863f02000c18301a2031c0c0817b010e15f401080df000201cc06e892702f60364376805680e756cc36d86d923b9015e18690a88003037c0108b31018e15948d88181010e0294285953903ce015c47880d7061e12a40108565236204440bd8087000219248db80e115522a6c49f8a3715a2299453c8507073208c4162814310aa43d405980b5284e127c039879a81c3142c010811102f6159434b830d01c228d4071ca250ff2288a070c021022205c452987bb14ed037e010817b010e20ba063c17b010e15f40688021100a0344063802102f6021c2be830d01bb17c455440d18aca46c40c0811102f6021c2be801b00b22a745558a3901fe034406e89a7124e2adc1bb886f14a103762be808702f6006c02c84b901a1035e043857d15662a7c0bd818d1459031e0bd818101ae031c06cc021022228d45688649236e298c18f8a76818f035c6bc8d750aca46c40c0817b1662044406c8a2d14520e6406386490bf225ac51140d983020444043857d031a4b6c8db8a6c81af060c04390a51516194c53f40d195a62f9c51c40cd8222033403e80cf82ee28da066c1771471024e849901d1dae)))) (q (q (ReplayFast.packedGroup 6 0x2a64005886c805305dc0a58a95124e01dc39e40198486209a005ca95097200648bc87d50052002c592807d1529002e55d8033172a2f8c160823f001500ce01986e304c500ce3ec887323560c342f04029998a32f45938be50ab213dc1f5858280332a5401b801924ae2a7200cc03314ae28a425c82e1107a0c5c2b68b2713aa275c6628cbd0a061f6400c82b7104a00449098871028244ac0148d48806f2a540198a5706321c5c54d892902d900ce4998669153a05dc25c892721d221c489591c314ae00c6a869227172900be54d801d000a2a52016c25705a20ccc06a80db00d607745ea402784862a5a00fc00304950076514801f152a009c00e83ef15390076013801f02ee00bc4938a9d061e0c5418c802d0dc6000c2b4814501f244d44aa824709be011437a801d0062302c4d195b7007500c6aaf80fb11ed00be3768a9d07de00b62808559114a0d2c8c6402782ee007c0138a57005a45dc29e808b152a000cadb83090eb6465c37686e3028a249c07c895512060114123402da2ee1d8c5354027952a4cd414a887d0dda20a49378a6b067a020c0a2899b096a137431995d9124d007e0bd8a2880270adc4134011820a140c15b951a801b000c0c2400b86360bac1ac40098022007a001c0090006009a004c003005a2e040c18013279e00240ae8003030600340058629269e45f48bf83851325002e001802d0306004c9e68009042208340ae821302fe05e4006800b132651cc02283af00f604d44338a4d1182027405d800519a241da004c009005b060c019800d000600b4009814b012e15ac0b2803129060d8431c91490eca00bc97a827e805f1964972827e805b004c9e78013005e0bbc1b286390066000c8f792f50b8e08f4006803300060834526802d1506080c47e8f2f03823dda017c02f0067060c00980031a3e003404b842b02ba0a1caeb85cf0942052c9e790e680630d944c58d231e41009e0c1801302960d8c1af898b1e4202cc6ac815d1336007c04b803300ea4bd4142401f92b2007c0138f64803f0104a1c400b8026007c005800302ba151c0258718803f004c0bc83270026000c0a5815d0016266c52e80130296000c1b28301042608340bf856b2a4a02847c68d9b00620f7c955806107b610dc11e817f00260ff4006800300f20cbc00f803711fa3dec7b8869b008d00de102859921b241dc52290c2806305fc009800301120ebc03c402f8006520a006c013279a002c0098003064e052c4cd802f001a0dba017c0310016004c193817f0296266c001802f02ba0834143866f125600dc0bc8078806f02241d74031802605fc0058327029600c417f899b000600bc0ae820d042605e40b0825716ce02bc08c800d06e6028456082870cde1c7c4d783a30e8217da018c00b00260c9c0a58003005e057446d402f93362e04006d1270cb9002e9e7801280130dbc001c003001e003400482dd030600e2001c0030b9a067c006800905b20d9400588792a2a013a001c00d001200bc018803727a2000ca44800b10f100de9fa82d90e92175c138819f07ea019a018c00d0062002416c802f012e000c01b855304420d92001c2d900061d2402985d71e2900de04b8031005e003400482d92262063c01f857d0a2a1d243a785d7121618fc01b403f99422a9c046403180120b642139504805f0b74004400d801a025c2e989f1033e060c01e814b002500360438009830600bc0068009006200e69fa8009002644c402783610422084c9228f4500be10d47a380928063004c02d82fa801b00348a285d70b2e54540219519002600bc898817902fe05744aa817d007201540188a4d00ba025415e8993000a01cc56b4031807245142cb91310bae2554009815d02fa05fc0069515008654641b08a4d00ae00fc018899280bb49248c48a4c80ab2d64561800517fd011e15d8a60807345142cb91310bae2554009815d02fa05fc00685932a2a010ca8c803905da264c5b38007070e06bc02a4039805e004c006816100ae45142eb815d050209342cb913112aa05f40a5817f02f25454a8c803900e22abc120805d007e27d4302873918662da401f804300ca21ec1099381008d01760318ce3187211dc59d40578656440494d821306c900e68a285972262175c4aa801302ba05f40bf8179001a5454a8c802f146a204401c80a300ca355a01cd1450bae0574140913112aa0584009814b02fe05e42ca95152a3200fc6ca873906ca084c450887b0156011c01c8ac2808f447c30291250c96436201cca61008e2862006d1450bae16542c9951500865464009802f22620d8c1af8275059a0b5c134814b248a0bfc17d8f45097a1d8c4c98179085a00c401c8071001a11ec34a80bf14c228645d58047975a4f545cf400d80260d7c1348f452a324914898804305f6264c216846302f20b5c017814b05fe1d8ca8a91450b2616541b185d7059a09d425e80310072003443a887f00e22cd41598c890c56011c86f806d0e7500e655780bf04821a54552847b068500c60bc8013027a2934047807117f62fbc5fe8bbb0dda5112017c02f0306004c0a5817f02f244c44aa805d006200e41b1827504d2059417d951900864514a8a89930d92186c1128c89000e01e4034805715c207fc3b5868d174101a6038808517ee2b1a023c7ab17ee33840388bb08073060c0098031005e) (ReplayFast.packedGroup 6 0x4fc5634027804e05ec0c08045146e00bc08f8a78805f0604088800d0f8e0b846698044804f00340c08111003e0d140138a37082a0cec53c4027803e00341a28341004e0c3c0c0824f067613e42b281810222093c01789270a16038a017c2c509f200ca013c181022200045198acd2b820cec53a401f808a00040208181022200341a283410676011c027804d0022002c5dc91bc8023060408885650a2631a46a18388801b0044569801f0682009c53b800d0302047c029402780222b4c8bc801f94c60034000807500a605ec51a802715a10046008800d00a60c6c3694011801a000403a8053030204440bd8a3501fe13e4568400d958a014c568800d14c6004453b8d7f022205dc568801114ee1d6c0068a6300da2b140298a35269222f447387db03d246ac332401180a62b14568806d001a298c00f8ad300220444077892702ee28d48748317278a21cc29991ab00e21d12008c053158a0044568401f9ce601f2006cac515a2014c00680118fb221f44148b8514990036568800d15962b14029811100fa2b4c0bb8a3527fa29dc58188e6801b1a5c017800d00a6090c0178111003e29dc18384c9002228d200fc69722f2007a008cac5005e04442818697003e00348bc8010805f1a5c5628acb00a62b440bb8a3500a229dc01c802e80a3007c5688177146a2b2c0299179004e298a00fcad3158a014c00f807d15a1007e5698ac51596014c08d800d00a22acc237801f00324b7453b80b110e249541fd8a3480a3046c035800c803311bc2268076802329dc02991770ea62b44184864f15e900360298a630022003453b8311060e4222006ca63001a044402982b7158a140c565801906ce2b4a008c11114c62b140088051067229da028c30f00a60adc281805115a10046187811100a6298c5628acb002228d203bc87125b9018e031804880eb15f40dd8021159501ce030910700b9000e00182508057000c015406d800604ba00dc003003501ae001896e8047000c01140258006009200ac003002901a60018b6080cf000c5ee4065800625f2031c003168501860018b4080bf000c595405d800612da02dc00322d50166001824680af000c48640558006243a029c0031511013e0018a54809b000c534404b80062a12024c00314fd011e0018a26808b000c5454043800628fa020c003150d00fe0018a80806f13dc973403394464464512403182a20cd48eb402da2fa002a014c4752a9237542ab401d8d5a199c880400b806600dc014800b239e2a62005ca9b0062002c00e40299452002e0148a97007e002c000802c807f000454a80330076001454c403b926619a2005c00b14d500b60a1803106262a5401980050076330c59284b9005a32ec9e28c28807700c41898001152a239c923823f15d1002e005803780522a5a005c00b236e2a72014c03700660d9c5358037005205ec54a4029953600c401b80291afe05dc5074037806e28a2014c02914ad00de0148a57153600c401b8317018900e618b8aa08023090c0084037952a06040188a0f056e00e454a8033004200c401b956118ad00de01880370f7500e654a8181016e00c401982e100420c5c082824309f20d648ce8cc2805300a4019c00b153900a60188a9b005200cc0028a95030200e4ae08a0e807345e45354033953600c400e8029806600e40148a28807300840bd8b92806700c454d803303020084591917918ae090c5cb403395361ca41448031152a00bc53583370cce00c439b807f152100be473831302860c243ad88a9048a491c353912b1036040c8d4402d80622a540028cc322f231648f2912b10e212e48748cba8053225c058817700622a5434b856f007e2a445c58a0f00522c445204029912e051444c8038804f041418b84f8803f11bc26791c525b9002e0168031004e016454a8503003e002c5358315153601441608a40804f00c40138028805b00a40188027005a00c402c801f001612e454a807d007500b6514801f02ee05a2014c01f005200bc00bc3332abe005a014c01f097200c40198a95005a00a42818013184e30a43aa830d116900ce014803102f600cc5ca89a516c900ce0148031005a0c6c07f926909f230a2014c02f005200c457c880b164900a60188181005100b6018802d00b205ec0198b91008249a45304041806200b402c89cd005e005c00f402d805e007c0188a95005212e40058cb91432273427e801314c2005e01682d12ab2005c45b403f952a03f44598a90805f00c4017817b152a00e401f831517ae2a6a01fc039006200bc0bd8a9502ee2c2c62c87d910fa20a41ad82c1178500e60188037806e00c41848a9a805f007c25c8031005e060454a803906ae0c3401dcc59169e32ea01cc031005e060454a8b73062a00e45c784f70aaa266201cc4b9003d00be018802f00b22a5401c8031005e016454a8adb16e6140c18a91cd172900e64fe8357006f0c3462c402f806200bc62a8b7316160c6c07f84f918b100be01889fd000600c41838315003e061428a85650aea25d45c890090416208c54891ab172a20fc297864f0aba2e348528b8f009a030c0a487fe803f00c454c802f00b206040bd8027006e2e54186801f203900de01888d922f62c92019c05915dd00c60018a7c80531ddc54a802909ee43a4438912b238605dc018803316ca0c6c0244033805e)) (q (ReplayFast.packedGroup 6 0x4020864f000e015400d801f0006011c0278105001a00142b98057273e093412f80150032138c8ac4019829615ac2bc868f123d00560c08111057e142438783fd0b661c0c49384990aba1bb4a1a895f280200d445c88bb1186203c42b91ab22e60a6c3b681250bce1d643ab83b1222d004e003800d0012008c00a4007800a000c023801b0042012c00380710099001e009803f000e010400d80210012012c002856b0616226c3278025214a13d427b8341111a249a009c01b0042012c38e8003008e004c02784b9124e00649db804c80331cdc00d401380361c7400987370099004e003801b0042002438e80050026043416a8b2d0082012c2ac800b00ba1252009c0070082006c0108009009615642908110800f006c01080090c92008a002c003008e015400d800900920014231800700a60084025806308ce122c01f40078092006c0c6857d08ce018c032803f00460e741da88930d0201342a2854b089e0b9c1879247022100160248003008e001c006818d001a000c0028046800f0024024855f00aa006c003804f00a2006c8bc804d0042012c0048111258221cc32491ab128e0102003c01b0042012c25c8927279221c48958003008e4d24026801b004200241448023009612e449393c910ee229c02480410676016c00e40038012001c144801702f6008c012801500a6000c00c80630025006602a801b028a00f44ab830b009a1d8c07d89448027002400b80070512006c0bd802300820124326804b002a014c25c8927279221dc4538873108605dc08881010006004c0128019009a0cf400e80270eba07f41644027895607f420740198012005c0038289003605ec01180410092193400a8053009605dc08881010006004c25c89270ab21d6c3ae84ab108a05ac01f401382f6012c0bb81110a0612e44938023008215640128145003200f402480630182193401b8873221a12c437180128033006c38e805502f6008c013805f00c6018402e80730032255c22b8519094e0a42013c4b9124e05ec02581770222008c0208559004a4f2401b8873221a12c4371876b0027004c185804c8027006c0bd804b0972249c9e48877114e21d490583750a061c7419e84e726f218fc3338013024604843558069056601bc4bf400380aa05ec025828902ee044428181010972249c01180d301ea039c00c93c910ea482c0918003008500660318061017a01ca00bc0170011004e04184e7067a051401e8957132a2c4a003c0070026013c18680088027002400980170035004e0048013002f0c340034013828a4af444c804d001f002418580068013003c532800900560032007c009001a0b440074009802e009c56a804500122b1c0008acd02f6212451b4009802e142408d800f0566009c56a80450afa002453283190026261c386823d14962dfc2fc86e3124e4b742b480f908c61aa402c8b9d0da22b32004c02715aa011400b9239146e05142bd872f0e16046c00782b312820454adb8a4f0032249c2aa8add23ea2b3453c806724aa0cd401891db1e8a491449287670422240c004819d0e6100660078a4f004e2b540228017247228dc2be85090e5e0acc07c8019130e1c3430486e3226e002a00cc569002e046c07c80592b6e003c0a2802715aa2504022830f062a25a453c80d51206019c111826128c5005e00780450222060400b800d02ee00bc1678a64802f04440c08ac7001e0b540148a64801f003c08881810065003e0138017001e2b340168145001a2b5402282c502f62b1c01c831914ca4af4058801904a500e6016802715aa005c007817b158e2b3400680452ae6261c01c83590d52308453c400f805a005c006802715aa0114000800f00660b148079055069a416c19f833914ca0fe453c4033958e00b40b38027019a0112016ca37002e00340168001006500b651b8017001a009c56a8045159a446c5274017805a005c01d8045159a009c56a8a7901d228da01dc02715aa011400b8a79062a00b401d8a652512238c8f484b9124e43a40bd8ac6807705143908115067e4af41578b0f042e409201cc33920b5005e00b8a65005700b4566802715aa011425c892700722b1c2aa84f727ce28dc0bb81110056004a01cc02715aa0604088803926220c1201cc045056e009c56a8319104255b2016c02715aa0004563803914ca00ec088802d124e01ac51b8b4f0faa29e2035c03b02ee044201dc001158e009c56a80450972249c874887d105200ec53c8315149e0b04219403b807600e455d8a648077009c56a8001158e12e4493803914ca28dc5a7801714f100e60008ac7004e2b540228a4f0052148c59f4029804e2b54088802d0052249c27b93e7019d00b630081108053009c56a85270a4a46e40674027804e2b1c01481110a0600ec51b816b156a00e487492dd178e249c2358aa901f200b201cc0450052044401c806b14ca29e418882b710fa20a43d0406b80760d9c51b403b805200e45328027158e011409f800d007620f453c403b807229940228111056e55840224029807229940138ac7008a05dc51b802f001a00a453c8233167d00a601c8a65008a009c0bb802f001a00ec566871d146e2b1c4df82430cce00a40388aa8804f0084013405186820b5408688e50a3a1ca44264039808a45e43f480068067001456340278002009c566402f946e) (q (ReplayFast.packedGroup 1 0x400d800f22f20132000c007001a000c023801b0012013c0098001003e01043278005009a0c2c18e8011214a002c55f89970c064202002c0090026) (ReplayFast.packedGroup 0 0x2e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35621 : (runProg 6 (evenMask 217) (s35621,get4 s35621 0) p35621).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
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
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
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
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h64 h72 h78 h80 h84 h87 h90 h94 h126 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35621 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3528,(R (R Z7632 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R u22 Z1111 22),(R Z4724 u126 126),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1949,(R (R Z5413 u84 84) u126 126),Z1949,Z1949⟩,⟨Z2642,(R Z6839 u94 94),Z2642,Z2642⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3767,(R Z7771 u94 94),(R (R Z188 u72 72) u84 84)⟩,⟨(R (R u90 Z1356 90) u94 94),(R (R Z4861 u8 8) u72 72),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2080,Z5755,Z2080,Z2080⟩,⟨Z2821,Z6995,Z2821,Z2821⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4003 u8 8) u72 72),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1516 u94 94),Z4998,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2248 43),(R Z6068 u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u90 Z2988 90),Z7254,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z4252,(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1768,Z5268,Z1768,Z1768⟩,⟨(R Z2457 u16 16),(R (R Z6626 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3236 u64 64),Z7489,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3614,Z7663,(R u65 Z31 65)⟩,⟨(R u87 Z1185 87),(R (R (R Z4768 u8 8) u72 72) u84 84),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1982,(R Z5670 u126 126),Z1982,Z1982⟩,⟨Z2675,(R (R Z6873 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z237 65),Z3825,(R Z7791 u94 94),(R u65 Z237 65)⟩,⟨Z1392,(R (R Z4877 u8 8) u72 72),Z1392,Z1392⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5777 u126 126),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2847,Z7018,Z2847,Z2847⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4021 u8 8) u72 72),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1588,Z5023,Z1588,Z1588⟩,⟨(R u45 Z2298 45),Z6302,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u107 Z3035 107),Z7399,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z936,Z4516,Z936,Z936⟩,⟨(R u107 Z1819 107),(R Z5301 u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2513 113),(R (R Z6708 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3326,(R Z7535 u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3671,(R (R (R Z7704 u64 64) u94 94) u128 128),(R u65 Z66 65)⟩,⟨(R u22 Z1214 22),(R (R (R Z4790 u8 8) u72 72) u84 84),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2008,(R Z5705 u126 126),Z2008,Z2008⟩,⟨(R u113 Z2725 113),Z6933,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z344,Z3862,Z7827,Z344⟩,⟨Z1430,(R (R Z4893 u8 8) u72 72),Z1430,Z1430⟩,⟨(R u43 Z2212 43),Z5808,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2879,Z7088,Z2879,Z2879⟩⟩,⟨⟨(R u45 Z633 45),(R (R (R Z4042 u8 8) u72 72) u126 126),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u87 Z1616 87),Z5051,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2320 109),(R (R Z6446 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3092,(R Z7425 u94 94),Z3092,Z3092⟩⟩,⟨⟨Z998,(R Z4584 u126 126),Z998,Z998⟩,⟨Z1858,(R Z5363 u84 84),Z1858,Z1858⟩,⟨(R u49 Z2530 49),Z6779,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3390,(R (R Z7563 u64 64) u128 128),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3719,Z7751,(R u65 Z118 65)⟩,⟨Z1292,(R (R Z4845 u8 8) u72 72),Z1292,Z1292⟩,⟨Z2048,Z5728,Z2048,Z2048⟩,⟨(R (R Z2784 u86 86) u126 126),Z6961,(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3884,(R (R Z7850 u64 64) u128 128),(R (R Z485 u14 14) u26 26)⟩,⟨Z1466,Z4936,Z1466,Z1466⟩,⟨(R u107 Z2232 107),(R Z5866 u126 126),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2942,(R Z7193 u94 94),Z2942,Z2942⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4108,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u80 Z1659 80),Z5247,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u109 Z2356 109),Z6554,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 Z3145 109),(R Z7457 u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z1093 u86 86),(R Z4644 u126 126),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1887,(R Z5387 u84 84),Z1887,Z1887⟩,⟨(R u49 Z2578 49),(R (R Z6805 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3465,(R Z7597 u94 94),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3559,Z7647,(R u65 Z19 65)⟩,⟨(R u22 Z1115 22),(R (R Z4739 u8 8) u72 72),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1962,Z5653,Z1962,Z1962⟩,⟨Z2648,(R (R Z6847 u64 64) u128 128),Z2648,Z2648⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3794,(R (R (R Z7775 u64 64) u94 94) u128 128),(R (R Z192 u72 72) u84 84)⟩,⟨Z1360,(R (R Z4865 u8 8) u72 72),Z1360,Z1360⟩,⟨Z2087,Z5760,Z2087,Z2087⟩,⟨(R u87 Z2828 87),(R (R Z7000 u64 64) u128 128),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4007 u8 8) u72 72),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1523,Z5002,Z1523,Z1523⟩,⟨(R u43 Z2252 43),Z6086,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u43 Z3002 43),(R Z7260 u94 94),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4292 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1775,(R Z5275 u126 126),Z1775,Z1775⟩,⟨(R u80 Z2479 80),(R (R Z6650 u64 64) u128 128),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R Z3258 u128 128),(R (R Z7500 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3619,Z7669,(R u1 Z37 1)⟩,⟨(R u87 Z1189 87),(R (R Z4775 u8 8) u72 72),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1988,(R Z5678 u126 126),Z1988,Z1988⟩,⟨(R Z2679 u84 84),(R (R Z6880 u64 64) u128 128),(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3830,(R (R (R Z7796 u64 64) u94 94) u128 128),(R (R Z269 u8 8) u14 14)⟩,⟨Z1408,(R (R (R Z4881 u8 8) u72 72) u126 126),Z1408,Z1408⟩,⟨Z2155,(R Z5781 u126 126),Z2155,Z2155⟩,⟨Z2859,Z7027,Z2859,Z2859⟩⟩,⟨⟨(R u80 Z596 80),(R (R Z4026 u8 8) u72 72),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1601,Z5030,Z1601,Z1601⟩,⟨(R u45 Z2306 45),Z6320,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3044 107),Z7406,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u87 Z980 87),Z4538,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1833,Z5306,Z1833,Z1833⟩,⟨(R u113 Z2517 113),Z6721,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3351,Z7546,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3677,(R Z7734 u94 94),(R u65 Z70 65)⟩,⟨(R u87 Z1236 87),(R (R (R Z4794 u8 8) u72 72) u84 84),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2017,Z5711,Z2017,Z2017⟩,⟨Z2742,Z6938,Z2742,Z2742⟩⟩,⟨⟨(R u1 Z414 1),Z3868,Z7833,(R u1 Z414 1)⟩,⟨(R Z1434 u26 26),(R (R Z4897 u8 8) u72 72),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2217 43),(R Z5830 u126 126),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z2888 u128 128),Z7103,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4047 u8 8) u72 72),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1625,(R Z5056 u126 126),Z1625,Z1625⟩,⟨(R u109 Z2324 109),(R Z6460 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3100 u128 128),(R (R Z7433 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z1002,Z4600,Z1002,Z1002⟩,⟨Z1867,(R Z5368 u84 84),Z1867,Z1867⟩,⟨(R u113 Z2550 113),(R Z6784 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3418,Z7570,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3735,Z7755,(R u65 Z128 65)⟩,⟨(R u90 Z1335 90),(R (R Z4849 u8 8) u72 72),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2052,Z5738,Z2052,Z2052⟩,⟨Z2790,Z6966,Z2790,Z2790⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z3895 u8 8) u72 72),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1477,(R Z4943 u84 84),Z1477,Z1477⟩,⟨(R u107 Z2236 107),(R Z5871 u126 126),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2952,Z7210,Z2952,Z2952⟩⟩,⟨⟨Z738,Z4120,Z738,Z738⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5253,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6574 u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R Z3153 u126 126),(R (R Z7467 u64 64) u128 128),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R u22 Z1099 22),Z4684,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u45 Z1892 45),(R Z5394 u84 84),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2602 113),(R Z6809 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3493,(R Z7601 u94 94),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,(R Z7652 u94 94),(R u65 Z23 65)⟩,⟨(R u87 Z1177 87),(R (R Z4743 u8 8) u72 72),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1967,(R Z5661 u126 126),Z1967,Z1967⟩,⟨Z2652,(R Z6852 u94 94),Z2652,Z2652⟩⟩,⟨⟨(R u1 Z200 1),Z3810,(R Z7780 u94 94),(R u1 Z200 1)⟩,⟨Z1377,(R (R Z4869 u8 8) u72 72),Z1377,Z1377⟩,⟨(R Z2098 u72 72),Z5765,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u87 Z2832 87),(R Z7004 u94 94),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4011 u8 8) u72 72),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1573,Z5007,Z1573,Z1573⟩,⟨(R u107 Z2272 107),Z6154,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u43 Z3011 43),(R (R Z7271 u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4300 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1780,Z5281,Z1780,Z1780⟩,⟨(R u49 Z2505 49),Z6682,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3263,(R (R Z7511 u64 64) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,Z7678,(R u1 Z42 1)⟩,⟨(R u87 Z1194 87),(R (R Z4779 u8 8) u72 72),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1992,(R Z5691 u126 126),Z1992,Z1992⟩,⟨(R u49 Z2694 49),(R Z6892 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z300,Z3847,(R (R Z7807 u64 64) u128 128),Z300⟩,⟨Z1412,(R (R Z4885 u8 8) u72 72),Z1412,Z1412⟩,⟨Z2178,Z5787,Z2178,Z2178⟩,⟨(R Z2866 u64 64),(R (R Z7033 u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z605,(R (R Z4032 u8 8) u72 72),Z605,Z605⟩,⟨(R u87 Z1607 87),Z5042,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2310 45),(R (R Z6348 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3056,Z7411,Z3056,Z3056⟩⟩,⟨⟨Z990,Z4554,Z990,Z990⟩,⟨Z1841,(R Z5310 u126 126),Z1841,Z1841⟩,⟨(R u113 Z2521 113),Z6733,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3359,Z7550,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3691,(R Z7738 u94 94),(R u1 Z89 1)⟩,⟨(R Z1276 u26 26),(R (R (R Z4798 u8 8) u72 72) u84 84),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2026,(R Z5715 u126 126),Z2026,Z2026⟩,⟨(R u22 Z2750 22),Z6943,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z455,Z3876,(R (R Z7839 u64 64) u128 128),Z455⟩,⟨(R u90 Z1443 90),(R (R (R Z4901 u8 8) u72 72) u126 126),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u43 Z2223 43),Z5854,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2892 u128 128),(R (R Z7136 u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u109 Z660 109),Z4076,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1636,(R Z5199 u84 84),Z1636,Z1636⟩,⟨(R u109 Z2328 109),Z6480,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3104 u128 128),Z7447,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z1006,Z4612,Z1006,Z1006⟩,⟨Z1876,(R Z5376 u84 84),Z1876,Z1876⟩,⟨(R u113 Z2554 113),(R (R Z6792 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3434,(R (R Z7577 u64 64) u128 128),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z155,Z3758,Z7761,Z155⟩,⟨(R u90 Z1342 90),(R (R Z4853 u8 8) u72 72),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2060,(R Z5745 u126 126),Z2060,Z2060⟩,⟨(R Z2809 u23 23),(R Z6973 u94 94),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z500,(R (R Z3976 u8 8) u72 72),Z500,Z500⟩,⟨Z1505,(R Z4949 u84 84),Z1505,Z1505⟩,⟨(R u107 Z2240 107),(R (R Z6028 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2963,(R Z7229 u94 94),Z2963,Z2963⟩⟩,⟨⟨(R Z749 u16 16),Z4210,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5258,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6588 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3181 u64 64),(R (R Z7478 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u22 Z1103 22),Z4700,(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨(R u109 Z1918 109),(R Z5404 u84 84),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2614 113),Z6815,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3500,(R (R Z7611 u64 64) u128 128),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3582,(R Z7656 u94 94),(R u65 Z27 65)⟩,⟨(R u87 Z1181 87),(R (R Z4747 u8 8) u72 72),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1975,Z5666,Z1975,Z1975⟩,⟨Z2665,Z6859,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z226 65),Z3818,(R (R (R Z7786 u64 64) u94 94) u128 128),(R u65 Z226 65)⟩,⟨Z1383,(R (R Z4873 u8 8) u72 72),Z1383,Z1383⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5771,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2841,(R (R (R Z7008 u64 64) u94 94) u128 128),Z2841,Z2841⟩⟩,⟨⟨Z559,(R (R Z4015 u8 8) u72 72),Z559,Z559⟩,⟨Z1579,Z5011,Z1579,Z1579⟩,⟨(R u107 Z2276 107),Z6218,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u43 Z3019 43),(R (R Z7286 u64 64) u128 128),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u22 Z895 22),Z4496,(R u22 Z895 22),(R u22 Z895 22)⟩,⟨(R u43 Z1789 43),Z5291,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2509 113),Z6694,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3322,(R (R Z7530 u64 64) u128 128),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3653,(R (R Z7684 u64 64) u128 128),(R u65 Z62 65)⟩,⟨(R u87 Z1199 87),(R (R Z4783 u8 8) u72 72),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1996,Z5699,Z1996,Z1996⟩,⟨(R u113 Z2714 113),(R Z6908 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z326 u23 23),Z3858,Z7819,(R Z326 u23 23)⟩,⟨Z1420,(R (R Z4889 u8 8) u72 72),Z1420,Z1420⟩,⟨Z2204,Z5803,Z2204,Z2204⟩,⟨Z2872,Z7069,Z2872,Z2872⟩⟩,⟨⟨Z611,(R (R Z4038 u8 8) u72 72),Z611,Z611⟩,⟨(R u87 Z1612 87),Z5047,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2314 109),Z6404,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3075 u64 64),Z7417,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z994,Z4568,Z994,Z994⟩,⟨Z1850,(R Z5357 u84 84),Z1850,Z1850⟩,⟨(R u49 Z2525 49),Z6744,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3382,Z7555,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3712,Z7744,(R u1 Z104 1)⟩,⟨(R u90 Z1283 90),(R (R Z4841 u8 8) u72 72),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2043,(R Z5723 u126 126),Z2043,Z2043⟩,⟨Z2772,(R Z6950 u94 94),Z2772,Z2772⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3880,(R (R Z7845 u64 64) u128 128),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1452 90),Z4927,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2227 107),(R Z5862 u126 126),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2921 113),(R (R Z7162 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R u78 Z699 78) 80),Z4092,(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5204 u84 84),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 Z2332 45),(R (R Z6492 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 Z3113 45),(R Z7453 u94 94),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z1042,Z4628,Z1042,Z1042⟩,⟨Z1883,(R (R Z5380 u84 84) u126 126),Z1883,Z1883⟩,⟨(R u113 Z2558 113),(R Z6797 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3460,Z7592,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3762,Z7766,(R Z164 u8 8)⟩,⟨(R u90 Z1349 90),(R (R (R Z4857 u8 8) u72 72) u126 126),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R Z2072 u8 8),Z5749,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R u87 Z2817 87),Z6980,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R (R Z3987 u8 8) u72 72) u84 84),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1510,Z4993,Z1510,Z1510⟩,⟨(R u43 Z2244 43),Z6056,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u90 Z2976 90),(R Z7248 u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4232,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1745,Z5263,Z1745,Z1745⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z6599 u64 64) u94 94) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3229,Z7483,Z3229,Z3229⟩⟩,⟨⟨(R u22 Z1107 22),(R Z4704 u126 126),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u109 Z1931 109),(R Z5409 u84 84),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2628,(R Z6820 u94 94),Z2628,Z2628⟩,⟨Z3506,Z7623,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3545,(R Z7643 u94 94),(R u1 Z14 1)⟩,⟨(R u22 Z1112 22),(R Z4732 u126 126),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1955,(R (R Z5415 u84 84) u126 126),Z1955,Z1955⟩,⟨Z2645,Z6842,Z2645,Z2645⟩⟩,⟨⟨(R Z189 u72 72),Z3769,(R Z7772 u94 94),(R Z189 u72 72)⟩,⟨(R u90 Z1357 90),(R (R Z4862 u8 8) u72 72),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨Z2081,Z5756,Z2081,Z2081⟩,⟨(R u87 Z2822 87),Z6996,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4004 u8 8) u72 72),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1517 u94 94),Z4999,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u43 Z2249 43),Z6074,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u90 Z2992 90),(R (R Z7256 u64 64) u128 128),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z4266 u84 84),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1769,Z5269,Z1769,Z1769⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6628 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3237,(R Z7492 u94 94),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3615,Z7665,(R u65 Z32 65)⟩,⟨(R u87 Z1186 87),(R (R Z4772 u8 8) u72 72),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1984,Z5671,Z1984,Z1984⟩,⟨(R Z2676 u84 84),Z6874,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R u65 Z239 65),Z3826,(R Z7792 u94 94),(R u65 Z239 65)⟩,⟨Z1393,(R (R Z4878 u8 8) u72 72),Z1393,Z1393⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5778,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2852,(R (R Z7021 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4023 u8 8) u72 72),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1591,Z5026,Z1591,Z1591⟩,⟨(R u45 Z2299 45),Z6304,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3037 107),Z7401,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z959 u23 23),Z4518,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u107 Z1827 107),Z5302,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2514 113),(R (R Z6710 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3327,(R Z7537 u94 94),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3672,(R (R Z7726 u64 64) u128 128),(R u65 Z67 65)⟩,⟨(R u22 Z1216 22),(R (R (R Z4791 u8 8) u72 72) u84 84),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2009,(R Z5707 u126 126),Z2009,Z2009⟩,⟨(R u113 Z2726 113),Z6934,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3863,(R (R Z7829 u64 64) u128 128),(R u87 Z345 87)⟩,⟨Z1431,(R (R Z4894 u8 8) u72 72),Z1431,Z1431⟩,⟨(R u43 Z2213 43),(R Z5814 u126 126),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2882,Z7091,Z2882,Z2882⟩⟩,⟨⟨(R u45 Z634 45),(R (R (R Z4043 u8 8) u72 72) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1617,(R Z5052 u126 126),Z1617,Z1617⟩,⟨(R u109 Z2321 109),(R (R Z6448 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3093,Z7426,Z3093,Z3093⟩⟩,⟨⟨Z999,Z4586,Z999,Z999⟩,⟨Z1859,(R Z5364 u84 84),Z1859,Z1859⟩,⟨(R u49 Z2531 49),Z6780,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3412,(R (R Z7566 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3722,Z7752,(R u65 Z125 65)⟩,⟨Z1293,(R (R Z4846 u8 8) u72 72),Z1293,Z1293⟩,⟨Z2049,Z5731,Z2049,Z2049⟩,⟨(R (R Z2785 u86 86) u126 126),(R Z6962 u94 94),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R u78 Z486 78),Z3885,(R (R Z7851 u64 64) u128 128),(R u78 Z486 78)⟩,⟨Z1467,(R Z4940 u84 84),Z1467,Z1467⟩,⟨(R u107 Z2233 107),Z5867,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2946,(R (R Z7201 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z715 78),Z4112,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u80 Z1668 80),Z5248,(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u109 Z2357 109),(R (R Z6566 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 Z3147 109),(R Z7458 u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u22 Z1096 22),Z4648,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1888,(R (R Z5388 u84 84) u126 126),Z1888,Z1888⟩,⟨(R u49 Z2579 49),Z6806,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3467,(R Z7598 u94 94),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3560,Z7648,(R u65 Z20 65)⟩,⟨(R u22 Z1118 22),(R (R Z4740 u8 8) u72 72),(R u22 Z1118 22),(R u22 Z1118 22)⟩,⟨Z1964,Z5654,Z1964,Z1964⟩,⟨Z2649,(R Z6848 u94 94),Z2649,Z2649⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3795,(R Z7776 u94 94),(R (R Z193 u72 72) u84 84)⟩,⟨Z1362,(R (R (R Z4866 u8 8) u72 72) u126 126),Z1362,Z1362⟩,⟨Z2089,Z5762,Z2089,Z2089⟩,⟨(R u87 Z2829 87),(R Z7001 u94 94),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4008 u8 8) u72 72),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u22 Z1528 22),Z5003,(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u107 Z2269 107),Z6094,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u43 Z3005 43),(R Z7261 u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4293 u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1776,Z5276,Z1776,Z1776⟩,⟨(R Z2482 u128 128),(R (R Z6672 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R Z3260 u128 128),Z7502,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,(R (R Z7672 u64 64) u128 128),(R u1 Z38 1)⟩,⟨(R u87 Z1190 87),(R (R Z4776 u8 8) u72 72),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1989,Z5682,Z1989,Z1989⟩,⟨(R Z2680 u84 84),(R (R Z6883 u64 64) u128 128),(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R u78 Z282 78),Z3831,Z7798,(R u78 Z282 78)⟩,⟨Z1409,(R (R Z4882 u8 8) u72 72),Z1409,Z1409⟩,⟨Z2175,Z5782,Z2175,Z2175⟩,⟨(R Z2861 u64 64),(R (R Z7030 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u80 Z597 80),(R (R Z4027 u8 8) u72 72),(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1602,Z5031,Z1602,Z1602⟩,⟨(R u45 Z2307 45),Z6334,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u107 Z3045 107),Z7407,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u87 Z981 87),Z4540,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1837,Z5307,Z1837,Z1837⟩,⟨(R u113 Z2518 113),(R Z6722 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3352,Z7547,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3680,(R Z7735 u94 94),(R u65 Z71 65)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u86 86),(R (R (R Z4795 u8 8) u72 72) u84 84),(R (R (R Z1253 u72 72) u84 84) u86 86),(R (R (R Z1253 u72 72) u84 84) u86 86)⟩,⟨Z2018,Z5712,Z2018,Z2018⟩,⟨(R u22 Z2743 22),Z6940,(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨(R u65 Z440 65),Z3873,Z7835,(R u65 Z440 65)⟩,⟨(R Z1437 u26 26),(R (R Z4898 u8 8) u72 72),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u43 Z2218 43),Z5831,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2889,(R Z7128 u94 94),Z2889,Z2889⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4048 u8 8) u72 72),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1626,(R Z5196 u84 84),Z1626,Z1626⟩,⟨(R u109 Z2325 109),Z6466,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3101 u128 128),(R (R Z7443 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z1003,Z4604,Z1003,Z1003⟩,⟨Z1869,(R (R Z5371 u84 84) u126 126),Z1869,Z1869⟩,⟨(R u113 Z2551 113),Z6788,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3420,Z7573,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3737,Z7757,(R u65 Z130 65)⟩,⟨(R u90 Z1336 90),(R (R Z4850 u8 8) u72 72),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2054,Z5740,Z2054,Z2054⟩,⟨Z2793,Z6967,Z2793,Z2793⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z3973 u8 8) u72 72),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1489,(R Z4944 u84 84),Z1489,Z1489⟩,⟨(R u107 Z2237 107),(R Z5872 u126 126),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2957,(R Z7218 u94 94),Z2957,Z2957⟩⟩,⟨⟨(R Z746 u16 16),(R Z4192 u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5254,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6577 u94 94),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3176,(R (R Z7473 u64 64) u128 128),Z3176,Z3176⟩⟩,⟨⟨(R u22 Z1100 22),(R Z4688 u126 126),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u45 Z1898 45),(R (R Z5395 u84 84) u126 126),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2603 113),Z6811,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3495,(R Z7603 u94 94),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3578,(R Z7653 u94 94),(R u65 Z24 65)⟩,⟨(R u87 Z1178 87),(R (R Z4744 u8 8) u72 72),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1968,Z5662,Z1968,Z1968⟩,⟨Z2659,(R Z6853 u94 94),Z2659,Z2659⟩⟩,⟨⟨(R u1 Z206 1),Z3811,(R (R (R Z7781 u64 64) u94 94) u128 128),(R u1 Z206 1)⟩,⟨Z1378,(R (R Z4870 u8 8) u72 72),Z1378,Z1378⟩,⟨(R Z2099 u72 72),(R Z5766 u126 126),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u87 Z2833 87),(R Z7005 u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4012 u8 8) u72 72),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1575,Z5008,Z1575,Z1575⟩,⟨(R u107 Z2273 107),Z6186,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u43 Z3015 43),(R (R Z7277 u64 64) u128 128),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4308 u84 84) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1781,Z5282,Z1781,Z1781⟩,⟨(R u113 Z2506 113),(R (R Z6686 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3317,(R Z7522 u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3637,Z7680,(R u1 Z43 1)⟩,⟨(R u87 Z1196 87),(R (R Z4780 u8 8) u72 72),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1993,Z5693,Z1993,Z1993⟩,⟨(R u113 Z2708 113),Z6897,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z315,Z3848,Z7810,Z315⟩,⟨Z1413,(R (R Z4886 u8 8) u72 72),Z1413,Z1413⟩,⟨Z2201,(R Z5788 u126 126),Z2201,Z2201⟩,⟨Z2867,(R (R Z7035 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u80 Z608 80),(R (R Z4033 u8 8) u72 72),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u87 Z1609 87),Z5043,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 Z2311 45),(R Z6366 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3067,Z7413,Z3067,Z3067⟩⟩,⟨⟨Z991,Z4560,Z991,Z991⟩,⟨Z1843,(R Z5312 u126 126),Z1843,Z1843⟩,⟨Z2522,Z6734,Z2522,Z2522⟩,⟨Z3372,(R (R Z7551 u64 64) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3707,(R Z7739 u94 94),(R u1 Z91 1)⟩,⟨(R Z1278 u26 26),(R (R Z4838 u8 8) u72 72),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2032,Z5716,Z2032,Z2032⟩,⟨(R u22 Z2754 22),(R (R Z6945 u64 64) u128 128),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨Z459,Z3877,Z7840,Z459⟩,⟨Z1446,(R (R Z4902 u8 8) u72 72),Z1446,Z1446⟩,⟨(R u43 Z2224 43),(R Z5855 u126 126),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2893,(R Z7140 u94 94),Z2893,Z2893⟩⟩,⟨⟨(R u109 Z663 109),Z4078,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1647 u64 64),(R Z5201 u84 84),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨Z2329,Z6486,Z2329,Z2329⟩,⟨Z3105,Z7448,Z3105,Z3105⟩⟩,⟨⟨Z1007,(R Z4616 u126 126),Z1007,Z1007⟩,⟨Z1879,(R Z5377 u84 84),Z1879,Z1879⟩,⟨(R u113 Z2555 113),Z6793,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3436,(R Z7588 u94 94),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z156,Z3759,(R (R Z7762 u64 64) u128 128),Z156⟩,⟨(R u90 Z1343 90),(R (R Z4854 u8 8) u72 72),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2061,Z5746,Z2061,Z2061⟩,⟨(R Z2810 u23 23),Z6975,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z3982 u8 8) u72 72),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1506,(R Z4951 u84 84),Z1506,Z1506⟩,⟨(R u107 Z2241 107),Z6044,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z2970 u26 26),Z7233,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u80 Z755 80),Z4212,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5259,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6594 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3182 u64 64),Z7479,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u22 Z1104 22),(R Z4701 u126 126),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R u109 Z1924 109),(R Z5405 u84 84),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2616 113),Z6816,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3501,Z7614,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3589,(R Z7658 u94 94),(R u65 Z28 65)⟩,⟨(R u87 Z1182 87),(R (R Z4748 u8 8) u72 72),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1976,Z5667,Z1976,Z1976⟩,⟨Z2666,(R (R Z6862 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z227 65),Z3820,(R Z7787 u94 94),(R u65 Z227 65)⟩,⟨Z1384,(R (R (R Z4874 u8 8) u72 72) u126 126),Z1384,Z1384⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z5772 u126 126),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2843,Z7010,Z2843,Z2843⟩⟩,⟨⟨Z565,(R (R Z4016 u8 8) u72 72),Z565,Z565⟩,⟨Z1582,Z5016,Z1582,Z1582⟩,⟨(R u107 Z2277 107),(R (R Z6230 u64 64) u128 128),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u107 Z3028 107),(R (R Z7289 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z907 u26 26),(R Z4508 u126 126),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u43 Z1801 43),(R Z5296 u126 126),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2510 113),Z6696,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3323,(R Z7531 u94 94),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3654,(R (R Z7686 u64 64) u128 128),(R u65 Z63 65)⟩,⟨(R u87 Z1200 87),(R (R (R Z4787 u8 8) u72 72) u84 84),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2002,(R Z5700 u126 126),Z2002,Z2002⟩,⟨(R u113 Z2718 113),Z6913,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3859,(R (R Z7822 u64 64) u128 128),(R u87 Z340 87)⟩,⟨Z1421,(R (R Z4890 u8 8) u72 72),Z1421,Z1421⟩,⟨Z2205,(R Z5805 u126 126),Z2205,Z2205⟩,⟨Z2873,(R Z7073 u94 94),Z2873,Z2873⟩⟩,⟨⟨Z615,(R (R Z4039 u8 8) u72 72),Z615,Z615⟩,⟨(R u87 Z1613 87),Z5048,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2315 109),(R Z6416 u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3077 u64 64),Z7418,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z995,Z4570,Z995,Z995⟩,⟨Z1853,(R Z5358 u84 84),Z1853,Z1853⟩,⟨(R u49 Z2526 49),Z6751,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3384,(R (R Z7556 u64 64) u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3713,(R (R Z7747 u64 64) u128 128),(R u65 Z115 65)⟩,⟨(R u90 Z1284 90),(R (R Z4842 u8 8) u72 72),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2044,Z5724,Z2044,Z2044⟩,⟨(R Z2781 u126 126),Z6955,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),Z3881,Z7846,(R (R Z482 u14 14) u26 26)⟩,⟨(R u90 Z1455 90),Z4928,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2228 107),Z5863,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2924 113),Z7163,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u78 Z702 78),Z4100,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z5205 u84 84),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u45 Z2334 45),(R Z6498 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 Z3115 45),(R Z7454 u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z1068 u23 23),Z4632,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1884,(R Z5381 u84 84),Z1884,Z1884⟩,⟨Z2574,Z6801,Z2574,Z2574⟩,⟨Z3462,Z7593,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z165,Z3763,(R (R Z7767 u64 64) u128 128),Z165⟩,⟨(R u90 Z1353 90),(R (R Z4858 u8 8) u72 72),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2076,(R Z5750 u126 126),Z2076,Z2076⟩,⟨Z2818,(R (R Z6981 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u90 Z505 90),(R (R (R Z3988 u8 8) u72 72) u84 84),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1513 u94 94),Z4994,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2245 43),Z6058,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u90 Z2982 90),Z7251,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4236,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1754,Z5264,Z1754,Z1754⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z6600 u64 64) u94 94) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3232 u64 64),(R (R Z7485 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u22 Z1108 22),Z4708,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1939,(R (R Z5410 u84 84) u126 126),Z1939,Z1939⟩,⟨Z2633,Z6824,Z2633,Z2633⟩,⟨Z3519,(R (R Z7626 u64 64) u128 128),Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3553,Z7644,(R u1 Z15 1)⟩,⟨(R u22 Z1113 22),(R (R Z4734 u8 8) u72 72),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1956,(R Z5416 u84 84),Z1956,Z1956⟩,⟨Z2646,Z6843,Z2646,Z2646⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3773,(R Z7773 u94 94),(R (R Z190 u72 72) u84 84)⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R Z4863 u8 8) u72 72),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2083,Z5758,Z2083,Z2083⟩,⟨(R u87 Z2823 87),Z6997,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4005 u8 8) u72 72),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1518,(R Z5000 u126 126),Z1518,Z1518⟩,⟨(R u43 Z2250 43),Z6078,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z2993 u126 126),(R Z7258 u94 94),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),(R Z4276 u84 84),(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨Z1772,Z5272,Z1772,Z1772⟩,⟨(R (R Z2459 u16 16) u64 64),Z6638,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3252,Z7496,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3616,(R (R Z7666 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u87 Z1187 87),(R (R Z4773 u8 8) u72 72),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1985,Z5672,Z1985,Z1985⟩,⟨(R Z2677 u84 84),Z6875,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z244,Z3828,(R (R (R Z7793 u64 64) u94 94) u128 128),Z244⟩,⟨Z1395,(R (R Z4879 u8 8) u72 72),Z1395,Z1395⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5779,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2853,Z7023,Z2853,Z2853⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4024 u8 8) u72 72),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1599,(R Z5027 u126 126),Z1599,Z1599⟩,⟨(R u45 Z2300 45),(R Z6314 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3041 107),(R Z7402 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z962 u23 23),Z4532,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u107 Z1828 107),Z5304,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2515 113),(R (R Z6712 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3328,(R (R (R Z7538 u64 64) u94 94) u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3674,(R (R Z7729 u64 64) u128 128),(R u65 Z68 65)⟩,⟨Z1219,(R (R (R Z4792 u8 8) u72 72) u84 84),Z1219,Z1219⟩,⟨Z2012,Z5708,Z2012,Z2012⟩,⟨Z2731,Z6936,Z2731,Z2731⟩⟩,⟨⟨(R u87 Z346 87),Z3864,(R (R Z7831 u64 64) u128 128),(R u87 Z346 87)⟩,⟨Z1432,(R (R Z4895 u8 8) u72 72),Z1432,Z1432⟩,⟨(R u43 Z2214 43),(R Z5816 u126 126),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2885,(R Z7098 u94 94),Z2885,Z2885⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R (R Z4044 u8 8) u72 72) u126 126),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u87 Z1618 87),Z5053,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2322 109),Z6454,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3098,Z7429,Z3098,Z3098⟩⟩,⟨⟨Z1000,Z4588,Z1000,Z1000⟩,⟨Z1861,(R Z5365 u84 84),Z1861,Z1861⟩,⟨(R u49 Z2532 49),Z6781,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3415,Z7568,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3724,(R (R Z7753 u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z1296,(R (R (R Z4847 u8 8) u72 72) u126 126),Z1296,Z1296⟩,⟨Z2050,(R Z5736 u126 126),Z2050,Z2050⟩,⟨(R (R Z2786 u86 86) u126 126),Z6963,(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨(R u90 Z488 90),Z3886,(R (R Z7852 u64 64) u128 128),(R u90 Z488 90)⟩,⟨Z1468,(R Z4941 u84 84),Z1468,Z1468⟩,⟨(R u107 Z2234 107),(R Z5868 u126 126),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2947,(R Z7206 u94 94),Z2947,Z2947⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),(R Z4114 u126 126),(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨(R (R Z1673 u94 94) u128 128),Z5249,(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z6568 u64 64) u128 128),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u109 Z3150 109),(R (R (R Z7460 u64 64) u94 94) u128 128),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u22 Z1097 22),Z4676,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1889,(R Z5389 u84 84),Z1889,Z1889⟩,⟨(R u49 Z2588 49),Z6807,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3488,(R Z7599 u94 94),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3561,Z7650,(R u65 Z21 65)⟩,⟨(R u87 Z1175 87),(R (R Z4741 u8 8) u72 72),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1965,Z5655,Z1965,Z1965⟩,⟨Z2650,(R Z6849 u94 94),Z2650,Z2650⟩⟩,⟨⟨Z194,Z3799,(R Z7777 u94 94),Z194⟩,⟨Z1365,(R (R Z4867 u8 8) u72 72),Z1365,Z1365⟩,⟨Z2092,Z5763,Z2092,Z2092⟩,⟨Z2830,(R Z7002 u94 94),Z2830,Z2830⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4009 u8 8) u72 72),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u22 Z1534 22),Z5004,(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u107 Z2270 107),(R (R Z6100 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u43 Z3007 43),(R (R (R Z7264 u64 64) u94 94) u128 128),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4294 u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1778,Z5277,Z1778,Z1778⟩,⟨(R u49 Z2497 49),Z6674,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3261 u128 128),(R Z7503 u94 94),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3632,Z7674,(R u1 Z39 1)⟩,⟨(R u87 Z1192 87),(R (R Z4777 u8 8) u72 72),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1990,(R Z5685 u126 126),Z1990,Z1990⟩,⟨(R u49 Z2682 49),Z6886,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u78 Z291 78),Z3835,(R (R Z7802 u64 64) u128 128),(R u78 Z291 78)⟩,⟨Z1410,(R (R Z4883 u8 8) u72 72),Z1410,Z1410⟩,⟨Z2176,(R Z5784 u126 126),Z2176,Z2176⟩,⟨(R Z2864 u64 64),Z7031,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z599,(R (R Z4028 u8 8) u72 72),Z599,Z599⟩,⟨(R u87 Z1603 87),(R Z5034 u126 126),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2308 45),Z6336,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3047,Z7408,Z3047,Z3047⟩⟩,⟨⟨Z982,(R Z4548 u126 126),Z982,Z982⟩,⟨Z1838,(R Z5308 u126 126),Z1838,Z1838⟩,⟨(R u113 Z2519 113),Z6723,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3353,Z7548,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z87,Z3683,(R Z7736 u94 94),Z87⟩,⟨Z1254,(R (R (R Z4796 u8 8) u72 72) u84 84),Z1254,Z1254⟩,⟨Z2020,Z5713,Z2020,Z2020⟩,⟨Z2748,Z6941,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z446 65),Z3874,(R (R Z7836 u64 64) u128 128),(R u65 Z446 65)⟩,⟨(R u90 Z1440 90),(R (R (R Z4899 u8 8) u72 72) u126 126),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2221 43),Z5834,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R Z2890 u128 128),Z7130,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u109 Z657 109),Z4056,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1627,(R Z5197 u84 84),Z1627,Z1627⟩,⟨(R u109 Z2326 109),Z6468,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3102,(R Z7444 u94 94),Z3102,Z3102⟩⟩,⟨⟨Z1004,Z4606,Z1004,Z1004⟩,⟨Z1870,(R Z5372 u84 84),Z1870,Z1870⟩,⟨(R u113 Z2552 113),Z6789,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3432,Z7574,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z139,Z3739,(R (R Z7758 u64 64) u128 128),Z139⟩,⟨(R u90 Z1337 90),(R (R Z4851 u8 8) u72 72),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2055,Z5743,Z2055,Z2055⟩,⟨Z2795,(R (R Z6970 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (R Z3974 u8 8) u72 72),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1490,(R Z4946 u84 84),Z1490,Z1490⟩,⟨(R u107 Z2238 107),(R Z5994 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2958,(R (R Z7226 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R Z747 u16 16),Z4206,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5256 u126 126),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6582 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3179 u64 64),Z7474,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u22 Z1101 22),Z4692,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u45 Z1899 45),(R Z5402 u84 84),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2604 113),Z6813,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3496,(R (R (R Z7604 u64 64) u94 94) u128 128),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3579,(R Z7654 u94 94),(R u65 Z25 65)⟩,⟨(R u87 Z1179 87),(R (R Z4745 u8 8) u72 72),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1969,Z5664,Z1969,Z1969⟩,⟨Z2660,(R Z6854 u94 94),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z221 65),Z3813,(R Z7783 u94 94),(R u65 Z221 65)⟩,⟨Z1381,(R (R Z4871 u8 8) u72 72),Z1381,Z1381⟩,⟨(R Z2100 u72 72),Z5767,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2834,(R Z7006 u94 94),Z2834,Z2834⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4013 u8 8) u72 72),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1576,Z5009,Z1576,Z1576⟩,⟨(R u107 Z2274 107),Z6188,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u43 Z3016 43),Z7278,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4492,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1782,(R Z5283 u126 126),Z1782,Z1782⟩,⟨(R u113 Z2507 113),(R (R Z6688 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3319,Z7526,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3639,(R (R Z7681 u64 64) u128 128),(R u1 Z44 1)⟩,⟨(R u87 Z1197 87),(R (R Z4781 u8 8) u72 72),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1994,(R Z5696 u126 126),Z1994,Z1994⟩,⟨(R u113 Z2712 113),(R (R Z6900 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z318,Z3849,(R (R Z7814 u64 64) u128 128),Z318⟩,⟨Z1418,(R (R (R Z4887 u8 8) u72 72) u126 126),Z1418,Z1418⟩,⟨Z2202,(R Z5800 u126 126),Z2202,Z2202⟩,⟨Z2869,(R (R Z7036 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u80 Z609 80),(R (R Z4035 u8 8) u72 72),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1610,Z5044,Z1610,Z1610⟩,⟨(R u45 Z2312 45),Z6386,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3073 u64 64),(R Z7414 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z992,Z4562,Z992,Z992⟩,⟨Z1847,(R Z5353 u84 84),Z1847,Z1847⟩,⟨(R u49 Z2523 49),Z6735,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3373,Z7552,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3708,(R (R (R Z7740 u64 64) u94 94) u128 128),(R u1 Z100 1)⟩,⟨(R Z1279 u26 26),(R (R Z4839 u8 8) u72 72),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2038,Z5721,Z2038,Z2038⟩,⟨Z2755,Z6946,Z2755,Z2755⟩⟩,⟨⟨Z463,Z3878,(R (R Z7841 u64 64) u128 128),Z463⟩,⟨Z1449,(R (R (R Z4903 u8 8) u72 72) u126 126),Z1449,Z1449⟩,⟨(R u43 Z2225 43),Z5856,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u49 Z2902 49),(R Z7141 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u109 Z664 109),Z4080,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5202 u84 84),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u45 Z2330 45),Z6488,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 Z3108 45),Z7449,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z1008,Z4617,Z1008,Z1008⟩,⟨Z1881,(R Z5378 u84 84),Z1881,Z1881⟩,⟨(R u113 Z2556 113),Z6794,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3437,Z7590,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z161,Z3760,Z7764,Z161⟩,⟨(R u90 Z1347 90),(R (R Z4855 u8 8) u72 72),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2063,Z5747,Z2063,Z2063⟩,⟨Z2815,Z6976,Z2815,Z2815⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z3983 u8 8) u72 72),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1507,Z4991,Z1507,Z1507⟩,⟨Z2242,Z6046,Z2242,Z2242⟩,⟨(R Z2971 u26 26),Z7234,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z776,Z4218,Z776,Z776⟩,⟨Z1731,Z5260,Z1731,Z1731⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R Z6597 u64 64) u94 94) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3184 u64 64),Z7480,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u22 Z1105 22),(R Z4702 u126 126),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u109 Z1925 109),(R (R Z5406 u84 84) u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2617 113),(R (R Z6817 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3503,(R (R Z7617 u64 64) u128 128),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3591,(R (R (R Z7659 u64 64) u94 94) u128 128),(R u65 Z29 65)⟩,⟨(R u87 Z1183 87),(R (R (R Z4749 u8 8) u72 72) u126 126),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1979,Z5668,Z1979,Z1979⟩,⟨Z2668,(R (R Z6868 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z232 65),Z3821,(R Z7789 u94 94),(R u65 Z232 65)⟩,⟨Z1385,(R (R Z4875 u8 8) u72 72),Z1385,Z1385⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5775,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2844,Z7012,Z2844,Z2844⟩⟩,⟨⟨Z579,(R (R Z4019 u8 8) u72 72),Z579,Z579⟩,⟨Z1584,Z5018,Z1584,Z1584⟩,⟨(R u107 Z2278 107),Z6298,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u107 Z3031 107),(R (R Z7291 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u90 Z929 90),Z4512,(R u90 Z929 90),(R u90 Z929 90)⟩,⟨(R u107 Z1815 107),Z5298,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2511 113),(R (R Z6698 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3324,(R Z7532 u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3656,(R (R Z7687 u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z1201,(R (R (R Z4788 u8 8) u72 72) u84 84),Z1201,Z1201⟩,⟨Z2003,Z5701,Z2003,Z2003⟩,⟨(R u113 Z2719 113),(R (R Z6916 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z341,Z3860,Z7823,Z341⟩,⟨Z1422,(R (R Z4891 u8 8) u72 72),Z1422,Z1422⟩,⟨Z2206,Z5806,Z2206,Z2206⟩,⟨Z2876,Z7078,Z2876,Z2876⟩⟩,⟨⟨Z618,(R (R Z4040 u8 8) u72 72),Z618,Z618⟩,⟨Z1614,(R Z5049 u126 126),Z1614,Z1614⟩,⟨(R u109 Z2316 109),Z6420,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3078 u64 64),Z7419,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z996,Z4572,Z996,Z996⟩,⟨Z1856,(R Z5360 u84 84),Z1856,Z1856⟩,⟨(R u49 Z2528 49),(R Z6755 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3385,Z7557,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3716,Z7748,(R u65 Z116 65)⟩,⟨(R u90 Z1286 90),(R (R Z4843 u8 8) u72 72),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2046,Z5726,Z2046,Z2046⟩,⟨(R (R Z2782 u86 86) u126 126),(R (R Z6958 u64 64) u128 128),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R Z483 u26 26),Z3882,(R (R Z7847 u64 64) u128 128),(R Z483 u26 26)⟩,⟨Z1458,Z4932,Z1458,Z1458⟩,⟨(R u107 Z2229 107),(R Z5864 u126 126),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2928 113),Z7165,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4102,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1656,(R (R Z5206 u84 84) u126 126),Z1656,Z1656⟩,⟨(R u45 Z2335 45),Z6518,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 Z3121 45),(R Z7455 u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u87 Z1082 87),Z4636,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1885,(R Z5382 u84 84),Z1885,Z1885⟩,⟨Z2575,Z6802,Z2575,Z2575⟩,⟨Z3463,Z7594,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z176,Z3764,(R (R Z7768 u64 64) u128 128),Z176⟩,⟨(R (R u90 Z1354 90) u94 94),(R (R Z4859 u8 8) u72 72),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2077,(R Z5752 u126 126),Z2077,Z2077⟩,⟨Z2819,(R Z6992 u94 94),Z2819,Z2819⟩⟩,⟨⟨Z512,(R (R Z4001 u8 8) u72 72),Z512,Z512⟩,⟨(R Z1514 u94 94),Z4996,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2246 43),Z6062,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2986,Z7252,Z2986,Z2986⟩⟩,⟨⟨(R u80 Z809 80),(R Z4246 u126 126),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1755,(R Z5266 u126 126),Z1755,Z1755⟩,⟨Z2435,Z6614,Z2435,Z2435⟩,⟨(R Z3234 u64 64),(R (R Z7487 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u22 Z1109 22),Z4712,(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1943,(R Z5411 u84 84),Z1943,Z1943⟩,⟨Z2636,(R (R Z6828 u64 64) u128 128),Z2636,Z2636⟩,⟨Z3522,Z7628,Z3522,Z3522⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3555,Z7645,(R u1 Z18 1)⟩,⟨(R u22 Z1114 22),(R (R (R Z4735 u8 8) u72 72) u84 84),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1959,(R (R Z5417 u84 84) u126 126),Z1959,Z1959⟩,⟨Z2647,Z6844,Z2647,Z2647⟩⟩,⟨⟨(R Z191 u84 84),Z3793,(R Z7774 u94 94),(R Z191 u84 84)⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R Z4864 u8 8) u72 72),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2086,(R Z5759 u126 126),Z2086,Z2086⟩,⟨Z2827,Z6998,Z2827,Z2827⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4006 u8 8) u72 72),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u22 Z1521 22),Z5001,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u43 Z2251 43),Z6082,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2999,(R Z7259 u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4284 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1774,Z5273,Z1774,Z1774⟩,⟨(R (R Z2460 u16 16) u64 64),Z6648,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3255,Z7497,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3618,Z7668,(R u1 Z36 1)⟩,⟨(R u87 Z1188 87),(R (R Z4774 u8 8) u72 72),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1986,Z5674,Z1986,Z1986⟩,⟨(R Z2678 u84 84),(R (R Z6877 u64 64) u128 128),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z247,Z3829,(R (R (R Z7795 u64 64) u94 94) u128 128),Z247⟩,⟨Z1407,(R (R Z4880 u8 8) u72 72),Z1407,Z1407⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5780,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2856,(R (R Z7026 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4025 u8 8) u72 72),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u87 Z1600 87),Z5028,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2301 45),(R Z6316 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3042 107),Z7405,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u87 Z979 87),Z4536,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u107 Z1830 107),(R Z5305 u126 126),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2516 113),Z6716,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3339,Z7539,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3675,(R Z7733 u94 94),(R u65 Z69 65)⟩,⟨(R (R Z1226 u8 8) u23 23),(R (R (R Z4793 u8 8) u72 72) u84 84),(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨Z2015,Z5709,Z2015,Z2015⟩,⟨Z2734,(R Z6937 u94 94),Z2734,Z2734⟩⟩,⟨⟨(R Z348 u72 72),Z3866,(R (R Z7832 u64 64) u128 128),(R Z348 u72 72)⟩,⟨Z1433,(R (R (R Z4896 u8 8) u72 72) u126 126),Z1433,Z1433⟩,⟨(R u43 Z2216 43),Z5828,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2887 u128 128),Z7102,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4046 u8 8) u72 72),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1621,(R Z5054 u126 126),Z1621,Z1621⟩,⟨(R u109 Z2323 109),(R Z6458 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3099 u128 128),Z7430,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z1001,Z4589,Z1001,Z1001⟩,⟨Z1863,(R Z5367 u84 84),Z1863,Z1863⟩,⟨(R u113 Z2549 113),Z6783,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3417,(R Z7569 u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3733,Z7754,(R u65 Z127 65)⟩,⟨Z1306,(R (R Z4848 u8 8) u72 72),Z1306,Z1306⟩,⟨Z2051,Z5737,Z2051,Z2051⟩,⟨Z2787,Z6965,Z2787,Z2787⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R Z3894 u8 8) u72 72),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1469,(R Z4942 u84 84),Z1469,Z1469⟩,⟨(R u107 Z2235 107),Z5870,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2949,Z7209,Z2949,Z2949⟩⟩,⟨⟨Z724,(R Z4116 u126 126),Z724,Z724⟩,⟨Z1678,Z5251,Z1678,Z1678⟩,⟨(R u109 Z2360 109),(R Z6572 u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 Z3151 109),Z7464,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u22 Z1098 22),Z4680,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1890,(R Z5392 u84 84),Z1890,Z1890⟩,⟨(R u49 Z2591 49),Z6808,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3489,(R Z7600 u94 94),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,(R (R Z7651 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u87 Z1176 87),(R (R Z4742 u8 8) u72 72),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1966,Z5658,Z1966,Z1966⟩,⟨Z2651,(R Z6851 u94 94),Z2651,Z2651⟩⟩,⟨⟨(R u1 Z195 1),Z3800,(R Z7778 u94 94),(R u1 Z195 1)⟩,⟨Z1371,(R (R Z4868 u8 8) u72 72),Z1371,Z1371⟩,⟨(R Z2097 u72 72),Z5764,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u87 Z2831 87),(R Z7003 u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4010 u8 8) u72 72),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1572,Z5006,Z1572,Z1572⟩,⟨(R u107 Z2271 107),(R Z6134 u94 94),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u43 Z3009 43),Z7267,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4296 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1779,Z5279,Z1779,Z1779⟩,⟨(R u49 Z2500 49),Z6676,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R Z3262 u128 128),Z7507,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3633,(R (R Z7677 u64 64) u128 128),(R u1 Z41 1)⟩,⟨(R u87 Z1193 87),(R (R Z4778 u8 8) u72 72),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1991,Z5686,Z1991,Z1991⟩,⟨(R u49 Z2688 49),Z6891,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3843,Z7804,(R (R Z296 u72 72) u86 86)⟩,⟨Z1411,(R (R Z4884 u8 8) u72 72),Z1411,Z1411⟩,⟨Z2177,Z5785,Z2177,Z2177⟩,⟨(R Z2865 u64 64),Z7032,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u80 Z602 80),(R (R Z4031 u8 8) u72 72),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1605,Z5035,Z1605,Z1605⟩,⟨(R u45 Z2309 45),(R (R Z6346 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3052,(R (R Z7410 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R Z986 u84 84),Z4552,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1840,Z5309,Z1840,Z1840⟩,⟨(R u113 Z2520 113),(R (R Z6730 u64 64) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3357,Z7549,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z88,Z3684,(R Z7737 u94 94),Z88⟩,⟨(R Z1275 u26 26),(R (R (R (R Z4797 u8 8) u72 72) u84 84) u126 126),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2021,Z5714,Z2021,Z2021⟩,⟨(R u22 Z2749 22),Z6942,(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R u65 Z449 65),Z3875,Z7838,(R u65 Z449 65)⟩,⟨(R u90 Z1442 90),(R (R Z4900 u8 8) u72 72),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u43 Z2222 43),(R Z5852 u126 126),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2891 u128 128),Z7135,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4058 u84 84),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1630,(R Z5198 u84 84),Z1630,Z1630⟩,⟨(R u109 Z2327 109),Z6478,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3103 u128 128),Z7445,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z1005,Z4608,Z1005,Z1005⟩,⟨Z1873,(R Z5373 u84 84),Z1873,Z1873⟩,⟨(R u113 Z2553 113),Z6790,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3433,Z7576,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z141,Z3756,Z7759,Z141⟩,⟨(R u90 Z1341 90),(R (R Z4852 u8 8) u72 72),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2057,Z5744,Z2057,Z2057⟩,⟨Z2808,Z6972,Z2808,Z2808⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z3975 u8 8) u72 72),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1503,(R Z4947 u84 84),Z1503,Z1503⟩,⟨(R u107 Z2239 107),Z6014,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2960,Z7228,Z2960,Z2960⟩⟩,⟨⟨(R Z748 u16 16),Z4208,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5257,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6586 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3180 u64 64),Z7475,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u22 Z1102 22),Z4696,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u45 Z1904 45),(R Z5403 u84 84),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2605 113),Z6814,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3498,Z7608,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3581,(R Z7655 u94 94),(R u65 Z26 65)⟩,⟨(R u87 Z1180 87),(R (R Z4746 u8 8) u72 72),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1973,Z5665,Z1973,Z1973⟩,⟨Z2662,(R (R (R Z6855 u64 64) u94 94) u128 128),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z225 65),Z3816,(R Z7785 u94 94),(R u65 Z225 65)⟩,⟨Z1382,(R (R Z4872 u8 8) u72 72),Z1382,Z1382⟩,⟨(R Z2101 u72 72),Z5769,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2840,(R Z7007 u94 94),Z2840,Z2840⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4014 u8 8) u72 72),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1578,(R Z5010 u126 126),Z1578,Z1578⟩,⟨(R u107 Z2275 107),(R Z6198 u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u43 Z3018 43),Z7283,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z883,Z4494,Z883,Z883⟩,⟨Z1784,Z5288,Z1784,Z1784⟩,⟨(R u113 Z2508 113),Z6690,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3321,Z7527,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3641,Z7683,(R u1 Z45 1)⟩,⟨(R u87 Z1198 87),(R (R (R Z4782 u8 8) u72 72) u126 126),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1995,Z5697,Z1995,Z1995⟩,⟨(R u113 Z2713 113),Z6905,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3854,(R (R Z7817 u64 64) u128 128),(R (R Z323 u8 8) u23 23)⟩,⟨Z1419,(R (R Z4888 u8 8) u72 72),Z1419,Z1419⟩,⟨Z2203,Z5802,Z2203,Z2203⟩,⟨Z2870,Z7043,Z2870,Z2870⟩⟩,⟨⟨(R u80 Z610 80),(R (R Z4036 u8 8) u72 72),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨Z1611,Z5046,Z1611,Z1611⟩,⟨(R u109 Z2313 109),(R (R Z6400 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3074 u64 64),Z7415,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z993,Z4566,Z993,Z993⟩,⟨Z1849,(R Z5356 u84 84),Z1849,Z1849⟩,⟨(R u49 Z2524 49),Z6743,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3375,Z7553,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3710,Z7741,(R u1 Z101 1)⟩,⟨(R u90 Z1281 90),(R (R Z4840 u8 8) u72 72),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2041,Z5722,Z2041,Z2041⟩,⟨Z2763,Z6949,Z2763,Z2763⟩⟩,⟨⟨Z474,Z3879,(R (R Z7842 u64 64) u128 128),Z474⟩,⟨(R u90 Z1451 90),(R Z4921 u84 84),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2226 107),(R Z5860 u126 126),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2916,(R (R (R Z7144 u64 64) u94 94) u128 128),Z2916,Z2916⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z4088,(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5203 u84 84),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u45 Z2331 45),(R (R Z6490 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 Z3111 45),(R (R Z7452 u64 64) u128 128),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z1009,Z4619,Z1009,Z1009⟩,⟨Z1882,(R Z5379 u84 84),Z1882,Z1882⟩,⟨(R u113 Z2557 113),Z6796,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3439,Z7591,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3761,(R (R Z7765 u64 64) u128 128),(R Z163 u8 8)⟩,⟨(R u90 Z1348 90),(R (R Z4856 u8 8) u72 72),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2066,(R Z5748 u126 126),Z2066,Z2066⟩,⟨Z2816,Z6978,Z2816,Z2816⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z3984 u8 8) u72 72),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1509,Z4992,Z1509,Z1509⟩,⟨(R u43 Z2243 43),Z6054,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z2972 u26 26),(R (R Z7237 u64 64) u128 128),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),Z4224,(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨Z1742,Z5262,Z1742,Z1742⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z6598 u64 64) u94 94) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3211,(R (R Z7482 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u22 Z1106 22),(R Z4703 u126 126),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R u109 Z1930 109),(R Z5407 u84 84),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2626,Z6819,Z2626,Z2626⟩,⟨Z3505,(R (R Z7622 u64 64) u128 128),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3613,Z7662,(R u65 Z30 65)⟩,⟨(R u87 Z1184 87),(R (R Z4750 u8 8) u72 72),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1981,Z5669,Z1981,Z1981⟩,⟨Z2671,Z6869,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z233 65),Z3823,(R (R (R Z7790 u64 64) u94 94) u128 128),(R u65 Z233 65)⟩,⟨Z1386,(R (R Z4876 u8 8) u72 72),Z1386,Z1386⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5776,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2846,(R (R Z7015 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4020 u8 8) u72 72),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1585,Z5020,Z1585,Z1585⟩,⟨Z2294,Z6300,Z2294,Z2294⟩,⟨(R u107 Z3033 107),Z7398,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),Z4514,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R u107 Z1818 107),Z5299,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2512 113),(R (R Z6700 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3325,(R Z7534 u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3660,(R Z7699 u94 94),(R u65 Z65 65)⟩,⟨(R u22 Z1212 22),(R (R (R Z4789 u8 8) u72 72) u84 84),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2006,Z5704,Z2006,Z2006⟩,⟨(R u113 Z2720 113),Z6932,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3861,(R (R Z7826 u64 64) u128 128),(R u87 Z343 87)⟩,⟨Z1423,(R (R (R Z4892 u8 8) u72 72) u126 126),Z1423,Z1423⟩,⟨(R u43 Z2210 43),Z5807,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2878,(R (R Z7081 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u45 Z631 45),(R (R (R Z4041 u8 8) u72 72) u126 126),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u87 Z1615 87),Z5050,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2317 109),Z6434,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3087,(R (R Z7422 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨Z997,(R Z4582 u126 126),Z997,Z997⟩,⟨Z1857,(R (R Z5361 u84 84) u126 126),Z1857,Z1857⟩,⟨(R u49 Z2529 49),(R (R Z6763 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3388,Z7558,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3718,Z7750,(R u65 Z117 65)⟩,⟨(R u90 Z1287 90),(R (R Z4844 u8 8) u72 72),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2047,Z5727,Z2047,Z2047⟩,⟨(R Z2783 u86 86),Z6959,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3883,(R (R Z7848 u64 64) u128 128),(R (R Z484 u14 14) u26 26)⟩,⟨(R Z1464 u84 84),(R Z4935 u126 126),(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨(R u107 Z2230 107),Z5865,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2937 113),(R (R Z7169 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4104,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u80 Z1657 80),(R Z5207 u84 84),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u45 Z2337 45),(R Z6534 u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 Z3143 109),(R Z7456 u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u87 Z1083 87),Z4640,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1886,(R Z5384 u84 84),Z1886,Z1886⟩,⟨(R u49 Z2576 49),Z6803,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3464,(R (R Z7596 u64 64) u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z182,Z3765,(R Z7769 u94 94),Z182⟩,⟨(R (R u90 Z1355 90) u94 94),(R (R Z4860 u8 8) u72 72),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2078,Z5754,Z2078,Z2078⟩,⟨(R u87 Z2820 87),Z6994,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4002 u8 8) u72 72),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1515 u94 94),Z4997,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2247 43),(R Z6066 u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u90 Z2987 90),Z7253,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R Z4248 u126 126),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1756,Z5267,Z1756,Z1756⟩,⟨(R Z2456 u64 64),Z6616,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3235 u64 64),(R (R Z7488 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u22 Z1110 22),(R Z4716 u126 126),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1946,(R Z5412 u84 84),Z1946,Z1946⟩,⟨Z2639,(R Z6830 u94 94),Z2639,Z2639⟩,⟨Z3524,(R (R Z7629 u64 64) u128 128),Z3524,Z3524⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35621 ok35621)
