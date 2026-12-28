import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s30013 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 216393) (lf 3589) (lf 3589)) (node (lf 31321313929) (lf 26892341306) (lf 31321313929) (lf 31321313929)) (node (lf 8036632797480068) (lf 8952252160589908) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 27037223) (lf 22296426534) (lf 27037223) (lf 27037223))) (node (node (lf 13764332424324) (lf 210303) (lf 13764332424324) (lf 13764332424324)) (node (lf 23802498703) (lf 7893826718952472) (lf 23802498703) (lf 23802498703)) (node (lf 58041037) (lf 16248990390376) (lf 58041037) (lf 58041037)) (node (lf 17486886587598) (lf 13492657617968) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 77335) (lf 21918969886) (lf 77335) (lf 77335)) (node (lf 7664848407) (lf 7190414955148318) (lf 7664848407) (lf 7664848407)) (node (lf 45591) (lf 6203738553337870) (lf 45591) (lf 45591)) (node (lf 6777925769845846072) (lf 16248963387452) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 11817509) (lf 25809682456) (lf 11817509) (lf 11817509)) (node (lf 31291) (lf 6768204634420270) (lf 31291) (lf 31291)) (node (lf 59095765) (lf 11429460593700) (lf 59095765) (lf 59095765)) (lf 222127))) (node (node (node (lf 83603) (lf 210263) (lf 83603) (lf 83603)) (node (lf 6556273527833738) (lf 28506630216) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 14112033289) (lf 14522669618212) (lf 14112033289) (lf 14112033289)) (node (lf 27562537) (lf 8174891796815914) (lf 27562537) (lf 27562537))) (node (node (lf 44906123) (lf 51204136) (lf 44906123) (lf 44906123)) (node (lf 17064495) (lf 13764327936024) (lf 17064495) (lf 17064495)) (node (lf 32132931215) (lf 5992631513925640) (lf 32132931215) (lf 32132931215)) (node (lf 28615217) (lf 15966836652082) (lf 28615217) (lf 28615217))) (node (node (lf 14955017) (lf 12806293058614) (lf 14955017) (lf 14955017)) (node (lf 16929735402646) (lf 8950870523287582) (lf 16929735402646) (lf 16929735402646)) (node (lf 126663) (lf 12113702576142) (lf 126663) (lf 126663)) (node (lf 13378873891805276) (lf 16799258171454) (lf 13378873891805276) (lf 13378873891805276))) (node (node (lf 24607805063) (lf 27690310686) (lf 24607805063) (lf 24607805063)) (node (lf 8471211551) (lf 8952247060316206) (lf 8471211551) (lf 8471211551)) (node (lf 34553051857) (lf 8174890991509540) (lf 34553051857) (lf 34553051857)) (lf 198949))) (node (node (node (lf 43330181) (lf 197987) (lf 43330181) (lf 43330181)) (node (lf 23801976485) (lf 34150087776) (lf 23801976485) (lf 23801976485)) (node (lf 31327621769) (lf 14523744937002) (lf 31327621769) (lf 31327621769)) (node (lf 65919723) (lf 14316489177130) (lf 65919723) (lf 65919723))) (node (node (lf 23529856651) (lf 52465731) (lf 23529856651) (lf 23529856651)) (node (lf 32664022707) (lf 6766965536346142) (lf 32664022707) (lf 32664022707)) (node (lf 25469517) (lf 8174474916549640) (lf 25469517) (lf 25469517)) (node (lf 30729813) (lf 15967641958456) (lf 30729813) (lf 30729813))) (node (node (lf 81563) (lf 15418170064954) (lf 81563) (lf 81563)) (node (lf 14963225) (lf 12529524829224) (lf 14963225) (lf 14963225)) (node (lf 56994505) (lf 6274108103346196) (lf 56994505) (lf 56994505)) (lf 9024756340350174)) (node (node (lf 14105727527) (lf 34135407656) (lf 14105727527) (lf 14105727527)) (node (lf 17071665) (lf 8951423500331062) (lf 17071665) (lf 17071665)) (node (lf 118467) (lf 8386546981433380) (lf 118467) (lf 118467)) (lf 201009))) (node (node (node (lf 52252295) (lf 211321) (lf 52252295) (lf 52252295)) (node (lf 6589009423) (lf 6133920906631192) (lf 6589009423) (lf 6589009423)) (node (lf 54367883) (lf 16246164740152) (lf 54367883) (lf 54367883)) (node (lf 16317982808236) (lf 9023439901874218) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 47000211) (lf 66684542) (lf 47000211) (lf 47000211)) (node (lf 16020005) (lf 6767377853209630) (lf 16020005) (lf 16020005)) (node (lf 108179) (lf 16373517940744) (lf 108179) (lf 108179)) (node (lf 31254071) (lf 9023441780922424) (lf 31254071) (lf 31254071))) (node (node (lf 29838095510) (lf 14595952257100) (lf 29838095510) (lf 29838095510)) (node (lf 8471737907) (lf 8951421621282856) (lf 8471737907) (lf 8471737907)) (node (lf 113307) (lf 12664263700500) (lf 113307) (lf 113307)) (lf 33878625)) (node (node (lf 31317118629) (lf 27426068526) (lf 31317118629) (lf 31317118629)) (node (lf 104131) (lf 13769696645184) (lf 104131) (lf 104131)) (node (lf 26511909) (lf 8390120394250276) (lf 26511909) (lf 26511909)) (lf 220475)))) (node (node (node (node (lf 69253) (lf 215373) (lf 69253) (lf 69253)) (node (lf 8175441434724488) (lf 30113579066) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 60658375) (lf 15348101308424) (lf 60658375) (lf 60658375)) (node (lf 61197991) (lf 16240104994854) (lf 61197991) (lf 61197991))) (node (node (lf 71179) (lf 217471) (lf 71179) (lf 71179)) (node (lf 32123999911) (lf 7190414149841944) (lf 32123999911) (lf 32123999911)) (node (lf 8318658068976836) (lf 17624993693812) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 17486885526702) (lf 8600953361059888) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 40185491) (lf 14044989790248) (lf 40185491) (lf 40185491)) (node (lf 5586648824694721558) (lf 8949633572697118) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 6165082517612825622) (lf 8314800894396430) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 63035) (lf 16386939738172) (lf 63035) (lf 63035))) (node (node (lf 8033879178167428) (lf 28494047256) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 31277) (lf 7894104549651502) (lf 31277) (lf 31277)) (node (lf 113365) (lf 6204153822991396) (lf 113365) (lf 113365)) (lf 208137))) (node (node (node (lf 9703941) (lf 218455) (lf 9703941) (lf 9703941)) (node (lf 8245948290253962) (lf 27702369356) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 28104298181) (lf 28362962980) (lf 28104298181) (lf 28104298181)) (node (lf 31333140680) (lf 9019316733239338) (lf 31333140680) (lf 31333140680))) (node (node (lf 88709) (lf 51207214) (lf 88709) (lf 88709)) (node (lf 10700453750265896) (lf 7895338547451928) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 7825252091006094) (lf 11288264067080) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 12956659814015024) (lf 17616110385202) (lf 12956659814015024) (lf 12956659814015024))) (node (node (lf 24870465161) (lf 13770115551286) (lf 24870465161) (lf 24870465161)) (node (lf 17068599) (lf 15414400696350) (lf 17068599) (lf 17068599)) (node (lf 111193) (lf 8597237945885710) (lf 111193) (lf 111193)) (node (lf 13378460767533116) (lf 9023443391535172) (lf 13378460767533116) (lf 13378460767533116))) (node (node (lf 6415535501558918) (lf 34132786206) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 17062196767) (lf 7260786921075766) (lf 17062196767) (lf 17062196767)) (node (lf 17622443342040) (lf 9019315927932964) (lf 17622443342040) (lf 17622443342040)) (lf 208165))) (node (node (node (lf 3936775) (lf 207209) (lf 3936775) (lf 3936775)) (node (lf 31855040165) (lf 6555171302161432) (lf 31855040165) (lf 31855040165)) (node (lf 8177095005538440) (lf 16795916888106) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62772939) (lf 16790399776810) (lf 62772939) (lf 62772939))) (node (node (lf 27824823943) (lf 54041667) (lf 27824823943) (lf 27824823943)) (node (lf 16655124874386) (lf 7470652983365662) (lf 16655124874386) (lf 16655124874386)) (node (lf 30253883081) (lf 12112897269768) (lf 30253883081) (lf 30253883081)) (node (lf 59989) (lf 17616915691576) (lf 59989) (lf 59989))) (node (node (lf 41760403) (lf 17479754382394) (lf 41760403) (lf 41760403)) (node (lf 16257413657) (lf 8949634914874408) (lf 16257413657) (lf 16257413657)) (node (lf 56988313) (lf 9018489146722324) (lf 56988313) (lf 56988313)) (lf 17557085609182)) (node (node (lf 6587435529) (lf 25814925356) (lf 6587435529) (lf 6587435529)) (node (lf 5769115597764849712) (lf 13219135520826) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 120483) (lf 15964957603876) (lf 120483) (lf 120483)) (lf 214325))) (node (node (node (lf 9291426234108932) (lf 217465) (lf 9291426234108932) (lf 9291426234108932)) (node (lf 6319525391) (lf 7259820821862424) (lf 6319525391) (lf 6319525391)) (node (lf 14651005509) (lf 16792278842936) (lf 14651005509) (lf 14651005509)) (node (lf 122479) (lf 12668021796912) (lf 122479) (lf 122479))) (node (node (lf 76309) (lf 15419375140888) (lf 76309) (lf 76309)) (node (lf 30700069) (lf 11978426833950) (lf 30700069) (lf 30700069)) (node (lf 6128138514200037396) (lf 16373517941768) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 64874167) (lf 31165807676) (lf 64874167) (lf 64874167))) (node (node (lf 17055257) (lf 15421668114516) (lf 17055257) (lf 17055257)) (node (lf 5660817894048293914) (lf 7894104281216044) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 108187) (lf 16237689075732) (lf 108187) (lf 108187)) (lf 33866305)) (node (node (lf 24874667657) (lf 45674542) (lf 24874667657) (lf 24874667657)) (node (lf 11427678725) (lf 14182013508672) (lf 11427678725) (lf 11427678725)) (node (lf 61196965) (lf 6204154091426854) (lf 61196965) (lf 61196965)) (lf 211265)))) (node (node (node (node (lf 99973) (lf 215375) (lf 99973) (lf 99973)) (node (lf 5372024291182269986) (lf 27430787136) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 102985) (lf 16236078480904) (lf 102985) (lf 102985)) (node (lf 64868007) (lf 17614499773478) (lf 64868007) (lf 64868007))) (node (node (lf 19682827) (lf 42807320) (lf 19682827) (lf 19682827)) (node (lf 16378903745702) (lf 12802255254552) (lf 16378903745702) (lf 16378903745702)) (node (lf 6020121941324106766) (lf 9776435043336) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 33873513) (lf 12668290232370) (lf 33873513) (lf 33873513))) (node (node (lf 41758355) (lf 17480963652648) (lf 41758355) (lf 41758355)) (node (lf 24878343831) (lf 13215377424414) (lf 24878343831) (lf 24878343831)) (node (lf 126681) (lf 6485625849009166) (lf 126681) (lf 126681)) (node (lf 66975419) (lf 17624163474492) (lf 66975419) (lf 66975419))) (node (node (lf 5298136284355380230) (lf 22590017566) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 17062723131) (lf 13217524908078) (lf 17062723131) (lf 17062723131)) (node (lf 65119) (lf 7330053738222628) (lf 65119) (lf 65119)) (lf 204047))) (node (node (node (lf 18106885) (lf 218459) (lf 18106885) (lf 18106885)) (node (lf 14642600491) (lf 34144844876) (lf 14642600491) (lf 14642600491)) (node (lf 28104298121) (lf 15971281588260) (lf 28104298121) (lf 28104298121)) (node (lf 31333126312) (lf 12667217014826) (lf 31333126312) (lf 31333126312))) (node (node (lf 73231) (lf 51211318) (lf 73231) (lf 73231)) (node (lf 25950509737) (lf 14588961663000) (lf 25950509737) (lf 25950509737)) (node (lf 107089) (lf 5992768952880136) (lf 107089) (lf 107089)) (node (lf 6669628066400871474) (lf 8177091893829682) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 12664958429320) (lf 24470417462) (lf 12664958429320) (lf 12664958429320)) (node (lf 8739122713) (lf 7259960408300584) (lf 8739122713) (lf 8739122713)) (node (lf 23374361) (lf 16374323247118) (lf 23374361) (lf 23374361)) (node (lf 17076903487) (lf 9023170124238928) (lf 17076903487) (lf 17076903487))) (node (node (lf 8104935922943110) (lf 25008567336) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 17062190623) (lf 7190830493237302) (lf 17062190623) (lf 17062190623)) (node (lf 6381115388755739682) (lf 8386134664569892) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 204071))) (node (node (node (lf 37556871) (lf 213361) (lf 37556871) (lf 37556871)) (node (lf 62218925) (lf 10878109891608) (lf 62218925) (lf 62218925)) (node (lf 104011) (lf 29976722480) (lf 104011) (lf 104011)) (node (lf 121453) (lf 15965762911274) (lf 121453) (lf 121453))) (node (node (lf 14177456166022) (lf 58803808) (lf 14177456166022) (lf 14177456166022)) (node (lf 14968341) (lf 6133921711937566) (lf 14968341) (lf 14968341)) (node (lf 30119664840) (lf 12250336224264) (lf 30119664840) (lf 30119664840)) (node (lf 32946899156) (lf 16792278826040) (lf 32946899156) (lf 32946899156))) (node (node (lf 49100427) (lf 15419385626688) (lf 49100427) (lf 49100427)) (node (lf 25952611993) (lf 7472853348814888) (lf 25952611993) (lf 25952611993)) (node (lf 63069) (lf 12114507882516) (lf 63069) (lf 63069)) (lf 33881697)) (node (node (lf 14103628297) (lf 28499290156) (lf 14103628297) (lf 14103628297)) (node (lf 67207856) (lf 8950874281383994) (lf 67207856) (lf 67207856)) (node (lf 8530729332999330) (lf 17614231336996) (lf 8530729332999330) (lf 8530729332999330)) (lf 213303))) (node (node (node (lf 9293627408781828) (lf 201607) (lf 9293627408781828) (lf 9293627408781828)) (node (lf 14910510607) (lf 7189589516114968) (lf 14910510607) (lf 14910510607)) (node (lf 11688645606021700) (lf 31730751548) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 33349167) (lf 23638603824) (lf 33349167) (lf 33349167))) (node (node (lf 9716662359303172) (lf 26212364312) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 30702101) (lf 7190140077239326) (lf 30702101) (lf 30702101)) (node (lf 32939281045) (lf 8319473013542920) (lf 32939281045) (lf 32939281045)) (node (lf 17487962426550) (lf 15969252575292) (lf 17487962426550) (lf 17487962426550))) (node (node (lf 18979) (lf 30115950688) (lf 18979) (lf 18979)) (node (lf 33603544234) (lf 14591646017580) (lf 33603544234) (lf 33603544234)) (node (lf 8811378329097370) (lf 16787446987796) (lf 8811378329097370) (lf 8811378329097370)) (lf 67501280)) (node (node (lf 23800924809) (lf 26891292726) (lf 23800924809) (lf 23800924809)) (node (lf 28642218693) (lf 8951425916250184) (lf 28642218693) (lf 28642218693)) (node (lf 64342725) (lf 12116923801638) (lf 64342725) (lf 64342725)) (lf 222127)))) (node (node (node (node (lf 99975) (lf 214357) (lf 99975) (lf 99975)) (node (lf 25144153739) (lf 50393152) (lf 25144153739) (lf 25144153739)) (node (lf 14114132549) (lf 16246153730062) (lf 14114132549) (lf 14114132549)) (node (lf 31773287) (lf 8319477040074790) (lf 31773287) (lf 31773287))) (node (node (lf 104075) (lf 42810398) (lf 104075) (lf 104075)) (node (lf 16378768215182) (lf 13214572118040) (lf 16378768215182) (lf 16378768215182)) (node (lf 32132931275) (lf 5991532002289672) (lf 32132931275) (lf 32132931275)) (node (lf 29139505) (lf 8386548860481586) (lf 29139505) (lf 29139505))) (node (node (lf 48049799) (lf 14182429793324) (lf 48049799) (lf 48049799)) (node (lf 24608853655) (lf 13765133242398) (lf 24608853655) (lf 24608853655)) (node (lf 108183) (lf 8315213211259918) (lf 108183) (lf 108183)) (node (lf 33876589) (lf 16245742149694) (lf 33876589) (lf 33876589))) (node (node (lf 5299825684776764422) (lf 25005945886) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 8740691487) (lf 7473266470984750) (lf 8740691487) (lf 8740691487)) (node (lf 130783) (lf 9018903611069476) (lf 130783) (lf 130783)) (lf 213273))) (node (node (node (lf 51712645) (lf 215393) (lf 51712645) (lf 51712645)) (node (lf 8200149541) (lf 30120394836) (lf 8200149541) (lf 8200149541)) (node (lf 31329718981) (lf 16795915315236) (lf 31329718981) (lf 31329718981)) (node (lf 28628523) (lf 8316179042037802) (lf 28628523) (lf 28628523))) (node (node (lf 9505146761122822) (lf 50415168) (lf 9505146761122822) (lf 9505146761122822)) (node (lf 25816291496) (lf 17475181277208) (lf 25816291496) (lf 25816291496)) (node (lf 21274185) (lf 8314937528044552) (lf 21274185) (lf 21274185)) (node (lf 64874163) (lf 9023990731434034) (lf 64874163) (lf 64874163))) (node (node (lf 14868143221896) (lf 13768902611002) (lf 14868143221896) (lf 14868143221896)) (node (lf 16255315481) (lf 6556822717099048) (lf 16255315481) (lf 16255315481)) (node (lf 31765065) (lf 8317824551395342) (lf 31765065) (lf 31765065)) (node (lf 6886012573489609790) (lf 9023997979191400) (lf 6886012573489609790) (lf 6886012573489609790))) (node (node (lf 5513169417) (lf 27692932136) (lf 5513169417) (lf 5513169417)) (node (lf 8740698681) (lf 8950598866604086) (lf 8740698681) (lf 8740698681)) (node (lf 117443) (lf 12666411708452) (lf 117443) (lf 117443)) (lf 199979))) (node (node (node (lf 39657095) (lf 219505) (lf 39657095) (lf 39657095)) (node (lf 6589011495) (lf 7048439709847576) (lf 6589011495) (lf 6589011495)) (node (lf 54368971) (lf 16247773255728) (lf 54368971) (lf 54368971)) (node (lf 28613165) (lf 8319477576945706) (lf 28613165) (lf 28613165))) (node (node (lf 75283) (lf 61507) (lf 75283) (lf 75283)) (node (lf 30702131) (lf 11840987879454) (lf 30702131) (lf 30702131)) (node (lf 58963) (lf 18269894664) (lf 58963) (lf 58963)) (node (lf 31780467) (lf 8599305167347768) (lf 31780467) (lf 31780467))) (node (node (lf 81439) (lf 14595423774792) (lf 81439) (lf 81439)) (node (lf 25818393752) (lf 7473128226723880) (lf 25818393752) (lf 25818393752)) (node (lf 6237280849675981850) (lf 6486176410133524) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 17347441217)) (node (node (lf 14107824649) (lf 24473267246) (lf 14107824649) (lf 14107824649)) (node (lf 36419) (lf 8952248670928954) (lf 36419) (lf 36419)) (node (lf 28625477) (lf 8177090014781476) (lf 28625477) (lf 28625477)) (lf 210235))) (node (node (node (lf 22722974341) (lf 215421) (lf 22722974341) (lf 22722974341)) (node (lf 14914706959) (lf 7049401782529048) (lf 14914706959) (lf 14914706959)) (node (lf 53843653) (lf 34415116348) (lf 53843653) (lf 53843653)) (node (lf 34288293551) (lf 16241447172144) (lf 34288293551) (lf 34288293551))) (node (node (lf 55915157) (lf 13765814292510) (lf 55915157) (lf 55915157)) (node (lf 10844765591980052) (lf 12528182651934) (lf 10844765591980052) (lf 10844765591980052)) (node (lf 8599858840176788) (lf 9023435338471432) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 6777925770117435448) (lf 15970863194172) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 85667) (lf 23125317656) (lf 85667) (lf 85667)) (node (lf 17205014647962) (lf 6767929756511278) (lf 17205014647962) (lf 17205014647962)) (node (lf 49757) (lf 9023986704902164) (lf 49757) (lf 49757)) (lf 201987)) (node (node (lf 31317117577) (lf 30112530486) (lf 31317117577) (lf 31317117577)) (node (lf 28642216581) (lf 15420574711884) (lf 28642216581) (lf 28642216581)) (node (lf 29151847) (lf 12254363280422) (lf 29151847) (lf 29151847)) (lf 206149))))) (node (node (node (node (node (lf 5637) (lf 218441) (lf 5637) (lf 5637)) (node (lf 6486041818646664) (lf 27429214266) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 101959) (lf 17484844953696) (lf 101959) (lf 101959)) (node (lf 62771943) (lf 13491315439654) (lf 62771943) (lf 62771943))) (node (node (lf 13766479907972) (lf 211867) (lf 13766479907972) (lf 13766479907972)) (node (lf 32124526247) (lf 12527377345560) (lf 32124526247) (lf 32124526247)) (node (lf 62235341) (lf 16798746208360) (lf 62235341) (lf 62235341)) (node (lf 17486886587566) (lf 16241447173168) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 8139287) (lf 17476666063902) (lf 8139287) (lf 8139287)) (node (lf 15986880039) (lf 7471889933956126) (lf 15986880039) (lf 15986880039)) (node (lf 61011) (lf 11289068849166) (lf 61011) (lf 61011)) (node (lf 128635) (lf 16386402865212) (lf 128635) (lf 128635))) (node (node (lf 5263725831013024772) (lf 26883428376) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 16021037) (lf 7049679613228078) (lf 16021037) (lf 16021037)) (node (lf 59095757) (lf 8174203796737060) (lf 59095757) (lf 59095757)) (lf 198921))) (node (node (node (lf 99987) (lf 213335) (lf 99987) (lf 99987)) (node (lf 8245948290520738) (lf 30117249096) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 14114132489) (lf 15347303339044) (lf 14114132489) (lf 14114132489)) (node (lf 16267907625) (lf 8315629286219818) (lf 16267907625) (lf 16267907625))) (node (node (lf 53302923) (lf 45172268) (lf 53302923) (lf 53302923)) (node (lf 12868137) (lf 8950594840072216) (lf 12868137) (lf 12868137)) (node (lf 32132404935) (lf 6203737748031496) (lf 32132404935) (lf 32132404935)) (node (lf 27566641) (lf 16241715607602) (lf 27566641) (lf 27566641))) (node (node (lf 5047131659050690568) (lf 13425310200886) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 16929735396502) (lf 7895889108576286) (lf 16929735396502) (lf 16929735396502)) (node (lf 102039) (lf 12113703100430) (lf 102039) (lf 102039)) (node (lf 13378873891805244) (lf 17624968783934) (lf 13378873891805244) (lf 13378873891805244))) (node (node (lf 31052357287) (lf 28495620126) (lf 31052357287) (lf 31052357287)) (node (lf 17062196791) (lf 17478134067246) (lf 17062196791) (lf 17062196791)) (node (lf 34553049809) (lf 8315628480913444) (lf 34553049809) (lf 34553049809)) (lf 199973))) (node (node (node (lf 51718789) (lf 200035) (lf 51718789) (lf 51718789)) (node (lf 46488235) (lf 66649208) (lf 46488235) (lf 46488235)) (node (lf 31329718921) (lf 28364535850) (lf 31329718921) (lf 31329718921)) (node (lf 62248651) (lf 15965762910250) (lf 62248651) (lf 62248651))) (node (node (lf 27824823947) (lf 52528712) (lf 27824823947) (lf 27824823947)) (node (lf 12806297306258) (lf 7048440515153950) (lf 12806297306258) (lf 12806297306258)) (node (lf 25469513) (lf 8315212405953544) (lf 25469513) (lf 25469513)) (node (lf 31779413) (lf 16242520913976) (lf 31779413) (lf 31779413))) (node (node (lf 79507) (lf 15419384053818) (lf 79507) (lf 79507)) (node (lf 31748649) (lf 8949360036965416) (lf 31748649) (lf 31748649)) (node (lf 56994457) (lf 6485214337452052) (lf 56994457) (lf 56994457)) (lf 17626477227230)) (node (node (lf 7661178377) (lf 23398997036) (lf 7661178377) (lf 7661178377)) (node (lf 17070649) (lf 15417621921846) (lf 17070649) (lf 17070649)) (node (lf 118435) (lf 8597653215539236) (lf 118435) (lf 118435)) (lf 203057))) (node (node (node (lf 6977933276680327) (lf 213369) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 14911036967) (lf 6415395885439000) (lf 14911036967) (lf 14911036967)) (node (lf 8247326714725514) (lf 16383603694648) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 31871047852) (lf 9023989657692202) (lf 31871047852) (lf 31871047852))) (node (node (lf 47001235) (lf 11222520970264) (lf 47001235) (lf 47001235)) (node (lf 16019989) (lf 7189590321421342) (lf 16019989) (lf 16019989)) (node (lf 109141) (lf 16785836374024) (lf 109141) (lf 109141)) (node (lf 33353271) (lf 9023991536740408) (lf 33353271) (lf 33353271))) (node (node (lf 29838095502) (lf 14595960645708) (lf 29838095502) (lf 29838095502)) (node (lf 8471737899) (lf 15415742873640) (lf 8471737899) (lf 8471737899)) (node (lf 128735) (lf 8316176089247764) (lf 128735) (lf 128735)) (lf 33878593)) (node (node (lf 24876765863) (lf 27694505006) (lf 24876765863) (lf 24876765863)) (node (lf 100933) (lf 7473131447949376) (lf 100933) (lf 100933)) (node (lf 62247653) (lf 8601226628356132) (lf 62247653) (lf 62247653)) (lf 203071)))) (node (node (node (node (lf 71301) (lf 216397) (lf 71301) (lf 71301)) (node (lf 8175442375035016) (lf 48820282) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 52792967) (lf 15971274248200) (lf 52792967) (lf 52792967)) (node (lf 64872167) (lf 16789862905894) (lf 64872167) (lf 64872167))) (node (node (lf 11279883) (lf 219519) (lf 11279883) (lf 11279883)) (node (lf 32123999887) (lf 7260782894543896) (lf 32123999887) (lf 32123999887)) (node (lf 106063) (lf 5780013451320328) (lf 106063) (lf 106063)) (node (lf 29153897) (lf 8601228238968880) (lf 29153897) (lf 29153897))) (node (node (lf 41759383) (lf 14178781253667) (lf 41759383) (lf 41759383)) (node (lf 5588619561984091158) (lf 7050089782607902) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 111315) (lf 8385169639098382) (lf 111315) (lf 111315)) (node (lf 33355323) (lf 16799258171452) (lf 33355323) (lf 33355323))) (node (node (lf 15690632610948) (lf 30104666136) (lf 15690632610948) (lf 15690632610948)) (node (lf 8740697655) (lf 12805208044590) (lf 8740697655) (lf 8740697655)) (node (lf 113357) (lf 6485628801799204) (lf 113357) (lf 113357)) (lf 197903))) (node (node (node (lf 18092549) (lf 210267) (lf 18092549) (lf 18092549)) (node (lf 88621) (lf 28507678796) (lf 88621) (lf 88621)) (node (lf 31325523653) (lf 29973575716) (lf 31325523653) (lf 31325523653)) (node (lf 31333140648) (lf 12254899627050) (lf 31333140648) (lf 31333140648))) (node (node (lf 105093) (lf 47737891) (lf 105093) (lf 105093)) (node (lf 23802501801) (lf 14039205845016) (lf 23802501801) (lf 23802501801)) (node (lf 8389164252632206) (lf 8174062599686152) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 12956659812966448) (lf 15966836653106) (lf 12956659812966448) (lf 12956659812966448))) (node (node (lf 24870464137) (lf 14044993460278) (lf 24870464137) (lf 24870464137)) (node (lf 14970409) (lf 17475986583582) (lf 14970409) (lf 14970409)) (node (lf 25473621) (lf 8316175283941390) (lf 25473621) (lf 25473621)) (node (lf 13378873084393532) (lf 9023993147353156) (lf 13378873084393532) (lf 13378873084393532))) (node (node (lf 8104935923207842) (lf 23129511976) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 8470158879) (lf 7471893155181622) (lf 8470158879) (lf 8470158879)) (node (lf 17622443342032) (lf 6486178557617188) (lf 17622443342032) (lf 17622443342032)) (lf 197927))) (node (node (node (lf 10228231) (lf 209257) (lf 10228231) (lf 10228231)) (node (lf 62216875) (lf 7047752515075096) (lf 62216875) (lf 62216875)) (node (lf 8177644761352328) (lf 28366108720) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 62772907) (lf 17615036643370) (lf 62772907) (lf 62772907))) (node (node (lf 27829018247) (lf 54101582) (lf 27829018247) (lf 27829018247)) (node (lf 8527424342803602) (lf 7892865451577374) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 30253882057) (lf 8174887233413128) (lf 30253882057) (lf 30253882057)) (node (lf 32946899156) (lf 15967641959480) (lf 32946899156) (lf 32946899156))) (node (node (lf 41760395) (lf 13770118172736) (lf 41760395) (lf 41760395)) (node (lf 16255308313) (lf 7190828614189096) (lf 16255308313) (lf 16255308313)) (node (lf 48733) (lf 6485626654315540) (lf 48733) (lf 48733)) (lf 131713)) (node (node (lf 14105727525) (lf 26888671276) (lf 14105727525) (lf 14105727525)) (node (lf 34544644785) (lf 7472855764734010) (lf 34544644785) (lf 34544644785)) (node (lf 124611) (lf 16239836559396) (lf 124611) (lf 124611)) (lf 219445))) (node (node (node (lf 9293627404848132) (lf 219513) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 14910510631) (lf 7893139524179992) (lf 14910510631) (lf 14910510631)) (node (lf 5984586550283113540) (lf 58489916) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 29152847) (lf 12668022321200) (lf 29152847) (lf 29152847))) (node (node (lf 22293011) (lf 20432569880) (lf 22293011) (lf 22293011)) (node (lf 30700053) (lf 8948808938970142) (lf 30700053) (lf 30700053)) (node (lf 6128983214411523092) (lf 16785836375048) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 66973415) (lf 31703727164) (lf 66973415) (lf 66973415))) (node (node (lf 25443865) (lf 28505337940) (lf 25443865) (lf 25443865)) (node (lf 25145726619) (lf 12804939609132) (lf 25145726619) (lf 25145726619)) (node (lf 128715) (lf 16787446986772) (lf 128715) (lf 128715)) (lf 33878625)) (node (node (lf 31321313959) (lf 34136980526) (lf 31321313959) (lf 31321313959)) (node (lf 5840188786643076100) (lf 14594330372160) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 64346853) (lf 6485629070234662) (lf 64346853) (lf 64346853)) (lf 213313)))) (node (node (node (node (lf 71303) (lf 216399) (lf 71303) (lf 71303)) (node (lf 5372023466279846922) (lf 27699223616) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 14112034373) (lf 14521858541582) (lf 14112034373) (lf 14112034373)) (node (lf 60657319) (lf 8317003138893862) (lf 60657319) (lf 60657319))) (node (node (lf 73355) (lf 39880216) (lf 73355) (lf 73355)) (node (lf 8385998717799566) (lf 8949632767390744) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 6020685853485732878) (lf 9776435567624) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 29151825) (lf 12668290756658) (lf 29151825) (lf 29151825))) (node (node (lf 48049811) (lf 14041901471788) (lf 48049811) (lf 48049811)) (node (lf 33200369331) (lf 7191377027829790) (lf 33200369331) (lf 33200369331)) (node (lf 111255) (lf 11701385712654) (lf 111255) (lf 111255)) (node (lf 65922747) (lf 17624968783932) (lf 65922747) (lf 65922747))) (node (node (lf 5299825684777029154) (lf 23126890526) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 8740695599) (lf 7191379175313454) (lf 8740695599) (lf 8740695599)) (node (lf 48671) (lf 8174478674646052) (lf 48671) (lf 48671)) (lf 206095))) (node (node (node (lf 70277) (lf 207763) (lf 70277) (lf 70277)) (node (lf 8199099941) (lf 28508203086) (lf 8199099941) (lf 8199099941)) (node (lf 31325523593) (lf 15972892200996) (lf 31325523593) (lf 31325523593)) (node (lf 31332602024) (lf 6908804147998762) (lf 31332602024) (lf 31332602024))) (node (node (lf 10611334667) (lf 48842298) (lf 10611334667) (lf 10611334667)) (node (lf 23802239144) (lf 8951419473799192) (lf 23802239144) (lf 23802239144)) (node (lf 13040393805) (lf 6203875186985992) (lf 13040393805) (lf 13040393805)) (node (lf 64875251) (lf 8600953629495346) (lf 64875251) (lf 64875251))) (node (node (lf 14863981684872) (lf 17479217511478) (lf 14863981684872) (lf 14863981684872)) (node (lf 16257413687) (lf 7471066642406440) (lf 16257413687) (lf 16257413687)) (node (lf 25473609) (lf 16786641680398) (lf 25473609) (lf 25473609)) (node (lf 6886012574028586078) (lf 8601232533936208) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 86569) (lf 25813876776) (lf 86569) (lf 86569)) (node (lf 5730834862954798110) (lf 13218598649910) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 118501) (lf 8597240898675748) (lf 118501) (lf 118501)) (lf 207143))) (node (node (node (lf 39654023) (lf 215409) (lf 39654023) (lf 39654023)) (node (lf 62216869) (lf 8947708622027800) (lf 62216869) (lf 62216869)) (node (lf 20748875) (lf 15352406777904) (lf 20748875) (lf 20748875)) (node (lf 55915) (lf 16240641866794) (lf 55915) (lf 55915))) (node (node (lf 14179603649670) (lf 58769475) (lf 14179603649670) (lf 14179603649670)) (node (lf 30700083) (lf 7189452882466846) (lf 30700083) (lf 30700083)) (node (lf 30119663816) (lf 12662653087752) (lf 30119663816) (lf 30119663816)) (node (lf 32946899156) (lf 8317005554812984) (lf 32946899156) (lf 32946899156))) (node (node (lf 79509) (lf 26222850112) (lf 79509) (lf 79509)) (node (lf 24878338713) (lf 7895065817026600) (lf 24878338713) (lf 24878338713)) (node (lf 47643) (lf 12114508406804) (lf 47643) (lf 47643)) (lf 33881665)) (node (node (lf 7663276553) (lf 30109909036) (lf 7663276553) (lf 7663276553)) (node (lf 34410426544) (lf 7895892866672698) (lf 34410426544) (lf 34410426544)) (node (lf 117349) (lf 15964957604900) (lf 117349) (lf 117349)) (lf 214327))) (node (node (node (lf 22722974343) (lf 211325) (lf 22722974343) (lf 22722974343)) (node (lf 8468057615) (lf 7259958260816920) (lf 8468057615) (lf 8468057615)) (node (lf 28105348805) (lf 31733897276) (lf 28105348805) (lf 28105348805)) (node (lf 29138479) (lf 13492657616944) (lf 29138479) (lf 29138479))) (node (node (lf 40184467) (lf 11841668929566) (lf 40184467) (lf 40184467)) (node (lf 30689813) (lf 7260508821941278) (lf 30689813) (lf 30689813)) (node (lf 8600134121530564) (lf 8600947992350728) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 16271594041) (lf 16244131530812) (lf 16271594041) (lf 16271594041))) (node (node (lf 20003) (lf 17484863044704) (lf 20003) (lf 20003)) (node (lf 33603544218) (lf 15416279744556) (lf 33603544218) (lf 33603544218)) (node (lf 113245) (lf 8600949602963476) (lf 113245) (lf 113245)) (lf 67501248)) (node (node (lf 31319216805) (lf 27428165686) (lf 31319216805) (lf 31319216805)) (node (lf 30791799493) (lf 8952250549977160) (lf 30791799493) (lf 30791799493)) (node (lf 64342693) (lf 12116924325926) (lf 64342693) (lf 64342693)) (lf 198981)))) (node (node (node (node (lf 75403) (lf 217429) (lf 75403) (lf 75403)) (node (lf 31590275755) (lf 34141699136) (lf 31590275755) (lf 31590275755)) (node (lf 10890807817) (lf 16795909548046) (lf 10890807817) (lf 10890807817)) (node (lf 31773285) (lf 8601226896791590) (lf 31773285) (lf 31773285))) (node (node (lf 40705675) (lf 41453086) (lf 40705675) (lf 40705675)) (node (lf 90673) (lf 7191376222523416) (lf 90673) (lf 90673)) (node (lf 28105873039) (lf 10188751906824) (lf 28105873039) (lf 28105873039)) (node (lf 33872489) (lf 8597655094587442) (lf 33872489) (lf 33872489))) (node (node (lf 78361) (lf 17477875334188) (lf 78361) (lf 78361)) (node (lf 33199842983) (lf 7473126884546590) (lf 33199842983) (lf 33199842983)) (node (lf 114375) (lf 8385581955961870) (lf 114375) (lf 114375)) (node (lf 33876541) (lf 16248963387454) (lf 33876541) (lf 33876541))) (node (node (lf 24607806119) (lf 25811255326) (lf 24607806119) (lf 24607806119)) (node (lf 17062723119) (lf 7895891256059950) (lf 17062723119) (lf 17062723119)) (node (lf 114335) (lf 6274934884556836) (lf 114335) (lf 114335)) (lf 218393))) (node (node (node (lf 76421) (lf 217441) (lf 76421) (lf 76421)) (node (lf 14642600485) (lf 55636052) (lf 14642600485) (lf 14642600485)) (node (lf 31325522569) (lf 15348109172774) (lf 31325522569) (lf 31325522569)) (node (lf 29152811) (lf 8386547786739754) (lf 29152811) (lf 29152811))) (node (node (lf 9505146765057546) (lf 50366016) (lf 9505146765057546) (lf 9505146765057546)) (node (lf 91699) (lf 6133646834028574) (lf 91699) (lf 91699)) (node (lf 25469519) (lf 6485625043702792) (lf 25469519) (lf 25469519)) (node (lf 65922739) (lf 24712345656) (lf 65922739) (lf 65922739))) (node (node (lf 14868143220872) (lf 13770116599866) (lf 14868143220872) (lf 14868143220872)) (node (lf 17068585) (lf 7049403930012712) (lf 17068585) (lf 17068585)) (node (lf 23368217) (lf 8319473818849294) (lf 23368217) (lf 23368217)) (node (lf 34560931575) (lf 8601373730987116) (lf 34560931575) (lf 34560931575))) (node (node (lf 14103629349) (lf 28498241576) (lf 14103629349) (lf 14103629349)) (node (lf 8740698673) (lf 7895342573983798) (lf 8740698673) (lf 8740698673)) (node (lf 117411) (lf 7331015810904100) (lf 117411) (lf 117411)) (lf 203051))) (node (node (node (lf 43851399) (lf 210291) (lf 43851399) (lf 43851399)) (node (lf 6589011471) (lf 7259545943953432) (lf 6589011471) (lf 6589011471)) (node (lf 61709003) (lf 16795918460976) (lf 61709003) (lf 61709003)) (node (lf 28613165) (lf 8600952555753514) (lf 28613165) (lf 28613165))) (node (node (lf 13380115) (lf 99960) (lf 13380115) (lf 13380115)) (node (lf 13388309) (lf 8948671500015646) (lf 13388309) (lf 13388309)) (node (lf 109267) (lf 13487288907784) (lf 109267) (lf 109267)) (node (lf 33354359) (lf 8319479455993912) (lf 33354359) (lf 33354359))) (node (node (lf 16530967) (lf 15420057501768) (lf 16530967) (lf 16530967)) (node (lf 24878076056) (lf 7895340694935592) (lf 24878076056) (lf 24878076056)) (node (lf 113363) (lf 12251946837012) (lf 113363) (lf 113363)) (lf 33881697)) (node (node (lf 23800925861) (lf 25010140206) (lf 23800925861) (lf 23800925861)) (node (lf 38467) (lf 17479744679994) (lf 38467) (lf 38467)) (node (lf 28625445) (lf 8317827504185380) (lf 28625445) (lf 28625445)) (lf 212283))) (node (node (node (lf 27017941637) (lf 217469) (lf 27017941637) (lf 27017941637)) (node (lf 23802500775) (lf 7190139271932952) (lf 23802500775) (lf 23802500775)) (node (lf 62233291) (lf 34393341500) (lf 62233291) (lf 62233291)) (node (lf 34288291535) (lf 16378886649904) (lf 34288291535) (lf 34288291535))) (node (node (lf 28628560517) (lf 13770109259806) (lf 28628560517) (lf 28628560517)) (node (lf 10844766130423828) (lf 8949358694788126) (lf 10844766130423828) (lf 10844766130423828)) (node (lf 8600133718083732) (lf 9023985094289416) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 6777925770117427256) (lf 16245742149692) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 87715) (lf 23393754136) (lf 87715) (lf 87715)) (node (lf 17070651) (lf 7190142224722990) (lf 17070651) (lf 17070651)) (node (lf 24422989) (lf 5992772710976548) (lf 24422989) (lf 24422989)) (lf 203659)) (node (node (lf 24876765833) (lf 47771702) (lf 24876765833) (lf 24876765833)) (node (lf 7473132551373956) (lf 8952251086848076) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 27577895) (lf 12666679619622) (lf 27577895) (lf 27577895)) (lf 209221))))) (node (node (node (node (node (lf 5639) (lf 211277) (lf 5639) (lf 5639)) (node (lf 8175442375036068) (lf 27697650746) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 20746823) (lf 14521856968712) (lf 20746823) (lf 20746823)) (node (lf 64869095) (lf 14315952306214) (lf 64869095) (lf 64869095))) (node (node (lf 13766483841670) (lf 213375) (lf 13766483841670) (lf 13766483841670)) (node (lf 32124526223) (lf 8949357889481752) (lf 32124526223) (lf 32124526223)) (node (lf 62233285) (lf 16799283079276) (lf 62233285) (lf 62233285)) (node (lf 16455422287022) (lf 16791205084208) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 14430743) (lf 13766462820387) (lf 14430743) (lf 14430743)) (node (lf 8470160935) (lf 7894102402167838) (lf 8470160935) (lf 8470160935)) (node (lf 60999) (lf 7329638468569102) (lf 60999) (lf 60999)) (node (lf 65147) (lf 16798721298492) (lf 65147) (lf 65147))) (node (node (lf 11842341913732) (lf 27420301336) (lf 11842341913732) (lf 11842341913732)) (node (lf 33341) (lf 7190417102631982) (lf 33341) (lf 33341)) (node (lf 115421) (lf 8314941286140964) (lf 115421) (lf 115421)) (lf 200969))) (node (node (node (lf 6836920372497540) (lf 214359) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 8245123388097674) (lf 52490312) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 5912387943877872708) (lf 14523474927652) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 6489412817325690920) (lf 8385998030921770) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 88715) (lf 51206188) (lf 88715) (lf 88715)) (node (lf 17064493) (lf 7262019845134360) (lf 17064493) (lf 17064493)) (node (lf 32132404879) (lf 6485212726839304) (lf 32132404879) (lf 32132404879)) (node (lf 12956659814027344) (lf 16379155085362) (lf 12956659814027344) (lf 12956659814027344))) (node (node (lf 20574972553) (lf 13218609922102) (lf 20574972553) (lf 20574972553)) (node (lf 16929599868054) (lf 14589766969374) (lf 16929599868054) (lf 16929599868054)) (node (lf 126615) (lf 8385994272825358) (lf 126615) (lf 126615)) (node (lf 13378873891797052) (lf 8600956045414468) (lf 13378873891797052) (lf 13378873891797052))) (node (node (lf 31050256007) (lf 30106239006) (lf 31050256007) (lf 31050256007)) (node (lf 8471207455) (lf 6768205708162102) (lf 8471207455) (lf 8471207455)) (node (lf 9022690991124688) (lf 8385997225615396) (lf 9022690991124688) (lf 9022690991124688)) (lf 202021))) (node (node (node (lf 51726981) (lf 207203) (lf 51726981) (lf 51726981)) (node (lf 31856089771) (lf 6132958833949720) (lf 31856089771) (lf 31856089771)) (node (lf 8177645701663940) (lf 29975148586) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 62248619) (lf 16240641865770) (lf 62248619) (lf 62248619))) (node (node (lf 27829018251) (lf 53516355) (lf 27829018251) (lf 27829018251)) (node (lf 16655125669538) (lf 7189178004557854) (lf 16655125669538) (lf 16655125669538)) (node (lf 28105874121) (lf 8385581150655496) (lf 28105874121) (lf 28105874121)) (node (lf 62069) (lf 16379960391736) (lf 62069) (lf 62069))) (node (node (lf 79499) (lf 25007288378) (lf 79499) (lf 79499)) (node (lf 31748633) (lf 7471891276133416) (lf 31748633) (lf 31748633)) (node (lf 59093705) (lf 11289874155540) (lf 59093705) (lf 59093705)) (lf 17626477223134)) (node (node (lf 14107824679) (lf 24472742956) (lf 14107824679) (lf 14107824679)) (node (lf 17070641) (lf 8952248134058038) (lf 17070641) (lf 17070641)) (node (lf 124651) (lf 22027991076) (lf 124651) (lf 124651)) (lf 211253))) (node (node (node (lf 70153) (lf 214393) (lf 70153) (lf 70153)) (node (lf 14911036943) (lf 6556133374842904) (lf 14911036943) (lf 14911036943)) (node (lf 105037) (lf 16792278836792) (lf 105037) (lf 105037)) (node (lf 16317982808236) (lf 12255704933424) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 47003283) (lf 13425302336536) (lf 47003283) (lf 47003283)) (node (lf 30702137) (lf 7259959066123294) (lf 30702137) (lf 30702137)) (node (lf 15725791765) (lf 17610473240584) (lf 15725791765) (lf 15725791765)) (node (lf 31247927) (lf 26324532284) (lf 31247927) (lf 31247927))) (node (node (lf 29838093454) (lf 27431596108) (lf 29838093454) (lf 29838093454)) (node (lf 8202774059) (lf 6556823253969964) (lf 8202774059) (lf 8202774059)) (node (lf 114331) (lf 8597651068055572) (lf 114331) (lf 114331)) (lf 66145)) (node (node (lf 23800925833) (lf 28499814446) (lf 23800925833) (lf 23800925833)) (node (lf 11428729413) (lf 7895343916161088) (lf 11428729413) (lf 11428729413)) (node (lf 64344805) (lf 9023439096567844) (lf 64344805) (lf 64344805)) (lf 205119)))) (node (node (node (node (lf 75397) (lf 218445) (lf 75397) (lf 75397)) (node (lf 7931189803) (lf 34140126266) (lf 7931189803) (lf 7931189803)) (node (lf 54365831) (lf 15972884860936) (lf 54365831) (lf 54365831)) (node (lf 62770887) (lf 17614499772454) (lf 62770887) (lf 62770887))) (node (node (lf 19668491) (lf 221567) (lf 19668491) (lf 19668491)) (node (lf 32123997839) (lf 7471889128649752) (lf 32123997839) (lf 32123997839)) (node (lf 14919441935) (lf 5991119685426184) (lf 14919441935) (lf 14919441935)) (node (lf 29153873) (lf 8601365677923376) (lf 29153873) (lf 29153873))) (node (node (lf 40185479) (lf 14594745608232) (lf 40185479) (lf 40185479)) (node (lf 5588619561984085014) (lf 7190827272011806) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 114393) (lf 6203875992292366) (lf 114393) (lf 114393)) (node (lf 66975475) (lf 17623895038012) (lf 66975475) (lf 66975475))) (node (node (lf 15691169481860) (lf 39907352) (lf 15691169481860) (lf 15691169481860)) (node (lf 8740697647) (lf 8949635720180782) (lf 8740697647) (lf 8740697647)) (node (lf 49759) (lf 11704338502692) (lf 49759) (lf 49759)) (lf 200975))) (node (node (node (lf 9710085) (lf 212315) (lf 9710085) (lf 9710085)) (node (lf 6588487205) (lf 30118297676) (lf 6588487205) (lf 6588487205)) (node (lf 27030030985) (lf 29973576740) (lf 27030030985) (lf 27030030985)) (node (lf 16042568028328) (lf 8315766725174314) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 105133) (lf 47793718) (lf 105133) (lf 105133)) (node (lf 25950510765) (lf 8950869717981208) (lf 25950510765) (lf 25950510765)) (node (lf 8389164252630158) (lf 8314800089090056) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 12956659544530992) (lf 16241715608626) (lf 12956659544530992) (lf 12956659544530992))) (node (node (lf 29173822101) (lf 15417633194038) (lf 29173822101) (lf 29173822101)) (node (lf 14970393) (lf 6415535471877160) (lf 14970393) (lf 14970393)) (node (lf 23374409) (lf 8597650262749198) (lf 23374409) (lf 23374409)) (node (lf 130687) (lf 8319482677219408) (lf 130687) (lf 130687))) (node (node (lf 8104385361822854) (lf 23397948456) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 17062194735) (lf 7894105623393334) (lf 17062194735) (lf 17062194735)) (node (lf 52837) (lf 12254094320676) (lf 52837) (lf 52837)) (lf 200999))) (node (node (node (lf 10231303) (lf 205711) (lf 10231303) (lf 10231303)) (node (lf 46488229) (lf 7469964983286808) (lf 46488229) (lf 46488229)) (node (lf 8177645701663880) (lf 29976721456) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 65918635) (lf 13491852311594) (lf 65918635) (lf 65918635))) (node (node (lf 27829026447) (lf 55658068) (lf 27829026447) (lf 27829026447)) (node (lf 16020019) (lf 11566109970462) (lf 16020019) (lf 16020019)) (node (lf 28105611464) (lf 8315624722817032) (lf 28105611464) (lf 28105611464)) (node (lf 64349412) (lf 16242520915000) (lf 64349412) (lf 64349412))) (node (node (lf 49102491) (lf 14044996081728) (lf 49102491) (lf 49102491)) (node (lf 5624718865320136728) (lf 13216719601704) (lf 5624718865320136728) (lf 5624718865320136728)) (node (lf 47699) (lf 11702191019028) (lf 47699) (lf 47699)) (lf 33881721)) (node (node (lf 7661177353) (lf 27425544236) (lf 7661177353) (lf 7661177353)) (node (lf 50688176) (lf 7895068232945722) (lf 50688176) (lf 50688176)) (node (lf 124579) (lf 16377276037156) (lf 124579) (lf 124579)) (lf 220469))) (node (node (node (lf 4758337233296296964) (lf 221561) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 8468059663) (lf 11840182573080) (lf 8468059663) (lf 8468059663)) (node (lf 11688643994620996) (lf 29985120316) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 29150799) (lf 8316179847344176) (lf 29150799) (lf 29150799))) (node (node (lf 22295061) (lf 21917397016) (lf 22295061) (lf 22295061)) (node (lf 16009749) (lf 6556821374921758) (lf 16009749) (lf 16009749)) (node (lf 6128982939130169364) (lf 8316999112361992) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 66973367) (lf 32779566140) (lf 66973367) (lf 66973367))) (node (node (lf 25461279) (lf 17483252431956) (lf 25461279) (lf 25461279)) (node (lf 33737762475) (lf 7895341231806508) (lf 33737762475) (lf 33737762475)) (node (lf 104091) (lf 17612083853332) (lf 104091) (lf 104091)) (lf 33878593)) (node (node (lf 31317118601) (lf 25012237366) (lf 31317118601) (lf 31317118601)) (node (lf 5840189336398889988) (lf 14045648296008) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 62245573) (lf 11704606938150) (lf 62245573) (lf 62245573)) (lf 215361)))) (node (node (node (node (lf 75399) (lf 211285) (lf 75399) (lf 75399)) (node (lf 5372024291182003210) (lf 28504533056) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 9816541705) (lf 14523469160462) (lf 9816541705) (lf 9816541705)) (node (lf 8671741968485542) (lf 8177090283216934) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 79499) (lf 51195928) (lf 79499) (lf 79499)) (node (lf 16378903745678) (lf 7050088977301528) (lf 16378903745678) (lf 16378903745678)) (node (lf 6020685853485730830) (lf 8313288260590600) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 29151793) (lf 8175442626375730) (lf 29151793) (lf 29151793))) (node (node (lf 41758343) (lf 14044990838828) (lf 41758343) (lf 41758343)) (node (lf 24878337687) (lf 7472852006637598) (lf 24878337687) (lf 24878337687)) (node (lf 108231) (lf 7330050785432590) (lf 108231) (lf 108231)) (node (lf 65918651) (lf 16244131530814) (lf 65918651) (lf 65918651))) (node (node (lf 5299825134215644166) (lf 23395327006) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 8740695583) (lf 7473129032030254) (lf 8740695583) (lf 8740695583)) (node (lf 115423) (lf 8315216164049956) (lf 115423) (lf 115423)) (lf 198933))) (node (node (node (lf 39129733) (lf 211297) (lf 39129733) (lf 39129733)) (node (lf 14641550885) (lf 30118821966) (lf 14641550885) (lf 14641550885)) (node (lf 31327621829) (lf 16246159497252) (lf 31327621829) (lf 31327621829)) (node (lf 29153899) (lf 7331016616210474) (lf 29153899) (lf 29153899))) (node (node (lf 10615537167) (lf 48793146) (lf 10615537167) (lf 10615537167)) (node (lf 25816292524) (lf 15413595389976) (lf 25816292524) (lf 25816292524)) (node (lf 21274189) (lf 11425702497288) (lf 21274189) (lf 21274189)) (node (lf 65923827) (lf 8601228507404338) (lf 65923827) (lf 65923827))) (node (node (lf 14868143221908) (lf 13219146793018) (lf 14868143221908) (lf 14868143221908)) (node (lf 7664849433) (lf 11979769011240) (lf 7664849433) (lf 7664849433)) (node (lf 31769177) (lf 17611278546958) (lf 31769177) (lf 31769177)) (node (lf 6886012574028577854) (lf 8601235755161704) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 6587436581) (lf 26887622696) (lf 6587436581) (lf 6587436581)) (node (lf 5733016363415923758) (lf 7472855227863094) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 120549) (lf 9019453366887460) (lf 120549) (lf 120549)) (lf 208167))) (node (node (node (lf 43848327) (lf 216433) (lf 43848327) (lf 43848327)) (node (lf 16241464267940) (lf 6133646028722200) (lf 16241464267940) (lf 16241464267940)) (node (lf 28088907) (lf 15972895346736) (lf 28088907) (lf 28088907)) (node (lf 55885) (lf 8598478654572586) (lf 55885) (lf 55885))) (node (node (lf 14179607584394) (lf 58820192) (lf 14179607584394) (lf 14179607584394)) (node (lf 16016933) (lf 7259821627168798) (lf 16016933) (lf 16016933)) (node (lf 43603) (lf 8175436989231112) (lf 43603) (lf 43603)) (node (lf 64342228) (lf 8177092699136056) (lf 64342228) (lf 64342228))) (node (node (lf 113301) (lf 17480559688768) (lf 113301) (lf 113301)) (node (lf 25952604825) (lf 13766475419688) (lf 25952604825) (lf 25952604825)) (node (lf 63059) (lf 8174888844025876) (lf 63059) (lf 63059)) (lf 33881721)) (node (node (lf 14107828777) (lf 45150252) (lf 14107828777) (lf 14107828777)) (node (lf 34410426544) (lf 8951424037201978) (lf 34410426544) (lf 34410426544)) (node (lf 27576901) (lf 16239836560420) (lf 27576901) (lf 27576901)) (lf 220471))) (node (node (node (lf 27017941639) (lf 212349) (lf 27017941639) (lf 27017941639)) (node (lf 14914706983) (lf 7471064494922776) (lf 14914706983) (lf 14914706983)) (node (lf 31864494795) (lf 32804497468) (lf 31864494795) (lf 31864494795)) (node (lf 17074789935) (lf 14317294483504) (lf 17074789935) (lf 17074789935))) (node (node (lf 55913107) (lf 12803741611038) (lf 55913107) (lf 55913107)) (node (lf 10844766130431012) (lf 7471615056047134) (lf 10844766130431012) (lf 10844766130431012)) (node (lf 7755433910044820) (lf 8390116636153864) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 16271069753) (lf 16793889441852) (lf 16271069753) (lf 16271069753))) (node (node (lf 22051) (lf 21246262296) (lf 22051) (lf 22051)) (node (lf 33603540122) (lf 17477865631788) (lf 33603540122) (lf 33603540122)) (node (lf 25475669) (lf 8601224480872468) (lf 25475669) (lf 25475669)) (lf 34560655552)) (node (node (lf 24874666633) (lf 27696602166) (lf 24874666633) (lf 24874666633)) (node (lf 28641168005) (lf 17481623728200) (lf 28641168005) (lf 28641168005)) (node (lf 60132005) (lf 8174891259944998) (lf 60132005) (lf 60132005)) (lf 200005)))) (node (node (node (node (lf 83595) (lf 218453) (lf 83595) (lf 83595)) (node (lf 25144678027) (lf 27432884296) (lf 25144678027) (lf 25144678027)) (node (lf 14116229701) (lf 16787447004692) (lf 14116229701) (lf 14116229701)) (node (lf 31773257) (lf 12117460672554) (lf 31773257) (lf 31773257))) (node (node (lf 44899979) (lf 51199006) (lf 44899979) (lf 44899979)) (node (lf 12869165) (lf 7472851201331224) (lf 12869165) (lf 12869165)) (node (lf 32132931271) (lf 8313700577454088) (lf 32132931271) (lf 32132931271)) (node (lf 28627537) (lf 23907039282) (lf 28627537) (lf 28627537))) (node (node (lf 6564361) (lf 17480964701228) (lf 6564361) (lf 6564361)) (node (lf 12668992310422) (lf 7895339352758302) (lf 12668992310422) (lf 12668992310422)) (node (lf 126687) (lf 6274931931766798) (lf 126687) (lf 126687)) (node (lf 33872445) (lf 16798721298494) (lf 33872445) (lf 33872445))) (node (node (lf 23532490375) (lf 26885001246) (lf 23532490375) (lf 23532490375)) (node (lf 17062723103) (lf 8951422426589230) (lf 17062723103) (lf 17062723103)) (node (lf 115297) (lf 12116655366180) (lf 115297) (lf 115297)) (lf 220441))) (node (node (node (lf 84613) (lf 218465) (lf 84613) (lf 84613)) (node (lf 14645748269) (lf 34146942036) (lf 14645748269) (lf 14645748269)) (node (lf 31329723081) (lf 15972892725286) (lf 31329723081) (lf 31329723081)) (node (lf 28087851) (lf 22833297450) (lf 28087851) (lf 28087851))) (node (node (lf 9505146765057542) (lf 51216448) (lf 9505146765057542) (lf 9505146765057542)) (node (lf 15494707) (lf 6415121812836382) (lf 15494707) (lf 15494707)) (node (lf 13040392777) (lf 11700580406280) (lf 13040392777) (lf 13040392777)) (node (lf 8813030826419378) (lf 13493731358776) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 79387) (lf 14044994508858) (lf 79387) (lf 79387)) (node (lf 17068569) (lf 7260510164118568) (lf 17068569) (lf 17068569)) (node (lf 31765017) (lf 8600948797657102) (lf 31765017) (lf 31765017)) (node (lf 34560931567) (lf 9023998516062316) (lf 34560931567) (lf 34560931567))) (node (node (lf 7663276583) (lf 30108860456) (lf 7663276583) (lf 7663276583)) (node (lf 17071677) (lf 8950873744513078) (lf 17071677) (lf 17071677)) (node (lf 120551) (lf 8175440747327524) (lf 120551) (lf 120551)) (lf 207147))) (node (node (node (lf 52240007) (lf 212339) (lf 52240007) (lf 52240007)) (node (lf 14911036971) (lf 7892864646271000) (lf 14911036971) (lf 14911036971)) (node (lf 53843595) (lf 16795918985266) (lf 53843595) (lf 53843595)) (node (lf 31871060172) (lf 8390121199556650) (lf 31871060172) (lf 31871060172))) (node (node (lf 39660179) (lf 66668158) (lf 39660179) (lf 39660179)) (node (lf 30696997) (lf 6415534129699870) (lf 30696997) (lf 30696997)) (node (lf 108227) (lf 15961199507464) (lf 108227) (lf 108227)) (node (lf 31780455) (lf 8600954434801720) (lf 31780455) (lf 31780455))) (node (node (lf 16530959) (lf 26894725192) (lf 16530959) (lf 16530959)) (node (lf 25818386584) (lf 8951009304419368) (lf 25818386584) (lf 25818386584)) (node (lf 113355) (lf 8597238751192084) (lf 113355) (lf 113355)) (lf 33881665)) (node (node (lf 24874667685) (lf 25815449646) (lf 24874667685) (lf 24874667685)) (node (lf 101059) (lf 7191381591232576) (lf 101059) (lf 101059)) (node (lf 30722629) (lf 8319476771639332) (lf 30722629) (lf 30722629)) (lf 215355))) (node (node (node (lf 27022144137) (lf 219517) (lf 27022144137) (lf 27022144137)) (node (lf 23802500751) (lf 7260508016634904) (lf 23802500751) (lf 23802500751)) (node (lf 31864494789) (lf 34418262076) (lf 31864494789) (lf 31864494789)) (node (lf 34288291503) (lf 16791205083184) (lf 34288291503) (lf 34288291503))) (node (node (lf 55913093) (lf 15415081746462) (lf 55913093) (lf 55913093)) (node (lf 93751) (lf 6768202486936606) (lf 93751) (lf 93751)) (node (lf 48729) (lf 6202639041701902) (lf 48729) (lf 48729)) (node (lf 6777679273082794040) (lf 16383181627452) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 91811) (lf 24467500056) (lf 91811) (lf 91811)) (node (lf 17070651) (lf 7893829671742510) (lf 17070651) (lf 17070651)) (node (lf 47701) (lf 6203878945082404) (lf 47701) (lf 47701)) (lf 206083)) (node (node (lf 31321318057) (lf 34139077686) (lf 31321318057) (lf 31321318057)) (node (lf 8036082504795268) (lf 8951426721556558) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 29150759) (lf 8175441015762982) (lf 29150759) (lf 29150759)) (lf 211273))))) (node (node (node (node (node (lf 4650039322884967428) (lf 212301) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 8174891678910600) (lf 28502960186) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 54366919) (lf 15346490689544) (lf 54366919) (lf 54366919)) (node (lf 61198023) (lf 15965226039334) (lf 61198023) (lf 61198023))) (node (node (lf 13766483841668) (lf 215423) (lf 13766483841668) (lf 13766483841668)) (node (lf 23533014671) (lf 7049676660438040) (lf 23533014671) (lf 23533014671)) (node (lf 62241485) (lf 17624990548084) (lf 62241485) (lf 62241485)) (node (lf 17486886575278) (lf 8319478382252080) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 14433815) (lf 13770111881256) (lf 14433815) (lf 14433815)) (node (lf 8470154775) (lf 12803060560926) (lf 8470154775) (lf 8470154775)) (node (lf 60951) (lf 8174063404992526) (lf 60951) (lf 60951)) (node (lf 63091) (lf 17623358165052) (lf 63091) (lf 63091))) (node (node (lf 15691170269858) (lf 27688737816) (lf 15691170269858) (lf 15691170269858)) (node (lf 17070637) (lf 7471892081439790) (lf 17070637) (lf 17070637)) (node (lf 58043085) (lf 8385310030842916) (lf 58043085) (lf 58043085)) (lf 206089))) (node (node (node (lf 5509637) (lf 217431) (lf 5509637) (lf 5509637)) (node (lf 8245948021818506) (lf 34143796296) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 5912387943877872648) (lf 15348108648484) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 31332864681) (lf 8597104265027626) (lf 31332864681) (lf 31332864681))) (node (node (lf 105099) (lf 45647406) (lf 105099) (lf 105099)) (node (lf 17064489) (lf 7473126079240216) (lf 17064489) (lf 17064489)) (node (lf 8389164252632262) (lf 11288263542792) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 12956659814027312) (lf 16791473518642) (lf 12956659814027312) (lf 12956659814027312))) (node (node (lf 24870465173) (lf 13426115510326) (lf 24870465173) (lf 24870465173)) (node (lf 94777) (lf 8951420279105566) (lf 94777) (lf 94777)) (node (lf 8670640303869078) (lf 8597100506931214) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 13378873889699900) (lf 8601230923323460) (lf 13378873889699900) (lf 13378873889699900))) (node (node (lf 31052353159) (lf 41480222) (lf 31052353159) (lf 31052353159)) (node (lf 17062196783) (lf 7190418176373814) (lf 17062196783) (lf 17062196783)) (node (lf 15491736383696) (lf 8597103459721252) (lf 15491736383696) (lf 15491736383696)) (lf 207141))) (node (node (node (lf 69127) (lf 209251) (lf 69127) (lf 69127)) (node (lf 45438629) (lf 6414433812757528) (lf 45438629) (lf 45438629)) (node (lf 7614145052117128) (lf 16246161070122) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 65920747) (lf 16378081343530) (lf 65920747) (lf 65920747))) (node (node (lf 23529856647) (lf 53577292) (lf 23529856647) (lf 23529856647)) (node (lf 16654588003474) (lf 7259546749259806) (lf 16654588003474) (lf 16654588003474)) (node (lf 30253883085) (lf 8596687384761352) (lf 30253883085) (lf 30253883085)) (node (lf 31779413) (lf 16792278825016) (lf 31779413) (lf 31779413))) (node (node (lf 95899) (lf 26221277242) (lf 95899) (lf 95899)) (node (lf 16257413673) (lf 7894103744345128) (lf 16257413673) (lf 16257413673)) (node (lf 59093657) (lf 8596276678510612) (lf 59093657) (lf 59093657)) (lf 17626476174558)) (node (node (lf 14103629321) (lf 25009615916) (lf 14103629321) (lf 14103629321)) (node (lf 17068593) (lf 7190831030108218) (lf 17068593) (lf 17068593)) (node (lf 120515) (lf 14315683870756) (lf 120515) (lf 120515)) (lf 212277))) (node (node (node (lf 9808654857) (lf 215971) (lf 9808654857) (lf 9808654857)) (node (lf 8468059687) (lf 7189452077160472) (lf 8468059687) (lf 8468059687)) (node (lf 14649955909) (lf 16795920558136) (lf 14649955909) (lf 14649955909)) (node (lf 31869474988) (lf 8597242509288496) (lf 31869474988) (lf 31869474988))) (node (node (lf 7400970914441363) (lf 13770107686936) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 14961173) (lf 7893277768440862) (lf 14961173) (lf 14961173)) (node (lf 6128983214411523140) (lf 16236078464008) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 66973427) (lf 27938290748) (lf 66973427) (lf 66973427))) (node (node (lf 15277104901262) (lf 17482178690124) (lf 15277104901262) (lf 15277104901262)) (node (lf 8471209515) (lf 12530061700140) (lf 8471209515) (lf 8471209515)) (node (lf 128723) (lf 19880507412) (lf 128723) (lf 128723)) (lf 66113)) (node (node (lf 31319216807) (lf 30110433326) (lf 31319216807) (lf 31319216807)) (node (lf 13578310213) (lf 14044574554176) (lf 13578310213) (lf 13578310213)) (node (lf 61196997) (lf 9023988852385828) (lf 61196997) (lf 61196997)) (lf 209815)))) (node (node (node (node (lf 83589) (lf 210255) (lf 83589) (lf 83589)) (node (lf 5370334616419582986) (lf 26893914176) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 8106588688450694) (lf 16236078474760) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 62770855) (lf 16789862906918) (lf 62770855) (lf 62770855))) (node (node (lf 11286027) (lf 83523) (lf 11286027) (lf 11286027)) (node (lf 12118160657550) (lf 7894101596861464) (lf 12118160657550) (lf 12118160657550)) (node (lf 6020685853485732934) (lf 6202225919532040) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 29153841) (lf 9023990462998576) (lf 29153841) (lf 29153841))) (node (node (lf 48050839) (lf 26216558632) (lf 48050839) (lf 48050839)) (node (lf 24878343847) (lf 7472302250819614) (lf 24878343847) (lf 24878343847)) (node (lf 111303) (lf 6204150870201358) (lf 111303) (lf 111303)) (node (lf 66975467) (lf 16799526607932) (lf 66975467) (lf 66975467))) (node (node (lf 7394316839) (lf 34131213336) (lf 7394316839) (lf 7394316839)) (node (lf 8740697631) (lf 7894516866514990) (lf 8740697631) (lf 8740697631)) (node (lf 48719) (lf 11704339026980) (lf 48719) (lf 48719)) (lf 203023))) (node (node (node (lf 18098693) (lf 215387) (lf 18098693) (lf 18098693)) (node (lf 8200149547) (lf 53538892) (lf 8200149547) (lf 8200149547)) (node (lf 31327621831) (lf 15352403632164) (lf 31327621831) (lf 31327621831)) (node (lf 16042568028328) (lf 12667216490538) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 27425576068) (lf 47744566) (lf 27425576068) (lf 27425576068)) (node (lf 25950510761) (lf 7895888303269912) (lf 25950510761) (lf 25950510761)) (node (lf 8389164117101710) (lf 8385168833792008) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 124531) (lf 16791473519666) (lf 124531) (lf 124531))) (node (node (lf 29173822089) (lf 15419383005238) (lf 29173822089) (lf 29173822089)) (node (lf 31748663) (lf 7048854174194728) (lf 31748663) (lf 31748663)) (node (lf 31765077) (lf 16236883769358) (lf 31765077) (lf 31765077)) (node (lf 17077952063) (lf 8600957656027216) (lf 17077952063) (lf 17077952063))) (node (node (lf 8104935117636742) (lf 24471694376) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 17062194719) (lf 8949636793922614) (lf 17062194719) (lf 17062194719)) (node (lf 54887) (lf 8315765919867940) (lf 54887) (lf 54887)) (lf 202023))) (node (node (node (lf 18632199) (lf 211313) (lf 18632199) (lf 18632199)) (node (lf 31856089765) (lf 7892177451498520) (lf 31856089765) (lf 31856089765)) (node (lf 8177645701662856) (lf 28366109744) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 61707947) (lf 14316489178154) (lf 61707947) (lf 61707947))) (node (node (lf 11978432910470) (lf 55674452) (lf 11978432910470) (lf 11978432910470)) (node (lf 14968357) (lf 8948396622106654) (lf 14968357) (lf 14968357)) (node (lf 30119664844) (lf 8597099701624840) (lf 30119664844) (lf 30119664844)) (node (lf 64349396) (lf 16379960392760) (lf 64349396) (lf 64349396))) (node (node (lf 49100435) (lf 14594751899712) (lf 49100435) (lf 49100435)) (node (lf 25952612009) (lf 7191378370007080) (lf 25952612009) (lf 25952612009)) (node (lf 47691) (lf 6907839122527252) (lf 47691) (lf 47691)) (lf 66175)) (node (node (lf 14107824677) (lf 27693980716) (lf 14107824677) (lf 14107824677)) (node (lf 67207864) (lf 7895343110854714) (lf 67207864) (lf 67207864)) (node (lf 100003) (lf 16789594470436) (lf 100003) (lf 100003)) (lf 210231))) (node (node (node (lf 9293627408781830) (lf 199555) (lf 9293627408781830) (lf 9293627408781830)) (node (lf 14914706987) (lf 7048852026711064) (lf 14914706987) (lf 14914706987)) (node (lf 11688645606021706) (lf 31193878588) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 33349199) (lf 8597654826151984) (lf 33349199) (lf 33349199))) (node (node (lf 22292997) (lf 20432586264) (lf 22292997) (lf 22292997)) (node (lf 30702117) (lf 6767927609027614) (lf 30702117) (lf 30702117)) (node (lf 32940337813) (lf 8177086256685064) (lf 32940337813) (lf 32940337813)) (node (lf 64868023) (lf 34393324604) (lf 64868023) (lf 64868023))) (node (node (lf 25461273) (lf 30107562080) (lf 25461273) (lf 25461273)) (node (lf 25145463962) (lf 14179329154092) (lf 25145463962) (lf 25145463962)) (node (lf 128667) (lf 15962810121236) (lf 128667) (lf 128667)) (lf 34560918209)) (node (node (lf 24876765861) (lf 25817546806) (lf 24876765861) (lf 24876765861)) (node (lf 5840189336935760900) (lf 14183087250504) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 62245541) (lf 8596691411293222) (lf 62245541) (lf 62245541)) (lf 220481)))) (node (node (node (node (lf 83591) (lf 212309) (lf 83591) (lf 83591)) (node (lf 25144679083) (lf 30115151936) (lf 25144679083) (lf 25144679083)) (node (lf 14112034313) (lf 28357195790) (lf 14112034313) (lf 14112034313)) (node (lf 119401) (lf 8317827772620838) (lf 119401) (lf 119401))) (node (node (lf 87691) (lf 41436702) (lf 87691) (lf 87691)) (node (lf 16378903743630) (lf 7190826466705432) (lf 16378903743630) (lf 16378903743630)) (node (lf 28105873095) (lf 8383657005292552) (lf 28105873095) (lf 28105873095)) (node (lf 33873457) (lf 8316180115779634) (lf 33873457) (lf 33873457))) (node (node (lf 48053911) (lf 14179340426284) (lf 48053911) (lf 48053911)) (node (lf 33200369319) (lf 7895064474849310) (lf 33200369319) (lf 33200369319)) (node (lf 126675) (lf 8174475721856014) (lf 126675) (lf 126675)) (node (lf 17488499299514) (lf 15970863194174) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 5299825683971458054) (lf 24469072926) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 17062723127) (lf 7895341500241966) (lf 17062723127) (lf 17062723127)) (node (lf 114383) (lf 8385584908751908) (lf 114383) (lf 114383)) (lf 211225))) (node (node (node (lf 43324037) (lf 213345) (lf 43324037) (lf 43324037)) (node (lf 14645746219) (lf 54063182) (lf 14645746219) (lf 14645746219)) (node (lf 28104297097) (lf 16247770109988) (lf 28104297097) (lf 28104297097)) (node (lf 28628555) (lf 8175441552633898) (lf 28628555) (lf 28628555))) (node (node (lf 9502945590383622) (lf 51213370) (lf 9502945590383622) (lf 9502945590383622)) (node (lf 25816292520) (lf 8952244107526168) (lf 25816292520) (lf 25816292520)) (node (lf 13040393801) (lf 8174200038640648) (lf 13040393801) (lf 13040393801)) (node (lf 64349875) (lf 9023440975616050) (lf 64349875) (lf 64349875))) (node (node (lf 7612489329617032) (lf 13426116558906) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 16255315497) (lf 8948810281147432) (lf 16255315497) (lf 16255315497)) (node (lf 25473561) (lf 16786641681422) (lf 25473561) (lf 25473561)) (node (lf 6886012574026480702) (lf 9023448223373416) (lf 6886012574026480702) (lf 6886012574026480702))) (node (node (lf 7661178405) (lf 27424495656) (lf 7661178405) (lf 7661178405)) (node (lf 98881) (lf 7895067696074806) (lf 98881) (lf 98881)) (node (lf 124645) (lf 12666411184164) (lf 124645) (lf 124645)) (lf 197931))) (node (node (node (lf 52236935) (lf 218023) (lf 52236935) (lf 52236935)) (node (lf 89647) (lf 6415121007530008) (lf 89647) (lf 89647)) (node (lf 20223499) (lf 16246162642992) (lf 20223499) (lf 20223499)) (node (lf 55853) (lf 8317828309491754) (lf 55853) (lf 55853))) (node (node (lf 14179607584390) (lf 83576) (lf 14179607584390) (lf 14179607584390)) (node (lf 16016917) (lf 7470927861274654) (lf 16016917) (lf 16016917)) (node (lf 42563) (lf 8316174478635016) (lf 42563) (lf 42563)) (node (lf 126583) (lf 8317830188539960) (lf 126583) (lf 126583))) (node (node (lf 57750676) (lf 14045667956808) (lf 57750676) (lf 57750676)) (node (lf 25818393768) (lf 8950596987555880) (lf 25818393768) (lf 25818393768)) (node (lf 63051) (lf 8597101312237588) (lf 63051) (lf 63051)) (lf 17347441249)) (node (node (lf 14105727497) (lf 34136456236) (lf 14105727497) (lf 14105727497)) (node (lf 35395) (lf 15418158792762) (lf 35395) (lf 35395)) (node (lf 27576869) (lf 16789594471460) (lf 27576869) (lf 27576869)) (lf 205113))) (node (node (node (lf 27022135943) (lf 213919) (lf 27022135943) (lf 27022135943)) (node (lf 14910508559) (lf 6556820569615384) (lf 14910508559) (lf 14910508559)) (node (lf 54893259) (lf 34393335356) (lf 54893259) (lf 54893259)) (node (lf 34288293583) (lf 15966568216624) (lf 34288293583) (lf 34288293583))) (node (node (lf 40184453) (lf 13216058474526) (lf 40184453) (lf 40184453)) (node (lf 10844766130430996) (lf 7893827524258846) (lf 10844766130430996) (lf 10844766130430996)) (node (lf 8600134121530516) (lf 8601222870259720) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 6777925770117435480) (lf 17618526308412) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 84643) (lf 22588444696) (lf 84643) (lf 84643)) (node (lf 17205014647962) (lf 6556823522405422) (lf 17205014647962) (lf 17205014647962)) (node (lf 25475661) (lf 9023436949084180) (lf 25475661) (lf 25475661)) (lf 67485888)) (node (node (lf 31321313957) (lf 28501911606) (lf 31321313957) (lf 31321313957)) (node (lf 30791801541) (lf 14595940984908) (lf 30791801541) (lf 30791801541)) (node (lf 8601235784829092) (lf 12254362756134) (lf 8601235784829092) (lf 8601235784829092)) (lf 202053)))) (node (node (node (node (lf 99979) (lf 221525) (lf 99979) (lf 99979)) (node (lf 31590276779) (lf 27701320776) (lf 31590276779) (lf 31590276779)) (node (lf 11964549641) (lf 15346766466084) (lf 11964549641) (lf 11964549641)) (node (lf 31773225) (lf 7330466860392490) (lf 31773225) (lf 31773225))) (node (node (lf 53288587) (lf 44123688) (lf 53288587) (lf 53288587)) (node (lf 12869161) (lf 7895063669542936) (lf 12869161) (lf 12869161)) (node (lf 28105870991) (lf 5851894024521736) (lf 28105870991) (lf 28105870991)) (node (lf 28627505) (lf 13492926052402) (lf 28627505) (lf 28627505))) (node (node (lf 14955029) (lf 23396675630) (lf 14955029) (lf 14955029)) (node (lf 16929735402662) (lf 14040011151390) (lf 16929735402662) (lf 16929735402662)) (node (lf 114327) (lf 6486038165872654) (lf 114327) (lf 114327)) (node (lf 30726717) (lf 17623358165054) (lf 30726717) (lf 30726717))) (node (node (lf 24606232199) (lf 27421874206) (lf 24606232199) (lf 24606232199)) (node (lf 8471211567) (lf 15416548180014) (lf 8471211567) (lf 8471211567)) (node (lf 6345578553394901072) (lf 7330466055086116) (lf 6345578553394901072) (lf 6345578553394901072)) (lf 218399))) (node (node (node (lf 100997) (lf 220075) (lf 100997) (lf 100997)) (node (lf 14645746213) (lf 58781792) (lf 14645746213) (lf 14645746213)) (node (lf 29180138121) (lf 15348110221354) (lf 29180138121) (lf 29180138121)) (node (lf 62773995) (lf 13491852310570) (lf 62773995) (lf 62773995))) (node (node (lf 4866635143709463558) (lf 52512328) (lf 4866635143709463558) (lf 4866635143709463558)) (node (lf 25146779283) (lf 6555859302240286) (lf 25146779283) (lf 25146779283)) (node (lf 21273161) (lf 11700580930568) (lf 21273161) (lf 21273161)) (node (lf 125557) (lf 14318368225336) (lf 125557) (lf 125557))) (node (node (lf 15482395) (lf 14594750326842) (lf 15482395) (lf 15482395)) (node (lf 31752761) (lf 7893828866436136) (lf 31752761) (lf 31752761)) (node (lf 59093717) (lf 8601223675566094) (lf 59093717) (lf 59093717)) (lf 34560929519)) (node (node (lf 6587436553) (lf 44101672) (lf 6587436553) (lf 6587436553)) (node (lf 17071673) (lf 7895892329801782) (lf 17071673) (lf 17071673)) (node (lf 124647) (lf 8316178236731428) (lf 124647) (lf 124647)) (lf 198961))) (node (node (node (lf 43855495) (lf 203659) (lf 43855495) (lf 43855495)) (node (lf 8468586023) (lf 8948395816800280) (lf 8468586023) (lf 8468586023)) (node (lf 61710027) (lf 15971286831160) (lf 61710027) (lf 61710027)) (node (lf 31871060140) (lf 8601227433662506) (lf 31871060140) (lf 31871060140))) (node (node (lf 40708755) (lf 66649155) (lf 40708755) (lf 40708755)) (node (lf 30696981) (lf 6556271619103774) (lf 30696981) (lf 30696981)) (node (lf 124627) (lf 16236078462984) (lf 124627) (lf 124627)) (node (lf 31780407) (lf 8601229312710712) (lf 31780407) (lf 31780407))) (node (node (lf 5155429569463331854) (lf 17481641819208) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 95803) (lf 7895890450753576) (lf 95803) (lf 95803)) (node (lf 128733) (lf 9019451219403796) (lf 128733) (lf 128733)) (lf 66169)) (node (node (lf 22726658697) (lf 26889195566) (lf 22726658697) (lf 22726658697)) (node (lf 102083) (lf 7472856570040384) (lf 102083) (lf 102083)) (node (lf 30722597) (lf 8600951750447140) (lf 30722597) (lf 30722597)) (lf 219451))) (node (node (node (lf 11565309168772) (lf 221565) (lf 11565309168772) (lf 11565309168772)) (node (lf 32124526251) (lf 7471614250740760) (lf 32124526251) (lf 32124526251)) (node (lf 54893253) (lf 32804497470) (lf 54893253) (lf 54893253)) (node (lf 34288279215) (lf 17615841949744) (lf 34288279215) (lf 34288279215))) (node (node (lf 14588969297028) (lf 15419376713758) (lf 14588969297028) (lf 14588969297028)) (node (lf 8470687271) (lf 7049677465744414) (lf 8470687271) (lf 8470687271)) (node (lf 61017) (lf 5992632319232014) (lf 61017) (lf 61017)) (node (lf 6777925770114281528) (lf 17620136927292) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 84517) (lf 25004373016) (lf 84517) (lf 84517)) (node (lf 16021037) (lf 8949360842271790) (lf 16021037) (lf 16021037)) (node (lf 47693) (lf 6485353923890212) (lf 47693) (lf 47693)) (lf 209815)) (node (node (lf 31319216777) (lf 25818595386) (lf 31319216777) (lf 31319216777)) (node (lf 8036632260609156) (lf 15421648453716) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 31247911) (lf 8316178505166886) (lf 31247911) (lf 31247911)) (lf 214345))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x817cb36817613325081a984bc9d640b903a43b907e431910a43e8dee3998d16390612b7b590c5849cd8e37d5f2f26d9f2d848ca9209a611f1858fa31b48fa23edd0ee3ed611b382a081845c066057611384186153e7d1063e7610f2cd82167a560872c4a08533cccf283f610b0498049841df8e3e7610382490c1410d1064108a1183fcdce3758ba17cac9b67ca4fdf3f88fdd83ec1d20ab502742b902583dcd8a37d5ea736f865e7a960f330e8caa78060ef29c8c3a37f607f7bca07d829cb221d8a0a583ac28282760e729989862cf607f1b986ea160a07d316cc1231660e37a48049837c18201260db282884d7aacb367aa4a3b28e8a4a7aa5fe326d9fe1835c5de6da60d31858fa74338fa5812e04a44060cf2cc8e862b782c1832cb327a560c73878e1a2e860c32cc8e223a449ef26d89ed82fcbc632f49e726d89e541ed07e41e410f2058a4d042c10a004810d82ecc0682dcbc631660b333c8cfa2e860af38486fa39260ab15e9d39829cce239b60a31968615827cb3608b82c1826cb0a0ab4fab3f88fa9815e05640b60973228449824d106440608f2c88dc61cb8e69822c29a2cd9eaa1b9822208b858d821c1f20ab60832c88dc61d78e6981fc43e2e8607b0d1864981dcdc61cba04181cc1ee079804981bc80e226606b43b90e940cd03239290ce43c606715e85ed818d0ce40c605f08b9ea9810cb223828ea68108e6a816d0ea815d0ee4425ed37b490e9814c21e09a4f3f41f8f3d813d07a41f90d5812d1063f460470878dda19060433a9a03f3828e4980ec2167aa4ccf2ca8ccd0c1c0620c160372a08b1227a60332c387e227a5f1704b85127c5602f0358f573d590de3c14c273098c22293602b388a0273768e857e6c2f23099f997f7c2f21ab862e2938c267f741cb2e28b920728591808d0d63cdd07e3cd601f2f18c55806cbca31560171158cbd804cc56803cb7e366600b2e28d997e8cc8a04b9fa17f6c5fe2fe9fd9800cc1280041430508ae1801cb8a32f600302d83617ffcbc63049ffb0f38c557dcc2fa7dc5ff731d84e204584257fcc50230483ce7dd5fef06780b22935feb07085870be85857f9c11613484257f8cb0227b5fdf0308359215c8563145fdb0b8836e13a83257f2c13a7f25fd704b815d7f4c2fa35b858d7f3c2fa35d858d3fcd0663fc5fcb13e84497f1cbc632e5fc34238f417efc8f62438ae17eecbd63665fb72f28d997ecc8f22b85faf121844d7eac8160125fa71eb89ca1f65fa3125844d7e7ca822935f9b030835d7bbc0867bb5f97049819d7e4cc7e32f429f0a8829e0125f472f49f457e3d1064305f8b3dd8ef67c35f8714380b61128b7a0d84f7f3d590de3df85517a1c4567d14f3b0bb9e853c0cf023ce43170bb8bd20c55f832f79f7f0bb8315200c7ba2005f7b0308a4d7ddc0b60d6430f0bb830d7c4c2ee7c45f730709f25423d0de3d5430b0bb83093d7c48e7d5430b11583092fac2ee0228bea0c54ef73bd8f5d3bfcb623bf908d7dbcc721085f6b32e9f673208c862b85f6331f8d050d3cba2012834e2e8804a3779f5f08c86450c6c2ee2f98d6e0c6801a1634f734388f717d6c3b67d65f370ed82ee13d9f5e0c48b662da9f357d7c012005835a2de84497d6c49a7d5c2ee0c2c07a0c25f530a386e57d3cbe67d15f4b0bb83197d1c2ee01e83197d0c7ba0228bea1fe5f3f1ee808a2fa87fd7cec2ee2f4830d3dbd0de3db5f370d680261125f3328986457cbca827cacb1227b4fef42f8fed7c9cd6e1645f230bb83097c7c2ee0228bea0c44f4b42f8f497c6cc9e051844d7c5cc961125f13161858a0068b6e0c64ccf2c08a7e2d34cc73318b6a3335f0f0ba809a134832906bcc0631441ab06a802606b598b7c3897e6625f0f662896a50f5f0b0be82860a385917c1cd9251d59d325f8c3a796598b514897250e592f0258bf60ca59270518ae1646cbca365558704f8ae1137d586137992e1369989137c4f21379919561d97e64984e26744c67319958630f9631566d0d2400d0ae4004c673108c3a5664c633198b663185f032ca89b629f8a4d7bfc3820da99557b0cb2a26388b225448732cb9ec1215c8722158a4d7becc9a1125ef73238d017bcce2a3898ba1227c29601248932278a1e2245eef1ee89e22f888017bac2ee2fa8319323cc923238ae122fc8be2b88c8e2575ee72a4826d7b8c2860a280497b7ca9209c5edb41b9ed743b902d7b4d0ee41b5ecf230895d7b2c2ee0bc841139dcb322938e762b85ec72cb880e22c898a2545ec320389597afc80e2ca89922545ebb3888e897adcb2a2658b062d24d133888d761644d0f32584511b8cd122de8d0d09dc442112828e3268c9e2b8426309d8a2609846df1b88ade1b75eb308882920b35eaf2f28c517aac29a0b05ea715e86157a8ca7a19c8df57a7cd263469e017a6d43251f8a970b6934d27ec9aa27e8a962755e970a082c17a4c12a04c8ae17a3c06201599597a2cb922da9e8702083197a0c1c21635e7f0b88305) (ReplayFast.packedGroup 6 0x8b7cb167b882ad35ec58235e621f371a21d836e1b6419a0d98b6c8b225762d708582c98b4ca4a09c62cf08582718b2caae23762c7086a2058b0c80e26762bf1f18d7e27962bb290895d8adc68a37d62b385989d58abccd239962ab01f87f98a9cd767a062a340b8e418a7c126057629b4429ed6275629729282c18a4cb0a2a28b4d31bcc6e3be628f32aa28b2378aae39062872be81da36489d58a0cdda3a4627f028810189ecebe382a26736da26589dce223a1627329b81da7b6626f3388e6d89ace0a3994a0f2838df5899ccde39947ff244807e1ff62632ab8e65897c43a1ba625b7a4815d895ce0a36d8e65894e0828409ea1893c06a040624b3888ae1891cbca7ab8b7e3656243019815e0098101252cc8e25288c588fc14e012623b01c87f5836cd8630ea0d988dcbd632f422708c822588cd00e237622f405903588acf9e7a95edb2ba9ed9889c222012622336da21f3828e69886cbe21fe621784a89cd884c8b22534dab3398929367cdaa2db8d9d872cb0a2d361872eb9e7d860caea3b09edb3618b3e7b689d5855cc1e0d8505f3238d093becefa417612f3858e69812cdda3a15fe72f387f97d7c336191433f0cf9f5d7e1df8637b5faf3b08d867a85f8728288497dbc8a62475eff02187f97bacce21d68e7164bce0a829510701a807227a50ef08c90e302b8a4d437cca239042270898049433caf281250cb3aaa18142fceaa84b42770bd827542ecdc686150b73aaa15522fcb2e22f50af01e9ee9426c5e287243072f08305425c2f67e1508b0bd9fad421c2e67f950830df9efd41fc38e64b4fe30ba9f6d0c8c2e60c8432b0b983290ccc2e60cc43270b98325109c2ea109441f0ba841d108c2ea108442b0ba84291f5c7ae1f547db1eb87d91f7c7ae1f749db26a89d9248cb1e24849d726a89d5273c9aa2734b3f2c68b3d39acb2239a42bf2c982bd39bcb2239b4e672c88e6524acb1e24a491f2c7891d249cb1e2494fc33f88fc13e6cfe23e6505741f9055411d07e411500741f9005003d0be003505b43890593fad0e23fa4f474388f45405d0ae405504b4339049419d0ce4324f934338f91418d0ee418504f43b904d403d0ee4034f8f43b8f8d358d106358505344190513ecd1063ec4fcf3f390953fdcfce3fd4f274198f253c3d0663c34fcb4268fc93ebd09a3eb4b634378b613c5d0de3c54d6342d8d61418d0ba3584b634208b61417d08a2d8505b4218b612acd05e2ac50574188ab1414d0562ac504f4168ab1284d04e284504b4128a11411d0522844ef34118a11003cef2003620f2fd832f0b9832d839cb1a83941c735b81c6188858d882c2160b04e732c88e717a8cdbe7a8603726da035800c2f28005ff70ba9ff57f2c2f67f25f770bc9f757c5c2f67c55f270be9f257bec2f67be5ebb2cc9eb97b3cb2e7b34d130be8d11343c2f634347ff1ee87fd35ec9be35e41cf27081cd0c4c2ee0c4435f0bc835d0d8c2f20d844430bd84412d5cb2a2d54b4f2ca8b4d2d2cb2a2d2435b0bc83590d5c2f20d543530bc835127dc9b627d49eb26d89e927cc9b627c48c71f088c51fdc7ba1fd47fb1ee87f9254cb2e254481f1ef881d114c2f611444470bd8445113c2f6113444b0bd8449255cb2e255494f2cb894d256cb2e256495f2cb895d3a4cb323a44e832cc8e813a2cb323a245930be8591165c2fa165458f0be858d162c2fa1625e830be9e810b2cb360b242c32cd82c13a1cb323a14e8f2cc8e8d865ca8a8655fa30bd9fa17fcc2f27fc5f1b0bd9f197cdc4827cd5eb72a29eb57accb367ac6207012a0720848265880cb0a2d4cb2a2a28b5187fc0a203f801606861fb0a0822e0b3cb360b35e972cd9e9587dcabe0ab48132048a4d87cc02a07f61ef0a682c72cd82c587ae10237d61db2cca1d9879c06603f61e32df8c55877caf23828db681261db08b9e95875ccaa76161d32cb880e29361cb17585e66db61972caa1c93ffe1963ff61cf43e901b41f901940bd03a43e4f3340b8a0e43b8f3209161cb2c189962d3604b29a8ec281261c719b8dbe37d61c343a8e4986fcb0686ec98e244604b8538e497e3e04a1e4501f7e3901d86dd0ce3ff61b337f90c2440d1062c8910239a61af3858b221d18dc639a61ab19b8dbe37f60272cda025274c9aa27461a72ca8b51868c80a213619f356a19b432a19743390a53bec00e4198ef980acb3280a6193098826608786ad85ee17a434503b41f9039863cb2a2a38b51862d10640761832c88db686060970bda095861c75a85c61833388d5639ca17f824909d80cc9b680c617b35590ab42b90a980ecb3280e61772cda03985cc31e186614f37d90eb85390e985be14a85ae06a3f5616784a8df5858c8b22b8615f30e8849856c8a22b861572bea12d808e02237d61532ca8ede80a614f43b90c518fc4f618ec63a292863d84bce0a36d89aa2978d8684b614b3848d8a851c70239260db8368ded850c1f20878a8609a613f2af8ac21b9613b26a8d8627561372068105)) (q (ReplayFast.packedGroup 6 0x8e6d11a3628f023b786aa2c2a1a62949562074864e4c492fe2bea3a18e2cdbe8f163633878e91600c9d68e785ed57ad7a615e977d446c69e4fd9562505857a367869e5589fea51d87023649d4d3cbcf021aaa3b28324f0355886aa1a78f027fa81d2193911a3cb9475526e0665eb4f2f364a3913c0d562074869e1938f023cb8d8a3a6a39a4fe8e9a2c28e968698a522be89d640f8f9a81994193cbd56207486aa1a7864e8e98db68f18f2e5268a7a53f8d8a8ea549b19381d28e98db68f18e0a3628df68ea90c28248e6a1d4a3b657a502b362a3893cbc64e0748db68f18e0a55886aa1a79756546949a362828289496053c0c69e55886aa074864e37e8f020a08f2e40aa36236fa3a68f0949b3829562526502b1a786aa07495623cb8dfa193a3a640a8d8a1c0a1dd526cd8a8ee502b36d902a86b910e419a0f540ad02a8ef977d3cbc64e3cb4f033c08f2f3cb8e9a3b097b13cbcf2e3a68ec25e24f2f37e8e9a3b0980255b8d8a819a39e8a14f033cb8f0236fa3f13c0cf0236294998fccf2e37ea4468e9a3fe1d1a40d3cbcdfa8e98f2e8fc8af22bea419911c20e1d0a3f22a8a4464438e6a8e964473e99ea53cbcdb63cba36190fc45a11d8472722642b119846a73c61f3004a1f1909c082905cbe67d263ef56f95bb56e87621d395d956ed5ba1d496ed56fd6121d1875e56f56131d5873e1d696118edc2828ed63635d78db68d8549b29a8dbe8f9a3ee526a446546549b86b8746443a44a3e9949a083a3958fbe42a593502b363977d3cbc7523cb4f038fba43e5d6951e5e9960a5ec8d8e909a25137eca6a90f49db26a89da40a903e7b590423c090c6091882e37e4f2f57b95ea3cb95f58d8d75a5d5975e3cbcd8e9054087021880127ee10237f49db26a89fa276a44e0918f2e3c09042436a361913c82a21090424308df9912c20a0b59ea65938fa6443a1ad911c2d65816443083820a528643f2978a7a557643b2bd89d590dc87a2178a4d303cc0e3028a4d90ccaea275642f2f98da188bcaf6237a22e27564272a8a2b1908c2d6541641f0b594d9905ceae8f942eb0ba845a0c160d711984727145d7375ca4168359d51905c5b216e9ba175cdbce75c9e25440d1022cf64132f784a67d2640336da41d8f9caea8ac63d72978d8e2bda2b1558c6aa01d81fe06e9eaa070a3e68f5828e074869e19386e61b78ac6381a42210b95618ffcafa90549d31f289d18a6d02e80f55638ff94864d395622be9475558cd9e8a6956254194da364875e1c49dd98a6d4767c1a29a4fd63ff904a3fe900a42590ac2d65596427526964e57a95ae36287127a890ea80f64132bea411908c07607f89c200d82aa0748276825815a90897ee2be8afe90096355fbcafa2bf97ed908e4225218d9e4f4945e7c193f61d68caa7906423904a3ff297a3fe297a3ea907cdbe4fe64179058db636f95f5905ca5e8fa64134d1a40351e93ee90593118a6ca628a6a1198fce3f2900a41a29aa411906d55e600977e5918e0a905cd8a894641390382d69029565903d64e902cd8a87ace0a87a8e69901d4fe0b595e9900cdb636f97818fcca5e900a3ea36d8dbe8fc82d657d6403297a3ee8fa63ff3638db68ac63fb41e8b3d8fdcdf6813e04e2cf63f336d8dbe54263ef36d8dbe5e263eb361a2b18f9c6aa8d481c28eb63e34c6934e0b5947d8f7cd727a063db35b9e818f5ce961aa828e1e88562157807607f8036070a3d31b99efa1b763cf1c48cb67856097125a09575cc5aa75c63cb10b86e98e1c4362e8511b3679562364a3853eacfaa44663c7297a3c3361a3bf2bea2b18eec1d21aa864e8ea951a89496068edc2c28ecc2228ebc07607f63ab819a1ae8248f898e9e3a655997825ea8d8a7a8a0663e690d98e9ca5e3618afa8ac89d636fa0625d790f285263a381989d68e7d03a3e5639b3a694798e5c7467a96393298a28640f8f9a4fd9416819c70281961f72b7a1f58e3ca260b0638754887028e1638b853a149834cdc6834910d8e1d5068e0c57a753636b03e86a60879edd8d4c28e8d447eb1fa81fa80d488b8da8889440d10241a637f1608da58decce239c509704e90952d8cb623f9637716886d18dcc12e112636f02aa1e58dac07220063671f08ae18adcd8a8ad63632098df98d7cd92851635b1d3a26d8d5cdb637d6147384a1458cfcdda33da33d8d4ce221b9634f3828db63908dee3458e658d2c50634263471a58c3e38063432c58ae18cfe0c63a1633b3fd8f518cdca8e8cb4cef33d8cee2e863332078a4d8cbcb0a869632b4398e418c9c9ce88b88e1445d01a445632384a8ded414ce124146303419a1b64128dfe2138202193a301411d046435631f083a11a371a31b412910d8c5cd8a78963132f2a00e7ab4fc31b48fc243f630f35a8d998c2c21a04163071978df58c0c0ca09c62ff203894d8bec21e09c62f7039821a09962f330f868638062ef419a1b67e162eb03e82618b9c8a641462e32888a4a099418f01f87f5060c1820638049) (ReplayFast.packedGroup 6 0x302cc0a378612f36da12d913caee2cf644b2dd8b9a36664472dc8b96366638f2bb89822cf4187064818601249f32b0a38e27c408b020808a27a64432da8d09906c3623758c1e3a464132c489e588ce23241b640f2c49561842c2227a5828207e822a84282c58fccafe8fc64072ab891d8ffc2ca2b68a4625763f33828caa29f8b028698e963338962229a27a442900e81a88d68af8e41445c8a633788de4458e658f3cd6e7ee60df088a28e7a582820b181fa08aa0dd8efcd9a2f889e98eecabe2b086e98edce9a382a10337da10239963b3230804980cca8280c63ab2de8c518e9c07601f89e98a9c6ea8a986dd227c2220b282c608a889d8e8e0fe3a3628f2c49e960888282289822a0b189ea049807e012627301ea41160ece12392555704981a5440e0c633cce8633c8e892d8c8de23888aa2d887d93e6c2822c582ad3c0ce164404ccb0a686e50a4ca262918895077c6aa077829237e8cca3e695563c08d9e36381da1938aea2759ed64318ec289c8e026bc87963519aad555cf9a33282921aa81de37e869e193a28e60e87962ba8d8e367a3a24bf8aea3a595558e8ce9653b87028519cfa43e90f241e90662cf8d46380583b3e682923b0869e1aa8f9a0a481de37e8cca8a38d8e8e88dbe60e63a32ba864e1aa902a4bf628f8a38f021a7828e1e89562158855e2af8b1684f86ea04b844a0578b8a006858d8a3cf9a3328aea0a48d8e1aa81de37e8f021a7864e5588b168e78e962cf906e41c900e81a906637d8dbe8a394f58e7c9824c2583b60e94ed368cb8a368583b3678ec21c09e255b9e1ae3eaa395332cf9a2bc82923b08d8a36786aa0778dfa3c0869e1938cca9018dbe37d90d641e8b3e5b995622c5983a260954d60ec2d64d156e79018dbe2bc8ec237ea39e0b596e5332caf23b082827a582220b182ae292822a332940e40a8dbe4fb56e753f951a555cdbe40a4ccb0498abe0a08d8a84f86ea0be858e2e28b960128066054844a145a0c24e887126719ad6877823a55942933329475088c29208882c1478ce961e84ccb1aa8f0207796e660e8d9236795622af8b168f8955647691e20a39eaa5fea08a08a82c62db8b8a049804a0548cca536583b3c096e636781de1aa869e076828e3649ad61c4a3e27aa97fa558822a0b1a13e16381260be8b9601281524ea56e73c086aa3648d9e4c681da8ea9415526c5b2185503f15e960d3e6c1de3c086aa1a7983a193978655aa3e25ff8a6207692de4b882823678d928a1903e3e6949a7aa97fa6b5822a0b1871204996e60548049332ccca8f3583b077983a51c4cb732d97398e4e33a1f5583b1a781de4fc983a0768d9e3638f026b5864e36f87128f181de4e9a2973a5a22715887a1833c27e1c08e123e8583b1aa81de4c557fb0889ea95cecdf643a8e5557fce2228e8e8554ec94226755172298925477c58e1b951d72b58e89415deaa411c22a8894fa315e87423e88dc93efca5e29c95393cbcede3cb4f3f5fe8ce65ce4f2f370a1a62888a268334e534118dfd370cac22afa2963a14c6f3848caa39349db06682c5077c69e1aa8f023cb81de31b89da3678dc1372c20e8e94dc315e8d8e2c295621c08dc1276e3262c295621938d9e29789aa36f8d8e27694922c9820e3af8df643090c682490427b5a11a5498ede2d58b525438dca202898e54549db3638a5e36f81da082983a8f189da3a58b528e895fd372cafa8a189ce54387ca5444c6f3c0a32631b9345370c2ae75382861614c6f3cb8f022c295621a782ae0a18586503861315e87421c09d3917acade3a141df51d86aa1a78f023cb8d922c2864e558a32607781da8e442bf16182860ab41df26aa44247791d654894a215e827e1d08b262be8d9238487021b48fba3ef8fb23e48fa63cf9056439a06617a861218582be39481de0758dc2372811a0268bb631b63ab1c09ad53cbc69e4fd8f2e1a793ed8e0cafe40a63272c295eb0a082ad3cbcf022c28f2e558c28e0ab511b2bd87ca8c94f2f3c08d9e1a793da3cb86aa1a792f93cbc70236381da6b54f033c08f2e44695621aa869e37e95ea8e0a3aa576948e57b8afa3b0a28640ba1498eac69e1aa95624468f2e57aa38237e81d24fc8aea36389d681890f22ba8ec285282d653b6383901977d57ac6aa4468dfa3cb8d9e1a795627fa81d21938dbe8e0a3aa57a8ec22bc902a0b5951957ad7a657a8d8a1c09d4d8eac64e36f8d862be89d640f8f9a8f18ec281994118e9c7427a9638336f8dfa8e0a39f59196068e6cec22bc90298e0cdbe2be8d868f189d63b0903e5828f9a8194f9741590f93c0d11a3c08ede1aa8b0a8698a523cb869e55881d28e0932e3629332193a0663e5903a4d1a2864ba63832c28f023b78b524468d8a8698a52367869e5589fea074864e8e6a39e8e987028e063a7503a3a336f82062c98d8a27694018e7d3ee4f6a1a62948afa8e7a2858e6d11a3628f023b786aa2c2a1a62949562074869e8e694fe53b8afa275a39f81890f23afa149))) (q (q (ReplayFast.packedGroup 6 0x8a1ca628a143070b88305956cb2242d58a729f98a58ecce161c88e6974bc6a20879d2d39bccde9018e6d39acdb639a495b2568956206a3b1955e0e62619076954d0aa3565f9f26d9f9d859cd8685989cd953c96e202891d252c9b62c4813f2b8813e252614f36da14e80f654b02b885a207651b1ee8b962dc8b1294665473b48ec24a965431be8c6d94fe53e95085ca1779b7d950dd8678585d26e5653f76f9bc61709e1540ccd9240c63fb8fe90f994dca562be8d863b0903340c89d594bcafe8a2652b32a8cae48a62a342fa4aa665a52e8a891c294a8cae32a914a056918d94ac7ba4b0919e46d8d8694a8a926fea53594ad1b62e08b72314a52994dd1622e58046163a0ce8d4916d4adcc524ad9e698a8e52e42f999692a8e5a1ee92c22e38b9e2e58b822dc92ce46a919e2bc8a5694da2a2635906a41b9072824a06a419a53e8d391b594fc7ba4b0a53b364919d94dc7ba4b0919e2e38b9e2e58b822dc92ce2c5918e3b891b632a8d8679e652f42f87ba66592c22e58b7236961bf4429e7781a8e416faccaa445c96a44552c32c49be942fcb962dc8d9a42fa4aa2e38b822c292c294b8caa2d48ede34091b646591c23629e754b0d1b64b0a1bb865918d4b0cb722e08c5292a8d8a463815a4528cae94a50bf92a8b822dca53231492c294d8d8a42f52c394ca52d4afc7ba1f0a1bd42fcebe1eea526008804600f80322c98b0a86e92c24ab8afa2978c3a79c9e4a3b792be36d90be37b81d24309562824927a1d4911986ec7ba1f0a1b994dc7ba1f0a1be4b2652f1eea52692a8caa94b92ba4b587ca3649e4d94bcd8a94b65332a28992872652f2dc8b823148caa92aa52b79a8c3a461652729f8b022795e773379e75948c7ba2e58b7229f8b02946651f1ee8b962dc8a86946cd9a279651738b8ae192acb722e38cbe91fc15a32e63ef36198b18a8c7ba1f0896226089124636183363a45a92f85ae7636097341895d6c1c3e20c4599746a82d644a596f2778a4d659caee91f508365999964209b060e4996d752c7ba1ef8a922255bfb2cc89ba1ef9b9b3769b996faca866fe599765999966d083726fa5d330f99f394b3ceca4b35b9b0878a4d6d8db626e69b8216a9d896e6c59e1669b996d8db6274c85c275252db7d285627df52cf2e88ebe4b852bf4b392be1f292d9422c12e4224fff25ca1a23ff8d59823e22232e8c823a058d72958b3d62ccafa8a889d5629cb0227a4e573a9a08d391ce462a88e55626ccae354588b29aa18161fc13a325a4a9615c2d64bc584f1d787525b258476139856622847261158571179855613d89a613846661f58a30048026057586f945986e11c847e62c586f613847a61b585b61698d611c98a1617d8a6617575f1c1a4755bfd41a1d093f9584cb322cda3ee5bfa096584874a5d760972cc8b365bf96128fb95f5636c12e82546ef0be82f61bb507f0b9907d604c0aa03f580f6039811629d8a611c98d9615c45a6156517639989a11d9855944c12e110650f3048355942cbd20fc806e0c465030f6a50162acf4e3c380d1619cf0e3d3581b0ff85712b1caca2b1a3c9603d80e6068392619580f0e5980d0d2cb820d28049604d84e60483a262a452702a80a2149650758787ca5856503304a4ff02a835d93ecc72109580f0eb980d5c6cc1e0d556ff2cc8b368fb95d65c696fd93dce9a5cf64f301a810561ec0aa0d6587702a835160fd87693c983e0e5987993cc3820da986561dd84e62a837661d64ef93b959e1d5968593bc7621d69579598d66233896b993ac09693564e730783590cbc0960cb64e331d8425937c09a13ba4d55c6c7425c664db09080d1935cbfa0ca63ef2cc8b368fb64d304981a1933c0a206864cb4c8a4c74de82d64bb64c33079f7592fc5c61739b9d92edb8676e83967375ba76e985d278e64b704e850e11264b30149e7d92bc0c202d895192ac51611264a70359ab33fd8f114b1d2c66ac85da6d552c716b85aa6a152c34b192c201264a336d8eaa3995d2f2a382696cdc5ce1689b356d7dd2e17385a26d75d2f6df85b674b622331f8cb9446ce9a88841bf296911904dc1be04d8049927caf22cf635b385a359114c12e114649b01c8bce21d87f95a9cc3e30e96a552bc686197868a52b6497925956a1969785925c65e1a29501840cdb684064931568d05918c4fe1125bfb07c89e9655dbfa6de9b060e199556fedbfa0db839a65b5bfb66a83726fe596765983960e083ae64f596791883a20dd9965918e4626515c437109c866e4845a73b5c43710845e11c9b25710db421199c41923cc968dc648b0ae8c6591fca6a260a47d921c3760e09b394add2e230e92b5920cc2e00c80221ee921e03f889630e920d91fced68fd647b30e9e0d91dd4124bf82d64cc647307786b591bc4fe91acc96111646703c80e601264630e39af957cc3e27c8503f40f95f1917d7ae15e9785916e45a9179b661759a81917c5d21739ab9916dd366ac85e66d564572f7830d914cb0229fa1a5) (ReplayFast.packedGroup 6 0x5a4566343e90f640690aa2378d52229966164ec23e09099399b9dd9a0ae9a559b8c49e33164c71a2868652e5aef32a9b5e2bf88ca6bb864e0778d9e362a4c679e9f2a33184969b664c73628d9e077864e1e5a6e27459f2a931a6da151853e4e9842e4f366e336281de33184969b6a6df1939f299b6e3ba55866d73629f2295edaea7859dc31769bc56bbccaa6d788ca95e8d9e1eaa6ba7709aee79e823e361955d95ec8ca3b8a6d6558a3528ee879a04b8486057a462006a5799b5c8ca6d78caa9b3a6d24c58d8a9b29dbd9b4e6ba1e666cf6d78d9d9b2c2b291d823e384a3ee51c66c71219fd5994e6a699b5b5f6d78a7e9148cce7f898a69038ede2588d7e1f18caa8738e123829419873cafe238a1ce3905b5f2c4956232a9b5e232a65278682b21c0a475994cb129aaa6a63669f2e99466c33768e8d8cace12965a3299afe1be44666bb1288cc59adca1a2b85f2b0aca4769318e1230fa5f23905b5f2c49b5e9038ee232a8afe2329f2a9ad9f2e27d89a68aa8bce67494459adc64e0ac8d7e91d8e1239090f241989fe30fa4c61a7a6b383393f16d7db5e3b866af2cc9f1a04b8ae2387844d7cacb129aa8cba3879f299aacbd62f689f57cae6a6366a2227ca8a223a466a72db8b8a32e5b5f4c5a40e6d781522c482ae2cc8caa9a9a6a27cba0361f987ba3668b9a3599ee22059f9e08c80a69259ac76b1823a66b66a712887996d7cb120ab828a0a18caa2328cc6057807a01f87ea27da6a27c994d66d79ad19a8c8ca269868a76ba69f25f9445535d4d61c1951d9a6e14a9a5cc3a97c66931769bcd965cb26965668f36f865e40a668b32284459a1c68a40a6683259a44d99fcbde7d2667b9728df510cc4321ba661b2bfa61999dcbe67df6673362868a0818a7a852870243e90f23cd8f92419824617d89fe4fc83a21a79379902cdb690256d31c096d17d0cb127cb9f4199bcbd63655c537259c5211c9b3199ac81a2576667833a475998cb122b856d31c496d1997cb128efe3be7ca4c473118af61f29d55996c196012630736f8a6a8c14abb2ae8ada0ab665712a815d994e2aa27d664f089a1d1986cd8a986a145992e14654966478a19479990c2f612a5f332889f3184bc75284b663f0b592f992fc2827a582c6049a4bd8b0c8968b0889198eca2289d6637376821e1a8826209a8a9298a662f07ca62d98ccdbe8c1662f4b08b122a1a57e947a08601f8be28b18d9a9618b9a7b8662b019879a191a6270f2a60f02a8105037e06a7b58afe2978d86273a60e0376623255895e20389a58d8e2228d88cb9987ce220a389b62cc8b122b88c9e231815e09da3a633f8a22830661b43987528249119985c3026e566132cc8e2264986e9983c8ce390660b1d58615981e30e36685821b95f437d089f5980ca8695f4f031d48f0197fc1f28b1a5fb441826597dc70a362a5d297cd0ea27f65ef30e8c3e4da65eb1c28d8a39255171e4a16a3914ce73399515979c012005819d978ca8a264a06d977e19e37f65db153854a4d562cb2a8a2c9975c1ea07e8049974cd8a32a8e45973cdb62bf8e0a3628caa37ba5cb43a8e41971c2f604b8049970c97e50763af8eb82ad711db4656f9c458f2dcbe78584666f15d5b3889a330a3a3c9684da5e684846668c5c5b7169ca675686ca7755c5b9709c8a1b09c59970c6ce1b19d45885c7be26e8a4d755ca5e8855adf7559ade16f9e398b1d2c22a1a21a95f5d03289a2c5739c4f619141cf08481cd735ca1628c82690d2c34a0d75aa32dd8b860218c560a449cb73587821de9ce673e89ca6a85cd7735878a7429aa62729d01735dace77289ca7765cd373487861df878e7385cd37349cd61e29d75734c7821de9cd196fc81603165bb2c48a8696065b7028a5b3019810596bceee89d65ab2a4826609a80fa1ab65a74fc82da4cb485b2169f9d968d3460b69471849ca5e849546b2a492c207c886e099485b2a492c207c885a099504f260896a51a4df34428fb61b440e33b9a1a5037c9aa2bd904d000c0de00080e127fcdf227f8e01810cdb62bf8d8a1c2a041966caf6297a599967cdbe199a57185ecd8e297854e30fa17a8bc576b5daa0ce5e5659b30e87ca885e216380659709f9051964e0ce4f863ef297a3ed7d7cdda08786a67d7658f0629ecd3e5cb264f693ea9508e1209f88a63e5658b1c7872a4f6658708680ea09965834b0a57e2f8a3a61fe443b10e842e057657f07c9f29368cb6a368657b830a5773768dce163657383ea3c595bca8a2648b4d95acafe1f2a165959ca1e2d3559b27b98a635f87c6380959a2126563337896a35449d32bd89d192fc22a06e804990acc3e30e94b18edd2ea0b693158eccdb68ed4c6f2bf8c6d3e8c27e3e8634729ea3457b6ca6a7b6434b0bc83497bacdc67ba592f175a4bd56fc45a90a55bb56e8e5a56f4d633a7992d26cc9b2358506326c90613acceb28ec58d72ba98d5395ce0a395636f0f2a36d957cc068076463325a46157cc06e57c4fbf29e8fbd)) (q (ReplayFast.packedGroup 6 0x32a81d236794de79e8ede18c828e78581de76fa3ae070859a75a46330778caa2bf8dfa9af875218c955f1578799537c8ca077a71137eccaa37e54d7297a13937ed41a384a3ee51e46332c990b69af87625c3445304394be32a81d22bf863211494d63848dfa0a394de79e8ee28d481c20aaa3ad537cafe52f81d2043863232a94d63848dfa0a38e06232a61e3314dfb37e97a6547968e84ea12a8d154d78fb8e4255796be485d0f2419a345482ce128fb4de72f1a7068074b630a389b338886e924dcee21e746330438caa23284521248ee218c8cc678581de76f82b21e69e4215782ba69f89360a38e221ba813a918819e3a480b63769c3617f93f124de6ca5354633077a6a1124c1de92544530438d9d071dc5a91d410f52f8caa2bf81fa043a4523b78492193879676c81c6114a5267459e422fa82ba6f19a7e99199ee0e492ee4e08a7a9bf44531ad864e333896229fa51a2ca81ea07e8b1226d88ca802a676114828e9818b7618c814a12a822610e893638186e62b88626231892e7c0493732a8afe39090fa43c901a41988de27f88a630e8c3e4e08db69af876299e8a7a53746331938caa2bf88ca9928e0639090f241989fe30f93567f5815e1b79c46049861e14e851e4d6445399da00a2ca88ca6bba6ce05284aa0bd84520a9804a0d08ae2231893624c852d071c49276ca4522c48cce2588ede2ca81fa26d8caa0ac88ca1a781c69499e1679087c61c082ba69f86320a3a2a6873843a38181aa24d8ae118cc7c65068e0a87341c7124869e76ca45229f8cce3b7a51a07a81fa26d88ca7bba00a7f4863205281c60a386de1b982f610b8ad6389a30e0128b662f28d0637880ee266881a7c080b225741c71938caa2bf81c636d8e0a9af87521d7a67a29e94ed071d6fe0719dd518cc8ca9bda6cd124ccaa1249db218ca5262faa53d18cddb226d8b129148ede33389621248caa2bf879a14d9e520a3863215684861ba8e0639090f642a8d523568c3a30f966295b965e33896ad18cc28e14d81fa99d8cce25889b62718caa2bf88ca99285667f5815e381a30e1b7a2a60098126390a1ce2e9857603fa6e643990fa43d87ae7a3901a42a88de3548d5a2298cd22fc8c3a30f8de614c89b218c86362d89f02482880e4855e5314d896232a8afe6bb9b5e403901642890f63568e4230f969176cc9b62c48b2a232a15a9498bda5398cba3209a5b0a98ae1674dda20ae9a59124ccce2588b2a07e8b1226d8caa232849294987c68738e067a4a6a205754e72f68c8632e44932c4a4523b78cce07e89b6232a15a2588caa2bf879a14d8562157815e9928126381a6e639090fa43d901a42a88de35688a630e84929af87621a294df537a56e53944931a2931d071c702506410f52f81fa2718caa2bf88ca674810e07186b69b7828e1249d6f79e9a779ae87a1124deee856a6769819e527869bca2f29e6e30e8c3e9a741c707a81d21a7a4c6071828e8a99a7679e8cc69a984921639d7169de15a7f49e1a75b86e616aa30e2f99bc9043d9d219394be07e8b1226d8caa2bf88ca3b88b320439a761ad8dda7ca828e38886ea984a0c2252815e1259a7e0ae9e4169dcb3207e8b1226d81d21a7a4c6071828e8d48e221baa6127a0815e1258d72790a0c20ae894a69f41c70aca665043d4be3b88b32674864e07a81fa2c489b632a81d22bf88ca85689de946a6721ad8dda69d9f2a0a3a35276c81c604366730ac869e7f4a352931a6679999759931c69e833a6725405a772cc8caa2bf88ca5a98c6227f9e3643190d20aea06a42a9a763908e063848e92334894a352828e25f9799925de7a331a2c315887a9674d9d21e75db38d4a6120be8049674d4be07e8b1232a88ca76ca4c6674a2c22a089e61f9879a15892da331a53d8b0c8ca269a70e30e897e799a70a79759d352f9db29318ee29258dda07e8b1226d8caa2329eee277a51a674879a8b0863a19182fa7dc8d6e7c2a61208962c30f283ce8b059d3232a15a269a70e8c499d19c3c68a54f661f12586e976cd4be32a9db29c38ee22c489b62bf88ca7ca828e38886ea984879a121a61d9c3c822232a70e76fa7139a88cc59c3c36627188ca7bba15a7699d869a79b7e909a6a315887999a7c0622f087da3fc8f4e1c4830576cc8ca269a6a2856a69e76c66a323289a69a89dae25f953d804cbca804670b2f18c529c1cb7a32e670315687999bddfd61b740ef20580ee22566cf6bb88ca992cb0a2caa259802cb6a802615b9a99fb96d7cb0a2ca82a685688dd6bbcd6a38b8b6a8c354bf6d79aee9b394bd5bfd6fe1d4875e4f654bf9bd81de1938b0a0ab8ade55886b681294bd991c0a203f54bf3628caa2bfa64652f8db6382a61a99e8a5e54654bf55994be9928a5e43aa2f1991ca7a991a6ff36d8e0a99e664729e9382991a6fb84aa2f19bdccaa36288ca9b4a6f59afce0a9af66f776f9aea1719e15812cede81266f33b7879d9bbdd8e1769b859bac4a6331568736f8db65a156933848e0a) (ReplayFast.packedGroup 6 0x694dbba76d836e70c58df9a98de22d9a7055a8c41636796a20bb9f7e0128b662db80ae3788a4e637990617298bd148e3363b780f206b81f207b8c6236786367fa81d22c28a8e2d38b260ac88ca09c821a5e5814a42d97e2694855a067899a5b488e281c82f63638521694cb2642d8d9e5a857e30bb9f7e2dca2055a8d6a27599e0a16a9bbd5e5cd9e2328cc67c896bd06bc6362c28a8e2d3a3363b78b2a232826a0989cd6084821a16181ae95b886e22080f64b08d9e8268ade89690be9719ee22dd8b860bb8b9232e8d0212aa4965cd8d8e6d897963459ae55e5e1825cd4c4f363973506bc0f22a3826a086a5b209840f318d8a8e8cd8ede2ca80f206b824a03e80e61058c4e0528562102a071313c8ca7f98d9e331879a0f896bd105cb822e58de288541af18d80f207b88ca7f98b0a2a3a3363b78b2a0ac827206b8416313a6a25e557ab2e58b8e1f0a5155e5cd9e7d288ca33196bf32aa53d105c21a28c81ee7b29d4a0a4a072021c0860529db289641af2a3827208681ee8cd8ede2c28b4e2ca841637e92da81c899a05281ad4b6cb762e18c5106bca4628ca25a0579db204981ae7b34dfb2dc8b8231444179a88a8e09c8a3207ba3363b792da1059f4a7a28df94b6deca2a382720868a4607ba3363b78b0a2d38b2a157899a5e597a65af815e4b68126104a15625757a71f088c281c44935da94de30e84915cdd4de32a8d8a79054df537978283397a95afc21a28c8b7276ca0722308ae103cc8ca2c28a8e2ca8262735a2f603c80fa8268ade896856210290be7b846378cd8ede2c28a8e2d38b2a23286a2087a14274b827236781ee5af828e1e6a6ba9b186de1ba82fa2b38ad638a97365e9a56e03a88622938dde18d9ef65f8a6c6156a29e14c57e3159814a42fa0715e9e5b693c899a98a802602b8dde057a49225757371a8879a9b186de0be828e1baa142087a36a15883e20ff818e98a815e2fb8dde00f9ef15afdd2e07b81e607486a28508d9e0878a8e09c8b0a2d3a3363b7973687380aa04188821b256931a887991b2c6ca2978d8e90e9ed6431a2f232a969262c46cb5b08c3e1a18d8a76e452314896c229c86865af9d8271b86ca74a57372a39d2e079821e1a882725cd87995e5c28a7b8819e5b457370f2a1cd5b4cb821ef8b8e1f0a0955b0d6c298696895a8cd8e1488a725a88686362a4b95a8e5ce5b050b730e8c3e5a890b65ab56bf97397a9148d79698697e1124dba6765440b2dd8b860bc82ee3148409073e022073810e36788ca3628caa1249e7a9a985221a896be07b9e827e09d715afde266bca2729a4452379e9e261ea9dc69b885215a9ca5e8ac568f004815d148c5c26f3448b049a219073e02204388ca12286aa1a887963678d8a073828e3b88caa388a3521ba852207b82567a08b6e9a99f7e74599ee6f183924de45233628d9e1488496123a579148cd8a3678cc69b59aea785807a77041cf808810e1228d8a1e586a21aa8afe2328ee232a81ce074968e5e941cf1aa86a23678d8a5b4814a0549bae5a9825e14882866b881cd148cd9e3629bae161a2a25af973669f9fa2694a586012834a2dda2221485a5396d810602a851d5cdcd8a0aca21a5cd968e0ae9a6616b9a516ebe6ea7df9aea7858b6e16b858a75a56a75a99ae3162a6a695e56a78a896a669fdaea78585ae75a56a78b8a3622dd8bc674082662a496a67829ae616b9d655afdae26eb85b675740df2c9827e38480dd122e02204388ca3678d8a3b88caa5af828e1e68e221ba848a79082ba69f848a925a53e1209e8a7f2448b1228cc55afccaa8088afe04388ca5af57a75e9a0ce5df56bf1e68d8a367a49607496d2158855a5a396be5cd8686768568f29798b25358e127b5968e931d0c68bc57375e9874a5cd56d333196d27856497098a6ba94fa2c312695f1886c0a206761cf191863a3748591808c10e232a62d7f9c1f24b086aa09880fa01ca2c57e7c1de8b05f2b07495612acd04a2ac5eef36d8e161d4a1b17a3cb6a2de8c5579bc8823185e53020a67d76ccb6a2db8e2d75bc1c21645aef36d8e6a30f89f96b1c81a293556729ea0225595a7b3598d9a2d98de164ec3520d580be3095757302a4355c3de1674584726f1566329f9fe288698a51fec86e44187f9597cbe28aa556729e8206091551b2059f9d238de3a0ae9a790d3c2fa15f834d236c8da2a788e153ad93a6b154e73b7a63a86954df1d4875e5d5410f362810d52fd4e62f68ae238a8cb937ecb6e38ba64921ac86a7f946330d08649114cd122b8410f52f8caa2bf88ca043845218c8d9e37e94de3b79d6d537c64e0748b265378db638290b699e8a7a4c454df51e8a5e84e9ed64e0931e431a34537ecd9e18c8caa0748afe2c988ca5469e7a76f8ede37e807653790b69af87620ae879a69f8126991815e67b855a09094e9537cb0a0a381d2537a3ee8eb8e0607086e537eccaa2bf8b2637e551b232a6d1537d6c21a5956537ecdfa42da6be1d4951a1a5968918ccb0a)))) (q (q (q (ReplayFast.packedGroup 6 0x2d389622978caa32da36a95b90fe6d74cb71538c3e32d5b5f4d89b5e4dc50ff32a8dda0a3a0c23348fc230f93721c2901795c8e4628290e68629f6d39acaf61f28c3a6ef4e0309a81d227590364058caa8b2a3ed32de19e3804c476d88ae1204cdde204468f1239fd5186cdda83040df021942e39a8afe6e994722978d86311937a1a380de4fc8dbe1ca820e87190fe43094123e7861a0c793ce75693a61c38cb5037c086311937a6e98e6a51c80de5048eee80a40df3618a5e037a4c5311dba651c8d8629789aa2bf80ee3118a92021942e2c980fa8da93f236f86660838df685990c21f19042201889630ba5f543fcdbe1a386fa82b90e643c90fe3e790663f7861a27f83821e45ba7021942e6e9937a1a380ee3118a9295f92c22f881f239a88ca3668bea35b9d4a1ab81ad752c1f22cc81cd6e9c0ee31181f26e993f202180fa2a4a57e4b08be21fa8b1226d91aa4688e6a2cca0ce8c394120a3a5aa70ccae204c9d016efca726ef4c47511808650b80ee70c937a1a39d4a51c8d863115c335118a72021942e39a80ee75794727599c324fc5d6751c8d867d786a64f38d9e1cc867e7685d5f03b9d4b232a5b974ac21e1a9826d735e16a1e45ba708780fa1a99ee542dca862c4821e97f4e6b42d9ba65204c1736d827e1d48e167bb8e6a442910e3ed906637b85ca16986d103bc08603b8c152d2ca8a2648b496efc9ce40d9ed640090c67e15baf30f89fd6d8ce22984901b1ba8f9332788c503bdb6228180ee4c48a5e3619cd64c38afe32a9bbe4c79b5e4bf8e2225a867e1c28e465ce90e62828dbe8629f6e4be8cd28a040ef6eb9b622819cd64c38d8a2c289b62299b5e4bf828e2ca8caa6e9931e3888ae225a912a4488a8a2bf867e1c2a5f63918c2e30f90fa43c92ee4068f9223587c662980ee074a5d617b814615d86f16d7c96a32a88a62bf9b5e82b5cd794c9bad70ccdbe199a569283d0662835bbf1cea6bd6ebdb62281930630e867e97d5ba71cea0416d8ca064c05b5f43e901a2375af329f9fe16b8ca8a20389922235aa31ef9fa9339cd864dd4a070b48a066b88ce66a85013403a06a8a24ce72c28e222a2828e2ca88ca95b82ae2d3942607480762588afe32a88a6237900a404a18a8188ce653593ba50a9d5a26da259236c7c62365aeb01f888d6a8daa26b8443b10e86dd6b8c68a2819ae23889aea3629a7d6bac8ca6b989b6970941e2bf8d8a32a8c3a27f90c64039b5d6b9cb0a6b75ae329e94365078c3a9735adf29fa3a65985aa32a28b0a038488b264880e2a2888a9785a7f50aa59a50759270fe86b9637d06686d8e028af8849281c2d228157e330ea5f5230cdda2c28b2a874880e26482320898b4a7b888c22b88e7a2535797347891d5b0c7c635fa525281cafe29e8b0a4ff868a362a14a40a90e643c8a06965906622996c2380576b07690315cdc45a6e856c3509a56e30e941d5afd92609d568736f866637d54df2f18c51103cd86392433b0ce840d375cdd63a452c73bb8e85477cb1236750b7021942d339c96a05a8ce53f0c9fe8668d49378ca269464c4f2d9a00d305c08650b86cb0ac82d28ed41cf2a0a0367cb87e6946a00a366a30e2e68d661fa81ce0a286377b884930899519073c7ea2a08b1226d8ae27a4a64e23141af4b19b6e74885b66b0410f3f0a14503ce51a8e99ee1021c10e073a3363b78b0a2a38b2a0ac88ca18d80861aaa62e03c828e558a2a607481e607b824e09582f604b841688181ae95b843a06aa5be64e89be2b391dd06bcb2642d8c6236788ca10e98da32a8d8a79a40f3232a336021a62e36786aa19386363b780f207488ca124973637981ad124ca5e2bd8d8e8f589d69be968506bd6c25378c3e3629e3903cc8ca8cd808698b8d9e1e586aa19386362c28a8e2d389623b781ae03c8c2e3798c4e27f90c6403a06a32aa52d03cca8e961a09a0a282862b78ad203c806601f849103ccb0a2ca90be896804a9718b760bb80f1124c29209941af8cd8ede18d8086232a62e1aa8c6282682861618d9e1248d8e06b815201e8cc61b241af8cd8ede18d8086232a62e367a09a0a185861aa8c621248d8e2c28a8e2d3899a2b78ada2b487962ca90be89681ae094810696d80ae2578a4e30598de3788b6e7df86cb32aa579124d76a5378c3a6b741af826828a0a18a8e099821a74097e29718b7603ccb9232e84a9021c8ca0218b0a55881ee0a386361e6a6c68a940872c28a8e2d3a3363b780f206b81d207c8492021888236786c9148cc260d740872c2849206b81ee07c80f28cd8ede2a38b2a23282726a8821a02196a2881814a7c885215a8cb722e08c55148c8ca8cd80f22ca8b0a2a38ede06b849209c81f26a880863798d9e5af40870868a3207b81f27528292021a205124c1ae07c8d9e18d81ee07480f28cd8ede2c982b231885225e5814a42d96a2156a21a238849a3678d8e12456a32c9a3363b781ae07c81d203c863614881ee2a39fea5e5814a42d8b2a0928c6207996a1) (ReplayFast.packedGroup 6 0x434a18a7b5a06a40094d670c8e4697aa1a207589222478ca638380920598cda3be4fd720289aa3944fd32c2828e515a59e4f94dcb074a0992aac85a2a381ce362867e3338b022588aaa3f4a1962638e0229c8c3a07c89fe56690c22028f9e5028dca4fa4fd303b8c334f9a0ce5014aab2c08a9b07c9561216c1ce1c28d8a19f885a367876e1ac9d8d216c2d203b930a33389622c08a7e19f82d22c9a19626392fa4c1930e36f820e29c8c3a20287e639490f22aa8a9a97a477780c814e12441cf073870a362876e3bb87761fccd9e789477703b81ce1dd8dda2cc89b61b2821e2a18a4e85081f24b0885a5a786a609987f284d47770b69459073c7764828d9e0738b06865870a362867e30c8a8e2d3896226393b61cc854276595163f48fd63f6a18a81a906670c89fe30e8d1650f816a24953b7362867e55393b64f294e24ef554f0878dda362867e2cc9f5e318a5ee27f9e3a64190c2431871e0ae8a4e862a06a502880670c892142dcafa82b4c331dd920a073a196362867e0b493124c194e24bf47774828d9e0738b068658d8a19f8b321db82b21dd8a8e0878b4e258898e30c84ae1cc81aa76898fe69b86a67f7856e70784c27424c333768e223a48cd219f82b230c93ca06aa17a67486a64d64c337d78c6297b9e3a1e090b51ddcd9e17e82d21db87761cc9da21ae83661509d0a0fe83f60f19e3a6759c1e30e8c320008f560cb47773768e223a48cd286582d21dd92f633f98dd482c1ce2c1a196376867e0b48cce29f8962263920a553821e5a79f015accc62774569f98081f24b08c4e9528265553c70a362867e0b493064bf930e1f9871e2028fda40890f21e49c325e58e45482ccce2588a7e3768d8a3888e92334920a4c1930e1dd87e605a880a4088929482cdda3888e9229f89b62cc821e7c08c1a20790ee07c82651ddd2f668c9209073c70a362867e0b480ee07387765a7954e5c2a36a5019d963f58fda81a906682b8cb62be96b15c2c70a362867e7658fda41989fe30e9439553c70a19f954e5448afa85b9d955a7c67e362870a07387763678dda0b48b3203b969e2a2930a087a36a501871e63f8b0a2d3936e90d8c3e78e569f0b4867e5a78d8a76e970a5ca97263848afa30ea5f297a5dbb7d78c6276e954a78e5dbb1c794055a7cd8a553953654494e32bea6991ddcd9e1dd873277647773888d9e0b480ee1db87764c2a36a4f094e268ca5da15c9d09538c2d24c2876e1e0a36a68c8cc615c939a32b9d151ddc2d21dd9da25a794e25c986a630e8c6278e569f3768e223a4930a5a786a6756a5d91ddc2d23768e223a487821dd93c25a7df5e31890b6552cc3e30e969d42dc8e21429d111ddccd2538953633f8c3a1dd9549073c2d22cc80ee07390b64c25d971cc85421e441cf0739309759cb06263a56688448f30a38ae223c92c1757c98e2d34aaf2a38b4d2a7c7ee949477727f897220290c243190d2862a06a42a891e3558aae2a7877639244931fa84929755d4b3678ad62afa30e1fb8bd62445c332ab8a9e97a5ba72bc9adf29aa3f569fc3fa31846333768631637d30625c930d073c1f2073520b4c192f230e8cae3f04f97152989924ecb32376821e830893a2934a0f2808a0d1f9cc3a29c90666378a0a83b40ef0b687e5037c97e39a408703b80de02181f22328b0a6b78a8e07c88ca4b08b0a2d39fe22f887fa1ee89b61fa8a8e099821a2c28b2a69f4cb71a19bad021c7e60218cb650a47e719f80de2c280ee2a388ca1f9a58248247e73e580ee0378a8e2c28b4e2ca80fa48289b61fa92c207c9fe251aa51e1f9a2f669fe30e3668b9a7b89c31482d20a32d9a7e32d920a03780ee021a3363b99b5e4fb872a32a8d8a1c295156d7c54215293ca75693a13e5d20a03b808623286ae6d78f966d8d2c28b181f201c82616d7c08648286ae03b80de2a38b0a2d38f964b081f221b826169fd3ee833940d5f8c56e7568571482c67e23280de2c280ee2a3821e482a5fe32d97e2510520b19f80ee0378a8e2c28b4e087946a8da8f9732d937630fa5f5380e5925004cb732d80ee037a3360218ee532dccb603780ee2a38b0a2d389620218f9638090ff19793dd380c64e3628af6297821e3804f9702180de32d8b0a3e58af629793de9a38dbe4ff90170a3a5713e5c08603780ee32d8d8a2c28dda2bd89c626a8a8e2d3896232a9a7e8daa56e4d9942630f88a63f0a32a334a0c24ff4cb7363867e03780ee2a38b0a2d3896239a8cb63e5a5924f890fe5004f9732a8cb603780ee2bd8a5e26a8a8e2c28b4e258a56e4058f9636f870a5ce501732a828e967a5724fa8dae1c29016334a0c143fc28e9674cb736380de03b821e2978a8e2c28b4e2588caa32d864e09a81d28fb8aae88b4cb703b80de2a38b0a2d3896239a8caa0878a5e32d90fe6d7936a1a9826a50081d24825b5f43f80ee0378b0a2718d9e3768a8e2d38b2a232828e388a0c23349b5e1a998ce04f99d16d7c96232aa5ee3f050ff03b80de2a38b0a)) (q (ReplayFast.packedGroup 6 0x973e10e1ac410f384810d872ce1215e87020434fa32a3a1c9305ce163058fa230f8c3a4fb94428da9375970c21a03a9edd96fde1a6e8846a72565bb0b79311951ce0a3a78e658b9c966913a2e641a5f9b5a78e2237686ea0cf829d7e2df8a42149ef9aa89f627b890a2a0a2a96d9d3124dd80ce5105abb90d8c614f1ca2618a80bf7e6835e02f8a4d4a8e5464a88ec64b84e6f21d8e6d176c91a4f145bf3b180e116bc5ae176a5ba17785aa6ae45af96f85ae6e785be6d645af16b85e26d965bf6a09a8a16c9a8d96ec5da6ad85ba6b545db17985da16d9d4d969cec23a69481068e646028a10e068659f0978886042659b21e8c61619c05661980d5964c1167fd81723c98f79961c32a002842595fcea68584e6f2f38c5d223ca926a8804a03a888d24ae0928628cde24a82ba39b657b066a1f98c2c26a8c2826195ce6024b08be207c8b122a182621fe8ccd95acb3237690ed8edc0e24df5b6b4bc82d24c95abf8ed93016a4e56a6af9a9216b9b696afc5da16a9abd95adba26b685b67546567672884277b655700f8022057654b00e801e05765430188f463fa830632c87d594cce223b8652f73e85ae733559b3af959985bc70285b4c8732a958928dcea259548973158cba2258c863208a362b865173b0a515947d28649792e283391fd619d8660c15f7f64e8356304980d2facbea7df8bd2225559b3629599945cd8a6e95ab32ea88420009ab21f55be714f9be5931d0fa41e98d504dc27209a80a201a8135383c2ee3839f7d92ec06e0c5649704e844107dca8607da5f9162cd6e16264932ea907e920c7d691ccfea3d664330a68e22830987e1ba5d37326844d6e1db866d99d4e1709d356e1db866e7859e7635b8716685aa6e16023098827207b8a3228f821a80863f72cd828280f492b862a09224a63eb3b7a4518f9c6a285063d72c2a109255c94e255881a067639b02684c20ca637b1a086865365a876a185be6e163670a082c58cccc268cc444732684458b9cb1e2bba2e58d3c7368de632336f866e553610b0a097fa558a10a8eb492b24a8926282a2618c7cbca3138c5d8c0c8421f5441f045841d6b2dac26b285de6a162ef32a9dd58b8cc9e11262d329aa3998b2cd8e87162bf09c879a02a83ca0d662bb0a3814e056a3d1065c19684e4aab8318aa98acc02e00e819d8abcaf23b290d98a8e4721ac61b33b3a1b18a2ca5690c5ee72959ee535ecdd235e49d329689d1897ca92961624f29ca30188bce9a8d362171efa481836ca5a83661c7297a3e586dca728bb4b232c8a31d822d69e82261b32bfa54186ae2ba3a3619f04299f5866c806282a2ae25761831ba864604e8c3185ecc4295561733648ca585bcaf22959031372e4163729f4985ace421728e4d0d3c5820d361633828e4d39cc9c226f858d39bce722828e6d851dec61429c1d84ec8b299a613700c803e1ef819e2545f2f29a9f2d09bc0fa2a4829209b60e3289864982bce220a38b321ba96be9238a2e8306097852978d815c76244660432bca14980fc9ba8d960237b88ae1803c9865074c1b3068d097f8cc3a3525c937859c921189cf97f7caf280f5fab43b81057e1c8b22555f83363a6317cbcaea84e5ef77b48e4d7b9caea27341cf22c81ce25750db3848cae4365ecb19fa0f578ec15a4e45dc32cba16176ec90623d894d062c18a9965d9723b8ae1755e4a61f55c333618ded70accfe707c8b2262a2fd677d9de6ec837270a5a6f8c889d5675ca32086a0e1674c1f209858df288a2d15e5c29e89780495dacc3e86a572b4b69ec95c9c28e1bb56b702196b55c2cdb686c56c30209f2154dc08654d46330dfa4e908cc23218c569f0be82f61b7559b32d90c681aa5d1553c20e1d5a171535cbda2f589e550fcd8a98c53eb29e8672394cdbe39453b72de8cbd4b1d10e4198ded482d11a81580ed455cb9232f4dab2028da9329c71232950db1c18e4d3f7cafa5da40df36180dd3f6ccd27594fd713884293f4c8fe0634efb361a0ad383cb720124e0337692c5372c7ee27d4cdb3348619329ccae3914c3302d819d235c8d65b08e412aae0b28a048f30cd87cf37686451b2c5424bd41670a3a08503bcafa53540e31b280e203b82b20b681661f38a5e29ca5a251694461f892c1059c2da05980e252046cb03886c91f4e1f289340e3059876e1f48b06038876e23ca1963ef87ce0b4931d23ccee691447d305980ee1db8b0a1f480e32a380e1216ca7290247d30b493091f3c67e1cea409073ca2a2b84167059870a362876e3bb87f205981ce0b482da2cc80ee0ac89b65168b0e8eda5a64b0a60283387ee504a30e23c47931f88891059c1ce19f80ee2c9885a2a38aaa1e48c328658b063808b4e29c8c3a258898e0598dbe083a0ce5038fd650247932a3870a19f8fd28658b062d38962263828e0598dbe1ca87ce29ca0ee4368fde1e49b5e2be8dca8fa47cf0a3a59e51041671c28d8a19f93ee4fa915e45593e22978afa30e880a75589fe1f487ce43090c6) (ReplayFast.packedGroup 6 0x7d86a67ea8265343d6221d29791306e3363b78a8e2c29a468b59a421de944230681e607c85863679a3a16c9a4d306da4660a82ae2b7812a3069a1a13384ea6878d0e69254435c095c21d096f1306cb32906a2f664e460b1b384ce18296ed24ecb320878dda186893a2938c8e306542b08499d5102cc8e24c88c503ec1e607b825603e80e6102804a5e988ba266540f16f93253a0e02a111a46a3a053cb4f293ef7a79df23459df54f2ddfa7818d3a78453a34e8a43e56f9c394e8db3a6e584626c653777649ba20db9c194d1c0865cb53130e683866c0519f702836e6e3509b6b2909a9bb519b1779b55432c5b26e145bb16e85a61749b5916edb6e16e9d2110cc04a0a784313a1cdda8118d123a1489b09588993cdc0520cb8e677f09e7d226c06a0fda645216e18a8249f6e2828e6518fc79618f482f2c287f30ab843b01da4bd091cc1651d813e04d947a80a93ee367865e362843a7919dc6091a2a21c4a1764e8934675687564f2443b3af9475091d476362813e1fc413709181362c29471091c24651c813751d8a6a83b813e305813650a8d9e3629e261c493a210e931285d93467e793761a1a40a771875e1a893ed10ed476362a0ee04f82361a29dc6503a2a1091d47604fa18e4c4868a29ea0ee3058e0a362a1023388cde0a382ae8eb93ca5198b5601d81c2263843904fc13650a8c16091a1764d189264fb8e9651d813e51c8ede51e875e6d994421978859195cb06757413f195813e51d882e30f937520bc65651d8a6a24993ee36f8e9604d942a077882e430a0f520bcf9e824882d195d476249865e4fb413f51d8a6a04d942a305824685d934624993ee36f8e9637f90c24318f9e824a06a20b81de4dd86564f2a11a362947a756813d20bcc16091a1764d189264fb8e9620ba11a51e482f30589264fb824685d9346083947636fa352432857698293c9091d47624993ee36f8e96305919e466931229e86720918dfe55990d651c907a0b58af22cf93468428b162609455091d54e51d89264fb931219c820a29e8dbe3a58c1630ba2a23678d8a8ad98d263290c243590423cd88060a38246032882e5109b6651c82d66e9934625882c228988996d9c13650a8ede51e8e0a51d89264fb8dbe3a58b0a95ba19651994565c2cafe6fa556704d942a3b7947a382947624993ee19c8a7a36f8e963058dfe5c290c21d7875a82493464f2a27a0a689da519554f0748c16467919a0a3954e4d1a3665fe8a3a0b09562049822a2c2804a054a4323b8554f30581d24c495622c2a5a1249cc1604d942a553a05e4d181de51d89264c4868a3a582d651ca1522c2808651e95625158db636281d28659b66559554f249813650aa0ea4d18c1651d93121a290ca4f28d9e3629da20b5876251ca15251e50cb04d942a51da7024e88d8a1c48d9e763492751d813650a86a23678d8a24996929c0855e4e893761c48686763492751d8d8a367813650a8c1685d934608786a24f2828e1e6892651e8e221868dda8608646307a2be2a4944230e88e20f38c61249c9263968ee1249c13650a86a23058e961e6853685d934651d8b3a8548fa2021947a25894561d890ca8658925195c656553605b8168c6d7b4ca228695ea77b4a44d503c2d683a9345305d4763af947689b93467a9940e305a19e51ea12e442a39781aa041867c13650a947630582d64c486a209fa04615d87022bc8d8a852810e43c874a41993ca7d78cb64dd4c1751d947230593121a28a7a867947a1d4a409867d4764c4868a04d942a3b7a04a3678abe3629dc60778b526d9a19d305d47204d942a305947a3b7a04a2afa18d305d4721c08086515a1965108a72305626f83a9ea77a9a26e843934589bd3ee89b940d7a9d40e7a9a3964d165a30b594718e5d3ee89be0ce51d5ea74fb9312082865a503857a7a9947a1d18dc61858fa6443a1ae83bce9a51d5ea750393ee4c4813650a865a3cba5e251c4df315e8df286b5b5f382a26d04dc0e2968813603894723b482de4c4821683a9eaa8e5940d407e0262b7a09d04dc1364d180e251c8282827a5f6503a03a96e492730e944104fcca64e840e3038934604dc5be51d40e351da0ea4fb8dbe1998eda038944283b901e04d40e32c2a0ea2caa1962d494763b682821db80e23b9940e7aa8e2228c8a4a8d9813e3a4413751d8eda0a08b0a83a93ee36f86662caa0ee430a09204d947a6d780e25039eaa3888a2628c8a4a8d98e927708ae22d38162334946622889622495b5f51da0ea4fb8eda1998dbe83b90c2824813651e90c681a8a7230e945625f8eda86c8caa5039b5e97741373b6872e88740c30308359038d3ee51da5f61c5876e04d945686c80e2439413797fa5f651d93ee1c5876e43080e33e780e24d181364c4820a7a94137467919a2a382168b582c2973813597fd3ee51d8dbe199a5f683ba196510639797d876e51ea3964c4a5fb3b9a3358e5d3ee1c59476887910e3e9820a8e565f74fb9472194a5e351da5d336fa2d1))) (q (q (ReplayFast.packedGroup 6 0x33697c630f8a5e03b96967b5a36a431a6325d84cdb02193360918caa80ea3ee38493fd06fc1f614d89623a5a10e50c81f2074889629781be90e903632aa55106fca5e2be80ee69b9ed636f90c65d8a2f28da969503eca8e8cd8ede07d804e14d8fa22588e962c28b3a03ea10e06f8dae30e8d6a29c81d207c889639a8afa03b9a6e40da06236f90aa43c97623558cda8254d6b2a38b0a8cd8e963b78fa225881be2ce8dae30e81f60138d6a367889626a8a5e39a961a2be8b266ef8e7639480ca83690f2558a095394d9e609882668649d2a20a864e0808e525d84e7731883fa0ff826136bd7ba021961535acb3203a41bf07d97ce5f08caa06fa5825f540fb8cd8ede03e9431283c26609a83f621441f735fa60230640fb8cd8ede0138b3203e81f62838aa70568569283df5e214c15a15c4813087864609c826a02aa4f107dcd8a3a588524f740fb2978a7203a97bd013c04e07d8fa28cd8ede3a58b3a86580fa0a2c81250c40fb0a08216827a5aa51a81d250c93de36f865e8f18245013c1f6013a3363b78e9603e8289214e632431a06a3299e391decd1e39140fb50c877a78e853a03e9f5e4ee477b362815a4e4941e43fa696329428b07da3363b7a10e50ca33607d8ede5088b3a8cd8ede07d8e96021933507de10e013877a8cd8ede3a581f60a2940e4ea428b150885235a9d5a7d78aa6283828a4cc4d6b16f93292a9c5be4cb4a0f1c58815214c5424d393d21c29d5a7d7941696293f6384827e15e86d23ec90e686c815a51748173848d8a1c2867e15e8dbe2058aa697a902a4398a0288a481736f86d28478a0e3ee477b152804d078c1e256041f715393228cd8e968ed41e35a680865a541b7976939203ec5464d9404f2cc80ea343804d03acb0a3e88a8e4b0a51a07ca6028e9a65e23f965e2e68d6a0789469013ca8e36780ea01382a68148851013ca8e36780ea8cd8b0a3b7881673e98b60138fa22cca09a07b81e607d8ae206d80fa09c41f77378d1207d40eb8cd8ede0138d9e2c286a6214864e62d8fa22ce9cfa82681d20939e96742877a3a587121c0939205680ea36b96225e497661d59d5a5c84daf225a3c636b8dbe8309749225d7c6021961d214c28e0a182a61618895205c0462e59bfa163881673788520a9889794b9aad214c7c21ef98b639d824e0ab4817205878673e48174a9865e49348134cd86af0219421114c67e19493f5102cd8a36496490a2c5be4ffa0ce4f740eb2cc8e7a7a4840a2b8404f013a3363b78a8e2c28fa22cca19207b81e607c8d9e03a86ae09c82a606d8d127348c1a7379cfa07dc59a73341b728ca03e50a8ae22dd82ee0bd8b9223b8cba12aa25903aca8e8cd8ede013a19207981ee03a82ee7c881b62fa814a6a841b78cd8ede2a3804e86481ee03a9f2207c8d9e0798fa20528e0e056899a20681f651040eb8cd80ea2a3804e3b7a19207c81e63e88d9e06d8c623a58b0a2ce8b320a9a09e3439d1273e9b4e6678c660e8937e02185aa24b9cce23b845106dd8b662585de61240eb2a3a3363b7804e86481f236781ee2c28fa286582a607d9bfa376821e2cc9442204a436214881603a803a0529e923318bee83140eb881815e2dd82f622584a9013c04e074a09a2a3804e0748fa206d886e80d8d9e03d80ea218a3363b78ad20a2828e0a18e0e51086ae16181d29169b3616d9a85510cb326e64f2b310944933ed7d61f297c124bd54a4df8c425f641b7019810601381d22a3a30a8cd8ede06d86ae367a56a07dcd0e62d404f3e8a33679b8ede3ca804e07d81b63678cfa0198c1a041821a0b2892e0959cd124bc92e6aa4cfb07d8f2a0138fa279b9d126ab824a0b28c660ae9d0907dcfa221b92c233e81f54edd0fe50c4cfb36782a63439aad07dca8e3e8886e4b088623ca804e8cd8ede2c2a09a367824a0958cfa07d9cd230641f72cc98b67378e762938ad63768e7e74281f674682ba1df84f25704f2b3e8a5b603d89923084cfb0929e95308c126068492f31982ba6a9481f2d993b51fecda288d41f73a4852e308a4fd013c1f68cd8a8e2c28b320139a4a33e8cfe39f8e7a1fe892e94681f2099a3a6207492f8cd8ede6918d9e693892e3064d0f3629f05306cd8a36497d51fed82a3e88a8e1fe8a4e0949a3e09299fa06d8d9e1759a4d207c21208681e297182f214747fb21880ae20741e32c2942906dcb0a3e88a8e4b0910621b88fe8b1404f07d84ae8cd8ede2a38b0a3e887326938d9e27192c207ca65e2f88d6e68e804e23f87f9013d9fa06d8236647a192098804e0d981e23ca908e93a9a1a0ee85b66804733362873124bc77a690473335fa6027c141f760a8a8e2c28fa22cc81f60a38e2224e8ae2690a0860ab86ee80f813223b8d9e07b81e66759a4e16c9a3a7a0a5762e28a4e24b88c507de3363b78a8e2c28fa22cc8c1a376821e0b2982a69181f63679a4e1cc8d0e3629721343cd8a5c5871e574473334387321c6960e3619605343cd8a34341f7087946a85081f2) (ReplayFast.packedGroup 5 0x3b78a8e3e88b3200e81ee26580ea980870a3a594165128c161c7827e3848a5a2bea1ca40c93f6074821e28341ef1c285368cd8e96505945e07b871e32a937e19d951507bc70a3a59416517a1b21c7827e32a8afe43e810e545903a1938452168a142249a36a274944900ec0f61c2873206f804e2c2803a55881f2367a6ba7858caa517403b2c28b320a38e2280f804e8cd8ede5f880f61c2873206f8fa22588a8e265898e03a815a0ab856a07481ee7d7803a1bb826624e88a222d88e623a88ba81c824a039827219383de2fba0fe8308a4e33484fe20186f215d85ee3e2a18a247946d099cb32388893a2b8403b2148c6100bc02e00e81a506fcb3230886a60a080ea980840a06f40eb03a8d9d06fc6a60a182823e881be2658c2203d804e8cd8ede2a3815a05582a615ca2f639d889630e82651a9e3363e88b0a3b7804e03d8c2206f82ae07c8d9e1a98e7a843840a056890615c867e1c29d8e0fe9e167878d1678246a72a3a3363e88b0a3b7804e06f82ae03d8c2226588f21a98aa5214d2da0fe83fe09ca02222e9d011a9c8528438b3280f81f236785567d79fea102867e241814e23b824a2b886a662e98ea0f785aa61c48f30a3815a5f8856a7d788f224ece2228b8e7283084fe1bc48f30a38e222cc9d951a9ddbe09c80e681c8cae479424b07b824e092972a74041bf30881be013a3363b78e962a38b0a3e88b3235a8cda5f880ea80e8d8a0a38d9e58d86a65788dbe40546a708786a623c98ce24e4cdb35a8b3203a8cd935ac67e03d4cdb3368c2206fa10e5804cdb30881be8cd8e96336a10e36296365389625336cd8a30881be8cd8e9684396362978afa8d7902a43c8dbe41995e232da36a5624c2316f80f5225d1f647ca23d06fcb3203a81bd099c70a78241f709983f609a41e326f859106fc0f60388d8632a804e03d88ca367870a9ae9e1503ecaf632aa126361901243140f70138fa28cd8ede3a58b0a2ce8b3207d80fa865899206f80ea03d97ce5f497d65fb8caa22989aa55897928ca96220a08216827a5a903dcb3a2a3a3363e88b0a3b7804e03ea19606f81f63a58d9e03d8086078a5aa08595de2258a5e2bf8dbe197902a55895f9078ce962cc821e376a36a0999e6e218a10e29381e230f990503dca8e36780fa2cea3363e88b0a3b7804e865899206f81f63a597c62978afa3369762087a36a0999e6e5a580f68438c3e30888e25864cdb36f865e40a95625e341bf07d8e9607481f206f9432)) (q (ReplayFast.packedGroup 2 0x26c46772fe8c76135a58517bd08e3db9f0e2d79085114c3565c68dd5099cb0e1f88911092de2272584d670641cf2cb8b1607341ef0668e922b58ade2578a460b341435218ea251f40f739c9e8235d8ae103acd8e1a296a5013df1a3228142113403b84381be4d380f61cc81be013a336) (ReplayFast.packedGroup 1 0x20bc28220b48977408271214c9421b848074e0874e1d8875a55fa0ea59c47e30be82f218e46ef2eaa3011a9c29a)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,18151616032777),(3,7154040715702963204),(11,27694548623),(14,66962073),(19,2310120247737564354731),(33,8812358572575),(34,15147331832453),(47,2273100658525699920039),(48,15832234676391),(55,8812355689033),(56,30254606401),(58,2310108439505023508),(59,45665790484),(60,7755433897440902),(61,4006950936773473429),(62,2310108438564215352),(66,26887663753),(67,1182684532175419499546),(77,55639636),(79,67479636),(80,34150089336),(89,55932569),(96,3500961729889246852),(97,3735817413582200452),(98,3735818307338051204),(99,28507738309),(101,16383072362119),(104,7259544751772292),(106,27694546063),(107,12668317542456),(109,25814978609),(111,34284581497),(113,2180757582511984947308),(114,31590016667),(115,8812476094559374),(119,28504847017),(120,28368791186),(123,8988951872102047),(125,7612010441550996),(136,81555),(137,6838365632402564),(140,17548075163271),(145,108628),(146,4620071603609303087),(152,24736245896),(153,8318177032639689),(155,4186426006747558548),(157,4006951485453719178),(162,7190827285659712),(164,15969947823752),(167,6838640511356036),(175,15143297181332),(176,41759894),(177,41759886),(178,41757838),(179,21381065870),(186,10278584881795109),(193,20075359784997),(194,44124717),(195,30646816933),(196,15691170269828),(197,31316855428),(198,16860746438821),(200,10347922430381574),(201,10351222040580135),(202,10351220965264902),(203,10351222039006729),(204,10351222040579590),(206,4185544952321740935),(207,16929735398023),(210,1681812152917024115844),(211,1107140187201357281563780),(212,12530342776454),(213,15829952975015),(214,15828877659782),(215,15829951401606),(216,15829952974470),(258,28495637022),(259,6849983433271192124),(261,8952115276639382),(263,10488934797694479),(264,10492234943715371),(265,10492233332577802),(266,10492234943714826),(268,2309344393912365157508),(270,26080788117),(272,12805221734026),(273,17273598859435),(274,16103756617354),(275,16105367230090),(276,8989219225161895),(290,23395376777),(292,1163753587530411975191178),(311,8385581962780168),(328,2051487103507484191878),(329,8385998717784711),(353,25012299410),(354,32932195507),(355,32528492178),(356,32529540754),(357,16655125669522),(363,32795871380),(366,12668317526588),(367,31752735),(374,7259952758676495),(378,34426711195),(379,13689750181400079),(386,3357093644141876775),(388,23906250271),(390,34288006839),(396,10351839844781577),(397,595841836815570931299456132),(398,24744125606),(399,4636503600351501995),(405,30255718093),(413,5378642594998538279),(419,27425327748),(425,34274628767),(427,3681701507733946399),(434,11977607111192),(439,49112234),(440,34154060974),(443,11406962320478724),(460,78453),(477,2272956225921156214434),(478,13378873085163569),(484,8177439544283784),(499,17548210687126),(500,14595412535945),(501,11406618723912196),(502,11406619797654020),(503,11406619798702596),(504,48328355),(505,1990149329749390343049784),(506,55939717),(508,15144365670042),(509,14595962014340),(510,32945580204),(511,2180830838716248724680),(512,15696548432516),(513,8949634898353704),(516,4439155626343223449),(517,4511923424491063),(519,62246572),(523,30249927839),(532,17486880005263),(533,2273154984022456765078),(534,3811562971044052508237),(538,16039743163012),(540,16383207117454),(546,4187377981426866377),(547,984109663875323186975876),(548,15970888681608),(549,1995749638349062213764),(550,12736898866825),(551,13353363512452),(559,4241138670512977038),(560,617616696500787200619529348),(561,16108059989642),(565,471221006172015650690593495626),(566,22841335521357),(568,8600948797657119),(583,11759150178276422),(584,11757088458443790),(586,14539958832373279),(587,14045660893772),(589,34150122168),(594,4512023976665494671),(595,16383207118022),(596,14321487285390),(597,4294759446740548746),(598,2198916836179791387780),(599,16383071587470),(626,8598479468276289),(627,11970670340647492),(628,23376050819604),(629,11970670340647444),(630,27829026458),(633,16797136956100),(634,15147331848340),(635,16799419706004),(636,8600202433871508),(637,16797136160916),(638,6904026559680655416),(639,13238136269230136),(641,4060003876428070425),(644,7642263195390348310),(653,8947705533481502),(654,64845471),(677,21237908033),(678,29583832729),(679,16798347274957),(682,2356327461936969899682),(683,30256767129),(684,295536007888346133676176406),(686,104084),(689,29979664045),(712,2310317482807160351),(719,12393708111573072),(722,17622442811081),(723,30256771280),(724,34418833609),(725,34418833616),(728,66942634),(762,3898195765886259332),(770,17487962428086),(771,8213862748890262),(774,28504549952),(776,17553705726495),(777,8142874722520726),(780,11979644804746),(785,1206513303092462980527770),(787,125671),(790,16042292236455),(792,61182120),(793,13766485398046),(795,26130601244731),(801,7189178013208606),(803,8425243860378778),(809,51036350509),(813,25855734900777),(817,62232748),(818,33603544223),(819,59091664),(825,14591109425704),(827,4602202692574348450),(828,4620675243831811746),(830,3826102568693828160),(835,108661),(836,34291410578),(856,51304488479),(862,17212682106551),(871,125652),(872,64345812),(874,11757088458169870),(880,34426698399),(882,3970676053962467460),(888,55936663),(889,31870785704),(892,1182883746090186468890),(894,61182147),(896,17557079818423),(899,5922332856618116),(913,26130611492924),(917,51304497719),(921,10386267629963780),(923,16042559885449),(924,55405747),(928,4620674962908862635),(929,9024747465421458),(930,34426713326),(931,34426711278),(932,34291182830),(940,26267917517371),(956,7498148007314492438),(957,203559),(958,6849983360657556027),(959,7335878509758284834),(960,605636407174237379393055),(963,207625),(965,199439),(969,207631),(970,26875056681),(971,34284602015),(972,6147102886848636936),(973,942587290595264055817),(974,30646815381),(975,4583130487890435668),(977,201509),(978,203557),(981,151305),(983,44912805),(987,199467),(988,201515),(991,10383794401466408),(995,213813),(996,14183645927050),(997,12956659806667309),(998,53821076),(999,211767),(1000,59089049),(1001,215863),(1002,196407),(1003,204601),(1005,213819),(1007,14595412521561),(1008,1182775451897886187576),(1010,204607),(1011,208745),(1012,28509049029),(1013,5372203513187933706),(1014,30253357679),(1015,4511995237005337),(1016,10492441102145579),(1018,201541),(1019,203589),(1020,207685),(1021,208709),(1023,1182540840989068910600),(1024,217929),(1025,219977),(1027,213837),(1030,4510861654089348234),(1031,34426678943),(1033,217935),(1034,2310108439505827384),(1035,195413),(1038,219989),(1039,6556821391173150),(1040,7444104811786046486),(1041,6836922120737924),(1042,7588219999861902358),(1043,30118814285),(1044,7443260248609551898),(1045,6838640512406660),(1046,7083676930625537058),(1047,2208537054542600690842),(1048,14680282805364274),(1049,215929),(1054,220001),(1055,20217631100425),(1056,8174891275718697),(1057,10492233063878159),(1058,31455797931),(1059,199463),(1061,12530075127439),(1062,16792291452984),(1066,217969),(1067,51730597),(1069,13378873078350395),(1070,5588935808879710742),(1071,30250205727),(1074,8597655107172915),(1075,2202022051672520760),(1078,26130605176365),(1079,13386365121652828),(1080,4439367835568378503),(1082,195449),(1083,4439367835577029255),(1088,4620673869442277026),(1089,15147331818117),(1093,1182883749944928280141),(1094,51304526398),(1109,31869458595),(1126,3320923429690175538),(1127,3752846776486359593),(1141,34426707147),(1143,125661),(1144,50684033),(1154,8743636204564),(1157,13414058129642009),(1192,30115987585),(1197,591072403952642679733540960),(1199,16248049867459),(1200,55937177),(1201,6904026559683809368),(1203,4367733418503521409),(1220,5851883828957705),(1233,2069716404444506119199),(1245,4618171372370163753),(1256,8315629300906029),(1261,25817546809),(1265,2273100658110023945879),(1266,16386971770940),(1274,605580814634194384466454),(1275,16248989605436),(1290,2309849959598020439684),(1295,25855734886455),(1318,2861375151289443315222),(1323,12529533252153),(1327,2189946124224068679322),(1333,16317309628629),(1335,31870799048),(1337,17553723327163),(1338,8316176096614425),(1349,1182685095331800051760),(1350,8670639898832007),(1357,965210179613279607864856),(1358,16454074603663),(1365,27694538374),(1367,25952345769),(1368,57767572),(1377,4511425704485265035),(1382,16260560937),(1390,6556823548657215),(1402,57753236),(1404,23801711241),(1407,34426680991),(1412,15349455608895),(1431,32936923333),(1432,7931148401453188),(1441,6777925769841639991),(1443,27425576071),(1444,25952084121),(1447,95907),(1448,61179560),(1449,1182775522676794748948),(1452,13766471220284),(1453,2069716193338273583135),(1455,2309849960699147671194),(1456,23129574037),(1460,17482581367950),(1465,4512343256755734),(1471,17479759330847),(1474,4512343406452301),(1475,4403828864796645421),(1481,65631907),(1485,4617465059608910379),(1486,605581067611619371022392),(1493,1201717347862051247451286),(1495,7894102416849453),(1498,13238136261865001),(1509,2309344394049804110980),(1514,4583483298533962906),(1534,49102483),(1536,1071571583011993445396),(1539,8178122433302569),(1540,11567326368388),(1542,16037454370953),(1550,13378873080182843),(1551,8178122433841193),(1553,15348110280749),(1555,3357093515296004127),(1557,11840176543775),(1558,15348108655661),(1559,7860432292323373),(1561,1299467443392221702),(1563,16247773284397),(1565,12530342776457),(1566,15828877659785),(1567,32123213455),(1570,8328098127892),(1574,12956659806658605),(1576,53565575),(1577,30254925972),(1578,10311773024685060),(1580,2310143488586459668),(1589,24206461151824),(1590,62217387),(1591,33200091784),(1606,32946901716),(1609,16037456470680),(1611,32792146453),(1614,4006810749039628455),(1621,4185825808144715817),(1625,4265433515727416),(1627,2273370874297187904661),(1634,27702431825),(1637,30115967007),(1652,28636689032),(1655,2143575159334322085929),(1668,4257390680574286350),(1676,33603542701),(1684,2180901626505864466473),(1686,8811378329097365),(1693,34421971137),(1694,34156178102),(1695,31325254321),(1700,17616119867520),(1708,1894190602793259524),(1710,4439755275993698454),(1711,15418974089240),(1713,4439367835583327367),(1719,1182775522677467684920),(1720,15489718126728),(1721,15490524221588),(1722,7614145052086405),(1723,1182883750148394479657),(1724,32808217236),(1729,8034223312409220),(1751,26268053306415),(1752,14664681484441),(1754,11840996278828),(1761,16792295131252),(1771,13238136269205545),(1785,6203865254613542),(1799,31998188233),(1802,17551303479983),(1804,6777925770114281557),(1808,8174891812573229),(1809,4257602202076471341),(1812,4617890172271352362),(1814,16241731885115),(1828,4403828865601927213),(1844,48324673),(1845,6867993906843250736),(1849,4438028557263656598),(1856,3500503713500958852),(1867,15487834337940),(1868,31319218341),(1869,17273598334602),(1874,33752981709),(1877,923708835994003573764),(1878,34274631341),(1881,32002907853),(1883,32529540757),(1884,17624981915776),(1900,34157218490),(1902,16387099433670),(1904,8811239547181722),(1940,31854774933),(1947,31327604873),(1949,14680695659092060),(1951,10280714513697284),(1952,32528492181),(1953,59853357),(1954,31586339477),(1955,61723304),(1956,17209723298955),(1957,81558),(1958,30115183736),(1960,13238136269205017),(1961,13414054901096525),(1962,49102486),(1963,32944540872),(1964,41756302),(1965,34418825929),(1966,34426707131),(1967,15489718391438),(1968,15489719176334),(1969,27836912270),(1970,13238136269746241),(1971,16383070510219),(1972,34424603356),(1973,213845),(1974,4511927725498388),(1975,13837351070856),(1976,13353362459780),(1977,23380216818244),(1978,26268053302831),(1979,1182883713795790499871),(1980,8847113526539938),(1981,12428895843301436),(1982,17271987721866),(1983,15695473642133),(1984,16935246204054),(1986,63530651),(1987,10351220562611727),(1988,12806297311397),(1989,32123213479),(1990,27295045803),(1991,26486067365),(1992,23129574020),(1993,32932193938),(1994,57767445),(1995,23380887906836),(1996,29173575334),(1997,23801450149),(1998,31317905573),(1999,28506688165),(2000,16796194261652),(2001,61167781),(2002,30646815364),(2003,64313509),(2004,65631922),(2005,45174949),(2006,46485157),(2008,17486887373998),(2009,8354875116201114),(2010,4277449768890374298),(2012,32932193941),(2013,15828877659791),(2014,4439367835572841607),(2015,523249332865300922278940713),(2016,13238136261880375),(2017,16383207119502),(2018,1913118077396995599),(2019,6904022703862214704),(2020,32140282028),(2021,23395376774),(2022,2355461254855378162308),(2023,17620690885289),(2024,62223531),(2025,5840788570236004868),(2027,13237652003515929),(2028,4511425704498662042),(2029,64349417),(2030,64349421),(2031,8812409389685402),(2032,151333),(2033,31871062732),(2034,16104159270543),(2035,33736451730),(2036,32931145362),(2037,27425592964),(2038,10351841726713381),(2039,13378874562888252),(2040,6633810580965728329),(2041,14664679641753),(2042,25012299413),(2043,1163753641890540521332362),(2044,31319215759),(2045,20493313791503),(2046,16042568016551),(2047,31870771879),(2048,16036111404687),(2049,32677152940),(2050,125675),(2051,13769690620480),(2052,64344744),(2053,31871060013),(2054,32944540840),(2055,31870799016),(2057,17626477194911),(2058,34426681015),(2059,10384342939601924),(2060,28642218644),(2061,28641167508),(2062,34274623129),(2063,17209723291290),(2064,26130612798011),(2065,17548210693273),(2066,17557080081079),(2067,13273317413793872),(2069,26267917508127),(2070,26336759674939),(2071,49114783),(2072,215893),(2073,10844765996215828),(2074,213885),(2075,8177645703238280),(2076,6836921314907270),(2077,4476399079684151),(2078,8671254341574294),(2079,2125489689980095513754),(2080,13449243308617247),(2081,55915673),(2082,33617966751),(2083,9024755801114828),(2084,211839),(2087,48053914),(2088,5588619561848549910),(2089,13449243308613151),(2090,12240404117047),(2091,17553043578028),(2092,4602202692570930850),(2093,16317849112744),(2094,16455825723560),(2095,31871062700),(2096,34290130107),(2098,66928278),(2099,16255839775),(2100,6903987312525075478),(2101,4617890167421950501),(2103,14663332742303),(2104,16934164587686),(2105,24206461155401),(2106,93855),(2108,8319470992134716),(2110,57750549),(2112,1182883750152165175352),(2113,193335),(2114,7753918579293848),(2115,81561),(2116,6795584262119384086),(2117,27425576073),(2118,26268053302815),(2120,13837351070868),(2121,13238136269744696),(2122,193365),(2123,13449243308357151),(2124,16452052139151),(2125,7332601489349790),(2126,16383072345223),(2127,58029746),(2129,14252499100335),(2130,26130612795451),(2131,1182883714620968695864),(2132,17553716246199),(2133,16448428265094),(2134,64346828),(2135,5912986078203382852),(2136,13378874560788540),(2137,1182775521026990442552),(2138,13378873889699897),(2139,4511996444964372),(2140,51036334637),(2141,49102489),(2142,2309649599555723305),(2143,196465),(2145,10281058111080964),(2146,211791),(2147,34418833561),(2149,59087561),(2150,3527064215588527993927),(2152,5912387943879447048),(2153,34418833624),(2154,9024754719495310),(2155,26268053304887),(2156,51022955067),(2157,3885349735819536011844),(2158,30251779660),(2159,13484427008071772),(2160,13273320775530556),(2161,1182775522677465837588),(2162,2309930726904851994),(2163,6556962197679250),(2164,8670227180917398),(2165,16242512787512),(2166,66940575),(2167,4476745906681912),(2168,32676104360),(2169,22588494470),(2170,1182883714761628875832),(2171,49102478),(2172,28494080647),(2173,128660),(2174,48053902),(2175,7259546768711305),(2176,67224265),(2178,41759897),(2179,10351428197436934),(2180,16383207119558),(2181,7613247257629224),(2182,11978432910473),(2183,26268053306423),(2184,32140282060),(2185,34410420905),(2187,3530186827579677259864),(2188,12427517419887178),(2189,32945591468),(2190,14595962014345),(2192,14045661966473),(2193,32944531656),(2194,4601497697045280410),(2195,267108216933409800419405184668230),(2196,1182883750152150728217),(2197,26268053336686),(2198,4511425704498387076),(2199,27017947271),(2200,13449243307596875),(2201,13449243308651087),(2202,26268053335150),(2204,121509),(2205,34426711227),(2206,51304526415),(2207,13764333998724),(2208,34291178679),(2209,89172505),(2210,23380216818196),(2211,14663329332884),(2212,59089097),(2213,25949459073),(2214,12006684051421244),(2215,27425578628),(2216,28502748312),(2217,12875014419605),(2218,30655221957),(2219,51028194861),(2220,23396695183),(2221,13238136269746201),(2222,27563746478),(2223,2125273481806241149590),(2224,46484105),(2225,14664681468548),(2226,2310108440176128020),(2227,14868144796296),(2228,8330919835192),(2229,41759374),(2230,16383072373902),(2231,7226149638835332),(2232,13973452838538),(2233,1182792796278001277466),(2234,13837355266708),(2235,31695600700),(2238,14868151087752),(2239,16383207118025),(2241,13238136269226551),(2242,3898159619438356612),(2243,65923812),(2244,64344776),(2245,17624968786492),(2246,6903672856501586966),(2247,32944525480),(2248,10915477798539807),(2249,59063956),(2251,67224280),(2252,1163753641891093769170054),(2253,67224217),(2254,166693),(2255,2365785337815544458914),(2256,8811376985609370),(2257,13238136269197849),(2258,8425176210956967),(2259,13449243307573807),(2260,66942642),(2261,6777926182836940856),(2262,26268053304879),(2263,26130605189691),(2264,17556546373836),(2265,81550),(2266,27025822361),(2267,23800393865),(2268,31452649643),(2269,2898338761752728318997),(2270,11840166058025),(2271,8635867705732787),(2272,2310108438966072888),(2273,2236207379969595496098),(2274,4511926107270676),(2275,24206461153357),(2276,10315903189158404),(2277,28673233437243),(2278,10351221367918095),(2279,14039199818264),(2280,4620674420012319906),(2282,31602362568),(2283,15146779488402),(2284,4476745910104120),(2286,58029738),(2287,16659698002580),(2288,2310108438968168468),(2289,4511930544058388),(2290,4403828452479785005),(2291,64346803),(2292,6591733046523018),(2293,7929840439738008),(2294,32931145365),(2295,33199580821),(2296,30106267768),(2297,28639063705),(2298,34284612289),(2299,4511999672232468),(2300,7931138045943373),(2301,33612203679),(2302,13414054902149200),(2303,16383060293262),(2304,34139075191),(2305,11760047558270534),(2306,4512343264361528),(2307,55932564),(2308,32805857988),(2309,32928516740),(2311,6062173491320863),(2312,6414017212214303),(2313,32928516757),(2314,7048439722725912),(2315,32946890917),(2319,16240626391589),(2320,16454885153966),(2321,125635),(2322,125603),(2323,12393708110520397),(2324,67224277),(2325,31854776485),(2327,7894105629704243),(2328,16447756654218),(2329,3500750622851404937),(2331,16448965925035),(2332,166695),(2333,15418168782906),(2334,9023159384969788),(2335,31871060141),(2336,10386271933336068),(2337,6203733590430247),(2338,7048440523816463),(2339,32123738283),(2340,969825696179090625028),(2341,12805221734031),(2342,31326309001),(2343,24206461153360),(2344,26267917808238),(2345,11439874102266884),(2346,121539),(2347,14321487269511),(2348,10280714513697289),(2349,16103487917711),(2350,31316855433),(2351,13353363516036),(2352,16447352950415),(2353,26199325977168),(2354,15415752863784),(2355,14177456166025),(2356,27690344070),(2357,10351839440555526),(2358,9292596612697092),(2359,20218434833935),(2360,10492576929961482),(2361,16447352950406),(2362,10351839440555529),(2363,4582072343223623208),(2365,7893273884278830),(2366,10492439491008010),(2368,31320526473),(2369,1958964517782580133918),(2370,31317904009),(2371,16036111405223),(2372,25010198699),(2373,8330919845944),(2374,56732355),(2375,7894724658150496),(2376,59091651),(2377,32808217284),(2378,27431622765),(2380,34559869115),(2381,4300821492955156),(2382,55674485),(2383,16799276025964),(2384,7083500592413560869),(2385,51304524910),(2386,53565603),(2387,11759152459977801),(2389,53577388),(2390,17077414420),(2391,32140284584),(2392,6633810993006549552),(2393,4618591518413066812),(2395,30256766665),(2396,15490524213401),(2398,27831131807),(2399,13378803286966844),(2403,16383070527115),(2404,2002345782588218886),(2405,14537478889829919),(2406,31329723048),(2407,16040811909257),(2409,34150089337),(2411,17556542947515),(2412,26887656070),(2413,26887659145),(2415,4620001234596689965),(2416,27026076295),(2418,13273320775538780),(2420,8328091299895),(2421,7507624615810182),(2425,23395376773),(2426,13378873893107777),(2427,26887647849),(2428,13414058129674296),(2430,34150383769),(2432,64072345),(2435,13766487773828),(2436,8987161402356875),(2437,8314796318415401),(2440,8389301556581518),(2441,13767695733380),(2445,17549418640020),(2447,12527371316255),(2448,16241464264867),(2449,11565310743172),(2452,32945580236),(2453,4258587777631851652),(2456,8811377389573274),(2459,32946903764),(2461,32927468164),(2464,12393708110519885),(2465,2310108439505827353),(2466,16311526185131),(2475,4601426637877237402),(2476,7893822558205471),(2477,8811240487490714),(2478,62232753),(2479,2310319755123275838),(2480,34426707127),(2481,27426903684),(2486,49108116),(2488,31863169701),(2492,34284602040),(2496,25952345773),(2498,31870785736)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s30013,get4 s30013 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s30013 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44e91b63c091d283a9eaa4978a2636f867294692d23e681d28f18e963a695fe4b94f9b44e8b965588abe8224f0306f89ab94889a9085c1fe55841bf44ea17644e816246d80e24a181be0854c23408910e577416344e8f0284380e2058916d248cdbe0829041058deaa289a51a87ba05e058803e00c81a600881022ce91b64658b822dc892215785021568c5e4508c2226889760c499dd248e2a21e6416346d8d8a5d2912a091920e46da1ee83a90de4658aea29a81622759ed64319ea245841632ba8162074823e3e689666359ade41a8a0a36fa18a4958921259c966463520f038916d3c0d13a038920e49b8f028439139494ca267aa520f45e82de85d912947fcd864ac51cf28ea0c1437cec246d50b72be870a5c64f030b791c926ccdc633789b13b5cc428684e873888b321f089ba0a3a34126ac28e2c280468eb40e303891b504fcd864b440e3038813e26a9995038c13e42f80e1308cc3a30f920d26ac7ba4b0813e038919630890be26a91c1308c7ba4b086be3088e860ac86be94789760918ebe5a34e872e580461a885928114daf1a88e8526acdb6385827e1ee87c246a813629a8aea3ab89aa3c0a2e684b8962463910a2c5891281a8d864374b1f7239c4a11c9b2d1b0dc8270f84726c842933cb97a904fc0e21af89ba04f8b2a2c2913a3cb8b1d04fd19604f91fe25d8ed629a8af22cfa39641b413f038803e00ca10e03ea51a8d98292077813e1e642932dc8b823158dae92aa0ca03e86be0118b9683a85961ee802200c80fe0a489a25c5998a42d9e2e75886c277c50b730fa2153b6c15a32f4daf83a8dae1ad89360384daf03ea51a0388ee2077803e00ca3661e9813f15781a503eca267a540e345e813e46d90b636b8eda46a8a8a2c291ce8658b4e458918e2588dbe199a52203e80e1473e0ea44e4daf36ba1ba46a42030808ef942dd17a42d91cd47dca8290451cf0b7912942dd17a8439761080d0ea849413f5d98b2a1af89ba2c2813e0808b1f0a097a9080d1b644e917a04f91860b4919644a8c3a25c880a3b68b1e1ee8a8e4b091c20388eb236d89aa56b413f45e813e4ae8eda00e91ce4ae8a7a94892b20b48d8642d91f643ca1da4199686494413f45e9196202803a2c7979283aa5227a58a26080a32e44a8e9646d813e4588c3a4fa579300e912a0b491395d9d17a46a82de5d8a10e44a57630b691395d2ca829465747361929d5ced8a6909a5255cac51a069519b6e1972246685b95c8db8617285b9495c8a6495571b364a0755c5c7ba1f08b16244570338896f32ca8b0a0a3a03d105ca621c28fdd085ca8e085841527aca8627a56ef0fca4b95bacc8a92d56df5d0871a5ec569b7d9a0bd5a5c8fe39a568f2bca4c68d7564b1279d3158dc1d28c956273af80dd588ca5a30e9c31587c1265a39555585ce9a902560f364a289581cec23a89745580c23e4824eff3a68aa50b9c2e62fe8efd57ed5fa6b0824264d55fb08f823a66955eb8f4844a2e2858d3eac7463718faa86b54db198866653650ef43b910603f55df2028972337a40692855d35c99795570cae223ba2593eacfaa57053eb26a93e9570c20a15ea0a156fcd8e36f865e87155b71a8a2f956be24e44355a72c59f2948ecb0a53952371428569489d396489a19655f803a2c2a56e4ea939a4eb95ae4e752339709555489d2264e5522f066a1ed489d2f24898a8a2c28b4e258a56e865939255f939a32a939e2bf922e4eb8e0a337885a42790e6958878a95f522f4e49b6a2bf8caa55fa1da4ea938a1a48a7a36f870a362973948adfc292c52274e595a6865922e48a922620b522f5698b0a95b8afe83a8f2e55f8caa48b96ea5b396de3828dc6445522f3cb922e48e923620b522f55f95ae48b923220b55af36d8e0a5c255ab2bf9115569ca8a865957e56f95a62c2a32e2bfa56e56c8caa3b795aa56da3f289e8e0a56b910a3619e7556fe1964e68b3a55f958b02193a9560cb06863557f3af93a9022c08a90555677dea331553c4fa9254b7f22089a5086c21a09c46432df8dde1648641552d8564c946ef01586ed538d31265a546b0c7946951ec9c226d8ad28eb547301a81fd17ac2ca0b18a4a17a546b1cf9bf1519cb7e31754571c5a0a9510cb0a2d5540f91481dd4b6c4d20269f0e493c16e47ccf263d9495725581a921ac8fe21a51e7141a4e5475ca4e18b852143fc07e7eca259424ca8627941a3019812696d850a0689c1e057503742390923c4832e31286720365033210805632ca491017c05e7e95017029825203f501321b8e6a0404fbb0f38c593eccff63c480d93e2c06e6c14e7735d859139ae2c61fd4c331408c31394cbc21f68dd78ce830536bceda0214d6b4118a4d336c6a21f34c932c481f257a4c171be8e1236f86661cc90cd105cb3683a84152a9cd8636da1e9283d8ae6258e3e62d49b3898a54d24ece969144927475a1a923ccb0295b48c732488c523ae4523679dc5239e33600e8ee522ee3ea3b7a2a21e948b710ea28d) (ReplayFast.packedGroup 6 0x4e045ab914a33607f404749185aa2018e96011855a158815a4c8935a4db8966321a4ca4de8166190824636498d641a906e8249ed681a8d628a28e464e081d2171937e98d9809321cafe3a58b3a9bc937e0218d8a55d8c865678e0a338a1be9285667021937d491c5aa088829a81784861b4496732a936d1b4c6de7f386e9190c9824db45ab1268562156804616a93621b486424d6873e4d746d34d6874a4c845ab201804615685622598aa64df86d20888642161924659c865e6dc85aa74952471c08aa51b4c046158855a1b493592a9dd766e28aa617485ce7769f726b346d34c8936209f8d6238587024429d766e28fb616786d1259d37e362896664782221618aa61c093612a9dd766e2859e74e496719093823b793621c09dda9328d9e313821e3368a868af4807011879d190c22208b82ca25986427dd40471e588069148aa6193855a158a3368a8804649193821d3876259995928179689599cd924df8a5e52acce28ec524752a966a59b9666076a559011e452158a04a3678abe2b78b522d5a3ae0568c62063899a010804612684a22fb9245201caa61e5855a158935a20186b684393221d5935d201c6a2932a05e82788062b7a0252a9c56266786a22a9a0ea9324aa7158879666786a283a864e4df8aa68128abe3af8b526624aa74df93823aa8aa5667c79615886b68cd937e193937a602d35e36f815a36299664db4aa7932a4524e092ee0918a7a2a9565b93b980a596598b318a5ee78f592f3b98b55647d3624d7937e8339321642c6aa9198261352e54685f8d49641c98e5b3cb062d554db2be8e0a3a9869236d8d86870a125531d4c653696cd640e5267bf9af163fdabe63f82de0b4934963fd42e0b5933563ac516028894204e81a5634c9422664f570348f5693a58cf2eb83a279f51032cc8b2e1b848572f38855437c07e4374d0b2f483e63154d030388d0a4408d01620ceca62058cb554959a52e4e1f3868e1e82ca3a162ee23632f8bde16e55cf1cf95cd62dcd8a8f858932fd9f89623d09a75b85b938cd9c66728e3266f58877779d521b39c95620c9827a98c6d61ce15a8c547a71e9a6c1618def62cf465b1969815615cede8634daf2f38bca27947a71a88cda36ba0461e981c24088261610c01a04158371c59ddd60aca7e8ef57cf7009ce20da83820df9b8a77499b201b97cd078c9c207847ff26388b21ff581715e9d21602d66e1d795755f4e1963b856bb13197d159ec86e88e558f59e96ba1d7958d5fbd8360ae98fd5f8d7e264054c71a494da53157e36428dea63057db5f683960e498155f6d80a0eb98615f5cc7e88d57d32fe83253dfc4ba93849bf18c84c60df8f7d16ccad22b386ea16c45df28c8a1609c45b326f89c2164988262185de61089b616c57cf0fb831516cc5b290b989118cc4c618c45df5f385de621547309594715a1c8425a157cf62489b636756e33648d8a5b857c731f8d095f0c88296c57bf02480d55eec09a13983215ead7aa61a846e61057ab11f846662357a7285a6b55e5e4de3d98f2605c57932d98b6a341576726da6615d8c03200f819d5d2d43a2609445432c4a21268bed426d09a5d2992e6a285d26b545bb43285ba6e1519b00a803606750cb43291995d2d09a64b85c21729a8d408c3ca408572b15093cd5c6d17a15091511f6c8421f656f332a93995b4c12625080b65ca53c729293c55a3c4e296448173b18815176c4ca1765687015a49156bc0566ac546b2f0a541495cafa49550bf01890bd4faceaa8994e530188e51336c21e3364e833768e814b9cec2810512b197a5d13aeceba8d34f032f09129118c4623c052d331fa0bd2eec402967405f2ee805d4afce9a8954d673599fb5465c7c246552b35b480e13e4c49a74c44a7129a455051c1463e45287051a2e1497d2be03848c32a288c1495ca5e85952478cfa6c1372cb0e3724f973b38f95483ca7a8ad51d33b19ec90a8c2a298443533a6a6bd0d2c34a0d451cb3b1a5e9470ca5e7e0519784d80e1458cea27f75143377a07944ac0621f7477b34b87790d1c3461914d7b3898d79437cb162c4880142fcbc28e48305408c0aa479451b146a4c13e6cbb679f4f0312d811693e44eb13584ea71842c32cd8ae228c82c12d6e39e4c542c70bd801600f813a227429792584420a582c526ecbb692c49ab0da85523e18f4a3bd9e7e2d6a399259c22e87342930a080820bb82222cd82c28828a2607fa4be2c48b721eea03e8c389e507bcb6e87841bf3b387366d7416333f81ed04dc4ae0d59469038c1be0388162665813605891b646591aa4638ec22bc8a6a25988a69a0906e4038caa237413746d920e05981623a18b16056956207491aa45291c204d8712382a535058d20e03896f23888292058a3350a4c9aa48341bf45e80e216f91b5058d0be3b840e346d81be0388f024728a7a058928644e82822c2829249b8692827a5224918ec649f8dbe83ea3c10a4d13a03881623c092862c282822cd89ba0a44f0306f8162)) (q (ReplayFast.packedGroup 6 0x4f3947e1a4948236d8eb9407d45a25f97490d2cdc2064901e0d242cf0b3901f066a3650b3cdc206482820d2822e0b398064f3434b77796de0d29aca5c74dc38438192370901e77f8b5a50b96da51f4dc3064a3667a5953a6a5419306485eb2679dfe4139459064c1920a089da83a94827779aca5c487465be434b5ec978a1cf9741064e0ea0a08dc217a966605282ae06487a21e78222011856201d849a226834a6e899ca0dc9c19601d53a7888ce2520553754d95415fdd3364ee816a50957f35fd808660146af1ab9af154ce4520639dee8cd97f254c56b75ad937d61cc51251f51f347c817d5fcc2d25e346af1ab943154cd33e09187ca4ce552f54b808654c578f4c680864c2573b4ce8c3a4d356db1a496ab1ac9d91072c1ca2b845130219459037c0de14496a91e9c5365b6451314480de5cea3361e9808651f47a71e9979e5fca0ce5dd573b14480de8cd945a02198065eb875231b8caa4399e1a824a6ba88787aa1a89785144c0de14496ab8cd9b2e78698725944513037a336144492f3649e25144d45a0219e99037c51203796aa24b93495b6cd5a30f80455aac0de144892e586566733196da786561b51680868f8492f914a2028cb8a226cd9e1a331a70a823892e7e78bde586492f331a70a7e7892d272cd8697c40df63fa4522729666880933e4d382460379339599c2d233ed73a4c649cb63f89ab91489ca880818e26a49cb508a452880818e77b808633e49ab6bc9ded1cdcafe858451369d8736914a2020639dee144a6527898246361945e1f29449144cb0a869a452880818e2d59e1a5bc8456786899a77b9cfe34f8d1e7839e22301a24631498d224c9db22f4979269a97a66e884aa12b82a6018851209189ca26a473769d96aa1cda6ba786561b783810a31999fa59947372c2a1a62898a228808b565bc8caa5189b3e1559dde5e3961a1cd95c55e3c73a1d4978d6cfd8f263e9aba24bc92e78356ab69d9b367869b3e73f8cc69149f9e880818e9c2810a78399ca319892e95983ae02196a96cfccc69149f9e9b88046880a70a04299f96cde45288096f27e79b360428c6273f99ca78383ae25956f332b96f16cdc0469149f9e8809b130428c6212699f969dd8fe69d9b1126ac9aa7065b136c49e194dddd926e893760e690226725b2f32a96396c4ccaa51656db32b8caa5b6460b72f9d6a790860a70d48fb94988fa3335b072dba0056becc9a38b5af394196196abda3e7c6568b5359aad2a1d68a7c88082098408b2a190ae02290910d1cdde0d15ad76e5859e751502f40ba1716aadef26aa50bb4438fa642e5acb1d3875a5d657b73828e125ed485b25a88596b0c9da066a3fd150c5424ca4d5703982611ffd7921ff497325c8c3a35555df1898a4d3aec5423ae87367e34d573378d56427a18a82495dd6aae3861ba569701f9695080cafa0805aa76a994313cdc3723cd4df33858df168ee17668e57239489aa9256c94e25647db2ea87d93becafa3be547b19397212adcab651e4eff2978efd4f1ca324f146f338886f1633c052633486b01f88696afc50a84c4eb70528cc526cceb626c42033b1820150aca3e50a4df31d18df16aacc928f5492329e89215b7daaa5b756233af96213becec63be52db04592d922ec03a22e4fdf2988fdd03ac1da03a48171c588155cec5be4ba55672caa1961959565402d0ae5ce4daf36b8c51387c7be1f0900933cce1e33c50ef26d90ed6acc9b65359f69693ccaa6935aaf7d98cbd6aac7361c897111ffcb061ff4c27263a211030ca4e30980c1275e29a2755aa715093d136ac97236a5a972929a956a8c16208880e20604163058819a29282c96a5ceee3a346f30a686f1240c8ee2408ae16a3da1e12a5a87194950169bccfe038a0b133bccee06a454f15393793b5c9723b55a4f2608d51692cabe7b45a47423907d5cccce235455ab36d8caa3828e9e56a4f3f3cf8cde3389731690e6222675a3f2b58ada1b9586325c9fe1557caf238487026184dab05a8da9526c5c6178a355402c95e0384e4f077955d235c75209f8e161c08df1229ce0a371820e1d7a082442910e81a8fa63908e4e85a9499216ccde3828afe32a88a6216900a43988d53b5ca760338ed5640cb76912990168ed69e8424dd73758f01687c07a0c55a1b0be82ee16b5a030dd9bf567ed9ca6e883a278359df1c4a615675c0e22cba03d1b0c6c2677846667559df6779b8d519cb6e5194c2b2878a2230a59df1b0845e6cf59d7720845a73a573771499d65cd9cfd675e0d61179b51253c7be1f0894e03853a34e899d6677845e11e9b29677db4611b9b11675d3a290f847e711599f04b844d662daf66be845e6c0593364c9bda1169be164cc4721199bd13f1cef63f14183060889d647d91e08e823e65d591f64c82426a5580b02289e5317cc0e317568b01b9f2159cc0461e6566f0119355567cc1261e959d59ae19a213559f0879ede3185577121a3b94d6cace8a052473099879321e2022664807091a55a) (ReplayFast.packedGroup 6 0x957442725988229269dee26090bd0badba273f8cc62ce8b7e78383962588ca211584967258862788953a2699a6a208886e12d811677b82ea39490be3d08aea6358f6e41b84264038c7a23748632df8d2a783467b1288eb605743179aea27273f831677f867a200cd46783467b73f8bc68889dfe18ccd3278843176729cfe6e88b3a0c59e0e269882218c98ce11597367f58c8a01d9ada1799e262f58cc118cc3920148f4e3c397be34a9a6a54e9e210c5dba273f8bc60c5845619e431721a9dee2f08b3a269882225883920148ca292c8e5242f8f423d38aea635908e3db8f0e41b97be4039a6a237953a22b9e223df86327259c1a14398d9067c0de06783168b0806678698f263e9ba220083662189e0e0e783767649c1a405a36e02a825609785221879a91218cb3a6e8886277f836601998f29269dee23489662218d1a78889764dd9452405a1d23599e2647d8d0d218c36601998f263e8b7e783839e0dd9d9270690168db80aa09781061488862217c62e293480378680669b19c9611a8b3a2009dfe3e2a49a77b885e2088965200c0669b19c9611a8b7e78389a621b9dee3118bcd0d5d016041886221f91d50c5de1a73f819e03783160d58801217c8d242f43572208d3d0c5cc0a2599dfd067c19e01e831612683561a3c3667c843576729e1a3e49e0e126807a9b1815e725812631c9a6a0d59f5a70684d240c90ae77b43574d583b66249c190c5c19e01e99ca0379cfe0d583660eb8316783435773f9e1a34f9cfe786865273f807a6728b3a21a9dee01589a6208868e69a97be3c18f6e11883551a3cb3a67289a621e885e208886a77b805601e953a78884ba70683c22fa44bb025a02e18c43571a39c95067d9ca78680de6e8835673f8d4234f865201484760e489ba3d38f0e20897be69a81263d08f6e2ce98ee63d896221a9dee42f8e522bb88ce635906a54e9e220679c963df84ba04790523f8419f01484760e489ba3d38f0e20897be69a8f42423863270680b6143819e83aa001350c0de0d58d413aedcfe7868d3f34f9e0d350c0de302880373f9e1a194cd4277f43576e899ca78698f263e8652115846a725812e200836667e83720e69c1a7648c1213da51209d8356187a13d200de1a6e8865211a9c9604b84569189e222008eba3eecd167834ebb9b1807e77b882204ba4627888eba159856a0fe879d3aec4fa13d9a6a706a4de51a8f59200cb3a20089a677f480304ba462200492701fa6c5200de223469e19194dba267280522ce880277f892626e86523d3886a3c39e0e3ae88223459e2254e97be69a4ebb77f8c0b2ce89a5249dba267298f263e836667e83720e69c1a764899e2699ff2304a59a4f1880e293862e07b993a3028506249465377b9dfe2ce99ca26988221949e0e619809269a953a2f3cd16788465361980920258651200dba26728eba77b88020d999fa0dc8bce7068c12315480325899ca01489ba3d38f0e2008bce3e2cd3a783480301f99ca8aa88022088a82035808e024809669a9c1a7fc850281b95553aedba2672883623490be0d999fa0dc839a7069d923468c127888506943861e8069d71370c45642b4c5b2f7849e3e24c4754e902269a9c1a0dd85ee3d08305281c8321f54967260896526ac4563314967261943919eccc23229735194da6a7fc9c1915cd9ca6e899fa0dc8bc63ee9c19153c5fe5ee418f17fa20d037c54e037818e1948cc6786867a15c81b673f467b8cd9b35194c65219ea2022599cfe8cd810a67289aa0e4837e0eb9ba27069e0e2f78c5926ac9668cd810a2c2828e63c98fa7d99fc652f9e0e9599369259dcfe10b896519ec65210b84ae1af84a272584568cd9e1a3f88f763d2a202115810a672849a6e889ba31899f9194e336194856673f8cc606d9b3678646538cd8b0a0a3865273f867a880810a67298f263e9f667f194be783a5660eb936919ec67a1949cfe259e336786a20204299ca25983ae6a39e0d19ec4961949cfe8cd9e1a880867a1239ba119ec10a672839225946538cd856e8809b12011418f15380de063865215787a1194c67a19489a91abce22311418f153818e1ab940e1ea46af0639cfe037854e194a33647293366a9952e2819421063c0de15386522c28eba4728dc247280de1538eba194a45206386ae77b51cb037867a15340fb0f883e603e4ebb1588cc65bc9e19370cb4a06a97f669a467b1948679300d536525467b8809531194d2528cb45eb43a91c9153cdc2037a05e0378dc259985ea153828e066842e7ac86d1153cc0259984561538eba5ca9cfe19e82364f39d92194867e5e153cf0d983f60f783fa0f199ca6e89e0e706809601498aa633467b19e96a93aecc0250b454f15b854e73f4c03599a0ea1e787a2158a1761ad467b19e9a85027cc020278329153c54e50b4dc361c93490d2c4861ba42cf115815d064c45615c40fb9599e0d037c0de06480fa8cb419317a80de0d2a57a0b39dfe407834a064942e370972a73f856e8da8b5a))) (q (q (ReplayFast.packedGroup 6 0x19dc38a0dd9b6d194db9211a9c8518cda0611a9a25183dc0e6c0839e6fd460774d8e89180dc8211a9b8d17bcebe50c457333f8c8651044d32cd8d690d6d0460b243570d68355017cfee01744631189435130e3362c2909a16e82a6070a4528eb44b301b9811127e32e29f8d9d118ce9a50c444b87c80fd050e5a605044238cda2020424397581a4f65d043633db86750d6cec63b4947d0d5d4323b0942d0c5e0728b741d711d9e01067c0aa0198355047c11e65383ae6e4411f0e5839266e411b131a4d503ecbf22fe9c0d037cb1609d409f0bd9ef274d408f027811a023811e316849e2f799ca74c9e0e03783660e38312706801247940df027808e04780de31699ca232890a3e484a677b9e0e0ed83de03e8baa01586ee7069d923f98ff23fd80962fd9035047c11a027808e0379ba2047836606799ca4089c1a0dda55e783419f6e88c7e032837267e85727068c067fc9ec68d2411f023811a02780de04799ca0759c964089c1a6e884a20679a6a4b49e0e2fd831691c9f0d067c4a2142923615983f61e7411f6e8808e037819e706811e77f809601488ca2429dee2f0883675541d7023811a02784fe636419f6e8811a0238c7e02780de1418c1e5f18d0622c811e92b835a0d883c680a9d9217485ce1679e266b69f72754411f067808f046809e0379e1a0479e0e0759ba201e849a1a381d66e8849a02395f2672408f0759ba212688ca0239c1a108824a72588ca23f9dee5a184d269a844314289426af8852555822a832408f032850630783b60d69f1e0239dee95986ee015a4a5075c24a725846a07599ca4089c1a0dd90227068bf60929c9611a8c727e29a6a14280a25558942108cd3a77f41d723298ce3d38ff21bb9dee34e88fe77f411f046809e037811e7068c0678688ca3e49ba20929c9631c846a10883664dd8372672844269a809a04590863dd81d639b9ded075c0620754443019850a028a5b6122a6465f0955621da20a22c8ac224444233e49ba20929c9611a8bb6301842269a85ee3d089ba0c199ca77b83fe39b44233e49ba2142844276483ce67283fe10843cf014a4b23d38f0e0f344430fe842359b856d0f3c096936424b13f8c96101411f046809e03785060f3815a159411b0379e22046824a027811a592811d092c24a78343172eb88ca241890a77f9dee0188a05047de220479e0e04680de092c9063499dfd047dba2047811a788809e03788ca7ff9c1a0c5824a241890a77f9dee11099ca0ff8421110cbc201883720258836920a4d5108c56606885310c5c11a0478421075cfee0b887ae3c0800e27181b207594726b6411f04684a2027411b788809e0469e1a0478fb9046de22786809e0468f923ee411b6729e227869ba21109c1a3ee9e222fe8372786811a11a9c9611580de1129a6a9378f5a1189dee23f8315118cfea7868bb60b88c6a23287ae3c0905a2718d82357991a789444b02784fa11283fa159444b13e879e15a44437869ba27888fba0468456786846a725812e02784f61128b7a2da9ff9046de22786811a3ee4407121a371046c11a3e4809d046de1a788809e04699ca047c11e0c5cd1a77f411f0ff9e6d046dba22ed9e2202780de0469c960479c1a09280960dc8bfa48a8329047c0522ed88ca7fc83ce69a9ff63dd8fee3469dfe23f9dee3c087d636488228c79e25046cbb602784860469c1a0dca4b24d58f420fe908e7649fda777411b04b809e12180de0f384f64d58442943839a764861e8ae409f0c59dfe0279e0e3519cfd027c11e0c59dfe73f88026e8809e101811a109c4564b4411b037811a027840673f8426706836a30188ca2429dee42f882253744273018bc631f82f20f6a0ba1469ec63404423322a0bd101c31677f863273f4317067809f0278eb90bac4567c8409f027811f5bb8119027de1a73f86527869cfe04680de23288fe77b8d3e6e880627869cfe11d98ee63d8c2e0489c1a0da8f9a42f8dd63d08a5a4238f6e3479e220ba9c9612a84b24d5a4fa0278402002811e76442eb25880ca63b98f663a9a6a130809a8e6809e0c88bfe2138ffa410860e777412302a83da5f0411b048a272046419f24180dd048de1a0469cfe0679f4634f411f2ec8f423d3908e3db8ff20c8a4fa3f887de181860204781222be8e122ac411b67280de0469cfe6e8839201488ca241890a77f9dee2f0883642f87d611597363fd8f125ef80d669a80965ba9c19046dcfe786865203788ca73f9e1a6e88bb611d99ca01483923e68d1e7888f463e08f4e3fc8f423c58f6e42398ee63d896223f9dee1f58f0220f882a271819e0ba9a6a02484627259f169239c1a12ba39a0c885527778bfe183872a284816e05e9026046891d0badba273f847667283924d580523e68f423db908e61f96d27259c1a1018c7202584b207784220c898364e4419f05680df037819e0ba831601986790bae2720c582ea77f80661099fd65cd84b72609399109c3160ba9dfe6e89cfe200845634c9e221098366) (ReplayFast.packedGroup 6 0x25180c50e5d73e0e5934529bd7863429775009c026420983e40590e203f4a0f0c781ee1a8949e55a8f92125ce963a6a02a55b41ef0c7828e228815a558a2a6121849612387a21ad8e9607b825b5ad959507bc166367825a09581ee94380265f68a0d07bc25642081ee3b84147096824e39c9e8203d8d726b1814507be35207b9e8128dc42e14781268ee8ac60128e0e2dc9f6a12a431f0c7855a7568ee21e8497b10ba3ba1b79a323899e82558431f0c7843383aa1763fc431f10c831e31f8fc228d86a28f8815a2bc8a6e5a7864e4d4932a44e933e3828db636280ea840a5160918cd233a896225e89b64d0933a2cb880e21ca2fe1fa8a820499a3e08995dd3f0cc7e0c786a2228864e1868cd2056a4ca3b2a3e24cf8c3e2608d8a32a8fc131fc2d610cc31e1a892ea0c786a21938c7e4c7931a10c92f531fc15a0c786a2228a02a1868e96334a4ca2d6931a4bd930a29a8c7e9134ff322886b53e7c2d64cb431f10d831d3e6caf23b0a04e5da44370a38f9a10da2a53e6d576558493b0a38e221ba843710d84050c7c31e39688a219386b6059815a24e965a3e78f9a5a04f9f3a8a21e44390664df8a6a50f493b193893a4fd8f9b3a88a6a362a356430a0924468de74ec87624cb493b3a8864e24e93d2404934d24ecdc63a88af20918d0e3bf92564099ade1d7875a23495c50c7c8a219386b6059815a0c78af24df8a6a3b086422cf9072419943e4d7431f0c793fa050935252193d6091a32284191c10c7c15a0a38e2211487a21ba8e960c78f9a36793f64ec8d0e4f98ff232a8de6745431f3678246343831e4f4893a4d3431f2958dbe84990c24358f9e41e84960c7a38e4f0431f0c7a32270d8caa4cf502736d8e0a3a68d86972a125408c20e1d7a0d2846501308390ba846443329a8b79009d8767df401700f8026005803610c4ff75b196525e18bc65cf4ff330f853e7444bc71d5831e2f189393fbe63e4fc4f9b14f93b124ec7560c79be5228c8a2077893a07788a229f86aa946969e158869e0a3882e22ea40e056a2a610b8f9a52193f6229d34e229945d3e6cb3a3e68fe34cb80864f94f9b1938f8a2ce8ab229e865e4ca875a5854f8b2ce8b7d228e29622881de378cb127aa8de268e48a732a88a5228c8a23b8a225228ce222cc86aa0778f8a3e696525288af229b828e5d9815a2288fe258f4f9b3e2934a077869e2cc8e220a397662288a6a193815a3e695e22bc8fe332a898288ca38d3e6cdbe36299664cf4f8b1aaa3e23889a321aa869e1938f8a3e6820629e80868d48576056972e5dd8fbb36f943e1d5a1113e6c6aa3e4c08605695513e2c2d60568b5a98f8dbe9454f7f5d892b1030c21e2cc8dda0308cd93dbc58e16e44335a784313d3cc3a86d90713ccc02a6104f2b36f96213c5cd8688b466f19ba12528dcec228d426f30b826d3c4cce29514ebb97b8f2935ad5ea1b44c7f41d853e42a8d692f1c7967084a5b4738bc61a943d31a28c7d094c6aa094419f0f4819d01cc07240449d73a68a5925cce9a275460712186051cac5c21ca48af3aa897120cc3ca22b44b314088310efc3be12c41370d981353add59e9434d4b3a78d49216ce9e2164e5364c99891bdc6f65154d832c0982935aceca6934d673a5808d353dc62090997d34fccae14e8d4d346ceca34f4cf333c8d1a0384d432c59dc24174d3f2bca2ae25da3f9181c12e1814d373af9319347d57e2ee4d1b33fa6c1342cebe02147373a78735340cd862bea12643a983931fca7a2be8c7d1ddcb2a1dd4cc3441a032029c0a60404c7f076a2863cc80e931ed0b609140a702980ae7c04c0b302930131cd4a6021955931ac246311c1d29564c0f2a3a2f9302c68a50c49cb2a3a2cd103c9ca1034bff4119e952facb6a8ea48a72bf88a52eccbb250d4bcf26d96892eccbb24cd477b431a06a1de4bc761fa1ed060c222060479326587912eed39a562932517dcf8e17d492b337892a42798991cdccaa1cd4bb781786b1197c75e19796152ecc7524ff45eb3828db617a91d12dfd4620219351275ca5e3618afa2754b7b1d896152bbcb0a7a58a262d3440f2be840d2aed44a03393192acd78e4ba4a5b2be8d86297a14d293c982508485f18a885d1f6c0561f64a132c59561112c12e845406b01a84490c5c14e0c5425302a82521a8825e148411f0479b3a66483a273b43c30f0888201ba60d281cbba4058c0d26ec9a284e89a5250cc1234246070928605237cd6e7c282ad181deba18148cf3488d3678448af019a60d21fd19e75f487b20d974921dc0762ae48637179d8611a9b6d023c08e213cebe211ceca51f483f1349fed19dc6765389bf519dc6760dc93126db4677653836e669460f1838676760836e6e4483302d955520ac82a778884666d482b20c883666e46531949e01200d94e66f846a65e45a31ca9b5a1689a891cac59e1739ab519dc67618346031809df51a3c68e6e4994e0ec9b6d1a3c68e0e6839e66e468f76083a2669467b71e9b8a11a9dd5)) (q (ReplayFast.packedGroup 6 0x2978c3e10344371d78de5103cdb636192c6446418706183590a4d41a50594063aa8085050c1421449349093ca7a2df8db6585902a1d48afe4cf4027009947d043c1f21fa824d005c016043a10e011801683aa2a22c481520a082ae0528ab60568b367a582922898a46292a51a6aca642134410f0d9801683aa10e1ad401710d810e1a7937e15f8436043869e1a880161038e96914a2021088d9e2ae9416343853d103c6a24c6840e50587021a88ab62c2934e91487968fa8a7e2ca869e1a894861d497ce18a862e55990ee21699b223c8ab9103d416103947515fc43604386a28f844373af843514fc702671443715f8a7a14f810e1a786a2005864e184a3ea91487961b984364c893821d4961510dca7a24e9352362870230f8cb68ec877a10d493b30f870229e8b3a7bb8b7e865810a318944e03399b91b9ca7e29e8b3a4cc941a0218d8a8ec940633786565024613005810e1a7857e18486af1038245184d3620918d0e8d1a12a8a1457f3af810e1a892ea14f810e1a786a217e801615fa3ea18492fd10dcd8a1c08435184cb3a1ab8ab24c7870230fa1961d496b115fc10e005869e1a885fa19382461ab92fe1c08e1215f453f043853e3af80161a8869e18486e658295961c0959a05696391b9c0161a8869e251861391d8ec236292e6485a4c914fc10e1a786a2005853e547870205698c914fc64e005810e1a8869e91d8ec236292e6051a4c9103ce1224e410f14f93f614f840e04380161b9897a005a3ea9148e9650586123ea9655184cb1200582be184485b5179486216946d25ee4523a5a3ea54894a223595711b9c53e043a3e114fc40e0438016193853e1b9a3ea9148cce3a5896225e8a7a28095da57d8db6362902a8ec8afe3348cde5789d665794a031938a7a5bf96164fe497b9148e9629f8b3a2c494ee523950a021a12e53d910e86587e653c46e714f932e0438fee14fc40e2c4810e00586e614f897a0af820a9148e968fa8a7e36f864e4838d8a4318f8e81a933215e87025b9a0668529d4e074823a2bf9a7a6688cc2590497b8fa801629ea0ce197941914fc40e9148e968fa810e005864e25e949214f94a525ec40e9148e968fa8b3a0438016021a0ce5449526865865e29c950d1b9c6e600580251b9c10e005864e1b948478e3933d1b9cdbe8b4a475103e2a2043c10e98092c282181f2912a4462f8815a054a2aa093e25e7b8410f005864e0438b3a2c2803a8cd8e960af8d9e09386e610393f50afdfea0af46e71b98d8a1c09dda5bf932d1b9cdbe1c0a0ce14f8d02593424f50593da4cc80860918a5e197815a5e8410f093810d103c57a3678702184840a753410f0058846103978691796525ff870209f87422be8d92359810d103c2361038702359440f193897a1b9977e30f8e121c0840d25ecdbe1c0a0ce3409645211d60a5eb8d0a056979d093c6aa193897a09393f62118af24d3827e1d08d0e872424f213912a093935d25ec0163b2941600593da005815a29a943e435907a8e39405252e44a686493b1c08fdd24bc2d654848a322895ee1d296f9228c74257346e71b9869e1aa95011b9d4ba1a8967d1abd2ee1a8935d15fd31a3af8c3e103455b1c0892d14fc7465b98a02585443773ea01273b431f38e99ed093d2e6362814743a9bad009d4129ac9349005c02610b86de8ee855a5a78016228828e0ab815a68c81c20548ace8a986a218886261878a368eb851e02e9f01009c016228864e051a05e85d829a3cb969e28e9eaa2898a3220b97222c2824e05682ae2dc8b82008829231580264879222484921a2bf8caa409414700588a2056824e0518b0a53993824c88b3a4df8e9a021936d093cb0a0a381520ab879612186de07085a9051c0162c2828e539815a051824e1e88e9610d857e4d393d21d88b2a517824614f8caa0c7457f2ce864e29e84964ca8d8a52a449729e84530218b7a4f044373e294850c7ca7e6ac9d05051c0162c2828e0ab81d2539815a2ce864e271824e08d8a6205187a28eb8e9615f86e6381831e0e584332718d0e5178caa62c439736d8e9a8f1431f5218ebe2df424f005815a2ce81461a887a23a58ab107bcc7255c41470058b0a539814a0a382ae0568b2a22886b63e88a8e079824e0958f7e1b4969e123a07205186e62b38e2664e90825d58c61005c4320c7801615681ee1a8815a10d87a23a586ae4d241ef25e80170c7934a07b839680a831e0058b161a88ac610dd56a12582590e5c1ee1a880162c5831e3a5825a2529349096d56a527808655441ef0058b160c788a207b825a01191e107bc31e005a13e15d81ee0e584361e843971938e964d28b162c483965fc876240897863bf977d07bc0162c58abe0c788a211481ee24e87a107bce963fd934a0218a6e2f1972d005c31e4d28a0e08d81ee005831e2b1c15a05086ad252c31e3a5894705686af08d9619005d69e0a388a22cc8e228d48dda1868016675862215f861e8eb815a5588ab61249766252a5d61ab810a) (ReplayFast.packedGroup 6 0x196803a6da465b00e8b0a296828287682ae53181d24ea957e14f80ee8e2a0625b290f23be43d34e9803a2c2a3ea3b794e6091922655f96e2367855a53296d60f4868a03388ea5039355191cb623b846373368ee118bc36e703453f091853e2c0914645285630a087f114fc24614f8a7e2c0957e489a452333896215886564c992f24e785be1a293921f98ede30893ad158cb3a347453f07c922614488226b9451b07c9ae6144ccce23f98a5125e5be1259bca11b9b31125c46611f9cc1124c46e67f445313e856510dd91e53a846e57e443394493a1103c13a4a19efa2b8434f42b98090a4c4fe13e8e1d093cb0e42441371c08659030c96640740af06b80471ca85c61669a81009e2b25d88ced005c016030a6f215f801600980c29bca70283a80ae04d8512011853e4d4418729e88a104dc0ae009a0ea056851204d92e902bc0c2144804605680ae00580269c0a0ea9bc8f7e0528b3a061883e0a3815212186ea1b78e2a0d3979209393d21a087623389d9d093ca7a1a58451061c29220f824e4f48186517424f1a2824d050cd8a050413715880c20528026005a70283a9d2e0878a8e00e8fa28f98c0e0798f7e367967a79b87e281ca5c202a88128738dde374828e4329aa902bc0c22c2814a00980169c08b2a2cea0ea1448562056849695c9d2e0878a8e00e8fa23038d0e36781e63dfa21a79b967a5fb87e2491a072191a1ce97080ae3778dd20a3899a22f90ca2e840c30308136009a0ea4d3434b0a386e9030c0c204d947d061ce0a1c0a05a82940c318b82d604d802637680164c6a3e698d8cda81196929c0834a36781e63438d121588e920308eb61468eba238413704d801610d41431a287027634137056802683a801610389a60618ee21ea81361588c3e3189e622598141061c15a10389a6005879a0d2856230f8c6210c810a061869676a99aa033974910ccc6200989a60548e6a8f98cda367a60e3629e5e792887a679440f18b815a00980169c0a0ea2cc8dda1f8879a0d28562030818610c840e2a0814a946849110cc016009a7021e6856203081860d287e23768b32056a0ea054814a1038b1280d82ae1ee8635103ca7a0918d868d190d641e840e4d28d0a516440f0b58845061c026005879a056a0ea0968b5a29aa49e41d90aa1e98caa4c2402710393f60098b0a052840e10c815a0a082ae05481868808e9619c41870748f2e06186e695682451b9d7725de96265e0467300580262c2814a1038432056877a0a082ae054867295b86e629e8f2e4fe8db61d38afe56aa6865d4474f29e974e5bd874e228c68a585467319ca10e541467319ca10e53c818653d962653f46733cb8b0a95b88a653e94f656a950910cc40e10c8ebe4fd443310393f6009840e2ce815a3f8440f10380263cb857e0098b0a052840e05682820ab815222888d606186720748f2e521944a0918e0a29d8431235c6722c28f2e056a56e1b997b6521945e51b8dc65c246732c282820ab81d2054815a0528dbe19ca3c62358246061e522333990207a818626648d72c28f2e056a56e1b98a7a19c8dbe23588da56a8faa50248db3ea9405235d4628e09419228c40e228a10e4c648a3009840e36f877a056801623588a284392f64c293063388caa30e897e35248d72c2a56e22888a64c295aa4c348a748ca2d5228cf2e843931d1b9cb0a95b80e25a7882d10dce961e7440f0098b3a10d815a1038496228857e2ce883e1b98e0a005867229ea702005879a56e9aee01148a3005a6f1103c0169c080262ce803a056a3363a5883e3e88962005a57209184361e695ba14d8046887840e444945e4f490aa32a9731125cd362ac443700580262c28b3a9bca702056956215f81d220f84362288ab2887910a81a9ed64038e0a3718b0a1258afe32a91163908d7e229824636189d251ba56e51248a729f8cce279896223644972ce945e4cf867212548a355881d2059824648288a520fcb7e521466b2359411043c10e821434b005967104dc01601187a9009c34a009866a378813618b46e75218faa50541372c482820ab9fea054814a1de8b3626d8016832a3661e68a262918a4a011a51a20f8b864a2923e498857a04d466b1b980270d2802618b8152378814a1de8b3626d8016832a3661e68a262918a4a126a51a20fa44a0864027009862f0058935009c66a4fc884e19a934a18b866a228820a29e867200980868d49d5a15d815a3ee972d228c15a096466b19a8f9e19a862e4be466b19a82d619c8dbe9458982056933d19ac62e29a8669216d6023bf477b005a7011b9c62e8f8466b05685122d68f9a011434b005834918bc016056862e0d2c5120d28d9e126821918be6026d8a086912a446043434b005851224d828e3888349086c5ba7fa9099039c0e6086443710d932a1d68de518ac69619a93f5184c8a258288a25c487565d6453f4d3932a36d869629e8c3e338853d15fcebe3a7948514fc9fa4af45130058799030ccda9708a92939935a030440f)))) (q (q (q (ReplayFast.packedGroup 6 0x1d18752492a0ea47b413f0bd82fa1b7873a1cb872247aa0ea49040af02b85a1040c4aa4e8804500cc01601182f60be87122e482ee2dd814a04f810200c9b5a11a8cbe716427b2dd9155052c0160118b920bd82ee2dd8cbe4e8413f0bd82fa1b7916500cc10200580461bf82f60be86de0bb804200786ce2a99b8a1e585b600c85aa6b3410300580461bf82f60bb804200782fa7159b1a16785b67179a9a1e5988616a8d65038c14a011403f2d9a44100ccd6677740270058046009827a88240271bf8df1008c026008a52246a402700980221ee92c22ce853d009c0229468a262c48b8e2e58de28328e2e8fd40230098ece94e80e204f803e8cd802200c8b0a2d281022dc8b823148b9636587ba79c99f67958842461403f00f827e2dc8b8e91f403f04f80e2497829237e899200f8aee4654293009876e3b9813e4978b962dc8d96038888a0a483d24ae8caa47f970278586fa49d43d304f925e009876e3b982925c080261ee83d21be8caa83c9de61f292d50f4d28e589927d0a4cb7204f80e222280262e58d960f492ca4ab8c3a78286fa5c0927909fe55604f8b8e2dc8cbe4974027009813e0058b8e2dc8cbe497a555009c0265d192a5009c292009827e196929909fc13e0388b8e2dc8b06497898e32f801664b402704f8b962dc8d960388b8e1ef8516009925e7b0819a3cb8cbe636827e12886a673e9d0a71386c649b4517145829204f8b962dc8d962e3929a32e80163b7a52a79e45170a48e961458ebe4b24517162813d0a4c8ca185803e196829100fcb722e38cba04f80e21ee80221f0803e6b889927af888a253850a14596a20fca655185cb722328b8e32e813e2e58d9603887ba196829232a9ae2222971a5a883fe74542934a9929e589929504fc13e3bb8b720a48b8e32e92a22e58d9694e9e7a32a918d0f4cd8a4b242932e38b723b6a53a04f8eee4a88b962dc8d9679e80222dc815a01183d2747856a0a49cc611a9f4a6f3413f185865e4b8813e0058b962dc8d960388b8e2e0865a32f971626292b5197c01632b8045185c016185804619b8ee22e38b7232f8b963658cae197466f0058b8e2dc8cbe185804619697163a1896246d8af229a8b3e41ba06a8ab916d197e53a79e465b005a555185cb962dc8b8e2e78b824b340270388b962e787be2dc8c267b09a6e009458b64180e1158c5621e2878e761456373c8786736453f66591390f4c54a45e427f454971a005853a011421f0ae92d9011c0464eb821e83a827e0f4938a4e3912a4ea427f296821f19c93aa087938e059824609f853e4e2427f01183d24c993ae0b69392087938e0a38e221ba86723369f16186421f0f493264ea82da4e4867255f8af244aa14a4e290fa08786a28f9907a40e8246839827e848939514fcd920f4957e8c190d641e872909fc3d2074960d09ac07a7d38dca7d0420f0a089da038a0dd022c68a36290cd011c3d201182d609a82462c4957e4c9914a0a0a09e68e865a4e240474bc826a09185624e4a3e64e285624e4826a09181668f9853e613820e4e3827e55f938e86b910e3e98dc609a824607ca6022c4808a162857a37c804618545630f482de0b692f214fd32609a8c92091426b09a853e15895b109ac65e817826a4e490b64e2465f4ea865e09a93923ac910a81a8ef9197d6d6158c26a4e483d22958aea17a453f09a93920b683d112dc34681f426b15884b60f4957e14f86a2087a36a2a4826a4d581d24ea8db61a1a2c914fc53e0f482d61978db614f83d22ba89c655f866e5328682815938639393568de90260e5925694588d20748a1253346833828d8e2958aea442910e7b5a06a4199f2e5268e4919bcdb62958e1609f875284b910a4438fb67b590667cba126526a375197c65e14fc6e612dc4b641aa0924e2957e846853e12d9072419906a824938a37189c655f9eea5688e4e4d5866e56c453f14fa17612d906a824938a371957e7baa26a33486825309ac233794d11a0d38a12d907241983d27eb93a9158c6824e544b714f83d215882d612d8156053914645290564c944b70f4957e12d98d5158c53e4bca17615893251cad57e0f48a568e383d255f939a2c5956207495be4ea469741c906641ba06a41aa0923c5453f4e2938e55f853d1a0c6961a083d22ba957e839906a824938a86b938d1a5c6820f48aea55fa0e641aa092862828e1a593861caa11a26c9326276939d1cac6824e2469755f9eea4e246831b983d22ba957e839869614d96921a0865d1a5c72a4d583d22ba957e839906e7b5869685e8caa4e695a6583472b1b983d22ba957e839906a27181de1e6855e4e1a09235846e783a93251a5e0ea4c983d22ba957e839906a824938e84b93a91a0cdb641c90661e6864e849467355283d1197e41e0f445634e293aa0f48a56197453f86b910e41991c24ea43d30f493a62c2957e451914a1588bb90f4d3a648983d24eb93aa36d8e0a14f962243090668248c229288fda4e7465b3ea938d0f4d3a60f49392) (ReplayFast.packedGroup 6 0x1199ba92eedb1e11f9ca52a0c06601d826120fc83e2db9e8110cc01623584311c7d7fa83a8282005871e8ee82c62a04bb30ab80762344ba337a9dd12e7c3663ae43bb0ee8015063c38a063427f0bd827d2e6cafa4094b73298801511ecd7611e4a070bc8b71189c6268f746735a7867125cc2fa35b864924ad10235047733a78929100c402281416b51b934e05a93d10e5d20a25c87720e54b978c98b930078439216d4362ec88592e3c0c60124b876ff9db65a19da5218d9ae11b997516cc86216c9b1611f9c7116cc46611b9b7d11ec6da6be447311c984a61a847a614447316c847211f98ad16cd8e211d989511ad7aa16c98e211a98510c7ce322e1831e67d4b8738d8e3e67c495b21c8f322564b831b996610e3d95616d8b82185838e0ec9afd2e0c616655994a0e2993d2dfcb822e18b7e6514b8711d847a6534b83666995a11c99bd2dfc47e6644b7b31d81163f54b7304980b60124b67288a0e12d6e00a23a48c724c88c52d2cc0a19f93192c3cbca3174aeb2c08aea12a4b03260942d2bacaea2b19c1e2934aeb5f29c1e2b14acf26193392b1d42e25d9425134c4fa8d940bb07e89b61b9835a02e84d1102cd7e98084092adcc9611347c32419441115c4561f04aab115999d1eac4561ea4a871159f9109fc45609f427b115827909ac45609a415f115815d114c456114440f115840d296c456296434f115834d011c4562a1401700580452a9c4568a74a831158d69207c4562074a771158bcd29bc456628444b1158449298c4566ab4a3b1159b05037c456037409f115809d28dc4564024a136a38045283c4567d342971158295013c4560134a03115a0bd27ec45694449db115954d274c4565f549b311598b906dc45606d497f115969925ec4565b04967115961d253c45657041a311581a1252c45643f494711592351fec4561fe493b1159d35111c4561114937115a49524bc4564a148f3115a54923ac45688d48e3115a0ad236c4565af48d7115a689234c4567f548c3115a6ad22fc45694248b71159819229c4567ce48a3115a48d227c45691b4897115987d223c456915488b115a42521ec4568904847115909520fc4563ce482f1159fc9204c4567c6431b11583191fcc4567c447e71159ef91f8c4567d2448f1238045126c49a01141530548045120c482011448712180450c3c4560c343131158311159c456159456b1158569113c45611342771158275155c556011442f10b80451f2c06601d99be08e9ad115ec2aa7a443170558315043e6024b081f20438512597445b16c857a117845a614457b625846661244bf24181d50eec3de0fb83ea0ee864e0bb84561aa81de1a790ae7c489c61f287121f8878a09aa42679484be1158b120d38a5209a9e8a794a4260748e9640282fe1f9857a36287f112fde0a6719cfa7059dda77a9e1612f90311fce42240f457b15e85f624b903d17dd43e36285f643147e7115a45e362999e72447e37329d3a74f99a26fb9d421f684be6918fe51f2c456402871202347c301d82a67efa2591efcaba4df47bb78d9ca211b9dd10d8d08e0d847ab04b80de62847a70e1a4e91e3cd6678644b70aa9a59008c02212d478b00888b5043c022043418b0088189060c02206047870088aa91ddc0221dd43170088315027c02202744d300884d10d6c0220d6477b00899091d8c0222254753008882d1d3c022411474700894291cec0227e6472b00895d11c7c02268e46ff008888d1bdc022230443b00884391bcc02274046e7008a5d5089c02208946cf008889d1a9c0228b74683008a07119cc02281f466f0089ee1196c0227bc464b0088ba1012c022012408b36d8e0a1c4808918bd9426bd83866c5461711f861666b836e65c46170e683726ff45eb17a9bba1199cb117ac47e11b9b2516dc5b60e79a0116ddb020e29b6d16add8218b9b91168de5a70b838a76b459f0058cc5162e4866c041d71629b920759ced162c58a11c847e743458b6ee847a6d0453f0059f55145db9e6f1847a6d344330058432011429f0088a3e28c80b20a7958601244ab803942d078c14e05580222ff41cb07881c9128c39a661421f2fd821d0f4c7663f28f21057c1e2057a25a00d8e7509fccf23a0422f413822e25d945908bd04e514401f00c801e45c414b2bc8a6a17a401f09f9166007814a252822e0a4c1f20748e1285b824509fc032007814a04f828e2ce8b9a0bb8b760be822e8218da63ba9d7108bc22e007415b056804508bc2de448414b3b4801f0bd82fa0078042052827e47e86f208b928249688164b7427f16f92dd08bcdda0bc82fa08b8649052c01e00e804200c82ee0bea44a16e86b200e827e0b4814909fe1da44c413f3889725007c0320079171010c03245c401f468813e46e801e00c804209fa5fa471427f0619201010c2d2010414b16f91d9010d1a200c88e6448401f010801e8c985aa00c8ee504fc0320bd82fa1b7813e4aa92921bd871e499a0ea481413f0bd82fa1b7803204f926a)) (q (ReplayFast.packedGroup 6 0x30f838e04b844a019a196195835a31997ea1dc97dd044c38a0e79b0a3459b0d02fc046157879600585b20e680be044817e79b85ea0e2839e057ccae6c241131e5801616c855e4df815e8658c6212940bf005839a011855e1e580be06281121a385b205f810a22085ea16d838a2f141130058cae005879601185b20e683423a5855e02f88fe062821a0b282ba8b5853614c8cd235490b241e835e04480ca401909e82488ee4b080320c5a5c22688cfe0f4962e3109e6e17a43d3635964e58aa17a2998c422a896690d7d5964b098d656443431e5804602f818a8b5801608682ca0ae85b2157865e6e59c120db85fe18d95790b2cbba19e421b684863211f8491062c0161578126068817e0868a8209881e600c86f20629ede268417f05f85b1086e4ca44f81e102fc79600585b2011855e267891602f8aa6068819a2a0a4ca05fc676044c61620c862e0e1846e6c240bf0058a6e1e585b2011855e8d980be932a1e60d0867611b847e18b40bf005879616c804612b8a820b3811202f8cae21e9a126e59c120ae836e17f809a47c832102fc79600585b217080162ee87962a082ce04485b201184ae1db84920ae8cae6c29b2a17f809a1b183d205f40471e5801613d850614080be0b2821a0d780462a082ce04ca62269083b308b839b180839a11b847e6c8439b72b84666ed435f11482ca02f850213d855e1e5801616ca36e8d9a4ca32b834321e83422248466128421b0b280be14084f61578796005874601185b2086a36e8d9a4ca1468cae0d0c8020e69b95086c04614187461e5835e637a0c20bc831667483423678219011c7460b280be13d855e1e5801625080460bc83be0ec807a6a843b3932851a32b83b10d7c2f20d7489312482ba20c82424ba4833650846e65644931249a111d1c2ca3b8468f8d9a4c90b2c0be13d855e00582ca8658c6211484a718f85e90ecde0266f83b276142cb02f8016140a36613d855e0c2822b00586524d38cae21e82ba68440bf00589aa005881e7ff850614089067e1890a15784a616e879614d822a0b2868e22480be9328ede33393824df874657e81d220140bf24182ca1e5855e129890e13d82f200580be09885de28684560a983160799d4a0d086d208642cb8db82ca20c435f8db80aa0c543132f780820c442cb1e582f29ae8273970831502fc5de09c98de56d8a3e02f422b87e82ca08a835d1d1d4b622b94b118fcb9e97b937d16ec712005451b2d8975d114c55e14f40231e586523b78b0600580227e8890623d8c8a0a38b4e5e9847a26c40231948796053a1962c180162ca8022157840609d8b6a2e28bea3668cae5f8402323c8652005856611484f6146802226d85120a98ad9008c65223c851a005856613da19631882f61e5814e0558b062ca85ba18f8a8e3e887465a58762367a30a23b8f322fb82a603d8022873463f19488f2146801615984f6114a1960bd8796053815604294ae0899ce628b8a422b680c619b45bb1e585b9146c0163b785661948796865847a18f85ba14694ad23cc6520bd81e21e5814e8658ede3a58b060058b2a23c855e13d8c623078a7e1468512333810a0a988ee23f838e5d9a412381847a35f863e3158cae76d4c573198c3a90a967689496ad23cc24a10182762fa88f1307c65209287968658ede0058566318845213d88f23078ada11e85bb36785b9307c28e3074adb0bd814e055a1962c180162ca82ae2b8894e2dc8fa22d381c20428a1e2898b8d23cd8c26318d1662f4653005815e19488f21e589aa16c88d22c2807e01d98a65588c1d23cc79e914865200581de23c8c5215cc57215948f391481de1948016159a2023188ada13f88f12b6c016510a202266a4520778c628cb8a1e19485662c2a58e0b380760ab8ada257845223cc9aa005849623c85e9314ce8e6928e8923cceaa30f9381194c01626a8102234812e2c2807e01d8bb262995621138b8a3689f0a16b415f193879a00586522c28e9619388f229b815e0ab956219b807e0198a826298c52307cc1e2aa4c5330989aa2ce84362ac415f0058c26057855e01da6c62a9868626a8cae684887a0ae9321309e3668c980762a94c1f2e28da2623415f1948ede00589aa0578b0a95b86e229b95568d9889e32b9a1221e82ba30084f24ca4c0372e9e121199bc11a2c68a522489f27e828e2ec44df09099bd057c016057a312137487b2ee9dd5137c9aa1938cae94f415f05786525a78b3a00589aa3a58b0a1d495620a38bb217a86de30e8dea32ba3ca8f68d9e8f9868a300415f00586523b785662ce89aa3a5864e2ca84de227846a17a8a6e30e8b0a057887a104a156307a0ea3418c0232382a610d44df00589fa005865215989aa3a5864e17a88f230e815e1d484dd057c0162c28b2a2a09fe6367815e16e44df29b9f962ce887a300824220084de1c19705194c64e1e745eb17a8651303ca360054bff20794dd2f8e2923184bcf86589a9006c03600682cd2f1c39e6c2846e6bd4bbb2ee846e) (ReplayFast.packedGroup 6 0x44853e00d88ca89c81ee0ed80160639d8675d9bf6133903275e88fe34e9d7d063e272044879614f803623281ee0ed8366090818e04c95ae701418f09088ca005809608f8dc2005876e77285fe0638f622838fae77a8dea1a641ff1e5811214f8036232a27207b83b600581fe7179bda71e80960638f5a3708fea1bb9c7d07fc01689c81121e5853e00d88ca07b83b607f9c726f5821e34e9c69087dc6223f9c6640c84ea1399c761109a2107fe272044879614f803623281ee0d98242087809607f9ca634e9c9e23f9c9a08fc8421bb80563ec421f044853e0ed801628385ca6f741ff0058bf617f832e3d685c61728fea37086ee6a7888a72a41ef0ed83e20f9836600587ba07b81fe7219c6e1728a0e72d41ff005876e07f9d82703824217f8096133832201e8f5a3d88fea3eb8dc21f88a0e1a69de22e99e0a0158d8e1f741ff005846e76d85ca2839e6907bd9e266e846e6604133370801502fddda2e89d7500de27214f83b60f883e60d981120bb80461e5801600d8436222808202f813211b8d4e07b9bd610e8aa608f9a2107bc242172998d04cc13275d824266c413302082ee04c9bf676099a671784ce40c8dc275e4133090996a65e84ce10e8aa664882ba32c95c502fc1e602f84de76140bf00580be04c824267b41e77668242673413300585ca02fdbfe71c9db62a9821e695403714f83e204482ee1e5801600d826202fa6da1fc807a29b8aa619b86ce0ab8b0a07140bf005801a005853e0ed879618e8036044a6da1648b6e7a1403714f83b60f88796005888a020803618e9f3207095b6370a41207f4037044801600d883e1b74037005888a079853e0ed81120119fea00d8ede32b9c5a1828d8a5eb403700580820bb80362a986cd00dc016011853e07983e21e58e9600d95ba184961202082aa0a981ee7a18fa21779db22534037005853e02083e21e58aa60b3803604c80be2ca9e8628d9db207f85de15e40bf005811201180be5e49e8502fc0be6909c9e78c846e77341e7005807a0798aa68d941e72ce8112191807a005853e0b380362ce83b60f8811201187962839e862db85920719fe60988b3a07181e60b141c732b81c50b1c63a07f873232b860909cc9f227d423f13982ba4ca4113011811200541a37aa82c61d341131018b6a7a140bf258822e21c80c1011c11202f80460058cae8d984d2066822e07882fa5a7916609e9c59044c04602f89622bb4047068811202f8962011855e1e58e963338246005823e09c8c3e36189fe431a06a32942732c28b4e2a28a8e3188aba2e7810a66a423f1a18b0a2d38a8e7cc862a4c641a302f89620448cce3b7855e005937e4e093222018ce60918cae2be83520748b9a1d7823e4d79d2e4bb411302f855e1e58112932803206882724da89864de41a31909379044c45204441974d089764d24113044801632b99dd044c112011863600589aa28e827a1e581960c5802a3db41972d68015044c01626a811206580461578796005a1461098a023228c8214c834a87f8341044c0461e5836e00540bf02f81a22dd8016157888e0c48112011879626a81e20d7a4ca0dbc712183435f06880be00589aa2f5855e22383120448ca2011879614d8e963b7817e2a7810a0d7863e655435f4e0937e36d8fbe97b8d5a42990663398ded068c35e02f80168058c820d280462a1853226a8a3a157888e044879624181a20d08cce1fe988d0d7c01602f8c8a805434309e89aa078a4ca91d870619d431302f855e0578015065c55e005881e82d411315780be005879600c89aa01189063e8863624292c20c5802a28e811299b8f6d05fcbce005415f207a01d044cc5a0c4826102fc45202f834205f84fa13f82f6157879614d8e9600581568d9811205780ca0d78c62041819626e937e4da8a724dca5ee4f28ffe11f9bb10d7c272932415f04480be13ea3660d0815604b817e0bd80461578796057804602f82f613e812e0d081560e1817e0058796157a366044835e2c5866e1a9836e062893a2b8438728c8a2a2708b8d0dbc15604b82f62dc81c2012815f05780c72878a26031435f286815d062c28e94c8ae1057c762932411302f84fa13f804615784ae1e5815e04485b616a9e6e21f41131e584ae157804602f84fe13e815e0058112062847e76b9bfe79b8376694418b6dd9b826df9e6e3458189044c79612b855e01180be13f84fa0578016044847e0e7836e6949e6e70b41131e5855e01180be13f84fa05f83420bda366044835e1a1a3e10d7c316065a5c22688c626ec415f00586760e386167a3908a005815e32b9b7d057c6be005876e0578386654995e64582ba17f8bfa02683323f187650d0c0be01187960058342112871219d434305f80be1e584fa157a6c62a0868d05fc0be05f855e008937d05fc0461578796005817e2f88cae168417f00580461e5855e02f8b420d08b463b784fa14d817e32b9a510d0cc627a3a1962ec828e422418b69485aa11f9b7905fc2f630b8c42))) (q (q (ReplayFast.packedGroup 6 0x7b9402f009817e0b59125009d136009a10e4494027009819645d402744d91b205f80162ce8a6a06a802e45a8a5a46fa5a600941ab05fa0ea45782822c6911e26b87b2453a20a083912609189224309fad00bc17e29a802e46f8eae009402f005841a83a915e1cf84ae00b870671e402705f89ae1eca0ea457802606a9125009e0ea457a176009916906ac20a2c68dc61d68ea28c6a21d065c2de05fc17e46c418b258992d05fd1a6447817e06285be45d418b46991b2062915e83a91363428ebe462819646fa15200ea3ea45a86ae449419746ca1964608a723afa0ea44d8b2644789ae1ec8db60659126081904a4438c2289a8fda46441970438c6a74b418b46987ae26b87b22c291b20628246297819646f8f2e6158ede44d912688094422c9892246089623fea15d065d1a646c818a0918a5e26b87b23aa81962c89135065d11e1d4418b46c911e26b87b28fa810e46f857e4498a7a2c8817f1d49135057cd6678941331f8801504ac022023411f16e808d030c79e02fc0221e640475e48a8500dc022005803602f89aa24186c223a8c822078046274845a61184561fea0327ab9c423518d2603040bf00880be1e640c32c79cf61199b4902fc01600d802216780be23e817e0778bfe03040bf008801600d9846116859e24186c223d804602f86aa077818a8f889ee5d782a625f9c423628d4673e40bf008801600d89061b0815605388f6242815e710801e011845a611818a04486a298083160af802a1bf85ae1c4947202f882a4da41138f88c3e93240c318f9c4102fc016710845a611811e921825239440b319381de091937e2e69381011c90e26a4037008810100bca5a0a5402300d80461e58016008802e044812a02f80b28d99e962898a4604c839a0658aa603080666ba41977a58a460a08b1622ca21239e82c104ce6ba09e81e102ccb2e02c81329ae827a2c588b20559f862548e7a28a881a11586a504cc2ca0e6821a0ae934a2608ace7b1933d02cc5662cb81267e5848a30c80b229b881a1048b1622ca212301842639f846a215891104ac0223b881960058046159896204c811200b8b2e00880361e585363a581aa07381e6334893239f8cf6071812a053a6ba269846a2b8857a2b98cae35490a281aa2ea436a475071c01606a856625881f22c58156241846a24a82a60a1801e1a9877a0cf82be07141f39ae82ce0198a8201d818e10d8259079ce922909ece8b6895e21d82cd073c016049919a7e5848a30c844224f8a6e02c87ce3a49dba37398de16581c506ae3667a584422928e91065cabe2b782ae2e48ad604c811200b802200d87963b88e7a0658126053a621065ce1a2b78abe0ab807600582ce2419d6e00585b251e81c605acade8218d9d04cc1120088645044c04600589fa1c7801604b80461f9802e2cb892e27e828e5d9824a0088796044919a7e5848a9798a6e1ea8b161778215044c1ce988402f005804602f856600880361e5802e09289fa63681122388a222928b160aa81f606a402f005804600ba36602f856600880361e58b6207985b20b2821a0ae816a07b814e07f840a0658cae04c8d5600c4133007813207c89a23679e6507fc2ca00b821a0aea3665d7868a32b84da72241ef26783b1079c01628e8b627ee988d00bc02e25941ab259899e08ba3660e68cae227844a69c9e320aa94ea06a40bf3b8802300d80463b780be00841ab0ae92e902fc01602f8b0a95b81aa29b86522278c260b29f9608682ba4d341ab2639d6633387fd02fe6ba2079f6275940233b78036011879600581fe07ba19600ba36600898da07989062ff8a7e1fe81aa05a87121b880be0879d8a7878dea781421f13c8f3e3619e0a30e93bd06ac6e206a821e1199a626998d923cf421f6859a0e3499a0906ada3668b8d2668a402f06a802e078402300d8ede01181fe07b814e8658b0a1b88b2a14d80168d9821e008827605a9832609847e60b421f0b2821a0ae816a32b8c0213c93be57588ae57241ef005a6ba2a9a6c607b41ff2c280160048156555a6ba22781ef309822900cc0320c541e79ae8b062418b4d063e4768f8a2ae29a90fa41ea49d04ce5c21a041133a4a0c211140371e58016044853e0f8a27204c803621899a500dc016011811214f83e21e5803689c8132063997a1728a0e663418f23281ee00583e20ed836606399be01e9e862838b6e67185d616999366688d1675b81c216399c21ce9791063c0160638bf61db846e67385fe13386c60c98f623f287660ac82ba64a81aa2c588b237085fe1b184ce2fd83263d88fca1d982ba64a82b61da8e5a3da8f5a3fa8f72607982223299da24487ae2ea885267a8c760b98e5e398842a00187d620e88263bc85ca1669061063d97265a846e65841331e5811214f8036232a27207b83b60f883e60d9801607f818e11b821e079824204c95ae70941e7005846e232809604c81e613396861728a0e79341e7079823e78a421f11b88ca6ff9d9a1338dc22e1418f07f8796) (ReplayFast.packedGroup 6 0x6e815e21641bb50c94360228c468c9418b0229431043c46250d9172865941e50c8db606e8a720628c3a091906637f810e30241bb0ac8b3a06fa19606e941d062cb06062943506ecb0630e8a5e50d8db627184623068dee419818b308818a509416705998fd057d43663f828e2c28c460ab40bb02e81ba7aa40bb3889eaa0a7a365022c35650b808a4ff80ba0a480ba02282025088b160d5942e29a815e091a60280c89ea35f8205057c9c602293fe3bb835606540bb362808a4ff942e302870244aa1de4f781c650d408b0578d9e2c48a9a2c4815e0a38eee0ab802e50b917227798fe57fa05e50d9a7a02280e202e415f05782469808209057ceee0d58d8a644990e50b8af229a8216074821a0578b3d086d06e41c86967b5906650d89ce80a87c64f78dbe7a8976a3ca8df637b802e4d9941e193826d057d42e2b184aa2ba8a4e7b1815a22589467319d1e117815d085c28e50b988a9568ac6293943622c8b16892420b3628eee0d58c0a7718bb663f420712a941e1f18f4e927420332a8ebe4ff8202239942e2c08a6a557420332a8ebe4ff802e29e820250b8b02557420332a88ca3af93fe2ce828a081824691482023b9420738496368fb42034ff802e8c9a1da07a85861ac81364f741ff05386e503cc0f20ab41f714980fd07cc2de51140cf033944d079c80220c847e1199985033d382033802d06fc4620a241af23f8925050c2de05f41337809686779403f9bc801606b803e050a6f2005865206f8132019807e01d8b7e62981de073e33688087bd06fe6f291481de314803e15c801504cc03e0508016234810100fc1329bc803e0319eb62c181423cb80161818c52914a1a62d582ca6af81de966821a92285e904cc03e0318142005810209f88b9031c07a04c403f5b3898e2dd9eb62c19582050a6f23cb80162cc87a21818c52914a1a66af803e0778a162888a261419aba04280c606f85ea0b2a48a08641bf91481de005807a25e86a506bcc0e01e818f07782e9051c7be0c741431f0859d02bc0ae06b412b00b812a0b48b96205934d04ac02e04a915a0b487524cb412b00ba0ea0118e121be812a0518dda4d38ec61a4876e36284160918a7e063814290486ba06f933e32a9e162f6a36106fd1321dd973a78283fa1e09cf9063ca7e376a0ea44c8b0a313818e06f877636b973a76041bf4cfa15a875418f26da0ea4d38d8a376802e29e912e44c84ae00986ba0d98336063933e8568afe31b8caa704902a43990f22828dba36ca18a419832627f8f5a30d973a41687ea22a86f64d0896a335891d063d34e36291321dd973a27f8163431a06a3298159051cdda4d38ec644c8b0a362841677682463138a7e051877636b973a77441474cfa15a8bb412b4d38ec61be876e4d487223b99ddd011c2d200bc12a4c0931a3b1802e4c780464488cfa87692fa0839e961998dbe0918a4a2be8d865a9820207492fe8c9a5ad04ac01600b931e011912204a92ea3cb820e0589316091930e2958d1a29692fd04ac02e4c7801604a93163b7923a9bc94428cba202503931a4bfa59a4c18ebe1c1a47904ac0161c48b3a00b931e011801604a8e220a386ea213931a0308cae193818e0918e4e36192ee0518e45063ccae0a3802e4c78e222cc8b125d98bb222c88ee23d930e25d9df504acb3a0ac801600b931e01192fe4c68a6a3af8d1a620930e063930a70a89864c1402f04a9302005871204a93020058cae04a930200b804644881be439a09207392fe030864e4c6a12e27592ea0838245073c1be073930e439a0924c692be33481e64c5802e011922e7598ab1079c12a0799301073c1be439a09207341e7362a1de19380c1073ce0a4fa931906fc02e3918d8a4c6412b04a92fa83a8cf904ace5644490aa04a817e4c58b0a1db8e5a06f930e337992e05689623e541bf2c2876e062c98e64b412b00b817e4c2870a1cd90e68248e564bea0ea2ac40474bd812a4c7802e073930205f93162c286ca33881be44490aa011930a32a818a3544047073930204a931e1b292f6338815a1c3856a32b9cf60119cf1073c12a4c7802e4bd912200581ce4c5931a36d8ce23c491121d490aa2ac8d3e8658c3a4c141cf00587124c6812a4c7802e4bd81ce439a0927baa0564bea0ea4ba41cf362916104ac12a4c681ce4c08f2e4c5a0ea4be912a1c792fd073c12a4bd876e1c28b4a87692fa1ac872675d412b04a801633e930104ad2f614e92ea07381e64c0802204a81f289d8a228cb41f300892f64bf874a1c1931a3af9ddd04ac712079812a4c041e71db8569073d2ea4bd81ce4bf874a1c19ce1073d2ea4bd8e2207387564bea2822288b61073ce222cc989e32b9d0626a8b160a388da0d241c787698fd05fc17e052931905fe10e05f41ab0288049065cd9e156417f0b6814a4d3402f396857d009c02605f802e0b6917500bc19645a817e46c801600b802626b87b62bc8ec29658706439873260e419705f91b2005802e1eb81660918d0e3b0902e)) (q (ReplayFast.packedGroup 6 0x786824276183fa062c8ce780418300884221e3417b0648177008806a1e3416b02484e60ae924e41f415702684ee5e541479379c11002e4de0ae8f663c9800904dc8a6123411304b821e12d410f2f2897103fc37e02584c63d540df0eb839278088a66e540cf1e09dd5031c41a14e9c3a2359cf1030c02a3bb40bf0b7a10e00b40b332784b502bc06604981a902ac8ee23140a723f807e234406b005871200aa45201a80167a180a602a80be03081de02b80b1030c01601a9e8600a84c102fc02a12740b30058652073842207940af005849600f9eb6560810a0c781463a680cd02ac0a6005806a7a1808200aa452007824a36780ae2aa840639384f603080aa2c19eb6560a1a6318a2a230a8d7a19240af0308c9a00aa45200580a601a9e860208b2a077856610f84f602a8b06560a1a60728b668a840ab005865211281ce32b99bd020c02a1e8406b020801628d806a0c2408302080a7167802a2c180160438b55020c02a029a4522c28d9e0208bed029e4522c28b523f48b55020c02a9148b52318806b07780c100dc02a3ba403361b8472037402b005802200d815e02c80ae029812e019844a2c5808200a986e11c8b72037818200c80fe02a818a558810a865a4ca01a82660c08712220858a12f40331e68b16005825600c9562062400b05d800a05e40a702b803600880be0fa806602c812e005986e00a81de26d815e1128b1609d80a68d481ba062866d029c01602c80ae02f844a01981de1a786aa3b8a19633380a629f88fe69ea41102bc0c602c8036008808204b801611c986e00a815e02b807623480de0aa82a62dc81ba2b8893a3898e4e1b9833a7ed81129498ee1044c8fe3338ee102bc0c6020802a04480ae90381dd044c08200a80b216b820200540c702c8036008808204b802a05780c6044818201d85ae00880c602c808200a803604b8112057818201da1f600880c602c808200a803604b811205780163328aaa0838da1044c01610c87e633240c7055813602c8036008808204b801600a8a62031893a3898b7e8c38d9e2f281d600581123608076234879297b87bd055c13602f86b6005808200d802208180b204b802a29880c6087893a1f98ade2af815e2ec81560899142196816a1fb8d0d05acbee5f48c6104dc0b200d8022020801600a8a62031816a1cc8205031c0c600d8082008801611c986e00a84b680285ad031c0b2020801604b802a7d4844d020c0be03180b20088036057801604d81de1a783ba37081a27aa808228982720d3831a84f40c702f80c604dc01625e80b204d830d031c0be19382fe0058e9607786aa1a783ba3038dc20318a0e2db826a90481d27a08a527d4a3528f88e069008d8a1c485f643393f102cc0221e6802200d810201e801602c828e0ee82e902cc02200d810202c801601e82ae2c4818d02cc0160a9897a077869e0ee81ea1b4404f73c9e0234a9e1100dc59e00d801e0784037013a27200d404f7e8804e8d48ee20089fa2013859e1e689067d49d4a8d48c8a2428ca2005a5268a48a0207780b2151863e3439d1104dc1362da8b165588aa904dc07a00580c62f99f4206340f702d9f95013e27200ac04e04b802a35b8022005a3ce61b847203d9f0a06f81c27dca3da0aa80761b696921e6862209d872a04d821a189881a65b41bf00a8d6e7c291de0ab40f7008801600a804e8f3847261b81be0be8156005812e03781822c581c27dca3da0a9804a1b696921e68622187a1f224086261a789de333951a43ba4ca2c39081013c2fa008810200d81e2167402b0be8216167802a078803500ac016085804e03d859e2c5802a8eb8016085804e1678b1607082ad03dc2161678b1600589b603d8036013822a2798a1a7e886da7ef40f71678b162cd828283a88f603d89ed08ac90a167402b085859e2c5821608b822a16782fa00880162428906093823e7e898da04ba20a1b682527ef9dc22cc985a61796920c582ae055879a393802a7a082561bf9466603936a563896e4de4253008969239c423f08ba20a00d422f005804e0a08035013cade2b28ad22b0804d08ac2161678b0608a89062ab404f1b5804d08ac2160058a3a1678b0623e821b7c282ae070a3ad081c2065c342171978016008970e040812e61b821600f821a08781ca2968d0e98098b5087ce2224e421b2c48d0d085c016008970e11c986e04082fa11e8d0e9808b121e281ca1b5894a94998b5072c8120728aa9082c5e21799b95081c51611f847673e42038028aa907ec3f6064403f3b7803d071c3fa06441bf2c588dd06ee352230418b02880aa1478ab614b416315280f1057c2ee0bd810104dd01a2b8410f24189a902ed3de03c9172062803a2c293b61ac802e043a32601d80ba4ff82be04d410f50c8dbe3af80f250c803a00b8a7a3628b3a37d81620a240f3118818a2ce80f24cd810e0a240f3843815d004cb1200481fa03c415f45c81ba0a0815e0918b1210e82ad06ed4324cd808a2ce810e06f415f00b9432) (ReplayFast.packedGroup 6 0x599be0d9801a73c802305e8499006c3660eb9a1e780401700283660039cf204982ee02b801a0059e01006c36601ba64608480a20418a9263898e60ea83827619c121488222217880e93340176878009003c1820648499002db96002800e005801a66f80a20d998e263997c278083760e7804a704401b0e883920dc8091005c00a00880160069c120098152281402708880f5006c01a0088016002815e73c9dd61e089be66f80ae0888489005c022006810273c815e00284ae143842e7049dd61e089be66f80ae0889cf21e0801615493364ff8f861d08ef65ae4023002801a049810273c815e0039b9663898e60099de601880221439c1200c99be03f823a1f28d2e6b482ce78688ee00a8112058403302880ae11280660888316934898a89f40236e5800a00380267798062049810273c98e263989361f987aa7e5829a81789022118aa61129c121f280fe66f401b008801a66f800e0029b96334803200580721218f423d49c8a3f3836270482f202d9ff212c80f67808bae2fc856e0f188ce786805a3128eee761801666f8992272824219f9529016c126208884277988fe01f87f62e089a500cc17615a40236e5801a66f800e00282e212b850213e9c127228bfa93a8c760498f5a3d180720099de61eb8bc24168d5e0078176008a53e0649d861049ad61738bca6b480767a09f727c282260d18671008db9612b801a66f800a1409c1293a8f5a3d1800e13e807200981763da8fce3d98f0e7228c762fe80227868d220719e01008dde61eb8fea02580520b88e9600881c67808bae04c88421f68af641680da3128db203a402723f807e2a9401b0028026334801a003800a6e5889a0fd81fa6b4805a15b850213e9c12722836279b8f428619e01003c00a334800e66f803203283f602793c9032ddf602ccd3273c40a70339365027c89a6b498e26398066100a01a0829e15024dcf27809ff27044033002800e66f80277619b966b585ce0079ad207080ad003c00a6e580ca00c9cf200993ee7fc800e7049d8619d83ce2e98bc22ef9de67859ad61738d6e6b49f727a089e28df400f009803273c800a6e59ff2704800e1219c89003c37200580520038236649402777d803273c93ee00998e600284fa63889da334813a24b89560a6840e20b8b6a7fc9c120259b960dc80521ea90de0699de68bf883669f9d8609080da3c1908e7f69dd5009db960029ff270483720149c8a003824276183fa05e400f135a4ea3d98f0e02580d1002c00a73c8032697800a73c800e66f9b960e48052024810204b98e2639802608d80fe0349c123c28f4601c80e67618d2a1749e027859ad61738c122f29ad2043809e02c4027697800a73c800e66f9b960e48052024810204b8cd200b80d6029824276180e6704811a12e8f5a2088fea048807600941237799ad207682463c098a623289a5039c00a73c8d2a78083d634b81b600a9e19035dcf20e484ca01c8f463e085520339cf101cd8ce0c19e0221a9de5012c19e761400f0029cf2003803334c9df5003c00a334800e00c83da01340330038366019800a040812e73c9a5e6e58cd2704809a0468f5a3d180260c19de621a804d003c0660029cf26979b960039c12026836a0468f5a3d180320c19de621b96960424033002810204b8cd2009c2ce14b8031003c00a3348122013400b6979b9663898e600299be019800e1219c8a7fd8f763d28ef60099df601c804a7048122989819e780886e7618bae779839e0189e7d01cc3660f28145012e4de0dd9e6e780402700299be00384863499e020ff8cd2006806663898e615b8026304a5029898866221885e806a53d009ccd214c400f334800a66f801a064800e0ff93c9006c0220609e1a0ff8189003c00a66f9a5e6e582e222d819207e9e020d983ca7618bae2fc9c129378f5a3dc800e112801a29b9c8a01c8c762de9de61af87ae4168d5e1649ad5003c3666979c129378f5a3fa9d860199b96232814e23f9de601887d63c08822271a53e1739ad60079ad20709fd21f4804a7cc80e5002c0ca05d99be6e59a5e024818e03581a20648366003802615a84ae13d9dd60029c11009c05202489162469df606b89a22679de620888ca009400f0d99b960149a5e0249c8a06a88ca00389162469df623f89a27798822009cbc2755400f13881160d980266e5805202482e205581727048f1e3c683c60038f7276181b206e41ab6979c8a13881160d9809200681aa05581727048f1a0f18f7276181bb2de9ad694f86be7c941ab24581ed068c4860569c8a5a38916246899e77d40d73a580922ce88e600b80d606484860569c8a04584e27fd8f7a3c9816e0ac82d20a240d7239802e0358366014824276183fa0f19e027048bae15a8e6693740d70d980520248cd212b85560909d860fe83c678093ca704907e3d98f0e03588222109de602988fe722899a0458916055418f6978cd21e388e600b81a20638191068c78e02484860569c8a5a389162468c8677d418f))))) (q (q (ReplayFast.packedGroup 6 0x12402b01f802e0b7813e00485be00a9349004c75200485be009407f0a3a08601c884e3438d9e1c280c278940770b7803b1d493f1008c2b2004c05a3628cce29f89b601c8b0a2ca807e43090c6434a18a3e3a06a400803a007803e01d801201785fa0a38e222d880222538486734403b33389629148e96271805a01c802e29e8b3a02185be0138042265898e144800a00e81d207f8c3a3b5880a36a8062212803201a8ca6375823215d85f101fe4523a58cce01c802e2ce805a7a8807602185be01389960028c3a01889fd01dccce26d8b0a2ca803e4cb805e18682a20a38e2202a9765009c05a0918d86009a32607480ee7b5a06243190f201d875204f80423be916501dc07200b8b0a016806e3af80061a489fe2d48c3a0024027091807200b805a00f869200993525368b9a1c38caa020402701c802e0168ebe0918afa2c280768d48026160821901dc02e00f86923af933204a932a1c68075017c046017801e1c2807e32a8752020c15a4cf407f29f89b62c28b2a00094d601f93320a0815a7da407f007805a3b1807200b86921d4812a4ca85421c68d8a545405f29f804601c8b0a2ca8cae1c3800229d82824cc812a4ca805e031407b07481da360824501dd33215086fa7358ef9009c0264cb404701c8045016c07646b805a1d4934d016c07601c802e0b4805901dd47e01680be2a5400f00385ed01cc00e239406f00380f101ac00e02e40670038089018c00e302405f0038569016c00e50c405700393dd014c00e4ff404f003942100fc00e4cd403b003942500cc00e4ee402300386b1006c00e059400b015802207c8022002875200640230148031002c022002813e49c4023013800a016944600e803e01586fa008403f015866600f402300c805a511a32600286be01380220179fea605405f003803a1ac405b01580320b78053843930500cc0324ce404f00893e100cc0560b6800a511803a0178055002c00a5134023002944e015803216f8056008803300ca1da58c403300c803a01640330138055002c00e3968ee651280529148032002828e2c282ae07480560e5824500ccea6015400b002800e01488e60158032017c5be016c05a550401b0169339002c00e0148e5a2c2992e01594021be801a0568906002401b00380561be917e3968b0a64b899a50ea1b232a90e6000a09226aa35a00693bd014c052015405b0b48057003941d014c142511404f0b6944500fc662550403358c80234ce802200ca10e00f97e6013872e83a976d013c18654f403f00ca10e05282de5514033843802200ca1da00f404b0038eee023403f5db82de53c403300a88165e682de543402b0038eee57f402736f80e9008cb964ce401b038819a0548359005d8fe003c06a00a811d002ccae000400700a8ee5000c00e006800a001803a00b803e7758b3a0009e1263894324ee8ebe0059e1a35f8e7a39190f24199ea24f7a0ea4cd828a1d293fe0a38c4e24a401b002800600e802e00f8b3a0009e1233f800e45c94325098ebe7868e7e0058d7e39190f243d906642a9ea261893de507a0ea0a2877636740173629e15003c00a001803e00340070029dd6001806a03c40071db8005002c78e00a800a003ddd6001c7821df9cf2761800615a856e0d983fa0fd83c60f79e0266f9c126e58bf602580528618bae3d08f3642387260ca40071e09cf20009e1212b850a14184fe6979c1272282ba0268116001816e3c78f1a3bd8f72421841e2d787160cc400b1e3800278480f239e8e0202e40070009e122519a5e15a84fe72281161419c1202684ae06483664b6816e2fd8f1e7808ef6071854e76140030019df600080b1001c00e0009cf200580a62588002001800e006800a35999be7618562090942e00b826267481d20919eda50c401b00199be003801a7618242239802d006c00e005801a4d988e600b82d22e59321006c002002c00a33483ee013400f0008081001c00a0008cd200183f2013400700180a20008cd25f0804d001c002006800a73c800e70483c2001400f6979cf27228c76005800a2fe800e7e2401b002848e002800273c800f22f800734a9e01000c00a000848200199be0f88182064400705d800a0009f367048096120801606483de0f99d86780824200384ae13e87a66979dd63d9816a3c38006034400f15a8481000dc8a0028022002800e66f80160f783e60ed9d8603e9c120908096135832a3d98f0e00b80d200099d201588227cf9de5003c00a0f8800d005c0160d9802200240170d9800a73c801666f83ae0379e021238a11005c00a01e9cf20059a5e0d982ee334801a0ef810a7048382780813622081f677d895a176401b00283663d7801a761825e0d9800a01e901673c801633498e26399c8a0099e020e09c1214a9245009c01a76182566b4825e0d9800a01e901699d9e160059a5e63898e62f488a61009ff639b8c5e3dd9de6208805d006c00a73c80160d98cd20ea83a60de9e0266f9c1204d8c1214a9879005c00a) (ReplayFast.packedGroup 4 0x4d2400f000803600b801e008801200b801e01c800e00080364fc948242d801a091401300b801e0048072003803600c934a4fc866a520403300b801e0008036008c17e0b69351007c05a007800200d85be008802a4cc4023003803600085be305932d007c05a00d80724d285be000401301c884d003c0020168012007800216f80360509351002c002011805e009400300e815a016806601a805a00d803e01b807200b8a7a00080528d4806215d85823628712008807a0918afa600400332b800e01c802e01a803600f804201b87060008a3a207800a1d280321e18bda2f5a5261ab400b32b8002207804201b806a376805a00e804a002877609187fa3619dd9012c8225378c3a774403b013803600f805a342805a2ce806500dc03617e806a01280be00d803a1cb8c7a324802e0618059001c006914403b46e875252040370a0803a015a1da01b80762ce82de3b4814200b941a821824600d819501de1da01f806d015c056456808201d802d020c05601c93f205093fa012805500ee05e015803a0b7814200ba03a4fe403b817915a00e407f0048059012c01e016401300485be83a9349004c07200b82d200480069148025004e1da44c8011007c01e004870a)) (ReplayFast.packedGroup 1 0x800e0b4800a003823600d801600082d2016802600a8005002c00e00080360b7800a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z479:=zu 9 0 [1,25,41] (by decide)
  have Z481:=zl 9 0 [8,11,13,1,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z730:=zu 14 0 [15,10,30] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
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
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1331:=zl 25 0 [24,27,17,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1377:=zu 26 0 [30,18,10] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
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
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1851:=zu 35 0 [33,43,51] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2023:=zu 38 1 [39,36,34] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2475:=zu 47 1 [45,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2736:=zu 53 0 [52,55,61] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2793:=zu 54 0 [55,50,38] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3061:=zu 59 0 [58,51,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3226:=zu 62 0 [60,54,30] (by decide)
  have Z3229:=zu 62 0 [58,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  intro h8 h16 h26 h56 h62 h70 h72 h78 h90 h94 h95 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u120 := (R u56 (m.sepC 55 (by decide)) 56)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s30013 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 35 3 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1035,(R (R (zp true [7,28,35] [] 0 0 (by decide)) u8 8) u72 72),Z1035,Z1035⟩,⟨Z1782,(zp true [41,47,62] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk49.2.1.1.1.1,(R (R (zp false [18,29,30] [] 0 0 (by decide)) u94 94) u95 95),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨(R Z189 u72 72),(zb 62 0 (by decide)),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1180,(zp true [11,26,47] [] 0 0 (by decide)),Z1180,Z1180⟩,⟨(R u70 Z1984 70),(zp false [51,53] [40] 1 0 (by decide)),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R Z2834 u120 120),(R (zp false [23,30,33] [] 0 0 (by decide)) u95 95),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z512,(R (zp true [14,59] [16] 1 0 (by decide)) u124 124),Z512,Z512⟩,⟨Z1368,(zp true [14,28,37] [] 0 0 (by decide)),Z1368,Z1368⟩,⟨bk43.1.2.2.2.1.1,(zp false [6,17,23] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3078,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z3078,Z3078⟩⟩,⟨⟨(R u26 Z894 26),(R (R (zp true [7,11,31] [] 0 0 (by decide)) u8 8) u72 72),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u62 (R u26 Z1526 26) 62),(zp true [22,28,31] [] 0 0 (by decide)),(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨bk109.2.2.1.1.1,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 42 0 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1089,(R (R (zp true [7,35,41] [] 0 0 (by decide)) u8 8) u72 72),Z1089,Z1089⟩,⟨Z1853,(zp false [17,20] [40] 1 0 (by decide)),Z1853,Z1853⟩,⟨(R u56 Z2647 56),(zp false [20,23,51] [] 0 0 (by decide)),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (R (zp true [7,19] [32] 0 1 (by decide)) u8 8) u72 72),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u56 Z1210 56),(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2032,(zp false [3,17,20] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨(R u56 Z2856 56),(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u16 Z582 16),(zp true [26,28] [16] 1 0 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1409 u95 95),(zp true [14,37,62] [] 0 0 (by decide)),(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R u62 Z3179 62),(R (zp false [30,53,57] [] 0 0 (by decide)) u95 95),(R u62 Z3179 62),(R u62 Z3179 62)⟩⟩,⟨⟨Z979,(R (R (zp true [7,14,38] [] 0 0 (by decide)) u8 8) u72 72),Z979,Z979⟩,⟨Z1584,(zp true [22,47,62] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨Z2475,(zp false [17,23,51] [] 0 0 (by decide)),Z2475,Z2475⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 48 0 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1122,(R (R (zp true [7,47,62] [] 0 0 (by decide)) u8 8) u72 72),Z1122,Z1122⟩,⟨Z1882,(zp false [20,24] [40] 1 0 (by decide)),Z1882,Z1882⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z340,(R (R (zp true [7,35] [32] 0 0 (by decide)) u8 8) u72 72),Z340,Z340⟩,⟨Z1293,(zp true [14,19,31] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨(R u56 Z2063 56),(zp false [3,20,51] [] 0 0 (by decide)),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u26 Z2956 26),(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [28,47] [16] 1 0 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u26 Z1427 26),(R (zp true [19,26,59] [] 0 0 (by decide)) u124 124),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨bk107.2.1.2.1.2.1,(zp false [9,17,24] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩,⟨⟨Z996,(R (R (zp true [7,19,62] [] 0 0 (by decide)) u8 8) u72 72),Z996,Z996⟩,⟨(R u16 Z1633 16),(zp true [26,41,62] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.1.1.2.1.2.1,(zp false [17,27,54] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 23 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 59 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1154,(zp true [11,21,22] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨bk109.1.1.2.2.2.1,(zp false [27,53] [40] 1 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R Z2783 u120 120),(zp false [20,53,63] [] 0 0 (by decide)),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [7,62] [32] 0 1 (by decide)) u8 8) u72 72),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u26 Z1318 26),(zp true [14,22,31] [] 0 0 (by decide)),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk43.2.2.1.2.2.2,(zp false [27,53,63] [] 0 0 (by decide)),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨(R (R Z773 u80 80) u95 95),(zp true [37,41] [16] 1 0 (by decide)),(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨Z1467,(zp true [19,41,62] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk109.1.2.2.1.2,(R (zp false [9,27,29] [] 0 0 (by decide)) u94 94),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(R u62 (zu 63 0 [61,59,47] (by decide)) 62)⟩,⟨⟨Z1019,(R (R (zp true [7,22,37] [] 0 0 (by decide)) u8 8) u72 72),Z1019,Z1019⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.1.1.2.2,(zp false [17,53,54] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 28 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 37 2 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1039,(R (R (zp true [7,28,47] [] 0 0 (by decide)) u8 8) u72 72),Z1039,Z1039⟩,⟨bk107.1.1.2.2.1.2,(zp false [3,23] [46] 0 1 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.2.1.1,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z194,(zb 62 3 (by decide)),Z194,Z194⟩,⟨Z1187,(zp true [11,28,37] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨Z1990,(zp false [57,63] [46] 0 1 (by decide)),Z1990,Z1990⟩,⟨(R Z2838 u120 120),(zp false [23,51,57] [] 0 0 (by decide)),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [19,37] [32] 0 1 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1381,(zp true [14,28,62] [] 0 0 (by decide)),Z1381,Z1381⟩,⟨(R u43 Z2225 43),(zp false [6,17,53] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u62 bk45.2.2.2.1.1 62),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),(R u62 bk45.2.2.2.1.1 62),(R u62 bk45.2.2.2.1.1 62)⟩⟩,⟨⟨Z932,(R (R (zp true [7,11,41] [] 0 0 (by decide)) u8 8) u72 72),Z932,Z932⟩,⟨(R u62 (R u26 Z1537 26) 62),(zp true [22,28,47] [] 0 0 (by decide)),(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [17,20,23] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(zb 3 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 42 4 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1094,(R (R (zp true [7,37,38] [] 0 0 (by decide)) u8 8) u72 72),Z1094,Z1094⟩,⟨Z1864,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z1864,Z1864⟩,⟨(R (R Z2675 u120 120) u124 124),(zp false [20,23,63] [] 0 0 (by decide)),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R (R (zp true [7,22] [32] 0 1 (by decide)) u8 8) u72 72),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R Z1222 u8 8),(zp true [11,37,47] [] 0 0 (by decide)),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2044,(R (zp false [3,17,30] [] 0 0 (by decide)) u95 95),Z2044,Z2044⟩,⟨(R u56 Z2864 56),(R (zp false [24,29,63] [] 0 0 (by decide)) u94 94),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z599,(zp true [26,35] [32] 0 1 (by decide)),Z599,Z599⟩,⟨(R u26 Z1414 26),(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨Z2242,(zp false [6,24,57] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨(R u62 Z3183 62),(zp false [33,53,63] [] 0 0 (by decide)),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z983,(R (R (zp true [7,14,62] [] 0 0 (by decide)) u8 8) u72 72),Z983,Z983⟩,⟨Z1588,(zp true [26,28,38] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨(R Z2484 u80 80),(zp false [17,23,63] [] 0 0 (by decide)),(R Z2484 u80 80),(R Z2484 u80 80)⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 51 4 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1128,(zp true [11,14,28] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z1886,(zp false [20,57] [40] 1 0 (by decide)),Z1886,Z1886⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z344,(R (R (zp true [7,38] [32] 0 0 (by decide)) u8 8) u72 72),Z344,Z344⟩,⟨(R Z1305 u90 90),(zp true [14,19,41] [] 0 0 (by decide)),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2080,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),Z2080,Z2080⟩,⟨(R u62 (R u26 Z2965 26) 62),(R (zp false [27,29,63] [] 0 0 (by decide)) u94 94),(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [28,62] [16] 1 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1432,(zp true [19,28,62] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk107.2.1.1.2.2.1,(zp false [9,17,63] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(R (zl 62 1 [60,58,54,46,30] (by decide)) u95 95)⟩,⟨⟨Z1001,(R (R (zp true [7,21,31] [] 0 0 (by decide)) u8 8) u72 72),Z1001,Z1001⟩,⟨Z1647,(R (zp true [28,31,59] [] 0 0 (by decide)) u124 124),Z1647,Z1647⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 25 2 (by decide))⟩⟩,⟨⟨⟨(R Z162 u8 8),(zb 59 3 (by decide)),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1160,(zp true [11,21,38] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z1955,(zp false [27,57] [46] 0 0 (by decide)),Z1955,Z1955⟩,⟨Z2787,(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),Z2787,Z2787⟩⟩,⟨⟨Z459,(zp true [11,47] [32] 0 1 (by decide)),Z459,Z459⟩,⟨(R u26 Z1322 26),(R (zp true [14,22,59] [] 0 0 (by decide)) u124 124),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2177,(R (zp false [3,30,54] [] 0 0 (by decide)) u95 95),Z2177,Z2177⟩,⟨bk107.2.2.1.2.2.2,(R (R (zp false [29,30,51] [] 0 0 (by decide)) u94 94) u95 95),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R u16 Z783 16),(zp true [41,47] [32] 0 1 (by decide)),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1489,(zp true [21,28,47] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(R u62 (zu 63 0 [61,47,31] (by decide)) 62)⟩,⟨⟨Z1023,(R (R (R (zp true [7,22,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z1023,Z1023⟩,⟨Z1746,(R (zp true [31,38,59] [] 0 0 (by decide)) u124 124),Z1746,Z1746⟩,⟨bk113.1.2.1.2.2.1,(zp false [18,20,23] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 31 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 38 2 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1064,(R (R (zp true [7,31,37] [] 0 0 (by decide)) u8 8) u72 72),Z1064,Z1064⟩,⟨Z1837,(zp false [3,53] [46] 0 0 (by decide)),Z1837,Z1837⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [18,30,63] [] 0 0 (by decide)) u95 95),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.1.1,(R (R (zp true [7,11] [16] 1 0 (by decide)) u8 8) u72 72),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨(R Z1196 u95 95),(R (zp true [11,28,59] [] 0 0 (by decide)) u124 124),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨Z2018,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z2018,Z2018⟩,⟨(R u56 Z2845 56),(R (zp false [24,27,29] [] 0 0 (by decide)) u94 94),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [19,62] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1389,(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),Z1389,Z1389⟩,⟨bk107.2.1.1.1.1,(zp false [6,20,27] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk109.2.2.2.2.1,(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨Z957,(R (R (zp true [7,14,19] [] 0 0 (by decide)) u8 8) u72 72),Z957,Z957⟩,⟨Z1576,(R (zp true [22,31,59] [] 0 0 (by decide)) u124 124),Z1576,Z1576⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [17,20,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 6 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 44 4 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1099,(R (R (zp true [7,37,62] [] 0 0 (by decide)) u8 8) u72 72),Z1099,Z1099⟩,⟨Z1870,(zp false [17,51] [40] 1 0 (by decide)),Z1870,Z1870⟩,⟨(R (R Z2679 u120 120) u124 124),(R (zp false [20,27,30] [] 0 0 (by decide)) u95 95),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z300,(R (R (zp true [7,26] [32] 0 1 (by decide)) u8 8) u72 72),Z300,Z300⟩,⟨Z1238,(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),Z1238,Z1238⟩,⟨Z2049,(zp false [3,18,20] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨Z2916,(zp false [24,39,51] [] 0 0 (by decide)),Z2916,Z2916⟩⟩,⟨⟨(R Z612 u80 80),(R (zp true [26,59] [16] 1 0 (by decide)) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1419,(zp true [19,22,38] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk43.2.1.2.1.1,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3229,(zp false [39,51,63] [] 0 0 (by decide)),Z3229,Z3229⟩⟩,⟨⟨Z988,(R (R (zp true [7,19,28] [] 0 0 (by decide)) u8 8) u72 72),Z988,Z988⟩,⟨Z1592,(zp true [26,31,37] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨(R u49 Z2505 49),(zp false [17,24,54] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 18 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 55 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u70 Z1137 70),(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1890,(R (zp false [23,30] [46] 0 1 (by decide)) u95 95),Z1890,Z1890⟩,⟨Z2734,(R (zp false [20,30,51] [] 0 0 (by decide)) u95 95),Z2734,Z2734⟩⟩,⟨⟨(R Z348 u72 72),(R (R (zp true [7,47] [16] 1 0 (by decide)) u8 8) u72 72),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u26 Z1310 26),(zp true [14,21,22] [] 0 0 (by decide)),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R (R Z2100 u72 72) u120 120),(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨(R (R Z2996 u90 90) u124 124),(R (zp false [27,30,57] [] 0 0 (by decide)) u95 95),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [31,47] [32] 0 1 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1445,(zp true [19,35,41] [] 0 0 (by decide)),Z1445,Z1445⟩,⟨bk45.2.1.1.1.1,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(R u62 (zu 63 0 [62,61,47] (by decide)) 62)⟩,⟨⟨Z1005,(R (R (zp true [7,21,41] [] 0 0 (by decide)) u8 8) u72 72),Z1005,Z1005⟩,⟨(R (R (R Z1675 u80 80) u94 94) u95 95),(zp true [28,37,62] [] 0 0 (by decide)),(R (R (R Z1675 u80 80) u94 94) u95 95),(R (R (R Z1675 u80 80) u94 94) u95 95)⟩,⟨(R u113 Z2521 113),(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 26 1 (by decide))⟩⟩,⟨⟨⟨(R Z167 u8 8),(m.conC 1 (by decide)),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1164,(zp true [11,22,37] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨(R Z1969 u6 6),(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u56 Z2796 56),(R (R (zp false [23,29,30] [] 0 0 (by decide)) u94 94) u95 95),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z481 u14 14),(R (zp true [11,59] [32] 0 1 (by decide)) u124 124),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u26 Z1326 26),(zp true [14,26,37] [] 0 0 (by decide)),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2201,(zp false [3,51,53] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨(R Z3047 u124 124),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R (R Z1514 u94 94) u95 95),(R (zp true [21,41,59] [] 0 0 (by decide)) u124 124),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨(R u109 Z2328 109),(R (zp false [9,30,57] [] 0 0 (by decide)) u95 95),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R (R (R (zl 63 1 [62,61,59,55,47] (by decide)) u120 120) u124 124) u126 126)⟩,⟨⟨Z1027,(R (R (zp true [7,26,35] [] 0 0 (by decide)) u8 8) u72 72),Z1027,Z1027⟩,⟨Z1768,(zp true [35,41,62] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk113.2.1.1.1.1,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(m.conC 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 41 2 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1076,(R (R (R (zp true [7,31,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z1076,Z1076⟩,⟨Z1849,(zp false [6,53] [40] 1 0 (by decide)),Z1849,Z1849⟩,⟨(R u56 Z2633 56),(zp false [18,51,53] [] 0 0 (by decide)),(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(R (R (zp true [7,14] [16] 1 0 (by decide)) u8 8) u72 72),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨(R Z1200 u95 95),(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z2025,(zp false [3,9,20] [] 0 0 (by decide)),Z2025,Z2025⟩,⟨(R u56 Z2850 56),(zp false [24,27,54] [] 0 0 (by decide)),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [21,38] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1400,(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),Z1400,Z1400⟩,⟨bk107.1.2.2.1.1,(zp false [6,20,53] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R u62 Z3169 62),(R (zp false [30,39,53] [] 0 0 (by decide)) u95 95),(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨Z962,(R (R (zp true [7,14,28] [] 0 0 (by decide)) u8 8) u72 72),Z962,Z962⟩,⟨Z1580,(zp true [22,38,41] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [17,20,63] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 11 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 47 2 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1106,(R (R (zp true [7,41,47] [] 0 0 (by decide)) u8 8) u72 72),Z1106,Z1106⟩,⟨Z1877,(zp false [17,57] [40] 1 0 (by decide)),Z1877,Z1877⟩,⟨bk49.2.1.2.2.2.2,(zp false [20,27,53] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R Z323 u8 8),(R (R (zp true [7,31] [16] 1 0 (by decide)) u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (zp true [11,59,62] [] 0 0 (by decide)) u124 124),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u56 Z2055 56),(zp false [3,18,53] [] 0 0 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨bk113.2.2.2.2.1.2,(zp false [24,57,63] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R Z616 u80 80),(zp true [28,35] [16] 1 0 (by decide)),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1423,(zp true [19,26,28] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk43.2.1.1.2.2.2,(zp false [6,39,53] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3236,(zp false [51,57,63] [] 0 0 (by decide)),Z3236,Z3236⟩⟩,⟨⟨Z992,(R (R (zp true [7,19,38] [] 0 0 (by decide)) u8 8) u72 72),Z992,Z992⟩,⟨Z1626,(zp true [26,35,62] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [17,27,30] [] 0 0 (by decide)) u95 95),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 55 4 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1149,(zp true [11,19,35] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨bk109.1.1.2.1.1,(zp false [23,53] [46] 0 1 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u56 Z2750 56),(zp false [20,51,53] [] 0 0 (by decide)),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z406,(R (R (R (zp true [7,59] [32] 0 0 (by decide)) u8 8) u72 72) u124 124),Z406,Z406⟩,⟨(R u26 Z1314 26),(R (zp true [14,21,59] [] 0 0 (by decide)) u124 124),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(R (R (zp false [3,29,30] [] 0 0 (by decide)) u94 94) u95 95),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨bk43.2.2.2.2.1.1,(zp false [27,39,57] [] 0 0 (by decide)),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩,⟨⟨Z724,(zp true [35,41] [32] 0 1 (by decide)),Z724,Z724⟩,⟨(R (R Z1462 u90 90) u124 124),(zp true [19,37,41] [] 0 0 (by decide)),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u45 Z2312 45),(zp false [9,24,27] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zu 63 0 [62,59,31] (by decide))⟩,⟨⟨Z1009,(R (R (zp true [7,22,26] [] 0 0 (by decide)) u8 8) u72 72),Z1009,Z1009⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp true [28,47,62] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk49.1.2.2.1.2.2,(zp false [17,39,51] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 28 0 (by decide))⟩⟩,⟨⟨⟨Z181,(zb 61 2 (by decide)),Z181,Z181⟩,⟨Z1168,(zp true [11,26,35] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨(R u70 Z1976 70),(R (zp false [29,63] [40] 1 0 (by decide)) u94 94),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2828,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),Z2828,Z2828⟩⟩,⟨⟨(R u78 Z498 78),(zp true [14,35] [16] 1 0 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u26 Z1331 26),(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),(R u26 Z1331 26),(R u26 Z1331 26)⟩,⟨Z2205,(zp false [3,53,63] [] 0 0 (by decide)),Z2205,Z2205⟩,⟨Z3074,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z3074,Z3074⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [7,11,21] [] 0 0 (by decide)) u8 8) u72 72),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R Z1518 u95 95),(zp true [22,26,31] [] 0 0 (by decide)),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u62 bk45.2.2.1.1.2.2 62),(zp false [9,57,63] [] 0 0 (by decide)),(R u62 bk45.2.2.1.1.2.2 62),(R u62 bk45.2.2.1.1.2.2 62)⟩,(zb 0 2 (by decide))⟩,⟨⟨Z1031,(R (R (zp true [7,26,47] [] 0 0 (by decide)) u8 8) u72 72),Z1031,Z1031⟩,⟨Z1775,(R (zp true [37,47,59] [] 0 0 (by decide)) u124 124),Z1775,Z1775⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [18,24,30] [] 0 0 (by decide)) u95 95),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 35 4 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z1036,(R (R (zp true [7,28,37] [] 0 0 (by decide)) u8 8) u72 72),Z1036,Z1036⟩,⟨Z1784,(R (zp true [47,59,62] [] 0 0 (by decide)) u124 124),Z1784,Z1784⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R Z190 u72 72),(m.conC 6 (by decide)),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1181,(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),Z1181,Z1181⟩,⟨(R u70 Z1985 70),(zp false [51,57] [40] 1 0 (by decide)),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R Z2835 u120 120),(R (zp false [23,30,53] [] 0 0 (by decide)) u95 95),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [14,62] [16] 1 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1369,(zp true [14,28,41] [] 0 0 (by decide)),Z1369,Z1369⟩,⟨bk43.1.2.2.1.2.2,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨Z3105,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z3105,Z3105⟩⟩,⟨⟨Z906,(R (R (zp true [7,11,35] [] 0 0 (by decide)) u8 8) u72 72),Z906,Z906⟩,⟨(R u62 Z1528 62),(zp true [22,28,35] [] 0 0 (by decide)),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨bk109.2.1.2.2.2.2,(zp false [17,18,51] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,(zb 3 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 42 1 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1090,(R (R (zp true [7,35,47] [] 0 0 (by decide)) u8 8) u72 72),Z1090,Z1090⟩,⟨Z1856,(zp false [17,20] [46] 0 1 (by decide)),Z1856,Z1856⟩,⟨Z2648,(zp false [20,23,53] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (R (zp true [7,21] [16] 1 0 (by decide)) u8 8) u72 72),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u56 Z1214 56),(zp true [11,35,62] [] 0 0 (by decide)),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2034,(zp false [3,17,23] [] 0 0 (by decide)),Z2034,Z2034⟩,⟨(R u56 Z2859 56),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z589,(zp true [26,28] [32] 0 1 (by decide)),Z589,Z589⟩,⟨(R Z1411 u95 95),(zp true [14,41,47] [] 0 0 (by decide)),(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [6,23,30] [] 0 0 (by decide)) u95 95),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R u62 Z3180 62),(R (zp false [30,57,63] [] 0 0 (by decide)) u95 95),(R u62 Z3180 62),(R u62 Z3180 62)⟩⟩,⟨⟨Z980,(R (R (zp true [7,14,41] [] 0 0 (by decide)) u8 8) u72 72),Z980,Z980⟩,⟨Z1585,(R (zp true [22,59,62] [] 0 0 (by decide)) u124 124),Z1585,Z1585⟩,⟨Z2478,(zp false [17,23,53] [] 0 0 (by decide)),Z2478,Z2478⟩,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 48 1 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u70 Z1124 70),(R (R (R (zp true [7,59,62] [] 0 0 (by decide)) u8 8) u72 72) u124 124),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1883,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),Z1883,Z1883⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z341,(R (R (zp true [7,35] [32] 0 1 (by decide)) u8 8) u72 72),Z341,Z341⟩,⟨(R Z1301 u90 90),(zp true [14,19,35] [] 0 0 (by decide)),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u56 Z2066 56),(zp false [3,20,53] [] 0 0 (by decide)),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u62 Z2958 62),(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [28,47] [32] 0 1 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u26 Z1428 26),(zp true [19,26,62] [] 0 0 (by decide)),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨bk107.2.1.2.1.1,(zp false [9,17,27] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(R (zl 62 1 [63,60,58,46,30] (by decide)) u95 95)⟩,⟨⟨Z997,(R (R (zp true [7,21,22] [] 0 0 (by decide)) u8 8) u72 72),Z997,Z997⟩,⟨(R u16 Z1637 16),(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk113.1.1.2.1.1,(zp false [17,27,57] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 23 2 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 59 1 (by decide)),Z139,Z139⟩,⟨Z1155,(zp true [11,21,26] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z1939,(zp false [27,54] [40] 1 0 (by decide)),Z1939,Z1939⟩,⟨(R (R Z2784 u120 120) u126 126),(zp false [20,57,63] [] 0 0 (by decide)),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [11,14] [16] 1 0 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u26 Z1319 26),(zp true [14,22,37] [] 0 0 (by decide)),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2155,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),Z2155,Z2155⟩,⟨bk43.2.2.2.2.2.1,(zp false [27,57,63] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R (R Z774 u80 80) u95 95),(zp true [37,41] [32] 0 1 (by decide)),(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨Z1468,(R (zp true [19,47,59] [] 0 0 (by decide)) u124 124),Z1468,Z1468⟩,⟨bk109.2.1.1.2.2.2,(zp false [9,27,53] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(R u62 (zu 63 0 [61,59,31] (by decide)) 62)⟩,⟨⟨Z1020,(R (R (zp true [7,22,38] [] 0 0 (by decide)) u8 8) u72 72),Z1020,Z1020⟩,⟨Z1731,(zp true [31,37,41] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.1.2.2.1.1,(zp false [17,53,57] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 30 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 37 3 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1041,(R (R (R (zp true [7,28,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z1041,Z1041⟩,⟨bk107.1.1.2.2.1.1,(zp false [3,51] [40] 1 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 62 4 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1190,(zp true [11,28,38] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨Z1996,(zp false [3,6,17] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨(R u56 Z2841 56),(zp false [23,53,57] [] 0 0 (by decide)),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [19,38] [16] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1383,(zp true [14,31,35] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨bk107.1.2.2.2.2.1,(zp false [6,17,54] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R Z933 u90 90),(R (R (zp true [7,11,47] [] 0 0 (by decide)) u8 8) u72 72),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1573,(R (zp true [22,28,59] [] 0 0 (by decide)) u124 124),Z1573,Z1573⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [17,20,27] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(zb 6 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 44 0 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1095,(R (R (zp true [7,37,41] [] 0 0 (by decide)) u8 8) u72 72),Z1095,Z1095⟩,⟨Z1866,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),Z1866,Z1866⟩,⟨(R (R Z2676 u120 120) u124 124),(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R (R (zp true [7,26] [16] 0 0 (by decide)) u8 8) u72 72),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1228,(R (zp true [11,37,59] [] 0 0 (by decide)) u124 124),Z1228,Z1228⟩,⟨Z2046,(zp false [3,17,51] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨(R u56 Z2865 56),(R (zp false [24,30,51] [] 0 0 (by decide)) u95 95),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z605,(zp true [26,37] [32] 0 1 (by decide)),Z605,Z605⟩,⟨(R u26 Z1415 26),(R (zp true [14,59,62] [] 0 0 (by decide)) u124 124),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨bk43.2.1.2.1.2.2,(zp false [6,27,53] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R u62 Z3184 62),(zp false [33,57,63] [] 0 0 (by decide)),(R u62 Z3184 62),(R u62 Z3184 62)⟩⟩,⟨⟨Z984,(R (R (zp true [7,19,21] [] 0 0 (by decide)) u8 8) u72 72),Z984,Z984⟩,⟨Z1589,(zp true [26,28,41] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨(R Z2485 u80 80),(zp false [17,24,27] [] 0 0 (by decide)),(R Z2485 u80 80),(R Z2485 u80 80)⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 51 5 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u70 Z1131 70),(zp true [11,14,35] [] 0 0 (by decide)),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1887,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z1887,Z1887⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [20,29,63] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z345,(R (R (zp true [7,38] [32] 0 1 (by decide)) u8 8) u72 72),Z345,Z345⟩,⟨Z1306,(zp true [14,19,47] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2086,(zp false [3,23,51] [] 0 0 (by decide)),Z2086,Z2086⟩,⟨(R (R Z2993 u124 124) u126 126),(R (zp false [27,30,51] [] 0 0 (by decide)) u95 95),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [31,35] [32] 0 1 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1433,(zp true [19,31,37] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk45.1.2.2.2.2.2,(zp false [9,20,27] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,(m.sepC 63 (by decide))⟩,⟨⟨Z1002,(R (R (zp true [7,21,35] [] 0 0 (by decide)) u8 8) u72 72),Z1002,Z1002⟩,⟨Z1669,(zp true [28,35,41] [] 0 0 (by decide)),Z1669,Z1669⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 25 4 (by decide))⟩⟩,⟨⟨⟨(R Z164 u8 8),(zb 59 4 (by decide)),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1161,(zp true [11,21,47] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z1964,(R (R (zp false [29,30] [46] 0 1 (by decide)) u94 94) u95 95),Z1964,Z1964⟩,⟨(R u56 Z2790 56),(R (zp false [23,27,30] [] 0 0 (by decide)) u95 95),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u26 Z469 26),(R (zp true [11,59] [16] 0 0 (by decide)) u124 124),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u26 Z1323 26),(zp true [14,22,62] [] 0 0 (by decide)),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2178,(R (zp false [3,30,57] [] 0 0 (by decide)) u95 95),Z2178,Z2178⟩,⟨bk107.2.2.2.2.2.2,(R (R (zp false [29,30,53] [] 0 0 (by decide)) u94 94) u95 95),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R u16 Z784 16),(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1509,(R (zp true [21,28,59] [] 0 0 (by decide)) u124 124),Z1509,Z1509⟩,⟨bk109.1.2.1.2.1,(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(R u56 (zu 63 0 [59,55,47] (by decide)) 56)⟩,⟨⟨Z1024,(R (R (zp true [7,22,62] [] 0 0 (by decide)) u8 8) u72 72),Z1024,Z1024⟩,⟨Z1754,(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),Z1754,Z1754⟩,⟨bk113.1.2.2.2.2.1,(zp false [18,20,27] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 31 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 38 3 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1065,(R (R (zp true [7,31,38] [] 0 0 (by decide)) u8 8) u72 72),Z1065,Z1065⟩,⟨Z1840,(zp false [6,17] [40] 1 0 (by decide)),Z1840,Z1840⟩,⟨bk113.2.1.1.1.2.1,(zp false [18,33,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(R (R (zp true [7,11] [32] 0 0 (by decide)) u8 8) u72 72),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨Z1197,(zp true [11,28,62] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨Z2020,(R (zp false [3,6,30] [] 0 0 (by decide)) u95 95),Z2020,Z2020⟩,⟨(R u56 Z2846 56),(R (zp false [24,27,30] [] 0 0 (by decide)) u95 95),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [21,37] [16] 1 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1390,(zp true [14,35,37] [] 0 0 (by decide)),Z1390,Z1390⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [29,57,63] [] 0 0 (by decide)) u94 94),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z958,(R (R (zp true [7,14,21] [] 0 0 (by decide)) u8 8) u72 72),Z958,Z958⟩,⟨Z1577,(zp true [22,35,37] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [17,20,51] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 6 4 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(m.conC 4 (by decide)),(R u70 bk65.1.2.1.2.1.2 70),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨Z1100,(R (R (zp true [7,38,41] [] 0 0 (by decide)) u8 8) u72 72),Z1100,Z1100⟩,⟨Z1873,(zp false [17,51] [46] 0 1 (by decide)),Z1873,Z1873⟩,⟨(R (R Z2680 u120 120) u124 124),(zp false [20,27,33] [] 0 0 (by decide)),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z315,(R (R (zp true [7,28] [16] 1 0 (by decide)) u8 8) u72 72),Z315,Z315⟩,⟨(R (R Z1250 u72 72) u120 120),(zp true [11,41,62] [] 0 0 (by decide)),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2051,(zp false [3,18,23] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨bk113.2.2.2.1.2.2,(zp false [24,51,57] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R Z613 u80 80),(zp true [26,62] [16] 1 0 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1420,(zp true [19,22,41] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3232,(zp false [39,53,57] [] 0 0 (by decide)),Z3232,Z3232⟩⟩,⟨⟨Z989,(R (R (zp true [7,19,31] [] 0 0 (by decide)) u8 8) u72 72),Z989,Z989⟩,⟨Z1593,(R (zp true [26,31,59] [] 0 0 (by decide)) u124 124),Z1593,Z1593⟩,⟨bk113.1.1.1.2.1,(zp false [17,24,57] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 18 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 55 2 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u70 Z1140 70),(zp true [11,14,62] [] 0 0 (by decide)),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨bk45.1.1.2.2.1,(zp false [23,39] [46] 0 1 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (zp false [20,30,53] [] 0 0 (by decide)) u95 95),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R Z349 u72 72),(R (R (zp true [7,47] [32] 0 0 (by decide)) u8 8) u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u26 Z1311 26),(zp true [14,21,37] [] 0 0 (by decide)),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R (R Z2101 u72 72) u120 120),(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,⟨(R (R Z2997 u90 90) u126 126),(zp false [27,33,53] [] 0 0 (by decide)),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1447,(zp true [19,35,47] [] 0 0 (by decide)),Z1447,Z1447⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [9,23,30] [] 0 0 (by decide)) u95 95),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(R u62 (zu 63 0 [62,61,31] (by decide)) 62)⟩,⟨⟨Z1006,(R (R (zp true [7,21,47] [] 0 0 (by decide)) u8 8) u72 72),Z1006,Z1006⟩,⟨(R (R Z1676 u80 80) u95 95),(zp true [28,41,47] [] 0 0 (by decide)),(R (R Z1676 u80 80) u95 95),(R (R Z1676 u80 80) u95 95)⟩,⟨Z2522,(R (zp false [17,30,51] [] 0 0 (by decide)) u95 95),Z2522,Z2522⟩,(zb 26 2 (by decide))⟩⟩,⟨⟨⟨Z175,(zb 61 0 (by decide)),Z175,Z175⟩,⟨Z1165,(zp true [11,22,38] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨Z1970,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),Z1970,Z1970⟩,⟨(R u56 Z2797 56),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u78 Z486 78),(zp true [14,21] [16] 1 0 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u26 Z1327 26),(zp true [14,26,38] [] 0 0 (by decide)),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2202,(zp false [3,51,57] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨Z3061,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z3061,Z3061⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [47,62] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R (R Z1515 u94 94) u95 95),(R (zp true [21,47,59] [] 0 0 (by decide)) u124 124),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨Z2329,(zp false [9,51,57] [] 0 0 (by decide)),Z2329,Z2329⟩,(R (R (R (zl 63 1 [62,61,59,55,31] (by decide)) u120 120) u124 124) u126 126)⟩,⟨⟨Z1028,(R (R (zp true [7,26,37] [] 0 0 (by decide)) u8 8) u72 72),Z1028,Z1028⟩,⟨Z1771,(zp true [35,47,62] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [18,23,30] [] 0 0 (by decide)) u95 95),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 33 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 41 3 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1077,(R (R (zp true [7,31,62] [] 0 0 (by decide)) u8 8) u72 72),Z1077,Z1077⟩,⟨Z1850,(zp false [6,57] [40] 1 0 (by decide)),Z1850,Z1850⟩,⟨(R u56 Z2639 56),(zp false [18,53,57] [] 0 0 (by decide)),(R u56 Z2639 56),(R u56 Z2639 56)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (R (zp true [7,14] [32] 0 0 (by decide)) u8 8) u72 72),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1201,(zp true [11,35,37] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z2026,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),Z2026,Z2026⟩,⟨(R u56 Z2851 56),(zp false [24,27,57] [] 0 0 (by decide)),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨Z565,(zp true [21,62] [16] 1 0 (by decide)),Z565,Z565⟩,⟨Z1401,(zp true [14,37,41] [] 0 0 (by decide)),Z1401,Z1401⟩,⟨bk107.2.1.1.1.2.2,(zp false [6,20,54] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R u62 Z3171 62),(R (zp false [30,51,53] [] 0 0 (by decide)) u95 95),(R u62 Z3171 62),(R u62 Z3171 62)⟩⟩,⟨⟨Z967,(R (R (zp true [7,14,31] [] 0 0 (by decide)) u8 8) u72 72),Z967,Z967⟩,⟨Z1581,(zp true [22,41,47] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [17,23,24] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 11 4 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zb 47 3 (by decide)),(R u70 bk65.1.2.2.1.2.1 70),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨Z1108,(R (R (R (zp true [7,41,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z1108,Z1108⟩,⟨Z1879,(zp false [18,23] [46] 0 1 (by decide)),Z1879,Z1879⟩,⟨bk49.2.2.1.2.1,(zp false [20,27,54] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R Z324 u8 8),(R (R (zp true [7,31] [32] 0 0 (by decide)) u8 8) u72 72),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1254,(zp true [14,19,22] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨(R u56 Z2057 56),(zp false [3,20,27] [] 0 0 (by decide)),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨bk113.2.2.2.2.2.2,(R (R (zp false [27,29,30] [] 0 0 (by decide)) u94 94) u95 95),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R Z617 u80 80),(zp true [28,35] [32] 0 1 (by decide)),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u26 Z1424 26),(zp true [19,26,35] [] 0 0 (by decide)),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨bk43.2.1.1.2.2.1,(zp false [6,51,53] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3238,(zp false [53,54,57] [] 0 0 (by decide)),Z3238,Z3238⟩⟩,⟨⟨Z993,(R (R (zp true [7,19,41] [] 0 0 (by decide)) u8 8) u72 72),Z993,Z993⟩,⟨Z1627,(zp true [26,37,47] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨bk113.1.1.1.1.2.1,(zp false [17,27,39] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 56 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1151,(zp true [11,19,38] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨bk109.1.1.2.2.1,(zp false [23,57] [40] 1 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R u62 Z2754 62),(zp false [20,51,57] [] 0 0 (by decide)),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (R (zp true [7,59] [32] 0 1 (by decide)) u8 8) u72 72) u124 124),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u26 Z1315 26),(zp true [14,21,62] [] 0 0 (by decide)),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk43.2.2.2.2.1.2,(zp false [27,51,53] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R u16 Z730 16),(zp true [35,47] [32] 0 1 (by decide)),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨(R (R Z1463 u90 90) u124 124),(zp true [19,37,47] [] 0 0 (by decide)),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(R u56 (zu 63 0 [62,55,47] (by decide)) 56)⟩,⟨⟨Z1016,(R (R (zp true [7,22,28] [] 0 0 (by decide)) u8 8) u72 72),Z1016,Z1016⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (zp true [28,59,62] [] 0 0 (by decide)) u124 124),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk49.1.2.2.1.2.1,(zp false [17,39,53] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 28 1 (by decide))⟩⟩,⟨⟨⟨Z182,(zb 61 3 (by decide)),Z182,Z182⟩,⟨Z1175,(zp true [11,26,37] [] 0 0 (by decide)),Z1175,Z1175⟩,⟨(R u70 Z1979 70),(R (zp false [29,63] [46] 0 0 (by decide)) u94 94),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2830,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z2830,Z2830⟩⟩,⟨⟨Z500,(zp true [14,35] [32] 0 1 (by decide)),Z500,Z500⟩,⟨(R u26 Z1333 26),(zp true [14,26,62] [] 0 0 (by decide)),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2206,(zp false [3,57,63] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨Z3075,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Z3075,Z3075⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [7,11,22] [] 0 0 (by decide)) u8 8) u72 72),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u26 Z1520 26),(zp true [22,26,37] [] 0 0 (by decide)),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨bk45.2.1.2.2.1,(zp false [17,18,20] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(m.conC 2 (by decide))⟩,⟨⟨Z1032,(R (R (R (zp true [7,26,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z1032,Z1032⟩,⟨Z1779,(zp true [37,47,62] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 37 0 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1037,(R (R (zp true [7,28,38] [] 0 0 (by decide)) u8 8) u72 72),Z1037,Z1037⟩,⟨bk43.1.1.2.1.2.2,(zp false [3,17] [40] 1 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.2.2.1,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨(R Z192 u72 72),(zb 62 1 (by decide)),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1184,(zp true [11,26,62] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨(R u70 Z1988 70),(zp false [53,57] [40] 1 0 (by decide)),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R Z2836 u120 120),(R (zp false [23,30,57] [] 0 0 (by decide)) u95 95),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [19,35] [16] 0 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1371,(zp true [14,28,47] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk43.1.2.1.2.2.2,(zp false [6,17,39] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R u62 bk45.2.2.2.2.1.1 62),(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),(R u62 bk45.2.2.2.2.1.1 62),(R u62 bk45.2.2.2.2.1.1 62)⟩⟩,⟨⟨(R Z930 u90 90),(R (R (zp true [7,11,37] [] 0 0 (by decide)) u8 8) u72 72),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u62 (R u26 Z1532 26) 62),(zp true [22,28,37] [] 0 0 (by decide)),(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [17,18,53] [] 0 0 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(zb 3 1 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 42 2 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1091,(R (R (R (zp true [7,35,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z1091,Z1091⟩,⟨Z1858,(zp false [17,23] [40] 1 0 (by decide)),Z1858,Z1858⟩,⟨Z2652,(zp false [20,23,54] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R (R (zp true [7,21] [32] 0 1 (by decide)) u8 8) u72 72),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u56 Z1216 56),(zp true [11,37,38] [] 0 0 (by decide)),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2038,(zp false [3,17,27] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨(R u56 Z2861 56),(R (zp false [24,29,54] [] 0 0 (by decide)) u94 94),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z593,(zp true [26,31] [16] 1 0 (by decide)),Z593,Z593⟩,⟨(R Z1412 u95 95),(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨bk107.2.1.1.2.1.2,(zp false [6,23,54] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R u62 Z3181 62),(zp false [33,51,57] [] 0 0 (by decide)),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z981,(R (R (zp true [7,14,47] [] 0 0 (by decide)) u8 8) u72 72),Z981,Z981⟩,⟨Z1586,(zp true [26,28,31] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨Z2482,(zp false [17,23,54] [] 0 0 (by decide)),Z2482,Z2482⟩,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 48 4 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1125,(zp true [11,14,22] [] 0 0 (by decide)),Z1125,Z1125⟩,⟨Z1884,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),Z1884,Z1884⟩,⟨bk113.2.2.1.1.1,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z342,(R (R (zp true [7,37] [32] 0 0 (by decide)) u8 8) u72 72),Z342,Z342⟩,⟨(R Z1302 u90 90),(zp true [14,19,37] [] 0 0 (by decide)),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2076,(zp false [3,20,54] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨(R u62 (R u26 Z2959 26) 62),(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),(R u62 (R u26 Z2959 26) 62),(R u62 (R u26 Z2959 26) 62)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (zp true [28,59] [16] 1 0 (by decide)) u124 124),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u26 Z1429 26),(zp true [19,28,41] [] 0 0 (by decide)),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(R (zl 62 1 [63,60,54,46,30] (by decide)) u95 95)⟩,⟨⟨Z998,(R (R (zp true [7,21,26] [] 0 0 (by decide)) u8 8) u72 72),Z998,Z998⟩,⟨(R u16 Z1639 16),(zp true [26,47,62] [] 0 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk113.1.2.1.1.1,(R (R (zp false [17,29,30] [] 0 0 (by decide)) u94 94) u95 95),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 25 0 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 59 2 (by decide)),Z141,Z141⟩,⟨Z1158,(zp true [11,21,28] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z1943,(zp false [27,57] [40] 0 0 (by decide)),Z1943,Z1943⟩,⟨(R Z2785 u126 126),(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [11,28] [32] 0 1 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R u26 Z1320 26),(zp true [14,22,38] [] 0 0 (by decide)),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2175,(R (zp false [3,29,63] [] 0 0 (by decide)) u94 94),Z2175,Z2175⟩,⟨bk43.2.2.1.2.2.1,(R (R (zp false [29,30,33] [] 0 0 (by decide)) u94 94) u95 95),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩,⟨⟨(R (R Z775 u80 80) u95 95),(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),(R (R Z775 u80 80) u95 95),(R (R Z775 u80 80) u95 95)⟩,⟨Z1471,(zp true [21,26,28] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk109.2.1.1.1.2,(zp false [9,27,57] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(R u62 (R u56 (zu 63 0 [61,55,47] (by decide)) 56) 62)⟩,⟨⟨Z1021,(R (R (zp true [7,22,41] [] 0 0 (by decide)) u8 8) u72 72),Z1021,Z1021⟩,⟨Z1742,(zp true [31,37,47] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk113.1.2.2.1.2.1,(zp false [17,53,63] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 30 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 37 4 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1044,(R (R (zp true [7,28,62] [] 0 0 (by decide)) u8 8) u72 72),Z1044,Z1044⟩,⟨bk107.1.1.2.2.2.1,(zp false [3,51] [46] 0 1 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.1.2.1,(R (zp false [18,29,63] [] 0 0 (by decide)) u94 94),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨bk1.2.2.2.1.1,(zb 62 5 (by decide)),bk1.2.2.2.1.1,bk1.2.2.2.1.1⟩,⟨Z1193,(zp true [11,28,41] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨Z2006,(zp false [3,6,20] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨(R u56 Z2843 56),(zp false [23,54,57] [] 0 0 (by decide)),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [19,41] [32] 0 1 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1385,(zp true [14,31,37] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk107.1.2.2.2.2.2,(zp false [6,18,23] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [29,53,63] [] 0 0 (by decide)) u94 94),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R Z934 u90 90),(R (R (R (zp true [7,11,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1574,(zp true [22,28,62] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 6 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 44 1 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1096,(R (R (zp true [7,37,47] [] 0 0 (by decide)) u8 8) u72 72),Z1096,Z1096⟩,⟨Z1867,(R (zp false [17,30] [46] 0 1 (by decide)) u95 95),Z1867,Z1867⟩,⟨(R Z2677 u120 120),(zp false [20,24,53] [] 0 0 (by decide)),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(R (R (zp true [7,26] [16] 1 0 (by decide)) u8 8) u72 72),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1229,(zp true [11,37,62] [] 0 0 (by decide)),Z1229,Z1229⟩,⟨Z2047,(zp false [3,17,53] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨(R u56 Z2866 56),(R (zp false [24,30,53] [] 0 0 (by decide)) u95 95),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z607,(zp true [26,47] [16] 1 0 (by decide)),Z607,Z607⟩,⟨(R u26 Z1416 26),(zp true [19,22,26] [] 0 0 (by decide)),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨bk43.2.1.2.1.2.1,(zp false [6,27,57] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3211,(zp false [39,51,53] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨Z985,(R (R (zp true [7,19,22] [] 0 0 (by decide)) u8 8) u72 72),Z985,Z985⟩,⟨Z1590,(zp true [26,28,47] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(m.conC 3 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u70 Z1133 70),(zp true [11,14,41] [] 0 0 (by decide)),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1888,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),Z1888,Z1888⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [20,30,33] [] 0 0 (by decide)) u95 95),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z346,(R (R (zp true [7,41] [16] 1 0 (by decide)) u8 8) u72 72),Z346,Z346⟩,⟨(R u26 Z1308 26),(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R (R Z2098 u72 72) u120 120),(zp false [3,23,53] [] 0 0 (by decide)),(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R (zp false [27,30,53] [] 0 0 (by decide)) u95 95),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [31,37] [32] 0 1 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1438,(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),Z1438,Z1438⟩,⟨bk45.1.2.2.2.2.1,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,(R u62 (zu 63 0 [62,61,59] (by decide)) 62)⟩,⟨⟨Z1003,(R (R (zp true [7,21,37] [] 0 0 (by decide)) u8 8) u72 72),Z1003,Z1003⟩,⟨(R (R (R Z1672 u80 80) u94 94) u95 95),(zp true [28,35,47] [] 0 0 (by decide)),(R (R (R Z1672 u80 80) u94 94) u95 95),(R (R (R Z1672 u80 80) u94 94) u95 95)⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 25 5 (by decide))⟩⟩,⟨⟨⟨Z165,(zb 59 5 (by decide)),Z165,Z165⟩,⟨Z1162,(R (zp true [11,21,59] [] 0 0 (by decide)) u124 124),Z1162,Z1162⟩,⟨(R Z1966 u6 6),(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u56 Z2793 56),(zp false [23,27,53] [] 0 0 (by decide)),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R u26 Z475 26),(R (zp true [11,59] [16] 1 0 (by decide)) u124 124),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1324 26),(zp true [14,26,28] [] 0 0 (by decide)),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2179,(zp false [3,33,53] [] 0 0 (by decide)),Z2179,Z2179⟩,⟨bk107.2.2.2.2.2.1,(R (R (zp false [29,30,57] [] 0 0 (by decide)) u94 94) u95 95),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R u16 Z787 16),(zp true [41,62] [32] 0 1 (by decide)),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1510,(zp true [21,37,47] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk109.1.2.1.1.2,(R (zp false [9,29,63] [] 0 0 (by decide)) u94 94),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(R u56 (zu 63 0 [59,55,31] (by decide)) 56)⟩,⟨⟨Z1025,(R (R (zp true [7,26,28] [] 0 0 (by decide)) u8 8) u72 72),Z1025,Z1025⟩,⟨Z1755,(R (zp true [35,37,59] [] 0 0 (by decide)) u124 124),Z1755,Z1755⟩,⟨bk113.1.2.2.2.1,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 31 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 41 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1068,(R (R (zp true [7,31,41] [] 0 0 (by decide)) u8 8) u72 72),Z1068,Z1068⟩,⟨Z1841,(zp false [6,23] [40] 1 0 (by decide)),Z1841,Z1841⟩,⟨Z2626,(zp false [18,39,51] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(R (R (zp true [7,11] [32] 0 1 (by decide)) u8 8) u72 72),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨(R Z1198 u95 95),(zp true [11,31,35] [] 0 0 (by decide)),(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨Z2021,(zp false [3,6,53] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨(R u56 Z2847 56),(zp false [24,27,51] [] 0 0 (by decide)),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [21,37] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1394,(zp true [14,35,41] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨bk107.1.2.2.1.2.1,(zp false [6,20,39] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk109.2.2.1.2.1,(R (zp false [30,33,53] [] 0 0 (by decide)) u95 95),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z959,(R (R (zp true [7,14,22] [] 0 0 (by decide)) u8 8) u72 72),Z959,Z959⟩,⟨Z1578,(zp true [22,37,41] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [17,20,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 9 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 47 0 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1102,(R (R (zp true [7,38,47] [] 0 0 (by decide)) u8 8) u72 72),Z1102,Z1102⟩,⟨Z1875,(zp false [17,53] [40] 1 0 (by decide)),Z1875,Z1875⟩,⟨bk49.2.2.1.1.2.2,(zp false [20,27,39] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z320,(R (R (zp true [7,28] [32] 0 0 (by decide)) u8 8) u72 72),Z320,Z320⟩,⟨(R (R Z1251 u72 72) u120 120),(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u56 Z2052 56),(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨bk113.2.2.2.2.1.1,(zp false [24,53,57] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R Z614 u80 80),(zp true [28,31] [16] 1 0 (by decide)),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1421,(R (zp true [19,22,59] [] 0 0 (by decide)) u124 124),Z1421,Z1421⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [6,29,63] [] 0 0 (by decide)) u94 94),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3234,(zp false [51,53,57] [] 0 0 (by decide)),Z3234,Z3234⟩⟩,⟨⟨Z990,(R (R (zp true [7,19,35] [] 0 0 (by decide)) u8 8) u72 72),Z990,Z990⟩,⟨Z1594,(zp true [26,35,41] [] 0 0 (by decide)),Z1594,Z1594⟩,⟨bk113.1.1.1.2.2.1,(zp false [17,24,63] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 18 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 55 3 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R Z1143 u94 94),(zp true [11,19,22] [] 0 0 (by decide)),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨bk45.1.1.2.2.2.2,(zp false [23,51] [46] 0 1 (by decide)),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨(R u62 (R u56 Z2748 56) 62),(zp false [20,33,57] [] 0 0 (by decide)),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R Z350 u72 72),(R (R (zp true [7,47] [32] 0 1 (by decide)) u8 8) u72 72),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u26 Z1312 26),(zp true [14,21,38] [] 0 0 (by decide)),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [3,27,51] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(zp false [27,39,51] [] 0 0 (by decide)),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(zp true [31,62] [16] 1 0 (by decide)),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1456,(R (zp true [19,35,59] [] 0 0 (by decide)) u124 124),Z1456,Z1456⟩,⟨bk45.1.2.2.1.2.1,(zp false [9,23,51] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(R u56 (zu 63 0 [62,59,55] (by decide)) 56)⟩,⟨⟨Z1007,(R (R (R (zp true [7,21,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z1007,Z1007⟩,⟨(R (R Z1677 u80 80) u94 94),(zp true [28,41,62] [] 0 0 (by decide)),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [17,30,53] [] 0 0 (by decide)) u95 95),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 26 5 (by decide))⟩⟩,⟨⟨⟨Z176,(zb 61 1 (by decide)),Z176,Z176⟩,⟨Z1166,(zp true [11,22,41] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨Z1972,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),Z1972,Z1972⟩,⟨Z2807,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),Z2807,Z2807⟩⟩,⟨⟨(R u78 Z492 78),(zp true [14,28] [16] 1 0 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u26 Z1329 26),(zp true [14,26,41] [] 0 0 (by decide)),(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨Z2203,(zp false [3,53,54] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨Z3067,(R (zp false [29,33,57] [] 0 0 (by decide)) u94 94),Z3067,Z3067⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [7,11,14] [] 0 0 (by decide)) u8 8) u72 72),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R (R Z1516 u94 94) u95 95),(R (zp true [21,59,62] [] 0 0 (by decide)) u124 124),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨bk45.2.2.1.1.2.1,(zp false [9,53,57] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(R (R (zl 63 1 [62,61,59,47,31] (by decide)) u124 124) u126 126)⟩,⟨⟨Z1029,(R (R (zp true [7,26,38] [] 0 0 (by decide)) u8 8) u72 72),Z1029,Z1029⟩,⟨Z1772,(R (zp true [35,59,62] [] 0 0 (by decide)) u124 124),Z1772,Z1772⟩,⟨bk113.1.2.1.2.1,(zp false [18,23,51] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 33 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 41 4 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1082,(R (R (zp true [7,35,37] [] 0 0 (by decide)) u8 8) u72 72),Z1082,Z1082⟩,⟨Z1851,(zp false [9,57] [46] 0 0 (by decide)),Z1851,Z1851⟩,⟨(R u56 Z2645 56),(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (zp true [7,14] [32] 0 1 (by decide)) u8 8) u72 72),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u56 Z1205 56),(zp true [11,35,41] [] 0 0 (by decide)),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2028,(zp false [3,9,53] [] 0 0 (by decide)),Z2028,Z2028⟩,⟨(R u56 Z2852 56),(R (R (zp false [24,29,30] [] 0 0 (by decide)) u94 94) u95 95),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u16 Z576 16),(zp true [21,62] [32] 0 1 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1407 u95 95),(zp true [14,37,47] [] 0 0 (by decide)),(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨bk107.2.1.1.2.1.1,(zp false [6,23,24] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R u62 Z3173 62),(R (zp false [30,51,57] [] 0 0 (by decide)) u95 95),(R u62 Z3173 62),(R u62 Z3173 62)⟩⟩,⟨⟨Z968,(R (R (zp true [7,14,35] [] 0 0 (by decide)) u8 8) u72 72),Z968,Z968⟩,⟨Z1582,(zp true [22,41,62] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨Z2435,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),Z2435,Z2435⟩,(zb 11 5 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zb 47 4 (by decide)),(R u70 bk65.1.2.1.2.2.2 70),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨Z1110,(R (R (zp true [7,41,62] [] 0 0 (by decide)) u8 8) u72 72),Z1110,Z1110⟩,⟨Z1880,(zp false [18,51] [46] 0 1 (by decide)),Z1880,Z1880⟩,⟨bk49.2.1.2.2.1,(R (R (zp false [20,29,30] [] 0 0 (by decide)) u94 94) u95 95),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨(R Z325 u8 8),(R (R (zp true [7,31] [32] 0 1 (by decide)) u8 8) u72 72),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u26 Z1255 26),(zp true [14,19,26] [] 0 0 (by decide)),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2060,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),Z2060,Z2060⟩,⟨Z2942,(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),Z2942,Z2942⟩⟩,⟨⟨Z618,(zp true [28,37] [32] 0 1 (by decide)),Z618,Z618⟩,⟨(R u26 Z1425 26),(zp true [19,26,38] [] 0 0 (by decide)),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨bk43.2.2.1.1.1,(zp false [6,51,57] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3239,(zp false [53,57,63] [] 0 0 (by decide)),Z3239,Z3239⟩⟩,⟨⟨Z994,(R (R (zp true [7,19,47] [] 0 0 (by decide)) u8 8) u72 72),Z994,Z994⟩,⟨(R u16 Z1628 16),(zp true [26,37,62] [] 0 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.1.1.2.1.2.2,(zp false [17,27,51] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 20 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 56 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1152,(zp true [11,19,47] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨bk109.1.1.2.1.2,(zp false [24,57] [40] 1 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R (R Z2781 u120 120) u126 126),(zp false [20,53,54] [] 0 0 (by decide)),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [7,62] [16] 1 0 (by decide)) u8 8) u72 72),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u26 Z1316 26),(zp true [14,22,26] [] 0 0 (by decide)),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk43.2.2.2.1.2.2,(zp false [27,51,57] [] 0 0 (by decide)),bk43.2.2.2.1.2.2,bk43.2.2.2.1.2.2⟩⟩,⟨⟨(R u16 Z732 16),(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R (R Z1465 u90 90) u124 124),(zp true [19,38,62] [] 0 0 (by decide)),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨bk109.1.2.2.2.1,(zp false [9,24,57] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(R u56 (zu 63 0 [62,55,31] (by decide)) 56)⟩,⟨⟨Z1017,(R (R (zp true [7,22,31] [] 0 0 (by decide)) u8 8) u72 72),Z1017,Z1017⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [31,35,37] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.2.2.2.2,(zp false [17,51,53] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 28 2 (by decide))⟩⟩,⟨⟨⟨Z187,(zb 61 4 (by decide)),Z187,Z187⟩,⟨Z1177,(zp true [11,26,38] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨Z1981,(R (zp false [29,63] [46] 0 1 (by decide)) u94 94),Z1981,Z1981⟩,⟨Z2831,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),Z2831,Z2831⟩⟩,⟨⟨(R u78 Z503 78),(zp true [14,47] [16] 1 0 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1360,(zp true [14,28,31] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk43.1.2.2.2.2.2,(zp false [6,9,23] [] 0 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨Z3076,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z3076,Z3076⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [7,11,26] [] 0 0 (by decide)) u8 8) u72 72),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u62 Z1523 62),(zp true [22,26,47] [] 0 0 (by decide)),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u62 bk45.2.1.2.2.2.1 62),(zp false [17,18,23] [] 0 0 (by decide)),(R u62 bk45.2.1.2.2.2.1 62),(R u62 bk45.2.1.2.2.2.1 62)⟩,(zb 0 4 (by decide))⟩,⟨⟨Z1033,(R (R (zp true [7,26,62] [] 0 0 (by decide)) u8 8) u72 72),Z1033,Z1033⟩,⟨Z1780,(zp true [38,41,62] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk49.2.1.1.1.2.1,(zp false [18,27,51] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 37 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1038,(R (R (zp true [7,28,41] [] 0 0 (by decide)) u8 8) u72 72),Z1038,Z1038⟩,⟨bk107.1.1.2.1.2.2,(zp false [3,17] [46] 0 1 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨(R Z193 u72 72),(zb 62 2 (by decide)),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1186,(zp true [11,28,35] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨(R u70 Z1989 70),(zp false [57,63] [40] 1 0 (by decide)),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R Z2837 u120 120),(zp false [23,51,53] [] 0 0 (by decide)),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [19,35] [32] 0 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1377,(R (zp true [14,28,59] [] 0 0 (by decide)) u124 124),Z1377,Z1377⟩,⟨bk43.2.1.1.2.1.2,(zp false [6,17,51] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R u62 bk45.2.2.2.1.2.2 62),(R (zp false [29,51,63] [] 0 0 (by decide)) u94 94),(R u62 bk45.2.2.2.1.2.2 62),(R u62 bk45.2.2.2.1.2.2 62)⟩⟩,⟨⟨(R Z931 u90 90),(R (R (zp true [7,11,38] [] 0 0 (by decide)) u8 8) u72 72),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u62 Z1534 62),(zp true [22,28,41] [] 0 0 (by decide)),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨bk109.2.1.2.2.1,(zp false [17,18,54] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 42 3 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1093,(R (R (zp true [7,35,62] [] 0 0 (by decide)) u8 8) u72 72),Z1093,Z1093⟩,⟨Z1862,(zp false [17,23] [46] 0 1 (by decide)),Z1862,Z1862⟩,⟨Z2670,(zp false [20,23,57] [] 0 0 (by decide)),Z2670,Z2670⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R (R (zp true [7,22] [32] 0 0 (by decide)) u8 8) u72 72),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u56 Z1219 56),(zp true [11,37,41] [] 0 0 (by decide)),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2043,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z2043,Z2043⟩,⟨(R u56 Z2862 56),(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z594,(zp true [26,31] [32] 0 1 (by decide)),Z594,Z594⟩,⟨Z1413,(zp true [14,41,62] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨(R u107 Z2241 107),(zp false [6,23,57] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u62 Z3182 62),(zp false [33,53,57] [] 0 0 (by decide)),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z982,(R (R (R (zp true [7,14,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z982,Z982⟩,⟨Z1587,(zp true [26,28,37] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨(R Z2483 u80 80),(zp false [17,23,57] [] 0 0 (by decide)),(R Z2483 u80 80),(R Z2483 u80 80)⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 48 5 (by decide)),Z88,Z88⟩,⟨(R u70 Z1127 70),(zp true [11,14,26] [] 0 0 (by decide)),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1885,(zp false [20,53] [40] 1 0 (by decide)),Z1885,Z1885⟩,⟨bk113.2.2.2.1.1,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z343,(R (R (zp true [7,37] [32] 0 1 (by decide)) u8 8) u72 72),Z343,Z343⟩,⟨(R Z1304 u90 90),(zp true [14,19,38] [] 0 0 (by decide)),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2077,(zp false [3,20,57] [] 0 0 (by decide)),Z2077,Z2077⟩,⟨(R u26 Z2962 26),(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (zp true [28,59] [32] 0 1 (by decide)) u124 124),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1431,(zp true [19,28,47] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk107.2.1.2.2.1.2,(zp false [9,17,57] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(R (zl 62 1 [63,58,54,46,30] (by decide)) u95 95)⟩,⟨⟨Z999,(R (R (zp true [7,21,28] [] 0 0 (by decide)) u8 8) u72 72),Z999,Z999⟩,⟨(R u16 Z1642 16),(zp true [28,31,37] [] 0 0 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 25 1 (by decide))⟩⟩,⟨⟨⟨Z161,(m.conC 8 (by decide)),Z161,Z161⟩,⟨Z1159,(zp true [11,21,37] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z1949,(zp false [27,57] [40] 1 0 (by decide)),Z1949,Z1949⟩,⟨(R (R Z2786 u120 120) u126 126),(zp false [23,24,57] [] 0 0 (by decide)),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z455,(zp true [11,35] [32] 0 1 (by decide)),Z455,Z455⟩,⟨(R u26 Z1321 26),(zp true [14,22,47] [] 0 0 (by decide)),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2176,(R (zp false [3,30,53] [] 0 0 (by decide)) u95 95),Z2176,Z2176⟩,⟨bk107.2.2.2.1.1,(R (R (zp false [29,30,39] [] 0 0 (by decide)) u94 94) u95 95),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R Z776 u95 95),(zp true [37,62] [32] 0 1 (by decide)),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1477,(R (zp true [21,26,59] [] 0 0 (by decide)) u124 124),Z1477,Z1477⟩,⟨bk109.1.2.2.1.1,(R (R (zp false [9,29,30] [] 0 0 (by decide)) u94 94) u95 95),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(R u62 (R u56 (zu 63 0 [61,55,31] (by decide)) 56) 62)⟩,⟨⟨Z1022,(R (R (zp true [7,22,47] [] 0 0 (by decide)) u8 8) u72 72),Z1022,Z1022⟩,⟨Z1745,(R (zp true [31,37,59] [] 0 0 (by decide)) u124 124),Z1745,Z1745⟩,⟨bk113.1.2.1.2.2.2,(zp false [17,57,63] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(m.conC 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 38 0 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1063,(R (R (zp true [7,31,35] [] 0 0 (by decide)) u8 8) u72 72),Z1063,Z1063⟩,⟨Z1833,(zp false [3,53] [40] 0 0 (by decide)),Z1833,Z1833⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [18,30,57] [] 0 0 (by decide)) u95 95),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨bk1.2.1.2.2.2.2,(R (R (zp true [7] [16,32] 1 0 (by decide)) u8 8) u72 72),bk1.2.1.2.2.2.2,bk1.2.1.2.2.2.2⟩,⟨(R Z1195 u95 95),(zp true [11,28,47] [] 0 0 (by decide)),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨Z2017,(zp false [3,6,23] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨(R u56 Z2844 56),(zp false [23,57,63] [] 0 0 (by decide)),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [19,59] [32] 0 1 (by decide)) u124 124),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1388,(zp true [14,31,41] [] 0 0 (by decide)),Z1388,Z1388⟩,⟨bk107.1.2.2.2.1.2,(zp false [6,20,23] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [29,54,57] [] 0 0 (by decide)) u94 94),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z941,(R (R (zp true [7,11,62] [] 0 0 (by decide)) u8 8) u72 72),Z941,Z941⟩,⟨Z1575,(zp true [22,31,47] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [17,20,30] [] 0 0 (by decide)) u95 95),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 6 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 44 2 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1097,(R (R (R (zp true [7,37,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z1097,Z1097⟩,⟨Z1869,(zp false [17,39] [46] 0 1 (by decide)),Z1869,Z1869⟩,⟨(R Z2678 u124 124),(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),(R (R (zp true [7,26] [32] 0 0 (by decide)) u8 8) u72 72),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1232,(zp true [11,41,47] [] 0 0 (by decide)),Z1232,Z1232⟩,⟨Z2048,(zp false [3,17,54] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨Z2893,(R (zp false [24,30,57] [] 0 0 (by decide)) u95 95),Z2893,Z2893⟩⟩,⟨⟨Z611,(zp true [26,47] [32] 0 1 (by decide)),Z611,Z611⟩,⟨(R u26 Z1417 26),(zp true [19,22,35] [] 0 0 (by decide)),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3226,(zp false [39,51,57] [] 0 0 (by decide)),Z3226,Z3226⟩⟩,⟨⟨Z986,(R (R (zp true [7,19,26] [] 0 0 (by decide)) u8 8) u72 72),Z986,Z986⟩,⟨Z1591,(zp true [26,28,62] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk49.1.1.2.1.2.1,(zp false [17,24,53] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 55 0 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1134,(zp true [11,14,47] [] 0 0 (by decide)),Z1134,Z1134⟩,⟨Z1889,(R (zp false [23,30] [40] 1 0 (by decide)) u95 95),Z1889,Z1889⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [20,30,39] [] 0 0 (by decide)) u95 95),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R Z347 u72 72),(R (R (zp true [7,41] [32] 0 1 (by decide)) u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u26 Z1309 26),(zp true [14,19,62] [] 0 0 (by decide)),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R (R Z2099 u72 72) u120 120),(zp false [3,23,57] [] 0 0 (by decide)),(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R (zp false [27,30,54] [] 0 0 (by decide)) u95 95),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [31,41] [32] 0 1 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1444,(zp true [19,35,37] [] 0 0 (by decide)),Z1444,Z1444⟩,⟨bk45.1.2.2.2.1,(zp false [9,20,33] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(R u62 (R u56 (zu 63 0 [62,61,55] (by decide)) 56) 62)⟩,⟨⟨Z1004,(R (R (zp true [7,21,38] [] 0 0 (by decide)) u8 8) u72 72),Z1004,Z1004⟩,⟨(R (R (R Z1674 u80 80) u94 94) u95 95),(zp true [28,37,47] [] 0 0 (by decide)),(R (R (R Z1674 u80 80) u94 94) u95 95),(R (R (R Z1674 u80 80) u94 94) u95 95)⟩,⟨bk113.1.1.1.1.1,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zb 26 0 (by decide))⟩⟩,⟨⟨⟨(R Z166 u8 8),(m.conC 0 (by decide)),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1163,(zp true [11,22,35] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨(R Z1967 u6 6),(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u56 Z2795 56),(zp false [23,27,57] [] 0 0 (by decide)),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u26 Z479 26),(R (zp true [11,59] [32] 0 0 (by decide)) u124 124),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨(R u26 Z1325 26),(zp true [14,26,31] [] 0 0 (by decide)),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2197,(zp false [3,39,51] [] 0 0 (by decide)),Z2197,Z2197⟩,⟨bk107.2.2.1.2.2.1,(R (R (zp false [29,30,63] [] 0 0 (by decide)) u94 94) u95 95),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z796 16),(R (zp true [47,59] [16] 1 0 (by decide)) u124 124),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R (R Z1513 u94 94) u95 95),(R (zp true [21,38,59] [] 0 0 (by decide)) u124 124),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨bk109.2.1.2.1.1,(R (zp false [9,30,51] [] 0 0 (by decide)) u95 95),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zu 63 1 [62,47,31] (by decide))⟩,⟨⟨Z1026,(R (R (zp true [7,26,31] [] 0 0 (by decide)) u8 8) u72 72),Z1026,Z1026⟩,⟨Z1756,(R (zp true [35,38,59] [] 0 0 (by decide)) u124 124),Z1756,Z1756⟩,⟨bk113.1.2.2.1.2.2,(zp false [18,20,57] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 31 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 41 1 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1070,(R (R (zp true [7,31,47] [] 0 0 (by decide)) u8 8) u72 72),Z1070,Z1070⟩,⟨Z1847,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),Z1847,Z1847⟩,⟨Z2628,(zp false [18,39,53] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(R (R (zp true [7,14] [16] 0 0 (by decide)) u8 8) u72 72),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨(R Z1199 u95 95),(zp true [11,31,37] [] 0 0 (by decide)),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨Z2023,(zp false [3,6,54] [] 0 0 (by decide)),Z2023,Z2023⟩,⟨(R u56 Z2849 56),(zp false [24,27,53] [] 0 0 (by decide)),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [21,38] [16] 1 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1395,(zp true [14,35,47] [] 0 0 (by decide)),Z1395,Z1395⟩,⟨bk107.1.2.2.1.2.2,(zp false [6,20,51] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R Z3153 u126 126),(R (zp false [30,39,51] [] 0 0 (by decide)) u95 95),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z960,(R (R (zp true [7,14,26] [] 0 0 (by decide)) u8 8) u72 72),Z960,Z960⟩,⟨Z1579,(zp true [22,37,47] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [17,20,54] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 11 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 47 1 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1104,(R (R (R (zp true [7,38,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z1104,Z1104⟩,⟨Z1876,(zp false [17,53] [46] 0 1 (by decide)),Z1876,Z1876⟩,⟨bk49.2.2.1.1.1,(zp false [20,27,51] [] 0 0 (by decide)),bk49.2.2.1.1.1,bk49.2.2.1.1.1⟩⟩,⟨⟨(R Z321 u8 8),(R (R (zp true [7,28] [32] 0 1 (by decide)) u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R (R Z1252 u72 72) u120 120),(zp true [11,47,62] [] 0 0 (by decide)),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2054,(zp false [3,18,51] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨bk113.2.2.2.1.2.1,(zp false [24,53,63] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z615,(zp true [28,31] [32] 0 1 (by decide)),Z615,Z615⟩,⟨Z1422,(zp true [19,22,62] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [6,30,57] [] 0 0 (by decide)) u95 95),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3235,(zp false [51,53,63] [] 0 0 (by decide)),Z3235,Z3235⟩⟩,⟨⟨Z991,(R (R (zp true [7,19,37] [] 0 0 (by decide)) u8 8) u72 72),Z991,Z991⟩,⟨Z1625,(zp true [26,35,47] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(m.conC 9 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1148,(zp true [11,19,26] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨bk45.1.1.2.2.2.1,(zp false [23,53] [40] 1 0 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨(R u62 (R u56 Z2749 56) 62),(zp false [20,39,53] [] 0 0 (by decide)),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R Z351 u72 72),(R (R (R (zp true [7,59] [16] 1 0 (by decide)) u8 8) u72 72) u124 124),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨(R u26 Z1313 26),(zp true [14,21,41] [] 0 0 (by decide)),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u45 bk43.1.2.1.1.2.2 45),(zp false [3,27,53] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.2 45),(R u45 bk43.1.2.1.1.2.2 45)⟩,⟨Z2999,(zp false [27,39,53] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(zp true [35,37] [32] 0 1 (by decide)),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨(R (R Z1461 u90 90) u124 124),(zp true [19,35,62] [] 0 0 (by decide)),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨bk45.1.2.1.2.2.1,(zp false [9,23,57] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zu 63 0 [62,59,47] (by decide))⟩,⟨⟨Z1008,(R (R (zp true [7,21,62] [] 0 0 (by decide)) u8 8) u72 72),Z1008,Z1008⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [28,47,59] [] 0 0 (by decide)) u124 124),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.2.1.2.1,(R (zp false [17,30,57] [] 0 0 (by decide)) u95 95),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 27 3 (by decide))⟩⟩,⟨⟨⟨Z177,(m.conC 7 (by decide)),Z177,Z177⟩,⟨Z1167,(zp true [11,26,28] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨(R u70 Z1973 70),(R (zp false [29,63] [40] 0 0 (by decide)) u94 94),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2827,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z2827,Z2827⟩⟩,⟨⟨(R u78 Z496 78),(zp true [14,31] [16] 1 0 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u26 Z1330 26),(zp true [14,26,47] [] 0 0 (by decide)),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2204,(zp false [3,53,57] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨Z3073,(R (zp false [29,33,63] [] 0 0 (by decide)) u94 94),Z3073,Z3073⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [7,11,19] [] 0 0 (by decide)) u8 8) u72 72),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R Z1517 u94 94),(zp true [22,26,28] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk45.2.2.1.1.1,(zp false [9,53,63] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(R (R (R (zl 63 1 [61,59,55,47,31] (by decide)) u120 120) u124 124) u126 126)⟩,⟨⟨Z1030,(R (R (zp true [7,26,41] [] 0 0 (by decide)) u8 8) u72 72),Z1030,Z1030⟩,⟨Z1774,(R (zp true [37,41,59] [] 0 0 (by decide)) u124 124),Z1774,Z1774⟩,⟨Z2574,(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),Z2574,Z2574⟩,(zb 33 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 41 5 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1083,(R (R (zp true [7,35,38] [] 0 0 (by decide)) u8 8) u72 72),Z1083,Z1083⟩,⟨Z1852,(zp false [17,18] [46] 0 1 (by decide)),Z1852,Z1852⟩,⟨(R u56 Z2646 56),(zp false [20,23,39] [] 0 0 (by decide)),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (R (zp true [7,19] [16] 1 0 (by decide)) u8 8) u72 72),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R u56 Z1208 56),(zp true [11,35,47] [] 0 0 (by decide)),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2029,(zp false [3,17,18] [] 0 0 (by decide)),Z2029,Z2029⟩,⟨(R u56 Z2853 56),(R (zp false [24,29,33] [] 0 0 (by decide)) u94 94),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u16 Z577 16),(R (zp true [22,59] [16] 1 0 (by decide)) u124 124),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R Z1408 u95 95),(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨bk107.2.1.1.1.2.1,(zp false [6,23,27] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R u62 Z3176 62),(R (zp false [30,51,63] [] 0 0 (by decide)) u95 95),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨Z970,(R (R (zp true [7,14,37] [] 0 0 (by decide)) u8 8) u72 72),Z970,Z970⟩,⟨Z1583,(R (zp true [22,47,59] [] 0 0 (by decide)) u124 124),Z1583,Z1583⟩,⟨Z2456,(zp false [17,23,39] [] 0 0 (by decide)),Z2456,Z2456⟩,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(m.conC 10 (by decide)),(R u70 bk65.1.2.2.1.1 70),(R u70 bk65.1.2.2.1.1 70)⟩,⟨Z1113,(R (R (R (zp true [7,47,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z1113,Z1113⟩,⟨Z1881,(zp false [20,23] [46] 0 1 (by decide)),Z1881,Z1881⟩,⟨bk113.2.2.1.2.1,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z326,(R (R (zp true [7,35] [16] 1 0 (by decide)) u8 8) u72 72),Z326,Z326⟩,⟨Z1292,(zp true [14,19,28] [] 0 0 (by decide)),Z1292,Z1292⟩,⟨(R u56 Z2061 56),(R (zp false [3,20,30] [] 0 0 (by decide)) u95 95),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2946,(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),Z2946,Z2946⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [28,41] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u26 Z1426 26),(zp true [19,26,47] [] 0 0 (by decide)),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨bk107.2.1.2.1.2.2,(zp false [6,53,57] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(zu 62 1 [63,58,54] (by decide))⟩,⟨⟨Z995,(R (R (R (zp true [7,19,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z995,Z995⟩,⟨(R u16 Z1631 16),(zp true [26,41,47] [] 0 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.1.1.2.2.1,(zp false [17,27,53] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 23 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(m.conC 2 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1153,(zp true [11,19,62] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨bk109.1.1.2.2.2.2,(zp false [27,51] [40] 1 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R (R Z2782 u120 120) u126 126),(zp false [20,53,57] [] 0 0 (by decide)),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (zp true [7,62] [32] 0 0 (by decide)) u8 8) u72 72),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u26 Z1317 26),(zp true [14,22,28] [] 0 0 (by decide)),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk43.2.2.2.1.2.1,(zp false [27,53,57] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z750,(zp true [35,62] [32] 0 1 (by decide)),Z750,Z750⟩,⟨Z1466,(zp true [19,41,47] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk109.2.1.1.1.1,(zp false [9,24,63] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(R u62 (R u56 (zu 63 0 [61,59,55] (by decide)) 56) 62)⟩,⟨⟨Z1018,(R (R (zp true [7,22,35] [] 0 0 (by decide)) u8 8) u72 72),Z1018,Z1018⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [31,35,41] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.2.2.2.1,(zp false [17,51,57] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 28 4 (by decide))⟩⟩,⟨⟨⟨(R Z188 u72 72),(zb 61 5 (by decide)),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1178,(zp true [11,26,41] [] 0 0 (by decide)),Z1178,Z1178⟩,⟨(R u70 Z1982 70),(R (zp false [30,57] [40] 1 0 (by decide)) u95 95),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2833,(R (zp false [23,29,63] [] 0 0 (by decide)) u94 94),Z2833,Z2833⟩⟩,⟨⟨(R Z509 u90 90),(zp true [14,47] [32] 0 1 (by decide)),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1365,(zp true [14,28,35] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨bk43.2.1.1.1.1,(zp false [6,17,20] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3077,(R (zp false [29,39,63] [] 0 0 (by decide)) u94 94),Z3077,Z3077⟩⟩,⟨⟨Z883,(R (R (zp true [7,11,28] [] 0 0 (by decide)) u8 8) u72 72),Z883,Z883⟩,⟨(R u26 Z1524 26),(zp true [22,26,62] [] 0 0 (by decide)),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u62 bk45.2.1.2.1.2.1 62),(zp false [17,18,27] [] 0 0 (by decide)),(R u62 bk45.2.1.2.1.2.1 62),(R u62 bk45.2.1.2.1.2.1 62)⟩,(m.conC 5 (by decide))⟩,⟨⟨Z1034,(R (R (zp true [7,28,31] [] 0 0 (by decide)) u8 8) u72 72),Z1034,Z1034⟩,⟨Z1781,(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),Z1781,Z1781⟩,⟨bk49.2.1.1.2.2.1,(zp false [18,27,53] [] 0 0 (by decide)),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩,(zb 35 2 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
