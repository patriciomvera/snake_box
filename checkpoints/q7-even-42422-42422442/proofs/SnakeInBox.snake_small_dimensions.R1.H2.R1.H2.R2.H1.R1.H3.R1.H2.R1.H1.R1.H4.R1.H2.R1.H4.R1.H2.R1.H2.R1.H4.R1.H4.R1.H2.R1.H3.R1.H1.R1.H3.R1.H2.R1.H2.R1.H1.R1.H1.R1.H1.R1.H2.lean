import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s34472 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522881) (lf 57349) (lf 57349)) (node (lf 12148056197) (lf 1008911876090232848) (lf 12148056197) (lf 12148056197)) (node (lf 5302231115) (lf 112162266251316) (lf 5302231115) (lf 5302231115)) (node (lf 15503777959) (lf 16375873652) (lf 15503777959) (lf 15503777959))) (node (node (lf 110511187370117) (lf 3187075) (lf 110511187370117) (lf 110511187370117)) (node (lf 16040468647) (lf 9297996766251510611992) (lf 16040468647) (lf 16040468647)) (node (lf 53331750395921) (lf 9298113886230101524552) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007157) (lf 127557308317776) (lf 2007157) (lf 2007157))) (node (node (lf 1812111379) (lf 98960543219752) (lf 1812111379) (lf 1812111379)) (node (lf 16577405095) (lf 1144016568389681180) (lf 16577405095) (lf 16577405095)) (node (lf 5973286937) (lf 134155385176180) (lf 5973286937) (lf 5973286937)) (lf 14020088513050675347548)) (node (node (lf 101715631349897) (lf 1135030264486920288) (lf 101715631349897) (lf 101715631349897)) (node (lf 1614019) (lf 138549069316126) (lf 1614019) (lf 1614019)) (node (lf 123709890896033) (lf 17180983304) (lf 123709890896033) (lf 123709890896033)) (lf 3490065))) (node (node (node (lf 1597579) (lf 3440975) (lf 1597579) (lf 1597579)) (node (lf 31339370061863) (lf 1135030259721961488) (lf 31339370061863) (lf 31339370061863)) (node (lf 44535388872717) (lf 7527136375461634375738) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742763) (lf 9002803831672416895012) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624254603) (lf 13086457872) (lf 13624254603) (lf 13624254603)) (node (lf 167129056083984) (lf 113259898847256) (lf 167129056083984) (lf 167129056083984)) (node (lf 1728707) (lf 9372081008709192351820) (lf 1728707) (lf 1728707)) (lf 139104664576181)) (node (node (lf 46731190509573) (lf 1008913530995081268) (lf 46731190509573) (lf 46731190509573)) (node (lf 4362543129) (lf 1144030862041055260) (lf 4362543129) (lf 4362543129)) (node (lf 614427) (lf 1062972119015325738) (lf 614427) (lf 614427)) (lf 69827243663423)) (node (node (lf 2080595979) (lf 954846689523597328) (lf 2080595979) (lf 2080595979)) (node (lf 8412670172896167502018) (lf 1135009369000722472) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 106994141370981130044981282) (lf 17181016076) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490077))) (node (node (node (lf 10000343173) (lf 3440993) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 6641539518842936737816) (lf 1400875) (lf 1400875)) (node (lf 8117504253868195217548) (lf 9298113878533520130106) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1639378441399468108) (lf 1153035864956862502) (lf 1639378441399468108) (lf 1639378441399468108))) (node (node (lf 9887797112474236461060) (lf 810731499300347928) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 31339638579237) (lf 900806791724777500) (lf 31339638579237) (lf 31339638579237)) (node (lf 974937) (lf 139654889193596) (lf 974937) (lf 974937)) (lf 17114783987)) (node (node (lf 954862087049461892) (lf 900825489529700416) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 137451504287914) (lf 7379508364282998194206) (lf 137451504287914) (lf 137451504287914)) (node (lf 1810525) (lf 15973736558) (lf 1810525) (lf 1810525)) (lf 141304358772929)) (node (node (lf 10551960982613777399822) (lf 810734797835190288) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1646665) (lf 1144027563506122792) (lf 1646665) (lf 1646665)) (node (lf 7315726437) (lf 87970862841876) (lf 7315726437) (lf 7315726437)) (lf 3227943))) (node (node (node (lf 10134560903) (lf 3309933) (lf 10134560903) (lf 10134560903)) (node (lf 15906201765) (lf 1143997876691861528) (lf 15906201765) (lf 15906201765)) (node (lf 131405532717199) (lf 113262583201856) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773485263) (lf 134152364916786) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 9346855575561) (lf 109964249595932) (lf 9346855575561) (lf 9346855575561)) (node (lf 99517816152213) (lf 139646432772124) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827015) (lf 1071979316256817164) (lf 1827015) (lf 1827015)) (lf 8389615723)) (node (node (lf 1237127) (lf 954875284275494988) (lf 1237127) (lf 1237127)) (node (lf 175926223028272) (lf 7527172388865490616350) (lf 175926223028272) (lf 175926223028272)) (node (lf 16980353229) (lf 10738532360) (lf 16980353229) (lf 16980353229)) (lf 3547567)) (node (node (lf 123158188531870) (lf 837768490630152208) (lf 123158188531870) (lf 123158188531870)) (node (lf 128106595147913) (lf 9297996781644673400884) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676901) (lf 11007164452) (lf 15906676901) (lf 15906676901)) (lf 3506485)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026919682161262724) (lf 954873077803057168) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13893214411) (lf 113261777895476) (lf 13893214411) (lf 13893214411)) (node (lf 7047028777) (lf 1044949473497514064) (lf 7047028777) (lf 7047028777))) (node (node (lf 109961364447366) (lf 3416479) (lf 109961364447366) (lf 109961364447366)) (node (lf 16040419471) (lf 8265006119719660945432) (lf 16040419471) (lf 16040419471)) (node (lf 123709085573321) (lf 138551887888456) (lf 123709085573321) (lf 123709085573321)) (node (lf 68727329415253) (lf 17181802604) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12013707411) (lf 548904) (lf 12013707411) (lf 12013707411)) (node (lf 135252279705750) (lf 12885426204) (lf 135252279705750) (lf 135252279705750)) (node (lf 14564368537) (lf 14966620196) (lf 14564368537) (lf 14564368537)) (lf 1711436585663037532)) (node (node (lf 6789122479188201341064) (lf 16912769148) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 46734412161093) (lf 927840484519739432) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345441441) (lf 720654015100207116) (lf 141302345441441) (lf 141302345441441)) (lf 3277077))) (node (node (node (lf 1089541) (lf 3391829) (lf 1089541) (lf 1089541)) (node (lf 57728185999399) (lf 1144052852273938448) (lf 57728185999399) (lf 57728185999399)) (node (lf 100344237589254090412032012) (lf 9298023806540972556346) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040960235) (lf 9002839860469435924516) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476885643) (lf 123158389325840) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 116558433779736) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 9298167932724164952142) (lf 64327135043605) (lf 64327135043605)) (lf 139104664330421)) (node (node (lf 83418980840616371454885892) (lf 13087703092) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12416622745) (lf 16912449564) (lf 12416622745) (lf 12416622745)) (node (lf 1810635) (lf 14966718512) (lf 1810635) (lf 1810635)) (lf 14093884494345342271550)) (node (node (lf 12550660251) (lf 86863432089616) (lf 12550660251) (lf 12550660251)) (node (lf 8412670172895966150788) (lf 1135012667535654952) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876163) (lf 792721504877281294) (lf 1876163) (lf 1876163)) (lf 3440927))) (node (node (node (lf 11074117765) (lf 3539297) (lf 11074117765) (lf 11074117765)) (node (lf 10994736881380117200906) (lf 7822131139562495524888) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8707854109071898083468) (lf 138550948364346) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127590605) (lf 17181261866) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1171471) (lf 878304192119652376) (lf 1171471) (lf 1171471)) (node (lf 64324987412517) (lf 10603446300) (lf 64324987412517) (lf 64324987412517)) (node (lf 778311) (lf 1004399483054063624) (lf 778311) (lf 778311)) (lf 2023655)) (node (node (lf 2080579607) (lf 1008911876090257472) (lf 2080579607) (lf 2080579607)) (node (lf 1126002723126591642) (lf 98966650126366) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510321693) (lf 2097247) (lf 6510321693) (lf 6510321693)) (lf 1157564759124213952)) (node (node (lf 8191075032088930599054) (lf 918821190502694928) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 57729259970569) (lf 15033172008) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852630117) (lf 90169885884436) (lf 7852630117) (lf 7852630117)) (lf 3244331))) (node (node (node (lf 11208351879) (lf 3285391) (lf 11208351879) (lf 11208351879)) (node (lf 15906250893) (lf 7822230218754297856024) (lf 15906250893) (lf 15906250893)) (node (lf 8781650092566125297806) (lf 9298113881832055013440) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114718439) (lf 114361557975096) (lf 17114718439) (lf 17114718439))) (node (node (lf 44531361898505) (lf 1335324) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702591025317) (lf 927840484519739420) (lf 134702591025317) (lf 134702591025317)) (node (lf 1630359) (lf 1004417075643023374) (lf 1630359) (lf 1630359)) (lf 8523833403)) (node (node (lf 10330428896601853558792) (lf 13826023502) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 141300197695665) (lf 8265060166213724373022) (lf 141300197695665) (lf 141300197695665)) (node (lf 778319) (lf 6125057697579801018376) (lf 778319) (lf 778319)) (lf 3326217)) (node (node (lf 319523) (lf 12080021520) (lf 319523) (lf 319523)) (node (lf 128106595131529) (lf 7600923348458071916596) (lf 128106595131529) (lf 128106595131529)) (node (lf 1892455) (lf 828759099197292592) (lf 1892455) (lf 1892455)) (lf 3391803)))) (node (node (node (node (lf 1335429) (lf 3457353) (lf 1335429) (lf 1335429)) (node (lf 10847144904496058220550) (lf 1008918473160097808) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893197963) (lf 9298113875234985246772) (lf 13893197963) (lf 13893197963)) (node (lf 128108541542600) (lf 140753864228980) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 2885787659) (lf 3359103) (lf 2885787659) (lf 2885787659)) (node (lf 1071953479747289230) (lf 7822320290746845429784) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 114912791199944) (lf 9298086866831360507980) (lf 114912791199944) (lf 114912791199944)) (node (lf 8389566549) (lf 140753058463806) (lf 8389566549) (lf 8389566549))) (node (node (lf 15944596496403) (lf 837768497676632116) (lf 15944596496403) (lf 15944596496403)) (node (lf 1515577) (lf 927853678659469340) (lf 1515577) (lf 1515577)) (node (lf 1008925627771322520) (lf 1004403883113906214) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 141304224719069)) (node (node (lf 7969822190145161576584) (lf 17047249022) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 117111747322053) (lf 1135006070465789992) (lf 117111747322053) (lf 117111747322053)) (node (lf 9445746397716005191840) (lf 10738565132) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3424537))) (node (node (node (lf 4630585349) (lf 3424599) (lf 4630585349) (lf 4630585349)) (node (lf 57727649128485) (lf 837753097467166744) (lf 57727649128485) (lf 57727649128485)) (node (lf 112713566560397) (lf 9298059835337991585850) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846282987) (lf 8560226089090658467876) (lf 16846282987) (lf 16846282987))) (node (node (lf 42333143932939) (lf 1597456) (lf 42333143932939) (lf 42333143932939)) (node (lf 12148170899) (lf 9298167903037351002136) (lf 12148170899) (lf 12148170899)) (node (lf 102762974708232082422267924) (lf 9298167936022699835476) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1135041812513849524)) (node (node (lf 99516071190661) (lf 1008908582051905594) (lf 99516071190661) (lf 99516071190661)) (node (lf 1531963) (lf 837756396002148382) (lf 1531963) (lf 1531963)) (node (lf 2056415) (lf 1044957721445335096) (lf 2056415) (lf 2056415)) (lf 140204578889967)) (node (node (lf 1279038238836817932) (lf 105557411463184) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 6912794631) (lf 13422362664) (lf 6912794631) (lf 6912794631)) (node (lf 1892515) (lf 114358739402766) (lf 1892515) (lf 1892515)) (lf 3178789))) (node (node (node (lf 13221798021) (lf 3342691) (lf 13221798021) (lf 13221798021)) (node (lf 12550758539) (lf 9371657641756916432920) (lf 12550758539) (lf 12550758539)) (node (lf 61028197556239) (lf 7822320312737077985344) (lf 61028197556239) (lf 61028197556239)) (node (lf 1135037413930598604) (lf 8560118009296671146032) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 9961593089371192508422) (lf 954870333587488792) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 64325255864341) (lf 102258474024988) (lf 64325255864341) (lf 64325255864341)) (node (lf 974871) (lf 1062972116733624328) (lf 974871) (lf 974871)) (lf 1693418338862825560)) (node (node (lf 10268893331) (lf 12885450816) (lf 10268893331) (lf 10268893331)) (node (lf 69823216705567) (lf 8264979101420431556638) (lf 69823216705567) (lf 69823216705567)) (node (lf 8389369933) (lf 1099005867393450088) (lf 8389369933) (lf 8389369933)) (lf 3162371)) (node (node (lf 999886538786652302) (lf 98959536488464) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 99135754527523827993837576) (lf 17046683688) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7852564517) (lf 1153022669609173012) (lf 7852564517) (lf 7852564517)) (lf 3211569))) (node (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (node (lf 1062946280492531852) (lf 9371756720948718764056) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 44535523156041) (lf 9371954901322555981888) (lf 44535523156041) (lf 44535523156041)) (node (lf 1990771) (lf 17181376568) (lf 1990771) (lf 1990771))) (node (node (lf 44533509398541) (lf 107212987236382) (lf 44533509398541) (lf 44533509398541)) (node (lf 1098979476296319140) (lf 1144013269854748700) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6510288981) (lf 14966489108) (lf 6510288981) (lf 6510288981)) (lf 16980598971)) (node (node (lf 10330573028832560971784) (lf 14227767363) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 140750441873584) (lf 9298086841542593069086) (lf 140750441873584) (lf 140750441873584)) (node (lf 1827023) (lf 8560036922513145774088) (lf 1827023) (lf 1827023)) (lf 3293453)) (node (node (lf 1368227) (lf 927843783054671888) (lf 1368227) (lf 1368227)) (node (lf 128107668906121) (lf 9298023803242437673012) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449927719) (lf 11946688562) (lf 7449927719) (lf 7449927719)) (lf 3244351)))) (node (node (node (node (lf 1335431) (lf 3391821) (lf 1335431) (lf 1335431)) (node (lf 26940786663461) (lf 1135020364117164048) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928551710789) (lf 9371954894725486215220) (lf 59928551710789) (lf 59928551710789)) (node (lf 1925227) (lf 8560036937906308562980) (lf 1925227) (lf 1925227))) (node (node (lf 5033517067) (lf 3506559) (lf 5033517067) (lf 5033517067)) (node (lf 1450033) (lf 7600977376260437671960) (lf 1450033) (lf 1450033)) (node (lf 696403) (lf 9298167931624653324364) (lf 696403) (lf 696403)) (lf 7852433461)) (node (node (lf 29139004497941) (lf 954862082686615587) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638497305) (lf 1135020364117164060) (lf 31339638497305) (lf 31339638497305)) (node (lf 680011) (lf 14966669354) (lf 680011) (lf 680011)) (lf 1153060609606910172)) (node (node (lf 1946378259) (lf 83565568262160) (lf 1946378259) (lf 1946378259)) (node (lf 117111478853765) (lf 927843783054671912) (lf 117111478853765) (lf 117111478853765)) (node (lf 942181) (lf 96766418878476) (lf 942181) (lf 942181)) (lf 3375389))) (node (node (node (lf 2483200005) (lf 3539291) (lf 2483200005) (lf 2483200005)) (node (lf 31339370061833) (lf 10200776728) (lf 31339370061833) (lf 31339370061833)) (node (lf 130306155323533) (lf 113262180548666) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224444023324234301610) (lf 8560081975002093977638) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 81000833945388945089052676) (lf 138551552344080) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16308986035) (lf 9372080980121890029592) (lf 16308986035) (lf 16308986035)) (node (lf 9003002018649834406036) (lf 9372081013107238862932) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 974963)) (node (node (lf 810731505810817156) (lf 12482797626) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11585104751532957843482) (lf 10603528222) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2056395) (lf 14966882372) (lf 2056395) (lf 2056395)) (lf 1153061708850118878)) (node (node (lf 1279072873654419468) (lf 229392) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 15503843527) (lf 1135019264605519912) (lf 15503843527) (lf 15503843527)) (node (lf 1990851) (lf 936826793187852302) (lf 1990851) (lf 1990851)) (lf 3309861))) (node (node (node (lf 2617319431) (lf 3342697) (lf 2617319431) (lf 2617319431)) (node (lf 11879669925) (lf 954846689523728408) (lf 11879669925) (lf 11879669925)) (node (lf 100949364644900102929432590) (lf 112163071557696) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1648386740300103782) (lf 127555160834096) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 113810124955783) (lf 1135014318682636312) (lf 113810124955783) (lf 113810124955783)) (node (lf 11363716797751741415444) (lf 116553870016540) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 2023641) (lf 1004396184787566604) (lf 2023641) (lf 2023641)) (lf 1693417238545760312)) (node (node (lf 10671546515) (lf 1144021520621748288) (lf 10671546515) (lf 10671546515)) (node (lf 35738356228145) (lf 7822284265248361283614) (lf 35738356228145) (lf 35738356228145)) (node (lf 15101305037) (lf 1152998479547695112) (lf 15101305037) (lf 15101305037)) (lf 3293443)) (node (node (lf 123708011454617) (lf 123151745089552) (lf 123708011454617) (lf 123708011454617)) (node (lf 128106595147973) (lf 7600896326860307644468) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241477) (lf 17181081620) (lf 15638241477) (lf 15638241477)) (lf 3227955))) (node (node (node (lf 40134926082057) (lf 3449251) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879669927) (lf 7600896311467144855576) (lf 11879669927) (lf 11879669927)) (node (lf 44535523123217) (lf 112163608428616) (lf 44535523123217) (lf 44535523123217)) (node (lf 16846332147) (lf 13959299134) (lf 16846332147) (lf 16846332147))) (node (node (lf 10035389090457605750792) (lf 13087522846) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12416606375) (lf 954865381221548060) (lf 12416606375) (lf 12416606375)) (node (lf 6510288969) (lf 1826976) (lf 6510288969) (lf 6510288969)) (lf 16846315707)) (node (node (lf 88520954912905) (lf 15033720928) (lf 88520954912905) (lf 88520954912905)) (node (lf 1153027619828400288) (lf 9371900839435329765406) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 12986944728738600517712) (lf 8560117987306438590472) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375377)) (node (node (lf 10773132748219717271556) (lf 1144016568389681168) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8560262138234951729288) (lf 109963242962996) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257831) (lf 140749837697080) (lf 15638257831) (lf 15638257831)) (lf 3408193))))) (node (node (node (node (node (lf 90117) (lf 3547567) (lf 90117) (lf 90117)) (node (lf 15369412773) (lf 12885426192) (lf 15369412773) (lf 15369412773)) (node (lf 5167996939) (lf 9298077846437966217268) (lf 5167996939) (lf 5167996939)) (node (lf 9076870068535266164902) (lf 2097312) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 83572078723204) (lf 3219847) (lf 83572078723204) (lf 83572078723204)) (node (lf 16040468623) (lf 9371783742546483036184) (lf 16040468623) (lf 16040468623)) (node (lf 53331750363153) (lf 123158724870216) (lf 53331750363153) (lf 53331750363153)) (node (lf 8389566579) (lf 129756331606096) (lf 8389566579) (lf 8389566579))) (node (node (lf 3422724115) (lf 107214866432040) (lf 3422724115) (lf 3422724115)) (node (lf 12013854871) (lf 900825483422728220) (lf 12013854871) (lf 12013854871)) (node (lf 729113) (lf 1004393987374891044) (lf 729113) (lf 729113)) (lf 1711436586065756268)) (node (node (lf 119307817394313) (lf 1144037461594194016) (lf 119307817394313) (lf 119307817394313)) (node (lf 1630403) (lf 139648580960286) (lf 1630403) (lf 1630403)) (node (lf 141302345474209) (lf 140746615668744) (lf 141302345474209) (lf 141302345474209)) (lf 3522833))) (node (node (node (lf 1335443) (lf 3457359) (lf 1335443) (lf 1335443)) (node (lf 26940786663433) (lf 1144037459110920208) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928820162573) (lf 7822284280641524072506) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449960491) (lf 97867541135396) (lf 7449960491) (lf 7449960491))) (node (node (lf 10403045515) (lf 107214463729680) (lf 10403045515) (lf 10403045515)) (node (lf 167130062790672) (lf 9298086838244058185752) (lf 167130062790672) (lf 167130062790672)) (node (lf 1990867) (lf 116562057658446) (lf 1990867) (lf 1990867)) (lf 134706483601589)) (node (node (lf 46732801187861) (lf 12080021539) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825541145) (lf 15033171996) (lf 3825541145) (lf 3825541145)) (node (lf 1007643) (lf 1099000916034355242) (lf 1007643) (lf 1007643)) (lf 14093884496544902529118)) (node (node (lf 3959676955) (lf 10200743952) (lf 3959676955) (lf 3959676955)) (node (lf 7822338331541218279556) (lf 1144016568389681192) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892581) (lf 936825693676224524) (lf 1892581) (lf 1892581)) (lf 3522845))) (node (node (node (lf 11074084997) (lf 3473761) (lf 11074084997) (lf 11074084997)) (node (lf 1342104577679573002) (lf 6862900447727854010392) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 8707800064226900869260) (lf 123157785346106) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127639757) (lf 96768432144426) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13758472331) (lf 810737553325326360) (lf 13758472331) (lf 13758472331)) (node (lf 31339638579221) (lf 927828389891653660) (lf 31339638579221) (lf 31339638579221)) (node (lf 729111) (lf 1004384089891045384) (lf 729111) (lf 729111)) (lf 2023667)) (node (node (lf 954862087250813060) (lf 954870336271843392) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 137451504287898) (lf 7527082316872943042590) (lf 137451504287898) (lf 137451504287898)) (node (lf 6510321749) (lf 16376389748) (lf 6510321749) (lf 6510321749)) (lf 141304224555201)) (node (node (lf 10551960982613777367054) (lf 837756396002066448) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 57729259986953) (lf 1008922871206674472) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852597349) (lf 1044923084413141012) (lf 7852597349) (lf 7852597349)) (lf 3326247))) (node (node (node (lf 11208302727) (lf 3342701) (lf 11208302727) (lf 11208302727)) (node (lf 15906201741) (lf 6862999526919656341528) (lf 15906201741) (lf 15906201741)) (node (lf 131405532684431) (lf 9298086860234290741312) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114718443) (lf 17181327410) (lf 17114718443) (lf 17114718443))) (node (node (lf 26939175854093) (lf 112163272884252) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702322573477) (lf 837768490630152220) (lf 134702322573477) (lf 134702322573477)) (node (lf 2023647) (lf 1004393985898496014) (lf 2023647) (lf 2023647)) (lf 8389615675)) (node (node (lf 1253401) (lf 1008918479804039244) (lf 1253401) (lf 1253401)) (node (lf 1441187619047669808) (lf 109961766567966) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1135030266232471756) (lf 936836692550746120) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3211529)) (node (node (lf 1008911880453079192) (lf 864790088797028368) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 128107132035269) (lf 9371783757939645825076) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547845) (lf 1044925284241702948) (lf 16443547845) (lf 16443547845)) (lf 3522869)))) (node (node (node (node (lf 1106053) (lf 3375433) (lf 1106053) (lf 1106053)) (node (lf 1324080283297005574) (lf 13422362640) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 15772262603) (lf 9298086853637220974644) (lf 15772262603) (lf 15772262603)) (node (lf 13282128667113555558440) (lf 1098992669026058320) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 109961364447364) (lf 3441021) (lf 109961364447364) (lf 109961364447364)) (node (lf 16040386703) (lf 105563317338136) (lf 16040386703) (lf 16040386703)) (node (lf 123709085556937) (lf 139651399532616) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727329415221) (lf 17181818990) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12013756563) (lf 1597480) (lf 12013756563) (lf 12013756563)) (node (lf 1107986675349635222) (lf 1144019866924613660) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 15101272265) (lf 1044957720103157796) (lf 15101272265) (lf 15101272265)) (lf 141304224768245)) (node (node (lf 7969714099905612644488) (lf 16913031292) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 97926681079912863791333380) (lf 954862082686615592) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345375905) (lf 78074720927756) (lf 141302345375905) (lf 141302345375905)) (lf 3293461))) (node (node (node (lf 872488965) (lf 3424597) (lf 872488965) (lf 872488965)) (node (lf 57727112241161) (lf 711652306021744664) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827939109294114947084) (lf 9371810782835944980538) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846266603) (lf 134151425392676) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624500363) (lf 286736) (lf 13624500363) (lf 13624500363)) (node (lf 11289668610479358230546) (lf 9298113859841822457880) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 102762974726248130400632900) (lf 138552290541646) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 134705544077493)) (node (node (lf 99516071190675) (lf 1135014320561684532) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953526425) (lf 17046683676) (lf 12953526425) (lf 12953526425)) (node (lf 2056413) (lf 1044957720908464176) (lf 2056413) (lf 2056413)) (lf 141304358985975)) (node (node (lf 12550627475) (lf 2684583952) (lf 12550627475) (lf 12550627475)) (node (lf 1630279) (lf 1144019866924613672) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 10738581518) (lf 1876131) (lf 1876131)) (lf 3473695))) (node (node (node (lf 13221601413) (lf 3162467) (lf 13221601413) (lf 13221601413)) (node (lf 1532075) (lf 8264852997332330070040) (lf 1532075) (lf 1532075)) (node (lf 1695823) (lf 139650460008506) (lf 1695823) (lf 1695823)) (node (lf 16980484325) (lf 1153035865225297962) (lf 16980484325) (lf 16980484325))) (node (node (lf 17043571204107) (lf 864780748853870616) (lf 17043571204107) (lf 17043571204107)) (node (lf 64324987412501) (lf 1134993975837704220) (lf 64324987412501) (lf 64324987412501)) (node (lf 778263) (lf 1004403881100640264) (lf 778263) (lf 778263)) (lf 7986815033)) (node (node (lf 1677910023) (lf 1008913531800387648) (lf 1677910023) (lf 1677910023)) (node (lf 35738356244511) (lf 9297969747952281223198) (lf 35738356244511) (lf 35738356244511)) (node (lf 6241820749) (lf 2097375) (lf 6241820749) (lf 6241820749)) (lf 1157564759124213952)) (node (node (lf 999887088878043286) (lf 1008893184392282128) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 57729796874249) (lf 1135030259721961512) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693637) (lf 96766955749396) (lf 7315693637) (lf 7315693637)) (lf 3309867))) (node (node (node (lf 13355835527) (lf 3342703) (lf 13355835527) (lf 13355835527)) (node (lf 15906152589) (lf 8264952076524132401176) (lf 15906152589) (lf 15906152589)) (node (lf 8781650092566125265038) (lf 9371900858127027437632) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040911055) (lf 127555697705016) (lf 16040911055) (lf 16040911055))) (node (node (lf 44533509398543) (lf 1597468) (lf 44533509398543) (lf 44533509398543)) (node (lf 134702591025301) (lf 1008905279020367900) (lf 134702591025301) (lf 134702591025301)) (node (lf 2023575) (lf 1044957718626762766) (lf 2023575) (lf 2023575)) (lf 17114833147)) (node (node (lf 10330573011789929414664) (lf 1008922877850550356) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 141300197695649) (lf 112160789856286) (lf 141300197695649) (lf 141300197695649)) (node (lf 1040479) (lf 6493992579054663139336) (lf 1040479) (lf 1040479)) (lf 3178765)) (node (node (lf 352291) (lf 1135006070465789968) (lf 352291) (lf 352291)) (node (lf 128107668971721) (lf 7822284277342989189172) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449944167) (lf 11812470832) (lf 7449944167) (lf 7449944167)) (lf 3506491)))) (node (node (node (node (lf 1597573) (lf 3293515) (lf 1597573) (lf 1597573)) (node (lf 1368199) (lf 13690830864) (lf 1368199) (lf 1368199)) (node (lf 8634004080183119200394) (lf 9371900851529957670964) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 128108541542600) (lf 6494001601647080685604) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 2885804043) (lf 3383707) (lf 2885804043) (lf 2885804043)) (node (lf 130853696258190) (lf 109961363914776) (lf 130853696258190) (lf 130853696258190)) (node (lf 123159329751244) (lf 116561923440716) (lf 123159329751244) (lf 123159329751244)) (node (lf 8389566517) (lf 8560226106682844512324) (lf 8389566517) (lf 8389566517))) (node (node (lf 46731190509587) (lf 878307492533633076) (lf 46731190509587) (lf 46731190509587)) (node (lf 35737953542185) (lf 13690830876) (lf 35737953542185) (lf 35737953542185)) (node (lf 761931) (lf 14966636582) (lf 761931) (lf 761931)) (lf 9445872513900345131228)) (node (node (lf 7969822190145161560200) (lf 1144052856904466556) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 125907840344261) (lf 1144013269854748712) (lf 125907840344261) (lf 125907840344261)) (node (lf 9445746397716005126304) (lf 87970325970956) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3473689))) (node (node (node (lf 1409392645) (lf 3359067) (lf 1409392645) (lf 1409392645)) (node (lf 31338833158153) (lf 918817891967795224) (lf 31338833158153) (lf 31338833158153)) (node (lf 130306155323589) (lf 8265060181606887161914) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943819) (lf 1153035864822644772) (lf 16040943819) (lf 16040943819))) (node (node (lf 15944059559941) (lf 138546786885648) (lf 15944059559941) (lf 15944059559941)) (node (lf 16308936883) (lf 9371954879332323426328) (lf 16308936883) (lf 16308936883)) (node (lf 134704470204565) (lf 9371954912317672259668) (lf 134704470204565) (lf 134704470204565)) (lf 1103514964915290292)) (node (node (lf 117108257235077) (lf 1008913531397734458) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638576115755) (lf 927828389891735582) (lf 34638576115755) (lf 34638576115755)) (node (lf 1826971) (lf 140749837066296) (lf 1826971) (lf 1826971)) (lf 9445881521099734106334)) (node (node (lf 10478164980977407000588) (lf 109955994845200) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13893181639) (lf 1144024264971190312) (lf 13893181639) (lf 13893181639)) (node (lf 1990891) (lf 127552879132686) (lf 1990891) (lf 1990891)) (lf 3195173))) (node (node (node (lf 7231862348606289805445) (lf 3178857) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15772115115) (lf 810731499300388888) (lf 15772115115) (lf 15772115115)) (node (lf 100949364644900102929465414) (lf 109964048269376) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1957999) (lf 9002839867066505691184) (lf 1957999) (lf 1957999))) (node (node (lf 10671480971) (lf 1008913529116033048) (lf 10671480971) (lf 10671480971)) (node (lf 64324987297813) (lf 109955994943516) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038938879508502) (lf 1099000913752653832) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1693418338862825528)) (node (node (lf 10671562903) (lf 13087801408) (lf 10671562903) (lf 10671562903)) (node (lf 1432179870104240158) (lf 102265185058846) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 6241755165) (lf 1099008066416705644) (lf 6241755165) (lf 6241755165)) (lf 3187075)) (node (node (lf 106113677910169) (lf 102258474024976) (lf 106113677910169) (lf 106113677910169)) (node (lf 99135754527527676485877768) (lf 1144052852273938472) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 6778560549) (lf 9932619796) (lf 6778560549) (lf 6778560549)) (lf 3244337))) (node (node (node (lf 22541666230281) (lf 3375481) (lf 22541666230281) (lf 22541666230281)) (node (lf 129754184630412) (lf 7084387477402337886232) (lf 129754184630412) (lf 129754184630412)) (node (lf 53331750412365) (lf 138551351017536) (lf 53331750412365) (lf 53331750412365)) (node (lf 7852679219) (lf 936849882932035640) (lf 7852679219) (lf 7852679219))) (node (node (lf 44533509398537) (lf 954849988058570782) (lf 44533509398537) (lf 44533509398537)) (node (lf 1098979476296319124) (lf 864793387331960860) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 5973385289) (lf 1044957719029415956) (lf 5973385289) (lf 5973385289)) (lf 17114816755)) (node (node (lf 88520954929289) (lf 14228676692) (lf 88520954929289) (lf 88520954929289)) (node (lf 140750441873568) (lf 8265096195010743402526) (lf 140750441873568) (lf 140750441873568)) (node (lf 2089183) (lf 96766150443016) (lf 2089183) (lf 2089183)) (lf 3326221)) (node (node (lf 1400995) (lf 1008908577555300368) (lf 1400995) (lf 1400995)) (node (lf 8560262142083443769540) (lf 9371810779537410097204) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040927463) (lf 12349341752) (lf 16040927463) (lf 16040927463)) (lf 3326271)))) (node (node (node (node (lf 1597575) (lf 3457357) (lf 1597575) (lf 1597575)) (node (lf 31338833174565) (lf 1144027563506122768) (lf 31338833174565) (lf 31338833174565)) (node (lf 42336231399437) (lf 138550545711156) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449976939) (lf 6789194542823244169252) (lf 7449976939) (lf 7449976939))) (node (node (lf 9597722763) (lf 3539327) (lf 9597722763) (lf 9597722763)) (node (lf 35737416572945) (lf 112160387203096) (lf 35737416572945) (lf 35737416572945)) (node (lf 680003) (lf 9371954907919625748556) (lf 680003) (lf 680003)) (lf 68727329300565)) (node (node (lf 46731190542357) (lf 954862087988478004) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825639465) (lf 1144027563506122780) (lf 3825639465) (lf 3825639465)) (node (lf 1007699) (lf 1004410480452206634) (lf 1007699) (lf 1007699)) (lf 1139548161054703836)) (node (node (lf 1946378251) (lf 810731499300257808) (lf 1946378251) (lf 1946378251)) (node (lf 125908377247941) (lf 954865381221548072) (lf 125908377247941) (lf 125908377247941)) (node (lf 876647) (lf 101164465455116) (lf 876647) (lf 876647)) (lf 3391773))) (node (node (node (lf 4630683653) (lf 3318163) (lf 4630683653) (lf 4630683653)) (node (lf 57728186064937) (lf 1134990677302804504) (lf 57728186064937) (lf 57728186064937)) (node (lf 130306960629957) (lf 9298086856935755857978) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941613) (lf 8560118003799113007142) (lf 1941613) (lf 1941613))) (node (node (lf 9887797105876965343236) (lf 139648916504592) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16308920467) (lf 86864103194652) (lf 16308920467) (lf 16308920467)) (node (lf 9002984002601856041108) (lf 138553498501216) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1040503)) (node (node (lf 954846693886673028) (lf 13087752250) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11585104749883086422042) (lf 1134993975837786142) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1663131) (lf 14966980688) (lf 1663131) (lf 1663131)) (lf 1148555360443678942)) (node (node (lf 1302559) (lf 138546786828304) (lf 1302559) (lf 1302559)) (node (lf 13893165191) (lf 1008919572671741992) (lf 13893165191) (lf 13893165191)) (node (lf 1990819) (lf 747685509006147604) (lf 1990819) (lf 1990819)) (lf 3326245))) (node (node (node (lf 4764803079) (lf 3178861) (lf 4764803079) (lf 4764803079)) (node (lf 11879669901) (lf 1008889885857480728) (lf 11879669901) (lf 11879669901)) (node (lf 100949364644899552838074382) (lf 9298077853035035983936) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1648378493627318350) (lf 134152230699056) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 13892706439) (lf 1144021517937393688) (lf 13892706439) (lf 13892706439)) (node (lf 101716973740197) (lf 123151745089564) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777815) (lf 14966423564) (lf 1777815) (lf 1777815)) (lf 2056315)) (node (node (lf 1237139) (lf 1008916280780783688) (lf 1237139) (lf 1237139)) (node (lf 1441187619047669808) (lf 8265006123018195828766) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16980386013) (lf 720654014831771656) (lf 16980386013) (lf 16980386013)) (lf 3318163)) (node (node (lf 105563922088088) (lf 327696) (lf 105563922088088) (lf 105563922088088)) (node (lf 110514274869385) (lf 7822257255745224917044) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241445) (lf 1153055654958497812) (lf 15638241445) (lf 15638241445)) (lf 3309875))) (node (node (node (lf 79791760605864921497911300) (lf 3473785) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11879669903) (lf 7822257240352062128152) (lf 11879669903) (lf 11879669903)) (node (lf 53331750412305) (lf 8265069196502723313736) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443662515) (lf 16375513150) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035389090457605734408) (lf 1144001175226703902) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12416606359) (lf 1008908577555300380) (lf 12416606359) (lf 12416606359)) (node (lf 794713) (lf 122608701145156) (lf 794713) (lf 794713)) (lf 16846250171)) (node (node (lf 101715631349909) (lf 15033983072) (lf 101715631349909) (lf 101715631349909)) (node (lf 565315) (lf 123155906297886) (lf 565315) (lf 565315)) (node (lf 1585320401457348696) (lf 9127313416) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3408145)) (node (node (lf 10773348927599102173218) (lf 900825483422728208) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 8560262142083443769480) (lf 9298059832039456702516) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911047) (lf 1310782) (lf 16040911047) (lf 16040911047)) (lf 3440961))))) (node (node (node (node (node (lf 90119) (lf 3227973) (lf 90119) (lf 90119)) (node (lf 15369281669) (lf 1135012667535654928) (lf 15369281669) (lf 15369281669)) (node (lf 5302214667) (lf 7822347327737772490804) (lf 5302214667) (lf 5302214667)) (node (lf 1908841) (lf 134151156957246) (lf 1908841) (lf 1908841))) (node (node (lf 900803497552822404) (lf 3375485) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11476983951) (lf 7527136356769936703512) (lf 11476983951) (lf 11476983951)) (node (lf 114912858317001) (lf 9298167929425630068808) (lf 114912858317001) (lf 114912858317001)) (node (lf 7852679253) (lf 17181573200) (lf 7852679253) (lf 7852679253))) (node (node (lf 10134659219) (lf 107215269134376) (lf 10134659219) (lf 10134659219)) (node (lf 101167016493206) (lf 927847081589604380) (lf 101167016493206) (lf 101167016493206)) (node (lf 15101272277) (lf 1004399484933111844) (lf 15101272277) (lf 15101272277)) (lf 1711436586065756252)) (node (node (lf 119309428072601) (lf 1144037463741677664) (lf 119309428072601) (lf 119309428072601)) (node (lf 1663171) (lf 9372080983420424912926) (lf 1663171) (lf 1663171)) (node (lf 141302345441489) (lf 8560226073697495678984) (lf 141302345441489) (lf 141302345441489)) (lf 3178773))) (node (node (node (lf 1597587) (lf 3539279) (lf 1597587) (lf 1597587)) (node (lf 57727649128487) (lf 16912449552) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928551661581) (lf 8265006138411358617658) (lf 59928551661581) (lf 59928551661581)) (node (lf 8255266859) (lf 101166076067876) (lf 8255266859) (lf 8255266859))) (node (node (lf 11476787339) (lf 109964249595920) (lf 11476787339) (lf 11476787339)) (node (lf 1369129474381381648) (lf 9371873814539030609944) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1728659) (lf 9298113889528636407886) (lf 1728659) (lf 1728659)) (lf 139104664461525)) (node (node (lf 83417800140907063963435012) (lf 12080930868) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11511056563710483300376) (lf 1135030259721961500) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 104576584825608356753915930) (lf 140752455024682) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 14093884496544902398014)) (node (node (lf 10671579283) (lf 1134990677302771728) (lf 10671579283) (lf 10671579283)) (node (lf 8412634141899923931268) (lf 954868679756480552) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925349) (lf 140746884104204) (lf 1925349) (lf 1925349)) (lf 3359007))) (node (node (node (lf 13221568645) (lf 3490145) (lf 13221568645) (lf 13221568645)) (node (lf 1342130966965346338) (lf 7379409281792660979736) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 8707854109071898132620) (lf 9298167921729048674362) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980484331) (lf 1153022671085568042) (lf 16980484331) (lf 16980484331))) (node (node (lf 13758472325) (lf 810731500307120152) (lf 13758472325) (lf 13758472325)) (node (lf 64325255864371) (lf 954849988058529820) (lf 64325255864371) (lf 64325255864371)) (node (lf 680007) (lf 1004392885984198664) (lf 680007) (lf 680007)) (lf 17114783975)) (node (node (lf 1237015) (lf 1008911876090232867) (lf 1237015) (lf 1237015)) (node (lf 137451504222362) (lf 7822230222052832739358) (lf 137451504222362) (lf 137451504222362)) (node (lf 6510321741) (lf 2097235) (lf 6510321741) (lf 6510321741)) (lf 141304291885280)) (node (node (lf 88521357615247) (lf 864777994168942608) (lf 88521357615247) (lf 88521357615247)) (node (lf 57729796874309) (lf 14227767336) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258181) (lf 1098966279941685268) (lf 7047258181) (lf 7047258181)) (lf 3162411))) (node (node (node (lf 13355786375) (lf 3162479) (lf 13355786375) (lf 13355786375)) (node (lf 11879620749) (lf 7084360455804573614104) (lf 11879620749) (lf 11879620749)) (node (lf 8781650092566125297862) (lf 8265096213702441074752) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943823) (lf 12348538936) (lf 16040943823) (lf 16040943823))) (node (node (lf 44531361898509) (lf 116561319460892) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702322573461) (lf 864790088797028380) (lf 134702322573461) (lf 134702322573461)) (node (lf 1826967) (lf 1004396184921784334) (lf 1826967) (lf 1826967)) (lf 8523833459)) (node (node (lf 31337759301641) (lf 13691805772) (lf 31337759301641) (lf 31337759301641)) (node (lf 175926222979120) (lf 9298059819944828796958) (lf 175926222979120) (lf 175926222979120)) (node (lf 1826911) (lf 1098966279136378888) (lf 1826911) (lf 1826911)) (lf 3227913)) (node (node (lf 123158188531864) (lf 900818886352863248) (lf 123158188531864) (lf 123158188531864)) (node (lf 114912455598217) (lf 7379562419573154644020) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547813) (lf 936839992696242214) (lf 16443547813) (lf 16443547813)) (lf 3178809)))) (node (node (node (node (lf 1138821) (lf 3408201) (lf 1138821) (lf 1138821)) (node (lf 1324114368224616482) (lf 1135017065582231568) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 13758980235) (lf 8265096207105371308084) (lf 13758980235) (lf 13758980235)) (node (lf 128108541542600) (lf 140751448309840) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1138699) (lf 3506557) (lf 1138699) (lf 1138699)) (node (lf 96768433111182) (lf 9298023787849274884120) (lf 96768433111182) (lf 96768433111182)) (node (lf 1008921229322191048) (lf 9372081006510169096264) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 64329148440629) (lf 17181868148) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 7748434236364146507923) (lf 138549404860456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135252279607446) (lf 13422362652) (lf 135252279607446) (lf 135252279607446)) (node (lf 15101272217) (lf 1004396186532397094) (lf 15101272217) (lf 15101272217)) (lf 139105067245805)) (node (node (lf 7969822190145161576596) (lf 17046683683) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 97926681115941660810297348) (lf 1008905279020367912) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9445746397716005191888) (lf 1152999579327774732) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3375385))) (node (node (node (lf 1409359877) (lf 3490133) (lf 1409359877) (lf 1409359877)) (node (lf 31339370061861) (lf 83565568294936) (lf 31339370061861) (lf 31339370061861)) (node (lf 114912724082885) (lf 8265042167208377647162) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726091) (lf 17181212708) (lf 15906726091) (lf 15906726091))) (node (node (lf 1155085) (lf 1335312) (lf 1155085) (lf 1155085)) (node (lf 11289920812058490978322) (lf 9371900836136794882072) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 102762089264516544363790356) (lf 139651802185806) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1135041812513980628)) (node (node (lf 117108257235091) (lf 1144021519816441908) (lf 117108257235091) (lf 117108257235091)) (node (lf 106115288703129) (lf 1144052852273938460) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810587) (lf 14966734898) (lf 1810587) (lf 1810587)) (lf 141304358985967)) (node (node (lf 12550627467) (lf 98959536390160) (lf 12550627467) (lf 12550627467)) (node (lf 5302198343) (lf 954873077803057192) (lf 5302198343) (lf 5302198343)) (node (lf 1990887) (lf 96766553096206) (lf 1990887) (lf 1990887)) (lf 3490079))) (node (node (node (lf 11074183301) (lf 3228003) (lf 11074183301) (lf 11074183301)) (node (lf 1400971) (lf 86871619387416) (lf 1400971) (lf 1400971)) (node (lf 61028331806735) (lf 9372080998813587701818) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906676941) (lf 97868346441776) (lf 15906676941) (lf 15906676941))) (node (node (lf 43432789811215) (lf 878307490654584856) (lf 43432789811215) (lf 43432789811215)) (node (lf 31339638464533) (lf 1144001175226662940) (lf 31339638464533) (lf 31339638464533)) (node (lf 974919) (lf 14966390792) (lf 974919) (lf 974919)) (lf 7852597305)) (node (node (lf 2080563219) (lf 12885426211) (lf 2080563219) (lf 2080563219)) (node (lf 69823350956091) (lf 9371756724247253647390) (lf 69823350956091) (lf 69823350956091)) (node (lf 8389369941) (lf 1062972120760156228) (lf 8389369941) (lf 8389369941)) (lf 141304291655872)) (node (node (lf 999887088878043278) (lf 10603446288) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 99135754527527676485877828) (lf 1144037459110920232) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315693605) (lf 97866467393556) (lf 7315693605) (lf 7315693605)) (lf 3326251))) (node (node (node (lf 13356032135) (lf 3482023) (lf 13356032135) (lf 13356032135)) (node (lf 96768433094796) (lf 98966247473176) (lf 96768433094796) (lf 96768433094796)) (node (lf 8781650092016033906830) (lf 123158187999296) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114718415) (lf 129754720993336) (lf 17114718415) (lf 17114718415))) (node (node (lf 26939175837705) (lf 138551552344092) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702322458773) (lf 12080021532) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002143725928598) (lf 1062972117136277518) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16980599027)) (node (node (lf 10330573028832560988180) (lf 14227767331) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 141300197630113) (lf 9298077834343338311710) (lf 141300197630113) (lf 141300197630113)) (node (lf 778271) (lf 8560027915313891016712) (lf 778271) (lf 778271)) (lf 3195149)) (node (node (lf 417827) (lf 1144013269854748688) (lf 417827) (lf 417827)) (node (lf 119311039013001) (lf 8265006135112823734324) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047274535) (lf 936845490254381104) (lf 7047274535) (lf 7047274535)) (lf 3522875)))) (node (node (node (node (lf 1138823) (lf 3342667) (lf 1138823) (lf 1138823)) (node (lf 1892519) (lf 1135019264605519888) (lf 1892519) (lf 1892519)) (node (lf 1679437) (lf 123157382692916) (lf 1679437) (lf 1679437)) (node (lf 15638249672) (lf 6789149506826970382372) (lf 15638249672) (lf 15638249672))) (node (node (lf 5033287691) (lf 3408255) (lf 5033287691) (lf 5033287691)) (node (lf 130853696225422) (lf 9298059816646293913624) (lf 130853696225422) (lf 130853696225422)) (node (lf 123159329751240) (lf 9298113888429124780108) (lf 123159329751240) (lf 123159329751240)) (node (lf 7852564565) (lf 9003056057440805912656) (lf 7852564565) (lf 7852564565))) (node (node (lf 46732801122323) (lf 918833290969448500) (lf 46732801122323) (lf 46732801122323)) (node (lf 35737953542169) (lf 1135019264605519900) (lf 35737953542169) (lf 35737953542169)) (node (lf 1007709) (lf 1004417077253636134) (lf 1007709) (lf 1007709)) (lf 1153060609606975724)) (node (node (lf 1269787) (lf 83564762955792) (lf 1269787) (lf 1269787)) (node (lf 112713432342661) (lf 864793387331960872) (lf 112713432342661) (lf 112713432342661)) (node (lf 843877) (lf 936836692819181580) (lf 843877) (lf 843877)) (lf 3490073))) (node (node (node (lf 2483134469) (lf 3391835) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999397) (lf 927825091356753944) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912724033677) (lf 112162668904506) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943787) (lf 6789194543922755797030) (lf 16040943787) (lf 16040943787))) (node (node (lf 42333143965709) (lf 138549404860432) (lf 42333143965709) (lf 42333143965709)) (node (lf 102816485367955) (lf 138548666662936) (lf 102816485367955) (lf 102816485367955)) (node (lf 9003002018649834406084) (lf 138552693194836) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1135041811574325428)) (node (node (lf 117110136316053) (lf 12482723875) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638576050203) (lf 954849988058611742) (lf 34638576050203) (lf 34638576050203)) (node (lf 2056403) (lf 1826878) (lf 2056403) (lf 2056403)) (lf 1153061709118619870)) (node (node (lf 1279072873654468628) (lf 112155286536208) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 15503794375) (lf 1008918473160097832) (lf 15503794375) (lf 15503794375)) (node (lf 1925315) (lf 134149948997646) (lf 1925315) (lf 1925315)) (lf 3227941))) (node (node (node (lf 1105927) (lf 3211625) (lf 1105927) (lf 1105927)) (node (lf 12550758539) (lf 837753097467265048) (lf 12550758539) (lf 12550758539)) (node (lf 100948774286038799349235726) (lf 9298059838636526469184) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826438324303) (lf 11811668016) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 113810124955787) (lf 10939990040) (lf 113810124955787) (lf 113810124955787)) (node (lf 11363716797751741530148) (lf 112155286634524) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1827033) (lf 1004380791624548364) (lf 1827033) (lf 1827033)) (lf 1693418338862694456)) (node (node (lf 10268893319) (lf 1135012670153392192) (lf 10268893319) (lf 10268893319)) (node (lf 1432213954964701214) (lf 9297996769550045495326) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 8389369885) (lf 720652915320127496) (lf 8389369885) (lf 8389369885)) (lf 3227907)) (node (node (lf 123705863954585) (lf 105557411561488) (lf 123705863954585) (lf 123705863954585)) (node (lf 99135754527527676485861384) (lf 7084387492795500675124) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906709733) (lf 114359142055956) (lf 15906709733) (lf 15906709733)) (lf 3309873))) (node (node (node (lf 40133852274697) (lf 3408249) (lf 40133852274697) (lf 40133852274697)) (node (lf 129753781928076) (lf 7379535382582227583000) (lf 129753781928076) (lf 129753781928076)) (node (lf 44535523155985) (lf 139650862661696) (lf 44535523155985) (lf 44535523155985)) (node (lf 111830139851395719213236274) (lf 140749836894264) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10035389073414974177288) (lf 954849988058832926) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1098977826827436180) (lf 900822184887795740) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 729173) (lf 1062972117538930708) (lf 729173) (lf 729173)) (lf 17114816747)) (node (node (lf 101715631349911) (lf 1135023667417153620) (lf 101715631349911) (lf 101715631349911)) (node (lf 140750441808032) (lf 116558836432926) (lf 140750441808032) (lf 140750441808032)) (node (lf 1826975) (lf 8560081958509419560968) (lf 1826975) (lf 1826975)) (lf 3293455)) (node (node (lf 1466531) (lf 12482723856) (lf 1466531) (lf 1466531)) (node (lf 7969930299079227113608) (lf 7600959377255090946100) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577798375) (lf 101165807681592) (lf 16577798375) (lf 16577798375)) (lf 3350935)))) (node (node (node (node (lf 1204363) (lf 3359055) (lf 1204363) (lf 1204363)) (node (lf 22542605918217) (lf 14227767312) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551710733) (lf 139650057355316) (lf 59928551710733) (lf 59928551710733)) (node (lf 8255283307) (lf 96768029491236) (lf 8255283307) (lf 8255283307))) (node (node (lf 10403029131) (lf 107212584452112) (lf 10403029131) (lf 10403029131)) (node (lf 1369129474381381648) (lf 9298077831044803428376) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 942163) (lf 138552156323916) (lf 942163) (lf 942163)) (lf 68727329169461)) (node (node (lf 46732801155093) (lf 954870335466537012) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825639449) (lf 1008922871206674460) (lf 3825639449) (lf 3825639449)) (node (lf 679963) (lf 1004417077522071594) (lf 679963) (lf 679963)) (lf 1153060609204256988)) (node (node (lf 3959660571) (lf 837753097467133968) (lf 3959660571) (lf 3959660571)) (node (lf 117111747289221) (lf 1008908577555300392) (lf 117111747289221) (lf 117111747289221)) (node (lf 942183) (lf 9395748876) (lf 942183) (lf 942183)) (lf 3440925))) (node (node (node (lf 4630814725) (lf 3375457) (lf 4630814725) (lf 4630814725)) (node (lf 57727649128457) (lf 1143997876691763224) (lf 57727649128457) (lf 57727649128457)) (node (lf 130305886822541) (lf 8265096210403906191418) (lf 130305886822541) (lf 130305886822541)) (node (lf 1639378441399517284) (lf 17181229094) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 9887797112474236461066) (lf 139651063988240) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 8929061900174174208146) (lf 810734797835190300) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9003002017000365523092) (lf 139653010145376) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 974951)) (node (node (lf 954862087250813074) (lf 1135009369000722467) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 94905178124557991190806554) (lf 1144001175226744862) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2056347) (lf 15571083368) (lf 2056347) (lf 2056347)) (lf 141304359002337)) (node (node (lf 10551960965571011592206) (lf 139646432673808) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15503777927) (lf 13825065000) (lf 15503777927) (lf 15503777927)) (node (lf 8929278100447367282850) (lf 792721505279934484) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162407))) (node (node (node (lf 2617368583) (lf 3195245) (lf 2617368583) (lf 2617368583)) (node (lf 15906250923) (lf 10200875032) (lf 15906250923) (lf 15906250923)) (node (lf 131405666967751) (lf 7822347334334842257472) (lf 131405666967751) (lf 131405666967751)) (node (lf 1648386740300103758) (lf 17181311024) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 13892837519) (lf 107214463729692) (lf 13892837519) (lf 13892837519)) (node (lf 101716973740181) (lf 327708) (lf 101716973740181) (lf 101716973740181)) (node (lf 2023635) (lf 936825693877698572) (lf 2023635) (lf 2023635)) (lf 8523849851)) (node (node (lf 10671546503) (lf 13423370312) (lf 10671546503) (lf 10671546503)) (node (lf 1441187619047669808) (lf 105563719991326) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 14832804045) (lf 9002677715489687502856) (lf 14832804045) (lf 14832804045)) (lf 3326211)) (node (node (lf 123156108132504) (lf 138546786926608) (lf 123156108132504) (lf 123156108132504)) (node (lf 128107132035271) (lf 8264979113515059462196) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443613413) (lf 792723705108496420) (lf 16443613413) (lf 16443613413)) (lf 3391797))) (node (node (node (lf 79791760605869319544422404) (lf 3506553) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16040468651) (lf 8264979098121896673304) (lf 16040468651) (lf 16040468651)) (node (lf 53331750395977) (lf 113263120072776) (lf 53331750395977) (lf 53331750395977)) (node (lf 16846315699) (lf 2097214) (lf 16846315699) (lf 16846315699))) (node (node (lf 1204243) (lf 1144001175226966046) (lf 1204243) (lf 1204243)) (node (lf 16577405107) (lf 12482723868) (lf 16577405107) (lf 16577405107)) (node (lf 6510288921) (lf 129757338665068) (lf 6510288921) (lf 6510288921)) (lf 2072701)) (node (node (lf 119307817394325) (lf 1135030259721961507) (lf 119307817394325) (lf 119307817394325)) (node (lf 581699) (lf 9298167906335885885470) (lf 581699) (lf 581699)) (node (lf 1585320401457348688) (lf 114358336749576) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3440913)) (node (node (lf 10773348921001831055364) (lf 918839882200645648) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8560262142083443753096) (lf 9371846808334429126708) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911015) (lf 15570567272) (lf 16040911015) (lf 16040911015)) (lf 3473729))))) (node (node (node (node (node (lf 155655) (lf 3293509) (lf 155655) (lf 155655)) (node (lf 125906229436549) (lf 1144019866924613648) (lf 125906229436549) (lf 125906229436549)) (node (lf 99740291179273090748661770) (lf 8265069185507607035956) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7047274569) (lf 17181179966) (lf 7047274569) (lf 7047274569))) (node (node (lf 109960357789828) (lf 3391869) (lf 109960357789828) (lf 109960357789828)) (node (lf 16040419495) (lf 7822284261949826400280) (lf 16040419495) (lf 16040419495)) (node (lf 123709085573325) (lf 9371954905720602493000) (lf 123709085573325) (lf 123709085573325)) (node (lf 7852679221) (lf 17181769832) (lf 7852679221) (lf 7852679221))) (node (node (lf 10403094675) (lf 123158389325864) (lf 10403094675) (lf 10403094675)) (node (lf 135252279705766) (lf 1008911876090232860) (lf 135252279705766) (lf 135252279705766)) (node (lf 14564368585) (lf 1004403882979688484) (lf 14564368585) (lf 14564368585)) (lf 1711436586065690716)) (node (node (lf 119309428007049) (lf 16912449571) (lf 119309428007049) (lf 119309428007049)) (node (lf 1613893) (lf 837768490630152232) (lf 1613893) (lf 1613893)) (node (lf 123709622460577) (lf 1153049057083326472) (lf 123709622460577) (lf 123709622460577)) (lf 3227925))) (node (node (node (lf 7158066364012550996100) (lf 3375445) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833174537) (lf 17046683664) (lf 31338833174537) (lf 31338833174537)) (node (lf 100344827939109294114947140) (lf 105565599039546) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7181262891) (lf 8560118002699601379364) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624270987) (lf 112163272884240) (lf 13624270987) (lf 13624270987)) (node (lf 1581233) (lf 8265096191712208519192) (lf 1581233) (lf 1581233)) (node (lf 1744981) (lf 123159127523406) (lf 1744981) (lf 1744981)) (lf 139104664461493)) (node (node (lf 83418980840614172431630340) (lf 12080144436) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12953526453) (lf 1144037459110920220) (lf 12953526453) (lf 12953526453)) (node (lf 1827037) (lf 1004403883784994864) (lf 1827037) (lf 1827037)) (lf 14093884496544365527102)) (node (node (lf 10671579275) (lf 1143997876691730448) (lf 10671579275) (lf 10671579275)) (node (lf 8412670170696942895236) (lf 12885426216) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990885) (lf 1153035863212032012) (lf 1990885) (lf 1990885)) (lf 3408159))) (node (node (node (lf 10000375941) (lf 3514795) (lf 10000375941) (lf 10000375941)) (node (lf 1342130965958639626) (lf 7526983234382605828120) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8707854107422429315212) (lf 9371954898024021098554) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726093) (lf 134151828045866) (lf 15906726093) (lf 15906726093))) (node (node (lf 112159649513604) (lf 878300893584719896) (lf 112159649513604) (lf 112159649513604)) (node (lf 29140480991253) (lf 1008893184392282140) (lf 29140480991253) (lf 29140480991253)) (node (lf 679959) (lf 1004396184519131144) (lf 679959) (lf 679959)) (lf 2089207)) (node (node (lf 1677910035) (lf 1008911880586788928) (lf 1677910035) (lf 1677910035)) (node (lf 1126002723126591642) (lf 8264952079822667284510) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8389402717) (lf 2097363) (lf 8389402717) (lf 8389402717)) (lf 141304291885248)) (node (node (lf 88521357582479) (lf 900806791724777488) (lf 88521357582479) (lf 88521357582479)) (node (lf 44535120437257) (lf 1135023662652096552) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258149) (lf 140748226986004) (lf 7047258149) (lf 7047258149)) (lf 3195179))) (node (node (node (lf 10134610055) (lf 3244399) (lf 10134610055) (lf 10134610055)) (node (lf 15906250917) (lf 7600869289869380583448) (lf 15906250917) (lf 15906250917)) (node (lf 8191291231262545068174) (lf 116561118134336) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773452495) (lf 107764488110136) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 26939175854089) (lf 123158389325852) (lf 26939175854089) (lf 26939175854089)) (node (lf 101716973625493) (lf 918833285130780700) (lf 101716973625493) (lf 101716973625493)) (node (lf 2023623) (lf 14966439950) (lf 2023623) (lf 2023623)) (lf 8523833451)) (node (node (lf 31337759285257) (lf 1135019269370642508) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288670369) (lf 9371846796239801221150) (lf 106115288670369) (lf 106115288670369)) (node (lf 794719) (lf 140748226887688) (lf 794719) (lf 794719)) (lf 3293449)) (node (node (lf 303139) (lf 1008905279020367888) (lf 303139) (lf 303139)) (node (lf 128107668906181) (lf 7527136372163099492404) (lf 128107668906181) (lf 128107668906181)) (node (lf 15369543845) (lf 11409817642) (lf 15369543845) (lf 15369543845)) (lf 3359035)))) (node (node (node (node (lf 1204357) (lf 3424585) (lf 1204357) (lf 1204357)) (node (lf 10847144904496058220550) (lf 1144024264971190288) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15772278987) (lf 116560312827956) (lf 15772278987) (lf 15772278987)) (node (lf 15638249700) (lf 1099005863165591656) (lf 15638249700) (lf 15638249700))) (node (node (lf 1006739467) (lf 3539325) (lf 1006739467) (lf 1006739467)) (node (lf 130853696258214) (lf 7600959361861928157208) (lf 130853696258214) (lf 130853696258214)) (node (lf 1008921229322191048) (lf 113263388508236) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8389566565) (lf 140751447654462) (lf 8389566565) (lf 8389566565))) (node (node (lf 1220629) (lf 139651063988264) (lf 1220629) (lf 1220629)) (node (lf 135251876954262) (lf 1135017065582231580) (lf 135251876954262) (lf 135251876954262)) (node (lf 14564270233) (lf 1004399485067329574) (lf 14564270233) (lf 14564270233)) (lf 141304224719085)) (node (node (lf 7969822186296669536392) (lf 17046986878) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 97926681115943859833552900) (lf 12080021544) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8302034753247350751392) (lf 792721504743063564) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3408153))) (node (node (node (lf 2483101701) (lf 3539285) (lf 2483101701) (lf 2483101701)) (node (lf 26940786647049) (lf 810731499300290584) (lf 26940786647049) (lf 26940786647049)) (node (lf 130305886871749) (lf 109963645616186) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726059) (lf 140748494716964) (lf 15906726059) (lf 15906726059))) (node (node (lf 15944059559947) (lf 548880) (lf 15944059559947) (lf 15944059559947)) (node (lf 12550840499) (lf 123155503644696) (lf 12550840499) (lf 12550840499)) (node (lf 102762974726248130400632852) (lf 123159530176596) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1135041812513980596)) (node (node (lf 117110136283283) (lf 900827140340645946) (lf 117110136283283) (lf 117110136283283)) (node (lf 105565532881048) (lf 810734797835272222) (lf 105565532881048) (lf 105565532881048)) (node (lf 1827019) (lf 14966784056) (lf 1827019) (lf 1827019)) (lf 141304358953199)) (node (node (lf 837756402512576650) (lf 102258473926672) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 6912811079) (lf 1008916274136809512) (lf 6912811079) (lf 6912811079)) (node (lf 1892547) (lf 101164599672846) (lf 1892547) (lf 1892547)) (lf 3522847))) (node (node (node (lf 13221666949) (lf 3309923) (lf 13221666949) (lf 13221666949)) (node (lf 1925291) (lf 9297870665461944008728) (lf 1925291) (lf 1925291)) (node (lf 61028197556295) (lf 7527172407557188288576) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980484301) (lf 101166881374256) (lf 16980484301) (lf 16980484301))) (node (node (lf 43432789794823) (lf 918841536568459288) (lf 43432789794823) (lf 43432789794823)) (node (lf 64325255864357) (lf 98959536488476) (lf 64325255864357) (lf 64325255864357)) (node (lf 581655) (lf 1004417075240370184) (lf 581655) (lf 581655)) (lf 7852466233)) (node (node (lf 2080563207) (lf 12886237248) (lf 2080563207) (lf 2080563207)) (node (lf 69823350956063) (lf 7527109338470707314718) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241820701) (lf 1062977070374420584) (lf 6241820701) (lf 6241820701)) (lf 141304157438144)) (node (node (lf 999887088878010510) (lf 1134993975837704208) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 99135164195684672269221896) (lf 16912449576) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852564549) (lf 101165002326036) (lf 7852564549) (lf 7852564549)) (lf 3178801))) (node (node (node (lf 7305658333200028598407) (lf 3359091) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 129754184630436) (lf 9297969744653746339864) (lf 129754184630436) (lf 129754184630436)) (node (lf 1712209) (lf 9298167925027583557696) (lf 1712209) (lf 1712209)) (node (lf 1144045712696983758) (lf 134152767569976) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 44531361882121) (lf 139651063988252) (lf 44531361882121) (lf 44531361882121)) (node (lf 828761849185206420) (lf 1135006070465789980) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1777753) (lf 1004396185324437524) (lf 1777753) (lf 1777753)) (lf 16980599019)) (node (node (lf 10330573028832560988168) (lf 14228414548) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115221553312) (lf 113260301500446) (lf 106115221553312) (lf 106115221553312)) (node (lf 1843423) (lf 6494001586253917896712) (lf 1843423) (lf 1843423)) (lf 3244301)) (node (node (lf 1351843) (lf 864793387331960848) (lf 1351843) (lf 1351843)) (node (lf 128107132035209) (lf 105565196386356) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449927751) (lf 1044931881311469616) (lf 7449927751) (lf 7449927751)) (lf 3211583)))) (node (node (node (node (lf 1204359) (lf 3375437) (lf 1204359) (lf 1204359)) (node (lf 15503515783) (lf 13825064976) (lf 15503515783) (lf 15503515783)) (node (lf 59928820162635) (lf 9298167918430513791028) (lf 59928820162635) (lf 59928820162635)) (node (lf 15638233288) (lf 7674593222366639472676) (lf 15638233288) (lf 15638233288))) (node (node (lf 2885902347) (lf 3441023) (lf 2885902347) (lf 2885902347)) (node (lf 130853293572238) (lf 9371846792941266337816) (lf 130853293572238) (lf 130853293572238)) (node (lf 123159329734856) (lf 123158993305676) (lf 123159329734856) (lf 123159329734856)) (node (lf 7852564533) (lf 1153052360450097232) (lf 7852564533) (lf 7852564533))) (node (node (lf 15944596496389) (lf 918841538447507508) (lf 15944596496389) (lf 15944596496389)) (node (lf 4362543157) (lf 13825064988) (lf 4362543157) (lf 4362543157)) (node (lf 761883) (lf 1062972118746890278) (lf 761883) (lf 761883)) (lf 1153060609606975708)) (node (node (lf 2080612379) (lf 711652306021711888) (lf 2080612379) (lf 2080612379)) (node (lf 125908377215173) (lf 900822184887795752) (lf 125908377215173) (lf 125908377215173)) (node (lf 876645) (lf 140748226920460) (lf 876645) (lf 876645)) (lf 3522841))) (node (node (node (lf 4630618117) (lf 3490139) (lf 4630618117) (lf 4630618117)) (node (lf 57727112224777) (lf 1008889885857382424) (lf 57727112224777) (lf 57727112224777)) (node (lf 121510062301325) (lf 8265069188806141919290) (lf 121510062301325) (lf 121510062301325)) (node (lf 15772246187) (lf 96768163708966) (lf 15772246187) (lf 15772246187))) (node (node (lf 9887580933094851559428) (lf 138546787147792) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12550824083) (lf 139648178307096) (lf 12550824083) (lf 12550824083)) (node (lf 8117540287063797563540) (lf 139652204838996) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2023543)) (node (node (lf 117110136283269) (lf 12483584058) (lf 117110136283269) (lf 117110136283269)) (node (lf 11585104751532957909018) (lf 1008893184392364062) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1728667) (lf 13154017348) (lf 1728667) (lf 1728667)) (lf 1153061709118554334)) (node (node (lf 1279072873654468620) (lf 123151744991248) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 13490512007) (lf 13690830888) (lf 13490512007) (lf 13490512007)) (node (lf 1925283) (lf 17181032462) (lf 1925283) (lf 1925283)) (lf 3260709))) (node (node (node (lf 1006706695) (lf 3228009) (lf 1006706695) (lf 1006706695)) (node (lf 15772115115) (lf 918817891967893528) (lf 15772115115) (lf 15772115115)) (node (lf 100949364644900102929465358) (lf 8265060184905422045248) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826438291535) (lf 114361021104176) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10671480967) (lf 13087473688) (lf 10671480967) (lf 10671480967)) (node (lf 11363716797751741530132) (lf 113254932480028) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1777863) (lf 1004393985764278284) (lf 1777863) (lf 1777863)) (lf 1693418338057388088)) (node (node (lf 1253527) (lf 1135014321366990912) (lf 1253527) (lf 1253527)) (node (lf 1581121) (lf 7379562407478526738462) (lf 1581121) (lf 1581121)) (node (lf 15101305045) (lf 7674476113383164837896) (lf 15101305045) (lf 15101305045)) (lf 3252619)) (node (node (lf 123708011454623) (lf 116553870016528) (lf 123708011454623) (lf 123708011454623)) (node (lf 114912455614661) (lf 7527109350565335220276) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443580645) (lf 134150351650836) (lf 16443580645) (lf 16443580645)) (lf 3162419))) (node (node (node (lf 40134926016521) (lf 3424633) (lf 40134926016521) (lf 40134926016521)) (node (lf 129754184581260) (lf 7527109335172172431384) (lf 129754184581260) (lf 129754184581260)) (node (lf 53331750412361) (lf 9372081002112122585152) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577896691) (lf 9003056044246666379320) (lf 16577896691) (lf 16577896691))) (node (node (lf 10035389090457605750796) (lf 10940039198) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1098979476296204436) (lf 927843783054671900) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 5973385241) (lf 1310803) (lf 5973385241) (lf 5973385241)) (lf 17114816699)) (node (node (lf 101715094462601) (lf 1144030866671910996) (lf 101715094462601) (lf 101715094462601)) (node (lf 1153027619828400288) (lf 9298113863140357341214) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1843297) (lf 101164197019656) (lf 1843297) (lf 1843297)) (lf 3326223)) (node (node (lf 1351717) (lf 1135009369000722448) (lf 1351717) (lf 1351717)) (node (lf 8560226109437932765320) (lf 8265042163909842763828) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257863) (lf 1044936279357980728) (lf 15638257863) (lf 15638257863)) (lf 3375425)))) (node (node (node (node (lf 1335435) (lf 3408207) (lf 1335435) (lf 1335435)) (node (lf 57727112241189) (lf 15033171984) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928820162629) (lf 9372080995515052818484) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742795) (lf 8560081973902582349860) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476770955) (lf 4496523280) (lf 11476770955) (lf 11476770955)) (node (lf 167130062790696) (lf 9371864807339775852568) (lf 167130062790696) (lf 167130062790696)) (node (lf 1745107) (lf 139651667968076) (lf 1745107) (lf 1745107)) (lf 139104664576213)) (node (node (lf 29139004465157) (lf 1008905279020367907) (lf 29139004465157) (lf 29139004465157)) (node (lf 4362543145) (lf 14227767324) (lf 4362543145) (lf 4362543145)) (node (lf 1007691) (lf 1044957720505810986) (lf 1007691) (lf 1007691)) (lf 2089087)) (node (node (lf 2080595987) (lf 864774695634010128) (lf 2080595987) (lf 2080595987)) (node (lf 125908377182341) (lf 12482723880) (lf 125908377182341) (lf 125908377182341)) (node (lf 942187) (lf 114358605185036) (lf 942187) (lf 942187)) (lf 3473693))) (node (node (node (lf 9463472261) (lf 3408225) (lf 9463472261) (lf 9463472261)) (node (lf 57728185999369) (lf 711652306692849688) (lf 57728185999369) (lf 57728185999369)) (node (lf 8707854109071898132676) (lf 116560715481146) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1639370194860933196) (lf 8560226090190170095654) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 9887797112474035109892) (lf 107212584484888) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1482805) (lf 837756396002066460) (lf 1482805) (lf 1482805)) (node (lf 729159) (lf 9372081019704308629600) (lf 729159) (lf 729159)) (lf 8523800691)) (node (node (lf 7822230218758660702340) (lf 1135009369000796218) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 102816283967642) (lf 6862999530218191224862) (lf 102816283967642) (lf 102816283967642)) (node (lf 9224371956932425629850) (lf 15839518828) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304359002305)) (node (node (lf 10551960982613777399830) (lf 86864103194640) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8486430125394151096454) (lf 1135020364117164072) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876069) (lf 10738630676) (lf 1876069) (lf 1876069)) (lf 3211559))) (node (node (node (lf 9597689991) (lf 3244397) (lf 9597689991) (lf 9597689991)) (node (lf 11476967565) (lf 1134990677302902808) (lf 11476967565) (lf 11476967565)) (node (lf 131405666967695) (lf 8265069192104676802624) (lf 131405666967695) (lf 131405666967695)) (node (lf 13503584176538450182222) (lf 9003056039848619868208) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 927828394254614662) (lf 107214866432028) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 134702591025331) (lf 138546786926620) (lf 134702591025331) (lf 134702591025331)) (node (lf 1728663) (lf 1044957718492545036) (lf 1728663) (lf 1728663)) (lf 8389615731)) (node (node (lf 1302679) (lf 954875282128011340) (lf 1302679) (lf 1302679)) (node (lf 175926223028280) (lf 9298023791147809767454) (lf 175926223028280) (lf 175926223028280)) (node (lf 16980353237) (lf 792721504474628104) (lf 16980353237) (lf 16980353237)) (lf 3350935)) (node (node (lf 1008911880453079192) (lf 139646432772112) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 114912455614601) (lf 102266661453876) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676933) (lf 828752502127525924) (lf 15906676933) (lf 15906676933)) (lf 3424565))) (node (node (node (lf 110511187370119) (lf 3539321) (lf 110511187370119) (lf 110511187370119)) (node (lf 11879637135) (lf 102264782405656) (lf 11879637135) (lf 11879637135)) (node (lf 44535388905489) (lf 116561655005256) (lf 44535388905489) (lf 44535388905489)) (node (lf 9224480056519836713138) (lf 17181474884) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1543675923) (lf 98959536488483) (lf 1543675923) (lf 1543675923)) (node (lf 12416508055) (lf 1135009369000722460) (lf 12416508055) (lf 12416508055)) (node (lf 729161) (lf 134154579869812) (lf 729161) (lf 729161)) (lf 68727732084845)) (node (node (lf 101715094446217) (lf 1135030259721961539) (lf 101715094446217) (lf 101715094446217)) (node (lf 614467) (lf 9371954882630858309662) (lf 614467) (lf 614467)) (node (lf 1585320401457315920) (lf 127552476479496) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3457297)) (node (node (lf 10773348927598900822020) (lf 927847081589604368) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1663051) (lf 8265060178308352278580) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 15839002732) (lf 16577781927) (lf 16577781927)) (lf 3506497))))))
set_option maxRecDepth 524288 in
private def p34472 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15d47ef8f7d034a009a814c4f9090615e2813c5491f893fbe32982928f4b1fdc3ff8893108e1e944228fef037d3d7e24f8f5ea04b3f140a48849037e1ebe40187aea04737cc70082cf1bc1408629e8716a03f152427e8fc502da4076420901b90f21e4280cc6f10e2d3e4e7c981be9f1f3e3c44850178fee0d72752c5751d4940562ba8f80a02715cc0e5853d0e693f867f087a4a0231bd437985bca01f15cc37b873aa01b127c2ae84b8a017127c25c5009872212d2803c49f096940164238844a00706740da500182da3ffe0da8ffd9f321e3a7c3c19702923e1c0df4ffb9d6a05b27fcc1491f75022e0ae83b709d90226044800b01153fde2b987349feb1e9444987f706c13fce2f98ff18baa18427f7c4c30af53fb633186690b793fae143833e9fd3046c7d2c4991f493f9e157833e9fcb1b8c3824fe3855e0d0a7edc56b1fb53f86449883c9f4f15ac7d34fdf8aea3f760af81ca9fb715ec41e88931f4f1e944488fa69f5315547d44fd9908e1e840da4fab89ee12647d54fd786be3f5642288470ffd3f4e41e8fd1912622427e7c2af06113f3607081b29f9315d47e44fcb84ae16f27e4c15f1d493ea61a78fa89f8f08541874fc589fa15ea7e1c7251122224c7e0c7f706bd3efe1d983fa9f7b22244434fbb8ada0d2c0d181be9f73222c41584ae9f6f20b4423888d0e093ed605a80751aa93ece3828ed11d4520ae43c882a9f63126427884af1f5f3b6c7514fad8ad61b747c48725110e222444a4fab895e05b4414c82911121e3a7d4c56b0dba3e2444388890f4e22547d3c1bf09a21c927d2c4af105621e43ce81b49f471c142bd8ed19da2221a7d0c15703193e7e29187049f3b1a0438247ad908e1eb27cdced303693e66444879a9f2f1b547cac845108e21f27c9c35f1f231e947c7c8930fed3e360ab8f8b8d8e0c227c4c6dd0e093e1e0da8f858f4a3e0e44987989f03054c7524f078ade3c1a7bfc3ad079d3df60d381ca83fb00f40fe4f7b8aba0e4425b4f798642140c0b745ff8c0217fc2764f778dee3dd636387349ee716cc2db810b05793dc612785bc9edf21f47b6c8470f293dae3cb87b09ed3178c25986b49ecf1f4415047c5853a1f143d94f658baa3d8e2fc860e8f8f07d47b147bf8bc61aba3dec6231ec1083e02e81e70f7a083c2ca859b03f63d6c7b047bd83ce1ef43df888111061ec43e381fb0b2e3d827b1c10905ca3c3a7b0c093048d3d7e2ab84b89ebb0dec212838e9eb711243d848079076201a7accf2f0f613d5e1db80269eab024405f4f5386f612a41c64f518c3618f27a7c08f01c602da7a6c5f70c1d3d2e28384ec9e9317543074f478bae183a319c04f0c65215e43888569e8b06b40d580268edb220c3b64f438cca16f27a0c5610e2d3cfe3e487571e091d463a88008841b07a42f8820c9e7b06ac1a14f3b90e2217a152cf2505490ea61c0843d07513ce61bd85cf09520e3a3c3c78710e21dba21dc507097110be21d842f0a7d1f5e3c2879791021f5a3b0c16f0e3b1d843cb47158e2a14ac38e4f3780d613b279ac38107513cce31e829f1e631f1442e47538c4207ac3a948638eda1f1644187d08ea70244212863f10b61d4c3e282468ebf1d7c4314f2f91021ef2796c1ef00a2179c1044f2b8be6183a3e0c85b0c7d1d5e3ab87c090a316843af885088c70e0c03584630bf60efa794c621048918b6328862b8c5618b429f4f27853e3c963de88810f9d085e2de8027042e16f401386c902c20c32791c67b0d5d3c8604882429e3f1efc78ec8830f8d0aae08182aa9e3711243b54f19870201442f383a48f170e0402885e7074d1d6e0f4820c8a53049c3ad878a889322043e2400783da001c1564443889214a42214f17817e3c56430877190761dc2789c76f1e2321c44024f0f8cf60af2786c85f0f6b21c43da4f0b8b9a00e40ff484d8eae21342d04f098c7e1f14440885a9e0f155c282858e9e0b07ac02e820e9e07224c3d24f018bb2183277fc5df0e253bf633d82e30d653bee77e8efb142611c450b4efd941631e423a8c7c9df711fc23c8c8e87fb01641fe4ef98bb6183277bc0ab0a7d3bd633d85d70d593bce35d86d71de30d8c43b88790ff5185e30b8b629ddf21ec776c86d1021185e3048b388c2b185c2d186149dd715bc24f850509d935b611282191ad93ba62b784870812119a761c5711d853b9e318866e9dcb1bec37c85bc9dc73ab40e88ee1834e009a1fec5ed04210fde1fe84d707ed18ce1c084b30bc60ea2318c6330c6214fa76fc50f031d3b7628781909db720fc76cc88910513b5e2a784ad036620ac43c879c9dab15240d985791da71e6c768c889107d3b3e20084289d9b104423644cb89a2132c3924ecb8ae20ecc204848508cd3b263788ec784960d12762c56f09123b0e1d9846a9d830ecc2b7848908cd3afe37b87369d7b15bc24585590b193aee378871a9d7315cc36386f70e760a241a2467d8dee19f415e4eb782de3ad63d288930f193ace2b681a30dd20704758c7250f5a211c44c4341833a0cda0c9c6370a7d06260c984db03110cfe1a0853d067d3abe2f586230cb53ab60ac81a503a13aae2eb860c9d530c5c1af46438c8619242de4ea78c8a192c2de4ea58352072a751c56709e2150c2bd4ea18396069409c4e9f8a8a12042144e9d813a028429f4e9b83ce07f274cc047018d) (ReplayFast.packedGroup 6 0x15c4766467d83ea19f2104c1ef04110e861c083a0874f0e041d3467f894619fa086c4a50219164e2b785928b2315bc2c8458f8ade163a2c6c56f0b1912f624f84bc896f127c25b44bb893e12ea209c38508250e8e1c083a2a2a3027474c43a587020e92233c57108cd0efe1c183be88d315c423444658ae21192235c57108d511b62b8846c8e7715cc39d47338ae61cca39bc5730e6d0af60fa82bc839f15d40e741c98aea07220e6c57503991ce62b98738a27b142c89e4ebd8a163af2756c5751d59453e0a8818aa21311fc88441d18aea07428a6c3b509d9452e0de852108a9452600b813ea28f102422247618ec221228a2d0530da9450e01f8082a2831c3c22148878a8e1b7435d8886a193127c35290c8a1fb047487e43d18c120f4289fc571076613b2712c2d105a638923cac69d0f2944f62b785590916163a813c55510f53cee31f88059e7620127e2c55520053ee634e913c8f2b12642aa87949f4720b4446487b832e06d2422c6dd0aaa1c12408c5671f451e5638281231f711cd62b986f70e691e462b38fc5108a2104423887910fa1e4488c44b58ace409a1e8c49f00f2140c191887b09a213340b787930f2a21b4423881110fa0f4436c83870d0212d2838c5030aaa41c288cc503064601e430491189e9b0fdc1fa85d71e9944f62aa90f08af7159c2bd488789f6221a89dc6e320ad44e67ff8168a17f052485f487b893e140c1918609226e1b5c267887b10fa21b442388110f2a0f440b48387021e12da89bc503064601e4304913582de3dbc36b51338ab2121c21f51318d761b742aa8693110d44be35d86dd0aaa13d434888878daa21d444488870e0944b643a86d0a2570ca409a9078a25315b40a481bea24f153c08d9002a24b211442387ff22470c7c1b25121821e402a7c7c10f03190d767c7835c8ddf1bbc37685bca23f14b429e871a901f21e4407501da03a05a288ec84920061e8e40187a2a23707947ee5119a1f605ba836c56b0dd241b288bc6d710e62246449856b11221c9281dc56f20751f6643887d8a22b15243749113833a0d447edcfdb098613047585111834a3b823bec0770ef9443e3758f758ae63dd2886c4fb0dd20d447ed41cb8aea072a885c6eb220d4426304807707120f5281cc5092071441e2ba8f74a20b03dc11c80f4895b126425651038aea156c28681d50b21440608c90d9a1b20d9287fc1190a9e43f634c8faaa0d715b483550fb89a21b5a87ccf990ff11df686780f9101e21e43be50f7875a0f4a84ac55321293e962a78fa4a1eb013409d50f3824606d2878c1231f4943be11e8f788eb3002441d8758a1db15240cb90258ada409281cc6a9207143ae0a4816c8973127c2af84b8a1d30d3c1af50e780e605ba7bbc5731eed439624c810f095d1e6e41f88890f3606da871c15709d9438608780ad0365437e274818aa18f21dc43c90c6905b211c416478390061e0a86ec78d103b224c40e41718de23f8a0b4c171098605a27c0c56f03aa3e0286dc5230a2a06d286cc16d21af406c3fd50d588f615242b3840121a21de43bf889310da20744218455097e15e2869c49909ea048c34c854f095d402624f9008a1a302d423a80f69ef7127c7bd50cf8c1213fc03b83ad08f20f4a866c80106c93f562b390431faa3aa2865c2af217941462b39050a1930e5c25a50c78ff60d9221dc49f0abe1aa421d504789ee411a81cc49f0abe40e2862c22f1c49430e42288470ffe0d92828d051208543060f28fc8a17f1b8c35d90a89f2715b47c950bd86523e3285dc49f207142e67c490b78daa421684288869f230d2c0a4835f1f223eea85acfbd0ff142ce2aa8119206242c67fe816ca15f06a4856ceb9213d42ae37490a986a23ac62b58eb0a117140c84550a78a06155424c811b0d2212bc852d05d0da93f0e2b58fc2a1471b7484e50718932046c83850a1826e04bc013509f8aea057c0d481d0a13b1a4c82b509b833a40c284cc4e909ce0c2284bc55f0e35425605a81b2a12315cc8485093881214fa848c74f1eed423e096802685eb0bdc17c82f4a11b13ec75186991f2d41062b385470dba4102845c16d1ede1b52844c1230a9e1a647d250878ade1d047bb5085911221d2183c33f04f20c1618284eb060d420e3d08847111942062a7811b02923eaa83fc6e320fb1a4c3825033a0661b42758ceb1037d4136363904ca0f718546fe507982ae14240c6504d8ae61cfc82650778a5641d62968342a0e71264838c691095d41be2aa85030d223fa2836c6bb069a3f0a835c1bf20d33e441b150018a06153c08d9000a0cf3e3c1b05065821e06d2831c50920193f7629685271fb941863a78e02a0bf159c7cd9042a0bb3b6443a505b8d321b5282cc6bb1f59415e2b384fb0a8e3e8a3f4c8890fd1415643a86d48cc7198c36050539fa221ca360c6c10d8a16f2828cfd506c512e628484b89003200c400482390da208a827c11b0d223eaa74fce9f0a4206da826c6eb0e69412e03a816ea0931aa42af8716a08f046c0b650458d261b52821c4fb0a9215ea820c7251fa615ea81fc743207540f639e903b8ab6164281cc13509713f2e7728fcaa06f128c29f4fcb86860d1415c8fcaa06b17e43085033899a0f4a818c119036940be03a816a9f4f065c36e83511f0706d47c18fa6a05b3e0c448502b8aea40ac02f81cea057)) (q (ReplayFast.packedGroup 6 0x492e18e908ca1cf0c8c873514380c6450a924c3850a7d491e3489056a3cf1a4c8f352458bca1ab2921c4ab070e1102920c5430af148fe3368738a47b13ac0e8523b8426009a7e7c4db09b23f3a0b8c1a902e143d6157817105e60bc408390f4a4731aec36a4307855e0c1c1b848339066201c1c55237855e48d637b834282df3db40b7523385160c32918cf1307151486066852108ad48be12b8344a45b033407a522b819a06f2914cfbd0a9a1c128efc1a323bd199e40487ba8cc3199c33085bca44f402c8038713026648962ef83a48393069c06a81c8a447065c0df5221877e13b290fc6b11d1948760918dd8a0bb4174368521b8dc61fd290cc6b10d3a048c6eb51f58f323c0c40e8ee9a3ea06f206dc3bb01b63ba290bcf0303810f5625483d4a42b16b435747ed866e1fb444752139da615ea33cc6790d5d484640c86d4a41f055c0c8520d87661192905c83f22ef3e647de9176a2972064407914aa41310043fa43a380960e8a903c4eb031948161d690bea307460c257520383a2474e06980d7004d1f068e9871a8b4316843e052018c3e1fd2819c0770c1240ca8ffcfe10af147f631d8446a3f70ae433f51f989ae13a40c751f78bce3cd277ac2ef1dea0bda421c823108547d62678454a3e711cc85f51f1899a11528f7c38707f1148629081bca3db0e1c3409006a36b46d43c751eb8e7a442a8f4c4e708d946d605a91b4a3cf0c7436a51e58a721c6a8f1c38708514786066886aa14b429425751df86a244a28eec04b0749476e1de8eeaa3b30524066816b23af406c8cc51d589d6072a414c829095d3e2e0af8f8aa32f140434084bd070e0f548cb83cea3a714e422351d1815a111a8e7c6c70e75473626686d4a397206c3cf51c980be02128e3c0cd1e41471604291c3802e04e28e0c8230f5546fe377853ea1cb1a0487251bd863a05b48ddc4d10da946e6022803f088546de21f804b074d46d62a98f99102a06cc2908428a367434c34c90a4a3631b0c159867ea35f147c39151ad8a461c9212ac25506893d762828f5ca35722547de915ca353140c18e9130a34f186c2e0860b0c7e469641d8854a3471b7435d8722a34306a40e8519f808202128cec01d0271466e3368468a3331ea44108f20a32f133c366816ea32b1ba48c9c6bb0e494646340912088c318c42308412a31f0eac22c50418d7641028c6c3ad08a93ca60b08f28a28340241c89140a31705240cb81bca31315242bd8197107a461e78181bc9f0b3e140de51859fa615ea8c1ced9107e15ea8c0c83f0af120c64188898a2ff0564013517d8d7645ee36e8724a2f314ec2365177a1b61c128bac6a9097945ce2f183a48d6b102423246b18d6a169c358505589ee1a442a684af1f563b6426890548f8b1f1474d5171875a45be2008454a2db148422a516b82b204328b4c7591065459e1588026a2cb1cf488751638e7a3dda8b0c5d90749457e283900aa1f7406c40c850321f6411a8aec5551fc920a6414816aa297452c368515b8faa0a723c2c7510f0944360b7901b221945663758ff6a29713341e6510d908215fa884cf03220320f42bf50f18a0615fa85fc40108a5410e7cc886ca05715248a95029855e0c12213c4270a3e1c1a80fc04f07493fa605d87550edd3ece3dc877101813ec6087900c9f4f010402284b69f0f058403284ec9ec304646ea4f5d8aae16327a8c63b0e0d3ca60ad80269e4315a48a54f0b862a44023bec4790ef93b8e2a790f09daf057c8154ed58a8e3eca759c5551f4d3a862b3901e9adb15b47c348938a9e3fa23d2c5670f4922262ba8ee29107126476b48818ace3b5243cc5751d4121de0d190be90e3068c88644f389e64422437c5431f6121b62aa903090d70d4475948698ace40a20fec5d303f921962b39042811715d4045485d8b823d4242cc1e91ec1213e2e58f5c8557088c6b641ed83da0aaa1fec22b07f9212e0f58f20908f07ac794480383ce3c2a0e0c56d0381082e0f4820a8aff159c2bf42ad83da0ab2123c1eb048d090e0f58242849307ac124424583d609121c5c37b07150e361bd838c871f0dec1c744b1893212c20fdc1e703f507fe0f381fe88ab15a422a44af893212ba255c499095515f62b3857c8e4b15ac39241bd8ada06f20e1c56d03851c9e2b587268e4715ac391445b8ad2116a22cc56908b1114e2b4845288af15a422b41f983ce07e23f6c8030fd91f8e40187e29063211c4184781908e1e023d0c8470f411d5643887548ecb21c43b247b391061eca41dc88310b9206e436881a8eff21b43bf44d390f2134a40cc87910ed1f7e43c87de902722244094815911220623eec8890fb919d644986748feb224c40a47e791261f9a3aec7f50eb920e63fa886a906f1fd442c48098fea2022203c83b080d1dd641d87748ecf20ec3b3478990d21e222d0c8810b411d464408750906b2204432467590de19d22d0c84b0b4120ce42785a08a4b20e42924831906e149240ac8330a49204e41a852489a720c426944079026101a3aec815080d00263ae80088eab1d5400451578d7642a637481a3215145562f6821183d208420dfc56d037d454e27e85798ace15e2804c5070aba4022394c56b0e5143262af90c89efb15d47be503d8ae640f281fc56f207d3ce601d8f388f7b07ac3de4efd8bca3bf2787c1f51e1d3afe2b98ebe9d9b) (ReplayFast.packedGroup 6 0x7040de80f506960ccc0a48071175634b4530832705c2063a884c5730ade2f345cdc4fb0afd2e662789240972b14cc2988573172a4d4c5d14b958a6614c42b78b9526a62e725cac26b040207bc2b885330a62138c2b784e517360d3c1a28b951732240c193847b06120c341588213004e026c061849319d12e6e2b885330a622e6c26881c31e0620f4884935317314426260847b0afd2e6e2b89355173211ec5cd8ba10a8e1b74939857c973715c45cc847b0a62149c38d86a9173613ec2a191090a464a529aac5330a624d4a599c5330a6215d45998b3126a70abc1a34b338aea15bc59b8571166611ec9ab429d9a3233e429985310aea0a740758ec726a64d549abcabb0aea15bc59b819d0a921e6c2be53558ae215cc2b780cd17822eec88a8ad6a6a34d4467c53538ae215d459880cd17310a76135856f0aea07841ab8093053a188469f53518ade15d40f0527b906e1f0a7adc05f01bd0a7693d829c9a633d6c1234d0b9a1634c469382311a0d39de28685909a570b347154d0b9a1634ac11a8d049a1708b411d8d0a9c5338a473b82311ca5388611d82351c414d3e01b838b1e2602e29a6c02f1d354d2e2f585c725ca4d2601a8e9aa68f0f9478c527ba4f6091a9a1c05d26854d16150886301754d0e2f68f2585423c9410845958b2a166c31f53418122091a99fc11906323a82884c0cd08f644240e0533d875a11dc22a495f92c2257c013533b8a1a07640c6530b81ba427a647c03f261531f663e8c7908ee323a63ec47308fa31f299cc6290ca14cde1cd843ea37f15848df43a787d2176402283a6a45b11d491640a3820e028c013530989f24c2298fc4f90afd414e2a48fd70af535be02285d907d20e926b5c6bb20a535a66b58231044a08f46b44d6b9ad608dc10f8d6e9ad74c7c6b5533587820e2a324c5610c921c62999c21f044a3872998c17901054cbe3da81fea65b25ec4ae847d12c94cae1998e48a653074c0e540fb816a03ea993c4870b194c960ec903e8fc71a643f151ff81c603c48ff81bc9dff157c3528eff200d4c8e3c78f9903614c860ce8ee2a3033e648c047e3a1a6048c41787e305b13e567ca86d6a63f08ac709531da4a6426a858c4fd21614c6e34087e185ae3f643f05319808e05020dcc5570a0a16420d8c1b10a2e06e298bc69315014c564d1848115354c4e27d857aa623115c2898578a61f15142bc530d80964c2e04d80c69d3f20fc40a8f990a923a7a3c2c09f018d0df602684bc8343013402884b6833f16ac00885bb02721abc8054129805a44a40e1851d032e06840cf805709a604a41be8784a613151c2bc491183ea07cc19f89108a331eac41187a90ada03341d684d30a321152983c50302d94c160e7853b09d211b2981c5dd0d5d4c06282855725ef401c97b900aa5ff3a9c38c52fd8352077297dc6af0bc612da97cd00b200e042497bc04f02714bd6295852d06894bce36e90538daa414c39146798dde19e2978c4951ef6124a208cead08220744444853b0776119a208c4e902ba119c208802688d711ac23484e925df14ec0e84f7b8a0e3dea976c047009612da770d2dd039e07340ae8ee0a5d71b0439c52e9a022198e7fb86630e6d4b9e27e857aa5cb182c41b87baa5c706a40e652e189b613a41fc52df9be236fc1638de0a2a73f848a952dd834a05640e552db8d3a21ba8c1c54323054b66333838aa2d706948b552d7849609ca96ac5610c9e1c62969c64f088d497e059925ea5a320fc25a50b182321524858909aa59f117c24952cd88e64b2e2008456a59319b465252c78d02422a8d9c4f523654b1627a9088a58702d454f52ab823a4aaa960c24b067d4afe3788342a57b14e439b52bb823236fa8bfc15d22fd4ae627a84ff152147560918dc4a0271d048ea859109b2136c8095283a5060b5a8eac52d0a5647547fb52b790160f3a95ac8190dad4ace05a8553036d4ac606e81cca55f104c29f52ad8d2644ea955c54d1f5547661d691d89f6f3edc25752a98dea1cea953c7b50edd49f6349927c910f1a4c44352a58d261a4460651498016452294fc4fb253d3fee0a48ffb22514a8e0278f34a3b301d48ec52a18a2a15ea94fc4f50a062a9a94ec3eb07ba13b294dc5f70bea13b292dc5d724b54a660f581fca52f3a3473182c91c594a1e9438e00a52b49cc2bc52938d32152c85252919f463e22947c69913d5451636e91450e494a3636a8f959f2a15e2945c5031032406c36b84d102d94a260498242a50f37c41648de0a50b03346db52838fc621fa940c50b0b2149fe34c8693155549f685b907ea4f73c743e84da9833a15540db4d899b12356c0768da890f7152443d524f8a92493c432527982323a8293bc75f0c7d49d60ce81b6a0ef0abc83b50ab8d7605240cb90aaa4e7224441e4edb9db6434a938c323028701cc0b4413d8286003c09e526f895e20bc3f182d6a4db120405a8880a4d70374765526980e644e2933c6910da949962a7924f1d4541c634887049f9b3a8c76d907090533ef43d34307864e0c1a413c149032e13dc08d854f105212bc413882f1e061e8c7e681bca4c70674837526182320c74750525f816a02bc1c58809001149760528026a4b7175438a5259864e427c1578305050a0cfa92bc6dd0f2949567e292539da612d2928c11b0a9e12d4927c83f1f3221ea926cf9b0969))) (q (q (ReplayFast.packedGroup 6 0x3f840e048f18a2a148c81243a98096177c1d4434783ea07cc1a3465d80ba3c921fec1e907f916fe03180828a5f174c997452783f61c62272c6230489138e0d19128807300e41539350842f14cc2988ec680734d4419380390a5e138c2728527042e342c47881f10bf216fc031830905623d241378277049a00fc013808707020fbc21f80c68b7f16fc32e8d050466332232ec239045a33122dfcd271a0e08bc66544d587de021a10bd3510402080c2df821309c6139418482b30562135417082e306e2085c10a85730ade197448787448cbb15c42b98575004216d433780df0525085e0f7824f049a097c13082170702149c297844719e2336c6a18d3f0cba34e2661c06300be0a4263dc24d04d92eae126923a93a7093c137495f8e9a1c5a487c53109c61394293830d061207c410a82b31d4e1c6c17186a71ee209ba478c8f11a4e341410d8d0e91e323c4681822d1a2123c611082191a0d1d4e2e587528cbb12a4212895e8c7b188412345d1829244d22dfc4e309ca2eaa2b2c61b0c7d0a762268eae841f14cc2988fe283db200c7b581ec807300e40569351054e0a7413985310a663b1c2b885730ade34a469a832706e2083c0788d3b0926193c3a2429d853a34d226ac52709aa0b84171900a853b093412785310a664d4476382a7007202b42b2829d04ed15969a882a7064e0dc40f984e30ae615bc27285750b7e23c42b245bf8b7e4d44153832706e207cc27185730ade13941a8890f0ac916fe9a882a70a6214cc763832706e207cc27185730ade1394481856586120c3415982151d4e1d1214ec1f326a20804101832709c613942ba85650b7e23c414e45bf89c615cc2728351121e0a722b2c4e309ca240c14ec30905620acc10b420f8ae615d44df89df06a2274a0fcc4f918a102662aa86e32225025e02c924080ab024c1234039853a34241078039012e0afc01781f90f623cbc3d987d101320152270c059042107ee2b9856f0e99026615080e719ce0a246a040558532079c137826d0132350493980550542039c67583fd19c5015615080f30aea15c404d80df00aa18a42b9856f0cde17a41088d1503c710e4967409983c6350204bc039041e0a64684829d057e025c137826d1a8202649398d3c813333342b88575013207ec04d8f5a813315c42b7809883f7171c0fd87b30fa2159415041e38c5215c42b985fd0cdd025e01c8d09057e025c1318ce124e6337c2e381fb0f623cbc0f1828719ad078e2f6821100ba0a2466a4097841e342415f80970f661f440f1409783f6173469f4039857e34241078cdb0c7a00e404b81e3853e0d5c2b78575199a34d427081e319f1159667380eb1a75078e0c081e289c30d646974097857e18f404b82a101e634ea04bc2bf005e07e43dc880704c618f404b83c109c215c42b7849289c3105421a802f0ade15d427081e106ae0a7a270ccfd19f617341c540978ae215bc24a4039857e34241078cdb0c7a0a6414e826f00721ec43dc8f2f089220d440385bf1a72174c01e809709c215941e385d11a7515962b88575071610542b282a101ce03cc674809b01be015403492411a2917be31182468acb15c42b7848c89c301c42b884e10ade13541fa80998872124a04bcd39007a174c31d863d012e02641c585710ade0a842e8856508f2120c65345d18ae215bc21c848e8acb15c42ba8564813315c42b78575082a0a8424780990acb347466786230f7a091c674808d1eb502662b8856f090211d423f8c7a812f34e41e0838d071612642a58d190c461ef412282470132025c2b282a10ba210ac40b881d0fea1ba432e86590bde11522e8c5710ade120423a8ca68b7f00e415f804b087a177c1d283c10e9616fa01cc2bf03f200e40fd45bf8bbe012c21e83a50b7e188c3d88449048e023406345bf9a3e17442df474b8b8e17ac97281fa8c6717ac30545d187c6347407982a08b7f331c1f48d1e807317442e385d30b7e00a401780391a7210f41d2874b0c6635446b78cd28e97330c1f48cf28c7b079c3e987cf0f6a11240fe81f903f6000c01780390b7e165c2e385d10b9a18f413182471a3633bc691843d09664a8a31ec74b1a9d083e68482bf041e34a412d8cd90f623cbc13c827b19ae335430cc05d0415083e6948d09057e083c30c863d0f6233660fd85cd26ad33461a78ba28e97334467a8d531a9a12cc1d3463d8c463cbc22487bd048e339c002827f2482344a30cc2a719b209a469085cd0c3607ec3dd875f0c7a15cc2b786fd0e963492107cd09057e18646a0820f1a3e171c0fd87b11e5e0a0c672828122123432676c05d0421083e67680c9041e0a0468b826919ad345e94a86211a2d33b69aa9359050633b29acc269050633529abcd3f04d2336a9aac63b0c420a0414192948c3334246a082bf0ae215cc2f992730cde0a041418619252a34846868ce50b9a01740fd93538f623cbc105529599ce024c10782471a2e1f242e687b503f549ce2f985710ae618a433752418be208428aac6470b79342614e8d08a21301748aa429d853a097c66d4bab864e0c3214ec29d19b52e560cb854903652cce23d8bbc853b0994694829d16662e545d586bb10d64d544e94bab8ae6277a5cac575137d2cce14e8d1916662e545d58d2d8d7621aa5d5c1a30ae215cc2b784e509aa2f345e0847b221220f44248f030f06) (ReplayFast.packedGroup 6 0x3b3a9e1c6c726ed4f061a7917ca77f20846ac93bd903246ea9ddc47508a94e562828f5ea4974e549258c1a9eaf0e0c7ab43c38786134a9dcc5df04dd4e46349939081ef1de407b53b78a0a4bb49c153b58d76438a418c40110611db62078665049e18e23b1c76d0ec547b640c880f0db247b41e653b380ea4ec606683ad23ae3de27b7cf6f1ef146b619085030d760d3c8d64d4f9a9e21d26acc81f104a3ef43d7907d0a4606f26abcd571ab2162c6aa53af821e1a047af53ad870e1a046744cef823a33ba9d5c74703714ea636e86e318554e9e20086d2a74b1c6c8d88ea6a7470abc9604d0385ee177468153a18d4e1a847f6529d8e9e3fda827c6a5201504a619081490a0615b435d834f0dba1c948278897113221cc3c687ad0daa3de40b686910251413e7818fd1209d184e94e8612a73f100440e87f5098a42fa612d39f184a0d3c623539f86960d44638539d8b5616ec357539b80924d7290ac5a324294e661908f908fdb1fb47f253978b5216e43575395a4961a6465a53938b5216bc30653918d22304a852c4f521494e3e2b681a30dc610626c3d2a51c21296618683050d860af24d0ca5900ee2682507cbb31b0e283a8fbc05123ed2e5e03a8b969767277c5d980751acd361e30480791b0d445e35d86e906a2445a9c6c2e72717013410451ad8daa21cc7818fd1235a44a29c4c3ef0c294e1e08482bca70b1b243618ea6a70714147af917311254e061f28fa707494dfe79484eca6fb0edc68352b983de07cc13645918e824ae42c8516187c64582839c4f520e54dee17c828ca6f3178410453778cda403a317c62f0ca14dd626c84db061116962d285b30d5d4dce0668454a6e3052418e86bb21154dbe02f8082a6db1d047ba5359a6b229ac18d8a5aa6cf0c14186815b05794d5e9b39356a6d71b1c39c52a98cf64aa29b4c5dd0bbe12f29b3c5a70b6619429b2c2a706dd35d62b68d74a6c71a4c972536188e64c3a20bc4170fe94d7e31d8272a6bb1794104535b8c7609da9acc31d06462e329abc5dd0d594d5634082a905e54d0e3d4933ba03634e299cc6eb0e314cc61258292a65f1aec85453298ae20ecc683428f84960a3a993c6931f2d4c967688fe49f2f1aec7cb52f3840209da8cac35123292eae14a8bab05254b9627d857b1082206480d91bca573136439a52ab80c6021a20ccfbd1db2154427a86910956106436952a98bca1aba951c33f05f20a3a94ac46908da0ecc24b5293a6724aa432852738a7e18c49394ef78ae61bdc77b8344a4e719b4209526586460c745c7454b863a152a925c6910d26303a20cc4190e0148ee0f782eea43711f450552078d3212ba8afc68122bd453e7d3818aa10b421426050a9829242a289ac35f1f261fe42918d4f9f7a41f22a5cd4f09a2152a899d0b506c1444e28584891f7d43f66fd858b1cf139ce6fa858b1ce53bce1a790b909863bca734ce691be5439e85a83649f830d3c7e0905b9e063f4482d50e3869e3e4c2918fc2a0d7068c1a5906a9d073a0c6ff50df857a0c3a7e0c3211f81152e2a590fca1931b241dc8eeaa1731aec1a7836320d61fdc2918890a0b70d3c827d1930a4644a21aec34d06ba3462812cdeb1cba162c72b4e839d12162c7414eb5869605242718eb51ef1404e7818fd10382148c8c945d18a061742734ce690b1639c27f1c73d22b13f8684287009fb73f6c349869117d53f6e5f8869918d13ede1c184a109d93eb6586860915b93ea6284812d229d3a46140873a856b0ad4086c151021938be26c920680df05540374d839b063a4411b8e2e9ed707d40f8830a9eb7135c86f4f4b89523a327a4c3b700dd3cd61fd83f50bb23cd2792c05f007e021a76ac4f520b51b4e24c854b1025130636984c10db135d60d1921a9aa70d346a94d718d760d3c7d64d698dd63fdc33184d91dfd354e35d854b0d223eb26a8c50b0912163a6a7c503023a4a4a6a6c15f039d350e80588930d020e1c36c8eef079935062d881f103e616dc337828e8e9708c43a54d3f844a4d0a69ec6bb25e534ee34e92aa9a73140c8734d358d3a3b52695c041266119d61688d2a893b127433a440786fe101a3aec37f0eb934be0cb8fa89a5317cc7a44d278ab24c9a692c1532651348e28192b89a430c9c7e741fd83ce07f2427c037109d34260a98d08912714144494d1f8a1a4c9268ec1d72025346e28390c89a331ba41a691929a2f1bc48244d1585520cec12082729a2715548274d118656055c99d4d0f89ea33f2686c12324c9338e36e834f1fb51fae19b87eb0fd21eb444a8ce29a173fd40e04d0983a63a92683c49f1e95118623b83ad08a5029e29f80a708c1341635d90b89a070bdc177867b0d5933f67dc85230f2933ee0d485750de2158429f4cf988024cf267ac743037133c6678891d0d2224aa679c5af0b52183a678c6990d2625d2677c69d1f6d33ae1c08385226533a62828557200d339e1c085b90b52142425b9007026a1aba667c53d0e310aae6b48ccf055638641178d7099cb0a9c1b84ce3834633861a8872519bf13440df4cdb8de21c6266cc57309420e0c66bc6c721c53356378853e99a7143c1fa4ccf9ad235d470f821d1c711e6e2a1879b173133368158ed32135332e0af830c99930c849834cc78d76492a449c557096d1c2627b88928e071c0c28a8708998b0c9c1b7490f8afa)) (q (ReplayFast.packedGroup 6 0x15cc3638157201e13b423185fb077e3e1c6ad8077179d12c63be83170d2e327489e8d3b1e0e1ac46918cb5156a322408e90eb0f1e1c7476c887f2496382c25883c5098134ee2378487144a2ad46448cab0fc305249d9477d8d2e1a4c88b87e11a76143461a913d0ab2163c2438c2f13ea30e4066877d173d46ee08e90549a771f8434991170d2e30d489e8693222e0c5c53f8c2f029234ec9f18f0708de121c4fa93b318711f8634b87e123761ac43498b13227a4ff28ddc7e10d2e46ec7838b13161a26e42438b1715ba47b6066877d85361df28ddd13d162544d60a4846f16262c344dc848700ea4ec458b4eab8d260c5c1af87fb1032208489a85171f25208626191ba8fc31a5c68787e10d6220826acd2111f252086349811f227a324a3f0c1971e0e20843f0848b0aaa1a4c18b85730d8e055c68383df1eb6043c0da879d1f321f7c40c87f905b213041b28231176d1f864108f070a0a127c3f08a998ae61b1c0ab900f08ba13b23f0c49f0aaa065c34983170fc12a3e33691ce8fc315cc3638157201e13b42fd83bf1f0e01b47ad830f021e0aa43f04821862e4ef44d193d51e0e11bc2aa8317277a194c3368821098612fc27f8d59153244f45474d59819a356422c482188de0c5c9de882109162a6a410c555062e4ef43498aa1152603341d693bf08b11a5e34b88211c1f50045ef4bfb8aa21fd420e870695ff134495a4821a80e20844bfc35720c1208634b88211c1e500457f4821a7de0c5c34b81970aa62fec0cb869727de3c1c237871f0d26208488b89f523da1b1c4bf47bf896e1efc8054e0f8d26445c57e4bfb98920d2c9e693ae90430c5c2a986970d26380490a8eab17f637f234bd2df06ae4fbc9d588210d2e15447078aeb09f615ec41e8fd127822bc2707d2df06ae4fbc9d5874910421a5c0cb85511c1e338c60e4e0f9c1e306296fd2df10422bb2213c8151f7a109c9d68702a5bf208434b93ef25be1a1a213c551084d502e84181b6a5bf3c1c2378551082a1b1c8078653281212240cb8c0925be27a2a04d3c3092120864109407a7de0d5ca0394058e92380a8f6c693062e154405a81b70f3a1e7c7cc87a30fbe206440d87f9111e13041b2907d0bd60a6c28f86e1085219641c3886711261ed408781fd05b1350e27f85570a0a47b46a151f5819a10048fa81b6a3df0eac8f752df816a03340db91cda80a4b2a410c697062e4fbc363900f0ca61a1c4108197277a25fc3368317239a1fe41b2881f1e0e11bc363900f0ca64b7c0ab8eeb0d8e403c23182990cd20efc036824b05194b7e5509205152547362828551082a3e640da810f11263d7c78c85e30d5e19ec96f50bf849609c24bfc317277a065c78391cd0ff2207c1b28f07091211bc85f89a312fe2a8285fcf07091211bc0ab8eeb075642fc5de829b142d47362a88f99036e06d405a810f1346224c0ab83d71dd52086363900f0ca60c5c783846f239a0d9441084150cda1242410cf0708de122458b88210aa226e451c80cd029235649654821891211bc3638693062e055c7758b1707560f5c20084531126207c410810f0fba206416c84c1280708c456e51cd8ca61a4c18b87f70ff6207440c866d162e42fc25f91cca77b065c0a48503216548463fd897d89864ef234bc35712fa15dc908897d0a8a13ec2bd883f1f3215dc1ab8697032e3f540db834f016a424451450e988c613b234bc97d0a8a13ec2bd83171092200434b90e916591a5e34b897d98364fbc4be8b292806501a6a1cd430f3a4192a03c1b906ae1d1aa02c7a310494ebe0cb8505062e3aa47c987f90ff613447cc88190daa4ebc0da54038d8e403c33693ef1e0e500c20a8490a8071b1c80786531e0e11bc2448a250aa6065c05a81b70f322074655897f819a4b2a4bec317164a25f44bf8687197e02c426193b4a8030d2c6fd52118d2e48429ffc35724231d2460f8e0f869e381a34bc5770d0f0d5c848411f8c2a383c63f8609178902c62a98197062e1aec1a79211276a3aa47e186870d2e05340a787f70ff21fec3738fd11f32206439481b5036e1b5c2f5811f016134066808cff02ae1b1c0c5900f09da3e1c2fd866d077d4ff630a8fad1c1d02c605891689dc713d434c8ee2a7f73ffc66453f7823629b29f7d3ef27ee303a9fcc6bb069e1b747e153f7a7ee1ac43498e00a7ef32d49f7d3ef27eb1a449f9c6b11c014fbe9f7869918354fc612592f4a7df306c27a8b291dc7065c77153ed86960d7a9f5c34b1d514fa618f829b06c545be239916ea7cf0c7c18b8b90a7cb0d2c5ef53e3987e303c9259116a7c30c7c18b8b8aa7bf2fbc18d8ba69de30d3c77853bb88024eea5fdcbfb0c122e3c88b8b9e97f730bc88b90b517f54f7643f880106bd4df60aa937ca7a319b46534ef18d7642e42618ef0a54b4f449528c16a29b1b248a653db8ae20ecc25186c309d94f6614d8bc8a7af3e9c0c753d58d8e403a9e9c23109810e862ef83a0a4230d3c35d90e306be130c90887faa7a30afc952869919614f3e35386a10b79445e18b81a30696445c9e6c4c31f25445e1a581a3062e3aa47c993bd0ff51b4635d81a306a21ba488b9193112a225c3f488190da20b1419b53cb862e41b29e4c1a3069641a683481c0a773142c244858c874b3c649dc83a49de33bc436a50b586963f9485a835ea78f18dc20953c588ea) (q (ReplayFast.packedGroup 6 0xc6c6b24eb78ca6468a708c1491d6e06f2707c691227533be2a68cee9bff1a8c8d84df987fe11126fac4f524cd37161b08d71a1f206da6acd02d2005348e1a78c8da0ce3462601d06d1501295e9509192856b06ac15a411fa802295c08f8c4897670c8455a4ad98696414a3c3c53d0961049e09387870175283e0d187ea905315343f0c6911fc91b666ac835e8a832064340882087af040c1eb45298e9e37e2258c6c72539109e355839b0979047e1ab811f20c107b62e381fe82532bf49cc8a38823f047c38f81290a1a0d5c3a381b91cee15040f6842706224fe2213d3c111321eb444a8f99069e3e3c58f411f8962109c094811f0db21a442a6850d0a52043c839882b11163f9457e46d98962109c094811f22560ca457c834b15b21b3e18f8df48963109c0cb81290a1a047c25884f50d221b3a258c1290a1a047c8958529021e409c7cc87f9187e2f1418f93ec884f109c2588b2a884f109c34884f50252143408f81970d9f3e94087852986523e82213c427196e12c609490cb023d109e094912b023d0f5e29487da83db1a446b8412982520d3c38f83570e8e381a094c129227a0d5c0f68747156e022430a8d67176601cc50741ed87ae44f40f68d231472052489e8b1f0d222c341908fad15ba1b6403c8f6e87af07b40cb8a5707ae0c847c8906f187d0f5e52b81ed227a348c2aa81970ab2268c55483d70d22121c41443d78aaa29fc55486e30d2212c438280ad111a1e846d441eda27a105478383d7226a0f5c1908f910a063c1c243846f227a047c213810f11260e041ce8161187230bc3f089f482c31b1c157900f067e07b41438161061d0f5e51c8f07090e44f408f83d70622300c2aa81971e0e11bc2828c8d10521a0436786cd19d23d7c1c3810f204e1e744078a9315420eb41e64d878696383a414caa114fe03341a58fe510520702646d4011339300e36382af201e3fac18243d78a0a0f5c60186811ebe043c8138f990ff24fb453f4c038aaa42d453f43d79e0e44f424386c7201e0abc32983d7028a3bac18785fb00da0efa1ebc9a31e0e121c2378a5d05360d943fb8f03103a1484550412982520d5c3a381b9156e052459583211a2632da094c3d70252295c5fdc3211f222bf252bd3a3023d25fe97680c680a70e647d392ed0342014a1ebca390253065c09483d712fe41bc64941bf9fea06fa4bfca9b07af0f5c19087d7863e29721ebc12907ae065c8378f910292065c61f8a1d0d8e4acc80787990cda3c0c9158ca28dff11c49024697824e1f5c15643d78252047c2aa8aa90d2242d49d18a7e825304a41eb831f0642295a1ebc12915363e4461a85570a0a140c213810f096e3c1c7c8811f0dfe0f5c1cc85570a0a1a5a48ccfed239d1bfea048c3482533c1c2ab8129064224646a886ff1bf5247e363830c8dff11bc1a58a7f0aaa1bdc37f491982523c1c2488dfb06420d2c9e18a7e885310048e584288d2f12dc1c086c71dd605840f6c2af246e0cfc0f98f4482531a5c28184271e0e11bc094834b03da047a34bcf0708de04a41a585570aaa29fc37b86971aa21bfe0cb89a3154202d406691cf036e194c8e64697a8123c1a0f6c6c7021e37cc2828f5f05be07b2213d0eb1ffa409a0f6c505057e3d7c35582e9252637846f88dbf03da37fa094c555032e15b47c9835f098e1fdc3fc87fb1f323ef42138819036e208437f8bfa823f3234094811f0d2e4ffa478c4fb069e1aec0a4905b11e220f44bf8eb08d2f1a5c64681291806047c1ab855912324a345374919991a04a41ab811f2756304460f83210292416c3c6904715dd04a6646811f06ae37149e08899200a24643a48ae702521ac46c34129a78222648028ae7123e04a453588951f324fe4188907915d6043c8134ae789f6356a48ccdc5191a047c34b835712322b9c2ac928c95cf14349e088951f324fe41888157031a043c8138ae69c0b15348394919991a047c1ab93ab12321a4469791ad145d246648c812914d1371608f8c8d1839359630484c0991b047c1ab9405023e0d5c9218559251a0d5c08f924327561ac489e8e111c0a3f0465c8c8d14521a6408e80751b8a35948a4919ea487490c708c11f06ae4eac3588e10a51b1d1c73b4e1186ae1a4c3a38e109c0b1ac408f8ab924fe0d3c702524386ae047c9d583170d2e325465086bb1daa21d476c90d3162912c62a684991fca22144468d75105a0ffc921411f8962047c60d4c0b8cda302a899c10f249d383e37191330e09047e258811f1c1d3e3e0cb81bf036a05147c74687890e163a08fc687023e1bdc34086c723f6403c2588697251a30020cfc023033d4a363408929124a492c7f68d43873633a208fc4b1023e340618f8b8e823f12c45768555032e12c494686c7201e13fc1e0866d1a861ac408f8a6d20de303a08fc1970a1a340408f810f1f49350e0cb8f0708de350c53689e90fc230226a1c6c702ae3bac1d58d430c122e3a946c4b1251a44f45fc528d89621a5c60052179e06206441081bc92ff145c2bd44b1896225fa908c6db20ad382e28f851320f9356e2a3857a99ff20e43dd477d89f64a32258ccff0efa1a5c258850d193a15642c784871892289465581a306964fac06692170fed34ee3fd8819098133fe3be86970962143464e913d0ab2163c2438a251956033469d849f0d62492c67f4d3b9912) (ReplayFast.packedGroup 6 0xf1c1c54de79bf60ccc6f342498c420922780c5db1ec5398616988029c573c340ff4e2387d23c026e6c015001a021a165c2c91b9238ac1658e22859339846e682c91bad398616982c71cc1522600a800d0105521e0c383f1011152161f586148ce719cc156548381a21dd43e547c38f861f34a40c211000a091aa3fc15f239e51f629e81d088d719b406e846aa8f70d3c6b6504b8a02412a1fac50f1eae009c03f83f4a8f3043c688547781ba07946a640f7819a504c07b547583b239da909c81d1e06065c90944298aa64e54674810f070e10a40d854739c5a37641638e62a8e336041e48e7ea8df0ed41fc546d8bae1aba052c00d014951ae796826c814b02945d654698d3a4c82a33c5530aaa32627cac4fb1f293e767cc883f0af937a627d9188921f065c4874ddd9f3a4e523cbcde91bb91676797879709c216741565465a6f209ca0c8ced31f89028e0c8818d00be01040515463808651862ed8208a8bf2e3c3048bf8a8bb16e400982bd028238bc184545b82a6074c0e7514f8a1204cc8a751818aa202d48c08da8a7170bb49c5545980ae00ac070807aa8af17042f683cb0c1551560c08082a85303b46b050a1a1424e5285dd0d3024620bc3d181b087a7029c91e41658a02133c0b283d29123142485d40538a0e014a19bc83d10921f9c400833706be0aa4a1441bf8dba0d3c0cb81bf06c213444485453a196076a22bc81d1fa2115aa28c50306421b52a27c5551f323ef47e28ed11fc94bee3cc888523c73f148ae8ed1821e478a1b9c32706e5389e284855d25f6403270dcea31da245726fbc74103710ba6174935c9bdf08c49a44de3811e02ea6efce1b1c4e089470a4ddd9bba377c11d8de29bd337a4118822d1bed37a66f782351bd151362ff9220a8971bac2ad873d0e2d51262a284810af950ee2b4854524111c4e2af86eb0e2546be0838138889f1314227881288af116422b84cd235d50e623d9413107a50e4a1d544782a607540e7512987920e2a5cbc073172d440608d8ffaa0d705249304eb58696068c27d8eb5225241ac78180f32201491692282f29dbb074c0ab832b1dba020476b54458a9215eaa21c11b1ad951060d1834b038150fe8088918a827207478194129c7f1eac71f8823097e1162a1dc57d0afe144ca1d543d8a8e15f2a08c0cd1e06207439c86532821145e23d916d107a145aa1ac3151f2104360d5810ca3f71b0c8fd503389fe40ca8dec5032379489e2af922699c7151c671451988f214628a5c4ff229547a68f48738a64b151c9928d5aa383151ca0b4ce183463f4478186e919c1145e066847b286a15fc28b8513097e07048e09372a877130c41254398a2e15f2412c0cd104a115a290c0cd08f615f441e873b1e0620743298520a63f120c98f543786260d92a1ac47b0afa45b441e4cdf8cd611b2448c8910fed1c9e7818fd10e4e1ca42918cde975b09cc9bc826c93af275c03a8baca8670e141c08446a8631b74383542f8bb640d29d9d3b318a545b640e8f03019a070e0e181c1099e45b2903c4fb240d50b6363929d1231295e27d8a56a74b1bac8e793a10cd24e92970c50f25c2063aa00c4fb280150ae2a3907ea8530c441845427a75e1a842de86a7275d49262509248a0d70524190906aa48b4914177542598a6120c50154238a8e3e22086c2b702193c86066847b1e4150861099028a47707d491d541f80fe3b7aa0ec40908d1506e327871aa40f150c90351e58886111425991e4a833052466454179da21c1a861c3172185411618b9044910f0c7444350938ae2424a774c47b019a207478185230a3e3ba2a0ac39d096d443624180752219503e044861505554b1e7bd9009021e4b1a7a1c28d052608547a14521a81e11ec2905413819a5046290940f899e1162a06c68310a150263369407881212149065401863a43aa988c47b0a8a15e441e8f03103a484a81bc5bd1dca40da909c401019a3ba271fc7ab1e06208c41e93109c630e4c21f4d859b0a38c410e8e3e9d233a441864b958a92484c5ca53ff8dd6473a037c21300dd417682e84aea7fb0ee42764edb9db63a8a9fcc60906361b5a9f7d29b0c1d09567a28255004d4fb605681b0a1ff052418e90fea7c700440118138a79b1a0491c53bfa01612f42838f18a77b150c08e869925c94ece23b8c60a5273f0c949835e94af21cc52b887c99a30d2c66853b1821e400a8b9c4b722e6402a57fcaff06bd416e796827695ff3e4c57f87fa8a370d2c1a78b0087870c840a484ff0ada1aec82d834f1d6221cc3c691290a361b5c7bc83c30f514ebe8d886430e354eb618b831f0642294a9d5cc8b20da30ba15ac12b05694b7e7718c149103043c44052a189f64a8295ac50f0266014a832d06520154a863fb87ff14af3f448028a56a53b07d40f8830ea5271fe47cc90daa51b0a0c8e752678f4a0d7a921c34f1bf548a60cb8f92a40b1aa49ca51e38d024e528e6c69f23f5472e100826ca293088c04b51359f22310a87cc3591bd52c86578811d164142d6330873aa12f07d40f9833ea0f31d3470150738d3e2462833c6a9212d1f963719228864b1f9419250618bbe17748035053821e21ea412c8250f5e06f2816cfc5204f3ff4875440f881e11926fccdf910253fd634084ba87ef0e5c1fb4fa18802478a7c7c609174d3dbe9298da89ebf30bc23b8c389acb))))) (q (q (q (ReplayFast.packedGroup 6 0x1a443f28874a49315d40d49248a9df13eca77556783b2004c0128d1106de0502ab2c55719cd54fe284953ea0bf043c0ce854920bd558e2ba815f1f6d54067cc9500972f14d429884ec95072e5c54147098d221c22ab0ca27170603346564ccf8a5a333aaafc7550fe155762a48cccaab70d2c62550b38a060c748595027a04e06c2aacc55f200d555e2ac858caaab156c2c655538d8e1d323bbc61b0eed482e25a81192415554631093408cbf188c32f554f8f324acaaa6c037017d35560718d54910706742808389016a046c44151aba2fa1a448d5554b89fe44c2a84cf871f4e020aa47c1190a9e536a728c627291d086e10d8e508d431a84a844a0f8dd2283a1a0c2a90681552635d83172525551e13f830caa8b046443d554384820cea3c3c15f0f0e2a42aa0c6c305720c228e8c63b23a154dea9b94489da702d4a248ed3036154fe09a84baa86f0a6ca1b520f8656483aa9ec1311c5d3a463638e90a9e34f5415783271fd73fac81451d78af6130c7dd451d8a3a025a3bcc4750ef132361a68c8c9eb319b4a88451d9eb24d3228cc3212a390dbe157832706dd134e28c84d30a3a48aa84ac19729e24252817c501205d412e0668479075a05248eb904aa2030c848804709832e1c22a9dc01127c64e0aa9cc5d907c61842a9bced325650d261f784968327064c1a4548fa91e091a7fecffd02d554d615487dd05ad47162d686c9057a0c22894c0412389411e7fe90469c7700c489447138d521c4a71ace3b046238d2a99c1bd107a130c2bc553188c6074209fc041027d44060cb84f7220106be0108025035e4922a97c1971f7154b6283900720160e6443c552980e654a2a95c1d71f9154a60d18e10a887153ca2151f58aa647d2859c197029242ca8b0c43522c101f62ec91dc805b059c016807ca4f70c042764f058bda182c93d8f048eef17c422680d10cb620e43bb475183d6024c02b8750aa4f20d432d55258a12401a7a9c03b1ea51676081859c82ef01840bb8082808b01149125523935a1a4c4dd544d84265132a90c68125f143f687e8e7caa3f474c444551d82364152a8dc1a90aee43e2a8cc31524f1545e14d9124aa2b04d49ca4729a936194c39444cb912a1e9c37484cb1f75070e40f87a703850cde0ce8336aa27174c1c686678cce07f280bc34f0e4e405a9f6c10f27d90df6028837caa233f7c29e91ceaa1f079491181e09adb153c08d834b1ad95436195891eaa170eb423c8458a28b13d434886bb2289542637691b0aa0f15843278cdaaa0b046c25650ed869e43b2a77c691230552660a48197069e3ac20e6cea50dee13aca4c81cca6c7155408c9362a64717ac8b44cc98642208466450d782320c5486b81b10f3a3e6480d87f902d203cc1b250d781e203bc1b290d702d14af643a887d10fe3e647b6880102320c540d894ef02d148b69918168a3d34af48f44779816a484c3bc922caa0704dc0295501832e4acaa7fc03f010a53f600a80c6a9f7043c0d854f98a9e046c0d940f9853603e281fc1d7207d4f1623c918ca32f154c05a93c482cb465c087816902d61b340b254f78abe14fa671c19719c5420e8418844a9eb4dcc28f9192a447054c8d0517b832e0d3c0db87991e063f4491184d122f553ce3278272a24b449443251f5832e02d423a91f4a9e3484c3cc54ef81da0d92a76c149064242e23e0c5610c9e1f02a75c43526193c8e2f2833f05c63c8aa4bc153292d4fbe2ed93eea71717949c554e983ea07c418251298b8a44a2a73c1a90dee0d12a40c5f10c46520270bcf2f08923c142cd88589b0b539c70b822b1b09539e0fb82371b0953960cb80cd1c21538e2ae8391087d538606e873b0a7214f423684e903a1537e2a6869120b153760bd9394a03b40742bd54db8d320c74852436fa0520dbc19f54d99fae12d2a6bc0e102d5535608c86932379534e2499009092953460879394a99f027406354cd806a532e3108091017e532678d8246a983363ca6044a389460af2777ceef219d531e08f8b38a98b047c4e654c1a9822d2a6c7c6930d322dda6afcd8f01c2357a85ad0112169530e78980bea9831a445a24cd78ae6335a947d28f143952fe1ef8065077d0a460f881f3052149ce2b9872d24e54a3e348928e9dab1aec76a54bd869e065c36e8fc3297713447c94d8d816a36327d1c69122ba3e8c70254b99ce238b410d8e3ca96f3a343668e86a96b373c7128e6ea96701fc0408254a1e7153c87954b1830a05d427644e1805e13847ac8e9aa95f17349a446cb89fe11e4407901b21ee1b2c82546878ab21a1aa56c36b1bd50dbe13c836e9f37043c7cd54ab864e0dc2a54c15f03a634941b781cf014609fc26c830ca94f0a9c68a47eb8dd2068c1a887eaa94b046492a54a38dc60d02a50c1a91d91410627d9040a93f1a04422549d907a3c0c0d1834b1f76051419b549b890e5072a4cc0a70e75525e0ea850d288e028c0e554958516427a3f6c6e30fd9461627d91851a31524e35d83211f8548f691e873aa9230c84836548f8eb21f2aa46c5571f4e4e0aa45c2030c9a09c4987c0c3018a009a87cc15f15213cfe239930f287620f2548c1e5039520ce1bd8832941337ec87c8df293af3cfc42c49a1a6d212f4805843d0a0e4772168cdbf1c020b446f940799342275c03c8073141126864d08a9080ab188402a4f0d883e) (ReplayFast.packedGroup 6 0x6c45481e524b224849cb813911de0464349895b010a01d46ae42eb91f206a445f838119aa54ac84f88e50a0a224c67488e305ca0bac19f8285205123964c5895311d625cc28c88d691bf1a4469e48cf91260bac67448c988f222c245fc8f9114e1c847c0897a8e4323e41b98721117e342449d48bf919e0dcc45f892f1192237c2a48791120522fe92c88be91bb3fbc39148bfa94223b467888bf11ba2474472936312e923b60d48381002600944529259272e04e425e852b1d8d233e46788a711da23bca508cf091df229428388e291db496445348cf914e233c452850724b2238e1c08013004a04e49cb84ba919f229c46788dd11ca152492c891d02324b9246ec4fb11c24ef492c88dc919f229c45fc3850942233c67d88d9117e234427d8cfd11c5233e45f88d109f625a44679361107e3b6486988e3a4b2231a470c11b23051c8647c8721114f0dcc49d472192c223b4452872112ae256436e909d2746244a390c96111da1c84477951b10ca210440c88a5132613ec2ba81530a123edc35b9045274624b2390c8ed114a15dc390951b2b1247447e448a185364342390c57712c223b4452874912d2228486084fb12d211ec2bf883d103a22942bb801300425624063848f213e3a3c6d380c908ae1c8445380b512ce42749d18916914f238467c88e2914b157cab748a1835215dc1c284a111422294432883d103a38fc0648cf9114e33ecac490f891db25dc9f892490db655bc92388ed12ea219441f8ed91f7a434c9d1892aa48f491c84e93a3123925de9f892490db655bc4b0899312ee415a495ccf1108a24aa969c6dd248d4b2e194902892c325842bb9090a3fb1a4438149618dee49241c284a119f6157c8fe88e312c2219441f8ed921a605c448b51fda13e25a427d9361107a207423986f701924b2c32991cea3a3124c3cd81e4a16f0abc1939244a1571aec85b884499ab15bc1c284a10ab6335282fc19703811bfe27c86ff103a55d2821c8490f0603d271fd50f25c5355e821883e9a6f01d46ab40f980e603e2679c549032e11ec0668e3f282654ca1b9c37311d51e6e28783810706110667983f286e70dcc4b484410f36417c47c8cdd83a620c619593648f3711044b483731a6e41344c886e9033a13ec2bb80130042235c25a883f1f3220c4458879b12ca124c0638f3f016a33723cdc8d707020e142b0864f087e50cc24a80ad0f3653e44b94d3792d20dcc0ce898b0dc634dc4b290ab23a2262a69bc4fb07024d8469b883ea157235c89d90ab0aba399a8e8d5891c1e25ca867d5110516073a855c4b5219e20fa82fc54909f60e041c29115288a264441f8f991f7a41344c586e3227636a469b8e670e0e02b482f896486e725ec22088eb06e6347c4c5956523a225ca1b9c8eb08820cc446b92d31316563c3a191fd12e6264435d90ab291e23e449481d706e54b4e475838124c625cc4498ce924a7043c34087e4a3fb156c2b78d1d2b194746a3c8fa2a2eb1a444b550cf8aaa0e041c28f991f7a06dc8e887069a6f3ef47cc8549033a1b8c6d48f3f0e0e109469b505f8aba47f23cdc5070abe0e0400980250f3612da749c0cd2a5125de4bb86911325399e4b98691131522761939364906311ec458448d828a3eea220c44112a625a444e848d12f623ac2a7819d093215a425083830a163a4c46b8cd71322399c37488311a313a4e6b6949111f226443639562891b23ac4b9889d091a25ec1c0889319d2043c34087e51315399e4bd957d12c9123622089530026141c1c0855f096e009480386a90272123466c8990891b1234836489d88820e0444e88eb10ca152441f8f992006043c73389730a0e5612733c54910ca20fc7cc9003021e3ef44b9819d0702141c7bd84bb0d02457445c92b312cd22764a9844111d6150c2508383033a21948c28e0f107e3e6489381b71cce2274ac188bc9ccf02b42bb84a1070602d47498e67193e560c4674e6787020e1473392d29d2712841c189932b062362733c52b0ac212c44c94ccda4a6449a3f2c5551f8a1e8c4478fe48f3755fc803444192d2399c3f284410abe0e044ae897b09fe11dc3cd88d70afe20fc7cc88eb0a9233348018929021e45d23cdc3810a1223ac82f84b6891b0c8418b88d7207224a2220ce6708824cb42469393070225744b9896507123a4c304890a888325cc4ae88eb0fca399c4bd819d0ac225a41c0838508ee1e6c056849508811f967338969219e25744bd898b12e611dc5cc86910fca20fa867c969070225744bd898b08ee1b8c2a39309107e3ef47f2907d0d0224a4a9f88d70f22242a733c9531cce433aac7c381002600944498ce92aff1aa409c4e67a72612841c1895d2afe23ac0ce88d71cce25cc2a7811b2b1622c2733c8d706420e040098025112633a409c82eb1cce39ac1e28e68a19f254c4b4895d1322346444b880f1162433c485558d8dd606baac5c32100ea44e2ac4c55d19cd561e25083830a12335aac2c55f096d560e2878cd6aa53140c1919528ab0315dc0ef557f8a1a335a896c7051f7a44b2abec381070a156475e848b0e8e193c21f557ba20e51f60af947caaf30a2c0e8557786da3452abac83d26c155ce3408fe481771b8c2aa8da91f8a1c1c0198091017655c678d863c9fff3ffc875556f8de24922ab6c6911f1133be27b8ceeaad7077c08f55699bea)) (q (ReplayFast.packedGroup 6 0x2f2c189829b1c9d374e29e86eb06ae39340af81d105f2374c5488a2103022f2c14d8e1d1d1f0a0c71bc74f26d5387633e800f0dee1bcc9c38dcb1ae638dc1158e1d28c239626e9ce4d06ae075419743418a7a057c0e886c71c9a390c37b86eb0db6374c0ea8c4514422f2c189829b06b639543fb827f0fce0d041874dd382be390c37b86eb06ae1bcc73393871ba6046455a4e678d8e0cbc1844e4d8a7a3f7a70ec6f30dd6387499982d31cb251b472d4e438dd62ca271fce4d0666390a251c4a5094538e62438409236e451a71ac13d243938ae2e68e2b0c7d387e194818e9a070bdc3878d0290c7218c1504e198c36109431f4e15844a4422709c2870619377e2cd82468cb3188c2f785eb0f9a20e432c44df89ba137c1844dc9808651526dcc76722b536d62e3821f0bda182a2e7c4a91e72173c23e8b1c827f05fc09f4d8d95da046c6074d5d80b2082a678c0ed054133ae02b80e700f533562c584968eef03943bb4c7984060bc25d5c48318f119d61018274859f52d433a8dc9059e375a4c9cc5308fe280a4c0cc0117f211fc4f440978c46025c78f824692ef00ac077807a8eef0174047877692eb0f14453457fa38215fa4b5c3b507b652fc21f49699fa6468a42ec5c10bd621748d2860a899305e4a7e919e889f132422740a5813602924b3c48123012596280910c914f00f445348e189e223824b1c5552861258601e951292b7055ca86495989ee54124a1c505291924be2e58f0c871f174c1c745cf8b9e3d4a33bc67728d924b62a4946691a71be4469411f8dfa047a495c04305d102ae05593c6924333ac00d491d8ac2509a489c561275d0a461488baa921f0dec92f49058abe4792481c4f520b923be2b4939e91db142491348e789fe4fe2472c50323cd236e0d68ef691b313f487548d38d864732468c6c91f8d23262ab93b6871f00f41c748c78b7a14ec3328638917f02d42a88f991f7a4acc0d88523021e377245ecea7270a22e610a830c91531be48fd484f8b8a109442788050c81229e2e992d903f922962e68e9a91472aa46878a38872b0e641ca85628e431574a0a421b8e42086c6ef82210452387a390c7211c6a08b411a8e388e433854709823b1c31086e10c821f04351c2698a8aae8d5b17349a644a18a1e02040c54441888a12541ca844686e7057c52c42ed8a92243a175c66d29c10b9633680dd23d25384395923c827719b40a980dd29c207442739178819f023c0678fe88167153c05981210365006e1b9898b11d604ec17588a706e6006c4a9857719c642444c8413b85d60dcc475801b032e229c09d844105da255c46c814906420b94800897485cb23641c08505112633a447188cf0d020b948d684a113250bb6175837311d6006c09d844107021ab446690b312261c244498ce9119e043c17682e5003623ac17590b3122615540cb88a720520cfc48282790646393c86291388e13233438489428d5b0bac1b9801b027606ec0ed811e89433fac9ea4441837655ac4a5413b85d60dcc475801b114e0e0409d894b13021c844c2834f1a5e3aac34088a52a7e248209dc2eb06e623ac00d8953131655942868e6719b234bc4c8401b86e622fc250813b088223ac17581bb12d2008400d80df114626044548921019a1ab2451c865107a22f446388b92146228a463c19710ca20f427d93111dd224a476d909d12ce56244ba48bd932624b445e8ee9213922fe9d188a6894323ac45f8549114e1bdc09d82eb12d2432c4638edb0942561c50e44a18a921282463c4a1114522fe1b98441130204ec17588a7037625a4010801b01be22a406686ad21962482356c2bf0d264e5c6da413b85d6229c1b988eb08821ab409d8381117e234c46c88db0dba42744638d2120ee401c3409056917f05244bd874524c20c1c49446ad91d60dcc45382eb1316235c85994f1125104ee0098025027616e485b86ac914b45d44c046ada53e33c435688a512d625d448e85492415229647090ff12411ab646988d11db6231a220c5b906e616a445283810d5a224c08795650a0a0bac4b48383117e22c422088c8917f0bac4b488bf091622c4464c8d712ba16d627f85b4917f11bc47582eb12d222c484a8964914b0dcc4c582eb114e23ac452838119d2559c34888b1104e235a452c38119d225ca2dac47923b1164e2ad85932aaa14340ed44a18d8e14821b9c37305d606ec4b480210036037c45880cd1b550dce45382eb06e612842da8f7703761cf447381df0e43432cac389211dc625aa2dac72109420dcc17581bb12d2008400d897b13220d3c452858b0b6a257406f88c9116203346dc48a5914e12844bd8cd5032a1c844c882eb114a25741e188d70a1a5554a838490914b23ac4bd82eb037625a4009802100363af44588965018e037c0668d8c8e430dcc4a945b58f36076a250c373114e0bac0dd85772b0212843a688eb2196561c4948ee312e5128625088a71eee2642250c37305d615dc38f874d12a60d3c73e437385d606ec4b4802100360dcc06f928511610dce1b685b50b5e229c826866f05d606ec010801b01be4cc2175c37312761c8445f82eb11a623e41c284a111ca33ec452896312d605c42a5892091cb0bac39088e7117e234c00985b9004a16a44c088e512d61ab409d86910236375a472c8f91f920bac390898111ce22fc4698013004a) (q (ReplayFast.packedGroup 6 0x4149104a1596da3ce450a48ef833a154c477879921353ce60a4819d282620943cc8513213532962d185350a564bdc8038017020a0e5c9104c958a561bac0cf88e30e621bcc357901125ee17ec0828b9699031bac1eb816b1e72058c09e8119030a3a3c68e8c811cce13dc50e4c81833a046439686eb1ea6320475e84891fa632945bb9095192932060ce8c811fa713dc8444f53833a14047a98f61a1122dda7a9c19d023205242da902f0f1e3e6487992c89e73058c09e8f6082d70f5c61d872d0dd614ac237816b1e723d742c684ef0a16399c23c8c889d1f1ac47474f398dd632ea0b5cc3b0e5a1bac0b587a98cda32a23d3c31d260d05ae23783d70232058c0c286eb0a563d742c6813d0d62135c2778e8f08de067408c86eb0a7234747338cab08ce03245c08149037a1e9c3d48f99203606c4077816a9d1f3f6c6eb4e67833a422450e4c3b87ae30ec7334e7b8a924c72733c6eb0dee399c624831d2161399e375853d028a05240e88b80987730ec3758a249877032433686530dd630ec23d8caa987713f408c86eb0dee40acaae883d108230ec40e901b08b2133c18e816c9a6b003c0434bbf8d8e48fa574c5070f7d0f5e3758c1a830b1bac1eb818518352b8e1908a6e957f075473b4a7b847a36023f0cabf107d19ce13e8e4887af19cc2aa853d07ae3f7c36386f7030a1bac37986db0a5629ec0ea8f1f1e1a1f8482b8691251e545c5c547e197ba30344f38b8d0fc20c7c7e94a7b87ae1bac1ab878707ae1bac1ab86f30a563fa41eb853d1fbe19cc0af81850b120d5c37986eb0dee14ac5368e670a324e1c3df8c0e8ce70614576446986ae1e1a1ebc1850a7229ec57183d7157a047c5df86730fee1ffc781900528822b9c0648aeb135a033457484690b1647a2339c18506be0c7c56743d795c6155453d81850db634d47cc87e91f7a528c3f087051cf6058c8018da9020600cc1eb86729cf715547de87e11cf629045a2832129b2513c5a34e7b8aaa3ef43f08357023e4e640ef944f14d134d60c28a7b15c634d45a4939914d934d63fc86c70de61bac37b852b1692047c78f835f1e1a0c7c3588b8b0d2239ea571ca7b0dee061437986eb0db614ac5718b3f1a6a065c74787f906be0c7c5c34a7b8dee061453d4e8f8aaa3e647de81b50e0a043c3408691272a2f6a69ac35715c62cfc5ee811f249e415c0ef810f0d223c345ed4abf8a1238fa53dd3e5169126de0ef8e0286270b0c6ec418594f626dc18986eb0de61b6c29583171d561a4c1af87f91f7a41f42a685551cca2afc0bd81850f7e34d255fc357136e0c5c7474a7b9bf626de189853d1e723f7c4db811f159126de79c8313023e0c4c2aa86f714f6043c29e8f391fbe26dc36d8abf15f31a4c83e888d11163db440c91bc957f290c34987e494f729ec29e8f391fbe26dc18986db15f236fc55f8119023e42745254abf8a7a3ce47ef8a7b15f20c4c37b811f157e4ab45634af98de61bac2958e6e94f714f479c8fdf136e0c4c37586f7027a29ec3588f5294f72be495d8a49069629ea7a9c69d1bae048c08e8a31069628aa79ccf390a7a26dc1ab8f5321f226dc37583570de614ac7f4cfe91cde1ac49258e8c9fd3057c37986f7270e399a7a9cf3902be26dc18986eb0dee0d5c37986db0a561d3c2c48fe9270e3d4a7f4c7bf0d62228c9258cef1bae046458f4f5386ae399a79cc9b71def0d5c0ed4af995f20d2c5624dd38a7a374c87c4e6f8a0a1efa4dbc6c706261bac37b86f30db614ac77b8f1f1e721a4c78686b11bae39bc18889b71a6a2dd42aa81d5143a427461e8fe9178534d656281d520ae2c724dbc6f70db6153469a81231ea62b240ea8afb136e3fa683f8fd38536439a7a9cabb03aa2b6a737c3171cdd3ce6189869306961bdc37986c71dee3c7c375852b1e1a1ac46eb8f3902462bf279cc6f7187d3c7e0ab938702f60c2277bc313023e3bdc29e8fdf0dee2d4a77bc53d1fbe1bac37b86f30a560d2c77b93871e1a1ac46c78e009e1b14243df4ef7869614f47ef81570d8e1bac379852b061e055c6f88de71dee380435893970a121efc8a7812d04f20a1414382909def1a046c792870a123cb48034ee982a607540e54e43851638f271fc5550db614ac7cc8fbd036a46443824e1d809a5182189c3130dd638745c0834b0dee1bac6244e1d9c860d5c1898e1d062e38fc747c32f1cc938fe7718fd50de61bac37b852b1c7e32c428487bf270e3e340bd8dfa9c7f3b8c3758cb51bf6143418b86f30dd614ac3df817b1cc938763758b80977f1cb473e434182f61efa189c3130aee14f40af81d10dd60d5c74783570dd61bdc72683130aee057c29e8a9106821bcc9c382e50036074406980c90d8e4a747218e3f26ce06047748e1d1b9627745df812321aa2f1c7138bb89dd31bac5e7829b144938fe33e800f0dee1bcc9c385490dea1bac29c852b042a0be414285bd1c6e09bc2f294651e5a12f405680c7087e11bc2be883f1f3206dc0d8819d0246310271bc5e10bba0b3a1a0c53d02be074436386eb061e0a2c71b43138a7a057c0e886c71c9a1bdc375835706820c4c187827f050a374c6228a2117960a6c71f4dd382be075473343138a7a1bac37b8e431c9a057c0e880d70d8e1bcc33e9387001e374c186827f0626075404193e71b9e393c7348d77023203cc4d243139442) (ReplayFast.packedGroup 6 0x3bec7424d1d8a7214ac99b46af830a1d045df81850e820b2c1bb833302d6138c0ce855500362db4357810f027a3d740da87a3111e55cc48dcce91a860e5c24846af8d5e06143a088c306ee0ccc0b586f30dd61a4c2958e6f0d622aa408c8dda8d5f230c19986af09c5230e1bb8a6d02d60ccc271818506ee230c6c6891a96db1bcc37a8fed25d5246e5b6891b24aa37da5b6cfa314d1246e68e850324c62d1481683231715230e0c2837709c60ccc0b586f30dd614ac461891b0a06305468e8e6f1692043c6f3902c92370ddc53648c386ee29b4199816b09c606742aa8b6d0a0e2fe43c88b8e85970ddc271833302d61bcc375852b27c60b2c461926312361efc26c84db25390b2e1bb93e303de07d437986eb0a561b1c94e84db0f7e1ac41654df794d6498c6064de7a4ca29b26e9c19d0aaa502c8ae4cf3a94a2dea652c50525ed32566f38df0992339f49958e62990b002c8e14c8194d6383c534479582320c6493446af833a4b121ebd08522b90dde0b5833309c606143578377190214ac5b886db07ae13bc2848795195d0dde0b583770d5f05ac19984e30d5e0612640c6db0d5e4274357852b16e2067437986eb19011abe2958b71182a067437586af190932066408f0d258a32ba642d24b2275320637986f7270e05ec7c64c3b89e23ee25b6ce3f25a12d7e006919c95ef055c3f0d44d061d0616199816b09c606143f08bef0aaa1bcc375852b20fe343c44687a11f8a043c7868c6695d3043c7374a358bfe0c3a515c6eb0e9d23be3d1888f20fd21fe7ed921e8fc306145f7818502d60ccc271819d151621b43ce901b10325352271c1850dee138c61347a980ea48b2271c16b0dee138c3d4837718851ea637b84e3066605ac2958d1d16e22d4c8598a7e8d5f1f8443244e38dee2f7a199c6f706662bf21ebc6f30dee055c1958f8d270e0632199caed02d60ccc9568b2286671ea43a0852b28ea0ccc517816b0dee28c468e8a2b26d61b1c34986f30dd615cc4ca8e8d0d62485435785e30bba14147378f5d08de0f5c442907f0aa228cc6938b6c87af50443368a3486672bb41eb87a906663474591433386660f5c59143338dd60ccc35887a902d61a4c3a08e8c86672b2418e85030a561bac3798e6f021e1bdc875878d1e060ccc2718afc866714ac37586f31cde043c18e87a90a0643ac3c6814902d61a4c3a08f5d08de1bdc84586b70e720ccc4d794110cda2bda199c7a90a561bac3798e6f021e05ac349831d0a0643ac3c787dd05b20b5c199852b0dd61bcc737810f1bee140c87587410292422c35b87390e3a21fc26086f711de4d9c1438e4491df1d041b394031cb91ea60c28b0887af0f5c576472b82be3f7c36387a906120dac9b543d782d60dde349921082d71bac594853d06ee05ac692837702d6054c1eb81850de61bac37b853d0a56072c0ea8c6f0a9230a40ce88ef1f3621920b5c3770dd62ba40c283d702d62d7c63981970de61bac37b852b26d61cac3a0815706560c249c38f0d258a32c25afc6eb0a562d7c5be8b718e8251d2574c3d70dd62ba40c28b5f16e20dda618c5d90bae401a5b8c6eb09f61bdc5aa819d0de614ac363815706560c249c38f0d1ec12ba61bb83d70de61bac37b852b15d21b1c0ab832b06124e1c78686eb09f6511441f8f99032e43cc65a4ae98dd606141eb83770de614ac6868c6922663c321bbcb7115d20ddc1eb831d0dd61bdc2a48119096a3a8441f81491f32426c5aa4b718dd630c465d816b16e130c657483d706ee076c18e832f1be52ba61bb816b07ae061437986eb0dee14ac5748c31185231bc0ce8e4d0a0642246348e6f270e374a618c37707ae05ac37b831d02321bcc29e936b0e563f7c0af836b06124e1c6e74ae982321bcc37586f70a7a14ac2a492d11f323b6484d8c29063a481c62084b51082406c3d38169028a1b1c7ef936b06d627dc1848075270e2ba46184b718e824daa1bbc6eb156905ae375816b06ee2ad250ac66d15451ea60af9579061d0dde50a87a90e5a0f5c5b8832b12b60a041bb4b718dd632ec29e8d250ca61bac37b8b71187632040918b7719e64b22640c6eb1902321443d8b76990b1bac37b8c8109f632149908c48990b21ec6c74c818f3a20ac9038cb4987727dc50e84f11ccd2dc639886f30dd61bdc2958f1f1e1928561eb81850dd605ac54687a918de1bdc37586f318520674398872d0a5613ec8448c691e1a3c7c70147a982d61cc439683d7030a1bcc37586f70a561ea45468e771e3e23be7868c6902463a3a3d4c72d0a5651d43758ab502d71bac37b8c490dd630ec50a8a21142a1bac61d87a9142a1bac61d819d0a060f5c8448cb1063a05ac08c81630ca614f436d88ef1e7232645be8b7109b6141c0e88c85019201d4a8590dd02d12dc639886530de61bac29c85350a5615cc3df8c9520c20e6c22380ad25da06c409c8799020a3ab440e84ed0192463a50ac1630e621cb41eb81850de61bac2958573190214147ae8e6f192a168c8308a1516e2349c1cd8b6c96e3046439886eb1922154c84d879d20363294281831d18c643ac68e8b70994b11745cb81450f4d32463368c90942b14ac640850502c61bac3798e6f192a41842d1872d02d61cc432983d7030a1b6c2b9844b194a3da44778b6d18b6347450a4b6d8a0a14e429a852b1d7a111c9768139002e)))) (q (q (ReplayFast.packedGroup 6 0x12d441e883f0fce40741938cb5054e0b1280ec16d1cab2aa473d8c0e858b3ef47cc86e305892f6e65b8549155212d44208819107a3f4473d83310aee1ba45ed82a7181e2874609c32712e61aec3918653178a13f41918073203a48e4087868118252f6e5ed8dfb864e37ea324ccb7222a2dd2162cfc50e0a0b140ce8649067537ee0ee9364982753a417b82f304020ac48e98290955b0dac6fd473586da3952324c2410c91115e39a8aac82db2c7c61f816d18262dd49d1930b143a427c06485772942424422b504f9c2644945c54457994625b44b88c0f196e115c65a4ebf88f6328a345c0c525e5115e23d943d107a115c32b8655107e3ef436e854928461c1c34585a09ba337446074e13862e0d926e8d0c310c9304e0b68c932746319c2bb8dd121221d243588c131faa0d3c65c93911d1937462a486f11ba21b1c9ea866d143a14846514dd18aee338e3a695069827304c6718c10923b1bc415788d1067e095c48e4dc7818a3d1247ac1e11c0505b60b68c9311ea37066848b7491eb287485b832b0a9215dc47a8c058e8a339247ac6f70d8e4f54290866d194523ce236801a8c933e647de81b70e0e02b49af4647818a472a0b6cb1f02da30fa10dd04f036905b610d857702da43042bb81df0aee42442bb940482db086c2bb90c1043615dc64981df02da41e49ea8fe70c6a425c3788df10cda006c48e416d8aee086c0ef8aa9027a192425a883d1e06191c38f93d502da2d140a481970cda28749158c048c8f19242bb874d0c8e437a324cbeb20d62d620b6c4b51082406c41f8f9909fa152408c83151b8206c40b6901d21d606d41aa802b028e052c47a88f30336557a323d0ed1d7e371a10dc21b187d0c1e323824f04e5086e10d8aa9060e49647e4815f027a192439a86c727aa3ddc1b58e1329cd1cd66099363197119267e48a1d0e3e1cd43248d8fa352303a324c5770e8a192239ac4b5107a3f4418883670d761cd436e87230ca6092c951473589fa15246088735178d192660881191ba10c1e10d85770c920c1ca7887448c932aa410d85d7981e12d42a485d70232210480d94008baf2ddc6c7920a84372aa464990e7187e057c2b086f12ade06a47e4909f02e2425c1a18345057219241b6836b050a0c3436486431f961c6c2f285d704362f12324c6f10ac2406432486b2a1cf30fc2bb90dd2111437e5bc906b182543760ee836ea18b046418e8dcea16f193c78f92c1054e092c858cefd04dd422625a883f1f32303caa28b74a10b393c82ed4ad1cb9413e0ca8a909d7f04645a24735823201cc80e46cb8c76345417943d38dee0f4a280c1d91061134e06681490ada140403a8479075a466436584d287a706a42ba873507a63afa76bc1d50a1a483c76b80411a211a5e0818696a08f4eec8f78ece8c5f09dc13690610c5d410e304912c831714340ea8153031540be2ac90928ccf199c1c74023804600440bd8138846f360471682371d0d40ae27e901c86270c4c7314603854a442226bc4d709b2180a813c0d10eea1f527f5c383070a119400d46ed8abe1bb434f871697b73fac5ed4f979f2e5112811c1970292411ca7c50018ad24e9a33fc49f29ed0aee2dd86c3004e0aec33f4fef8b5a1b2486f4ee1a3a63b827cecf9d17253fae5a28c1310e230327f4c0dd00353f6e2af84bc9fa70d44a214fb982924cfa7ced115165d3e6e67087989ed305e402081389ec341345954dd1863a37427a9c31d0232140c8134f3995ba29745cf8bcf24c62f12700cf5d0aae141424f856f1f4e021424593b907ca224c5af91af255d37c633486c5201d378603880fa858b043c9aa42c18d8e057c867830c84130b0410490230f8e3ce2104c209058337cc6f882c1058a0b0c7008de1271636fa79ccdf31bc20b346df4f1f8de23a3e2b0941a85a3276c2408bb6841308241688f0f001e1cc2104c04d270e169c10447ed833a1fb20aac155283d16862e485a09ad7193c8a345158a2a35aa733c3870f81393637092010e0d39160878cf29bef410c5cc4d718aaa4fea1adcd7106b513762a4911d1d450f4e26e83d29b2b157c8274d6383460d2c9334d1d82be480a679c55522ed23be674901f2729230e32792d68e630b8c9ae472d8b9600dc1c5472b9bda358c0768d948d5f3c1c1b58f5c8cfb117c24845118b8e08dc74d44e380b2087403d44958122087404b43938aba424a199c55b1aa10b962ed860e85a71c642b080c6859f006c974866e859715247ce81b0838f323c6c041858d56402a0b5c53d02d60ccc27188c30d5e061417281c70db605ac1bb88c3213a1abc557418586ee1abc0c288c309c60ccc0b586db0d26415c55781c7a16633ca0c2c8c3030a1bcc37586f70a7a071c16593030e563f7c9b5867d270e0dac0079379059d0b2e0e382cb0a7a0614461833302d6138c2aa86f30dee1b1c7ef936b28fe0dac9b382850a2209ca165c1850a7a3f7c1b6936a838f006c46182cb09c61bcc37586f70e5a3fb4a3e8289038e4c0c2f08c911d1a38b49c382d31bb1071ea3e82830e5a0a2446183770666138c0e386f30dee324472e867d270e003c6ec936f0232360407989a2838f05ac19984e3030a0ddc35786f30596006c7f6947d05061cb41ba81c7092a230c2aa85390a563a142498393088e144605688ef1b511256398872d092a118c5cb85111a3a) (ReplayFast.packedGroup 6 0x15244328415107a20fc424881d102a1e0c0588b750ac632dc8c28c3f2446287406480dd090202d407a8ca309263b3c0388cf927760e1c63f83ab19a5158e03c8caf058a02c45ba8865107e3e6420a8549143a02d493a8c3f29421d3c2b140b198ce32bc27d854912e225b44788cb7230a02c45b848f198ce32bc27d897312de2f1418f8ad9187e37c484893a304964b046e892f505720a644784aab8ab2118c2c74aa9832e0d2c6e24a2ba39e28ac9b5487d8f0221f22c3c409280e199433593db0b7a190c718436f95561614554858706de32dca4894a1187d0dbe555858723d60dba555c5851552161c1b78aab16e92dce0ed928095570c847c88c3f02920c848b193b5196d228e06e92ef1d810dbe2c28587195e2aa403c836f187e228c8608b74914712d4420901b06420524a0c9279274636321b7ccaf155225cc4b7807929220dbc73d8cb71146303a478cea71061228e88d93a48ac7158c1e9458780f2161c2bb874f18ce228c5558b73197252444788c4121822dda5b9caab00f23ddc62093990f0e2dda451c58700f2319c55488a316e632dca4893a3187d2dce03c85870aee1d3c7bb8c3f0f0e0dba2c3ccb500f2161c6338aa9292246a45b8cc3f2746303a2c3c5870b0a32dc03c8cb50b2242bc5ba4b4585162b16197830c8b2306ec0ed811e8b0f30fc03c858718ce28740ce8553016a06dc7cc87f915520c841b2829b1e710dbe1b78b748b0f30fc65a8cb70b22324c2c28b75195e118c2ac8aa90642287436385550dc606741758ca31e7215a414d83650ff21fec7cc8fbd203606dc3838d39015a18ec2638df88b0b01e4633446382be1b1c2b9848b0b0e3f7ca8881cf0a6e14f423191070b0a13b22c3c15f0d8e122c2c58587220e4dac29e9531172d164603c836f98ce4e64554407980f22c7a19bc6c3061101e603c83371a122dd41b7859119262874a249501107d2276681826e8b2301e42c88d1f195d20c68588eba8f0b1e1413745918b2220c403c45918b2201e419581d91809164619b9087195d0cde2c8833700f116461b78c9300f2164450e8c3f16ea2b1468f889c958b30fc05a8cb514d33e6c6d4489da22a32ba2c8ca690b211de61958ce48b2316441b78cb5143a324c61f80b51b523e6441f9449195d175e1958f8c80f301e458f43199e06462a03cc5d700f254ac18c45d79552175c18c87430ab60dbc6498a1d16ea2f14039877919464ee45d245d7996a01e45ba93a3218501e644e85d706321d0c2ad81d725020dbc6498a1d016a365ca7f80791acd2a9e670954e94d3413465b489d996a175c61f831903ae0dbc6498a1d016a374c44e924a8baf2aa42eb90df187d175e18c8591996e115e3a08649064e339218cc457163d050e18c814288af2aa422b85d7294216422ebccaf08ae16448449097055e0c9c7f3902921322d1487a8257042a0a14143846d00364f3a22bc5d70b220dbc6498a1d24b2115c5348aa71556512441f8f992566148c84e48a3a6c6303a22bc36f0b22175c92c8c93143a228c22b8c1102323b4a22bd09f03523ae46c78456914716442eb92591589175e2eb8aab0b224e8c4518a6896b3043c7504b458a7214ec1a145d7968a175c9d18590968b2a9c5b98591196242cc9d18c0c8c9305ac7ba4591987e32bc2c88e55163d164658f8aa9195e16445ac84b5107a3f441b78c930c92210440c8545054e287465b86e918250bd634082f48b232c7c657929f06de324c61f896714390dde3ce901b24e10dbe5b8910d1b822dc45a290e7221a2d148708b710ab21644a95836f06ed44365a28b7121ce2d14870913d16e244342868d11241e01041b78141002e021a886cb1f21c22dc41b790c31969442629c853b1d8d43868708b71168a439e3a19506a1c32c7c5a28b71210e075c0ec93a306ee32d40ec90c3955242cc6074b7196e230fa76bc15712392dc65b88b450ab2430c28681d9143a163c4b78973196e121c65186bb23c23b5c5ba50c3968a430c89e8c7f1552287403a80891ac1430e5a281d721862aa486fd32f16e9430e5b88cb6a09f0bcc87082729d7f4dbc6d74b71968a1d042ac8b711d7a1d0450e8aa918fe01d45d2c0891b012d1620a82c5195d0dde1bb8b4496f30caca748ed68e6b1cd473e4b1d834e3472562cb1d154e04f435892a5181a04646eb4a4984824d7a3d2c74319c91c961a88e7c86ef2b145248b7923522dda162cb1f02db05b464982c50e4a1e942bb8ebf174a1b1c0a9874f26d6441c29e837703a20ca49194ebf98ce2e940a986c7253a15842a48a1d0276006c75f93a50afa2124400904f203b0a6c5e24ba598ce15245d24ff9a5ba474c0e747a582da1c946338b75143a0bb60ce854906961e941b08ff9036e03c407182ec9ff31e647cc8f03107e475a5edc16b09612e968c28cb68e4b05b4162872506563e340ce854910ca20f441f87e71f323ef40db80ad174a1b8c383863b294d2e963928b59a09a32d2392c16d058a192419bc32b29d225cca5442c582da15dc1628aa91cf60cdc363872502be43e4175929d0a5a006c3c393a5181d1c960b682c5155212d4420901b107a3c0c3928ff916e91c965ac8149143a34e45d24337955212d40b682c517b62dd40af8c67196e20f47e886e9069a1c9435b833697b712d441e8f03222a3fe463542c582da15245ed904d1552)) (q (ReplayFast.packedGroup 6 0x27945125147a7323122861cb4927322f7a4f2cbc506b6155c28289e11b8227941e889d09bb7513c1a58dda9dcb20649458ed109813776445879d23c5207e1ab918f03b645e43a38f5d103e33046ee898913163b926eec6bb13122ad44c581a90aae14142b7849f18364af4a28815f0d024c2c97c891b2185207e8a383570e8e3d74237881f1bba235446b8ee49bbb140c19090971bba42ac3408ce907023b926eed09713223b9240fd18114da2a6c55b8317226202d436e84bf1bba427c40f80c901ba4eec55051818642140c1ad8c01183a02d48558681261610a4604514786ae1d1c0d485051a4e006c8c08ab51312330435d815f1dca451c60d8681257a51428c0c3570e8e460c28283570e8e349c00d8ebd0aae067c8c88a6d156e4604549519183520c84281835b183a42ac340815f228d463e512835703b64c2c1ab81db0036268c456835b1dca27a28c1c5051a4e006c84b8ee4a3030c5caa5517986ae42bc0ed517785c24efa6b8ca4d16920d6e190869306b604642918cf31ae221d441051758d52512a389c73d1eba1aa4389843319d110be378849f0ade1aa4833842f19d1459e3558d429ad31cf46b4515b9fa24bea0e6c1a903992f16282915502be127c2b786c71f06558c94e8ccb119e0e44a26830f178a0b7c9ca5155826e1c82896cebd091644b28a3c5570a0a127c2b78d4325f2430a6c2cd851af90fd62ab849f0ade3af41c892b50916450474e83f4a25b3dec9f69140a24b127c7bd8f0d0cf62bda88ec5050aae16340af86c71f06441cab1929d02d6198c355891aa1433ddc93993d49f071b1c1754413882640da772d09f01ae034c0d4815f0aae127c2b782af21421a8c3558ee49b8b065c95987991e0602d42a9834f1b8a417c07590fc9a5f15540cb834f1a5e1b743409395021e3e0a086c12d021942c61a790b0a2374b0476482a925f2065498d510d8aaa51ec7688d2e9bbb15547cc8fbd29f6377287ac1db2079439e3548ce9240a04dc2ad873d0e262dcc91250e18266055c8708ff8a1cb06142de50e182a604cc096817b2a3e084c52c45718ae21b249fe4fed98fe006c84f81a90a1238e408687211a3936562008fec91e70e0c1c288f291db1bac39b86c702ae142477f849f227e198434f88ec96db1bac2af8d9520e6402a331cb6d0cc5437e753906689d713642758e3115210b5e34082d687b7155c449818f1f4e0f6c0434fff8aa63ffa861c8a91dcb23440c947ed8aaa1fb20c9cee5032616f2740c58b1d0104162ab9395194a4be4082830aa05f036c7a2902ea163065ca5d9292a1133064a1b8bcc9817148460550658cda2a8280ed01d14393ec63408fb0a03b54dc0b64ff593460bb453f4fed88e246327ebc1330e413e7e8e794e912e13e6e5a48e7b14993e364b8900e9ee70524a8c4f5f893e5422769cf991f7a3e7c9594ecf903a4eea75ccc8b0f5302d43d44ea185362f2a74fd4491ce63b4c41f8387021e3ef4a4f84ba9ceb02d464c4705a8923b4ca9b8e73107e043c29183871f7a3fd43824e73816a3a7ca2446319ee618c272acfd7289138e6096813323a5210e239884325990e661cc84ba91db3d044764e318a5a06548324df9893e41843164843908615f26edc7f906bd3746233801a9b8f0e5c25d4dc19ef6494c8044d9783e207cc1464cb58a924932658c16d1961257e1c3895e888b14ec125864f01b6371c22240c58d621d1c9258dda8187156c327848701b6161c8a38cb5018a030c8b386a69b1f14340a981d506523f7c6a694e901ba006c0514d8d8652525a63cc64f174915a62b4920892bf0ffc21f42f18a5a14f44af42ef85de0bc2353c6a718f11f9608787e4995f28a44b689ec81f711fc03b80fa84e33dc413848518caa195c428436196922f7c67087f7195e0d826b6c12327ed359e55b8b831ada312a67cc54f16a633e45a44cfd815a53ca67cc1232005334e0a98ccb86120c3415882132a3d32e610082f6996f0d5c8604cb58ab238e2177d0e505dd1ad624386b4995f0a6c5c7478b818603148bf9202888b156413a8447088a122c3c54ca383523b1a63fc0dd2445310613d8e48895f4a442574c3f83522a42609c16b220d30462868cd902ae1b1c7b59496981f1bac350815706521b1c7b591cf12e216a49d24c0d9e065102326c64d22a90d6673e83591ce12f160af86c716ee0b741874ba5890e451a5bbc6c719952dd67ac92dd00363b820aec15d1e912dc601f8dcd018d2be60c08e0282a3005c0a8922092e709bc9cd827292e319b400d8fec92df0a6c5e78cfd171d25b609192da923b3d7c62148f181760cea2b1cb8119fa2d221b7cabf0a5a3ba20e4c1c901b2009a1adc55502322be2058c97312de01e4633836f01620d6c5ba8f81187e158c65b906d0e530c44a4b456386de02c41ad8b7503aa287477494470a7a01e4633928d178a0a6c6f5435b816201e4633836f06b632dc50e834f032e055c47885631926154c05a901d1b89158e2b18c3f069e1aec4b9896f123a303c75487f71fa2404c06480cd0e52328a478ccb5297a0c7c5e24563a03a32321adcc67143a0d6c61f819722ca4f548658bc50cda303c92593e10536328c70987f70ff63c0c40c882124550d6e0cb834b22ca32d45e285551d560c7c14d8c0f27920d6c19482c581ca39cc73a40b180f2319c1b78caf058a) (q (ReplayFast.packedGroup 6 0xd5c0dc87470aae055c8a785b70fc2007c64e8c4914b2306a0b0c0fb06ae06e43a3801f0a0a44f43438aab02c107361ab80fb03721d1c0ae9015003e3c1c282849f039a2a6445f41cd8a0a03ec343913d02ba405400f81618fc2322465591ed179d057600f8bb306ae03ec0dc87470d8e05840e6815d003e3c1c2ab85050ade127c4c48c9d1892154c7c887e12a22057c7ef81cf09da3df40d287950cfa540c7ab41cd82ba0d5c07d81b90e8e14140b08aab003e451c3f0415d86ae03ec0dc8747278605720b0c01f1569057607d81b902ba0d5c3a390af122105761ab80fb03721d1c0b0835701f606e43a385570ade127c0ae81cd27aa19b4488c01f117f1f8465591f519391f8600f8b8082bb155c282819f11c60d5c07d81b90e8e44f43438fc902ba1b1c2d28151242a2d7c642912901be0efc7758f2925da36246af80e71aa9057614c80fb0a0a1a1c7e4913d003e1f842ab819f11c63c1c23783650fee1fec781881d1032406c2d281510d02043c0ae88211992133455191c7149d007e07d801f225603ec6b888bf023e377245fc35701f606e43a3801f0aae054c8a785b796ea07d40f781f3273a32549438910803f03ec08f801f0b6e29341908b6b117e1fe41b2829b298d16de07d801f023e155c282913d149a2d8c1e894c6803f387c07d81b91e0e155c28283570e8e39147ac84912a062dd42d5801f03de07cc2db865112fe09d2722c5051555387e6b880fb023e387c526835b2185387e07d83570aae14140cf88e30372057c6a68fdf1ff214f47d392ed1ac236440768deb251a1d1a6b8cd712aca03ec0dc8f070aae141424f83570e8e1bdc70f8157021a1b1c54c8cd7229e4a7424883b704a9387e07d8f81023e44f430b907a9ae34e8c6b841618a0a1a1c8aa801b02c135c607d811f1f9235c21fdcf5707f5376e2ab92b52aca15bc7868ddb0d864df47a24ddbaaca155c44993951e1a0e5c33c867b068534be74e897e9807140c40c901b24723b449384541869e1aec871929306be043c3fd854127292b8e36491da946b068413649e58352155c282856f093e0abc0af9097081a1be46ff487d98062ae2406c503032e46b41a7868129a23fea3f0c31715c503560af830f00da513401380d5111116962ab85050ade127c97c8ca51152350c0d5815b08190576a2886d509fe2a520a8c5570ade224c9ca8151073648542d2815c881b064c1edc6c9146905760d6840d206d05462ab85050ade127c9ca8e6f0e421b0c33d8f290fc103ee282835702ba07540a8874701f633045128b81069e0d0460d813507b60fde0ab8e1e87b7224c1c38f5d08de141403883e51286322469384ff19560eb48b692b686830d3c18b95491d5248a408787fb09864e5440c93cc81f70d5c0a887471eba11bc0ae81d52aca155c28283db1a5e289c0ab8341191603ec27f81350652224c0c7838700e2250c6938cad075a0f3c9d1880d289e312a1a0cebd2772327c8fa8cac81f705441ab815d2aca07543a383db1a5e307434985570a0a322c27f80fb0d6e1b0c82287bf1c8a21d207dc15106ae0574ab281d50e8e0f6c6978c8b0aaa30748bc8c4b0d26289c28283411a4e2f4464f829b01f621f46b243db9eba11bc2ab8505170627340ab83db1692224409a83290d02224c0c78845070e0f944458b630c2e452a1edc5550aae0c5c34993cb1f1244c45a98885111e12fc27f810d103a3f444008b632346384c95a8ebd2772194c14c8b6b16de0a4406493ba82a305744f283db183605ac0ae81d517020d5c1fb81511892327452cc55322f10f6e0ae85050ade127c1ab86c719ae055c1fb8a59026a0ca41ed4a5983aa29640b58ddd1a02376c74091cf23ea19b461c4e8182a230d2680c3171a0137765a98b49289e1fe47098af785362ce252cc55513ea273497d834b22f21f9ca5189e9055242f24f2c1350a0a15bc24f86c719ae0ca40ab83dba3f23e1c1ed481f9d023a1a0a8c49f0a0a335c36391cf1fee17ec336858b02a23dec1c8900902f23d320a8c1570a0a15bc24f944d15ee054452c8f0f29b90fde7bb858b02ae1b1c94e93d503aa514cab285570a0a15bc3368341256a4df47a2923505721efc7c6817918620fda1a0c1570aae14142b7849f15ee513415c83410619057640f89e502ba2ad455b8a7f22b634620aec81f13ca0c840ae8cc120da31220aec32102ba5244a2787f906ca289c5e2c29b17a105761ad85550a060c8449d8c4b17be24dc88690ab16a61a040af939513ea043c09781371a3a474ca8f81950426562c89c8c2f00e205724f2c81f13ca2f1455a8a7f289e1fe452e829b22452f1640f8ddd189206744f28bc5193a4acc7cc87f90f322074190836506ae3d7c0ed47959892067460d8795179d2f166ee832106ae27940ed8bc51836435c1978e689bbb207c4f28ef706ae076c1908ddd25f6513c40e87f906ca3d7e14d815f0d8e3bac1d585570a0a15bc7c1911d0b163d7c5db8bbd08ea4eec0738d7c9bbb0d5c0ed8c350d8e155c282856f1f06447461c858b1ebe2e7c23a8ddc9def207c1ab81db178a0d6c2ab850517be37045fc83d1171d37760398d7c93cb268c4f2881f06423bdc4fa8a2514260674371855525f6513c3fc878f06ca3e0c50b89db0ad2377426390ef1dc945e69f591170ff21a047cc93b1272927964d1881f1dee) (ReplayFast.packedGroup 6 0x2dbc23c83918c2a185c1f942d7803e041481c819387b627a2035c105003e1414086815722c606fc23186f12072127c2b78991183a263c5138c8b062e40bcab08cad08f24b0412a8e6905fa13b430a8bd100d618246d941079dca1e72082c19306420b5c406810707222dac082801f240a04dc354855729222d4c75d8505200e48941ab81db139a3c1c19980b508de10a45b7439183260c8416b880d020e23dca488b53003e102c0824107820e064c16b949108c630d449b871f0642155c282801f020a1aa48038387240a043cac7849f0ade27d41c893ab1a36057c350842da29a103637790de872301d423f91b502d1041e0c982d729221c7c190801f020a1aa428285572012041c9d583d1173d0b5e0c9801f020a48140878357081a10b416b8390885b041400f9175144e064c00f8105240a043c2069175193e154ca508c4b20061e7c40d819d064244e4038879d0aae14143549007070e01d48cb93ab195a12247df86051dc9103600f81050e261aa48048c8b0326140c19085570a0a401c1c39205021e289c03a81690f1e1e4c7cc8eed0362193c0568905174a11bc7bf8cac8817563c3509205026e1aa42828557093e15bc75d842f0c8606b47a286c9077a4dfa1f9c81f1bf9064e3eb8357003e0414902810f0326293416b90b1156d0b5e38990e68327007c0829175156e481408781931536154c0b88a7f1ab234620d3c17114fd064e00f810522ea2adc083815b94fe1f5c8364107835210ba082c01f06ae155c083815b16e61cf40828a6d16923074190880c82b7064c1908105003e563c492815b020a155c00f849f0ade1bc40d4853f020e249468d958f0a0a057c469914d0b7a18dc1a2419394da041600f83570aae041c0c98b730e7a0c5c0828505155604641c88fc129222dac5a985532235064e0838317020a2a8c281819307e6069ca488c3513ea02d495e90d702be48e44518681085230e20d3c119062e327c5138c4b0aa6067484d91390f321e743cf8f99103a206c3fc8071016a154c18b850521ae3b94709860501ce444c8238cac83272a8c08c85030aae041c18b801f1a360414ac78505093e15bc0d486f107a6069c1a3815f229a234c0c982a925f21a049419238834f06a408c83171a36127c4c78c9f144e02d40d8879d0fbe406c9838145229a234c0c982a905ae4be20adcd6910f1041e0ad8105020e2fe4600815d034e27a44c080b51a6d0f4e39e83d28723140c1908b83193e065c7ff415b8722041c082801f0a0a0d5c0ae81a703b640f41ed815b1f822dac7da8b6287e747ac00f4391820e046419081052a76007c1c8815b292252849d589f50f5230d21c8c01f2b1e35a20adc1190642327c75c8a26820f29b40ad81052a76007cac785050aae117439e86eb0b1a3bfc24888ef0d3e198439b4105a75a0d5c282801f020e43d41c88105183a20345a4410586ae141400f810721ea04141edc9cd0682289a1c8c3570a0a007c08390f502b629042a08a7082b70d5c282801f21ea2aaa083c105020e0c5c190899a820f007c8f5810513d204144d181190a06041400f958f0a0a155c24f856f144e22b4a4889f50352234c2d2815f0d021a9491c840d2a6a21d2082c01f2b1e14142ab849f0ade0d5c082913d1d7a122c68d8f7b20120e440ed914116be4f8c34f870f087e4bb4205917f0b7a0ed494d83f2820b4eb400f850506ae0f6c0ed868721ea32540828107168220345fe41079692412c60441058a0a0d5c1ed81db003e40ec78390f52b1e155c24f856f109e401c8058d43194a10b49f1815b020e46fc36485ff065e041264aca6d155729341a08ab687b7007c8f58aa306422aac1ed8879983a41b45ef43db8a0a155c43c858d08de2a8c555815f003e47ac20a958f093e129c2b78c950d02402c6a18f4125f24f8c1ed86ee992b4af408c8503064246f4a2888210f1e1e4c2668f0b1f321f74776829b03620b649d580ed0cce0f3a43ccaa315560c840af801f23d614142ab90d7109e401c805839d225221e49d54ac5881215c48df487980ea21e42c58d7c909f4af486b81190a060c8400f86fd094e1a0438791bd28a248e426088211d061e3c3c984cd1e163e6477681b1191603b442783ce9557057c00f958f0a0a127c2b7835703521bc44698cfb068e169420586a50b7a1b242ff8ac49547007c8f5845d88ba118ea50801e88bb29b455b93cb14fd069e894894282bb14142ab92ed018e2d7c46440fb82ae3fe200fc0fb003e531407d815d0aae055c8a7956503720d5c3a386c7253a3fe20aec1a701f605720d3c15f01f606e478385050aae127c2b783570e8e3f7c363951108c6069c0d2929d09da11742488f572a060cbc1604a9988ea4252264c03f099125ae1d9896a89c308742704a598b821592265c2c3099525661159456925f11d49094511805e1442396c4250e59226617192a88f5b153c4ac45b7806224ba263c5c71bdd06fe2848fd6824f012c8b040ff8dba15541a7917d112a3ef438385b70ada065c35d8eb1098e204c20e81bf11321eb40e080e31f3206d4019808f293203fc75594df024d059627f816492230094a2e48bfa12e52ca3f0cd971e85095684b82548f2b16aca4545b78aaa45ea2cec32b2951132e113859c839b0d44265411d823a536a0b0c5eb234d0576a62801f82c2073407d815d2256)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x102e162871f06ae0d860ea8fdd06c10fce27a8691095d0f6e162801f016244bc18f851914b90b261888304858b0b241628a2485930b140e182c907b6102c36383f313e9102e1628a2687e7065c348834b10521fb436c888505520c44781848d06110f6e164811f03760b14035835707b6514c4f443dba74627b21e9c06b14d90b260e18691058a007c16483d307e627321e9c1c30a32268c162c40b081e102c1e981c3087e01ac2a78c1b07b60ca40cb8c49179e0d2c554831f058a342a21fc40b085f01ac9d18c1a88170f4c0e1840b08c610bc14d8b9f085e0d5c2c884f5219625ba217c40b032e0d5c2c8850d0ada11fc0ab843f173e24d4217447f832e0d5c2c8850d0ada01ac8658157087e248c2178b8e88c70f4c0e1840b1896117603593a3183910fe27a86911f4a043c2a78ed325661fe43bd879d0f460d94415888f062212ac8fe818f083e3782217c691063e10bc27a86911f4a04842a7849906ca0d043fb87f90d7a1ae476c8fbd095647f472685cb106510be18f86091a760d92205c6910a9e20a46c38dd3110a038c60643d383860b241e98b810816103e14d8bce88170f6c28681d51dd214b42c7846f0a7a511c946902487b72ad44c381468723046c190839087a70b240e183db0816103c57b83db08162d4c59c83d31051103e0e182c907b6102c27a90cb0ac5102e348801f07e707549f9832918210f6e28c8a4d0a32007c85783db053629721edca7f10523ce41e9c88f063e43321c8cfab09a242921b0c747157d0b2616483570e8e0dbc5c14341a18e1b52164c1c31982146455b41478642046c2a784f521b20d94268814702961fe43fd90a51f323b6480d90fb0d2a06c43d681690792243a035c01f00d6041677180b080d701ac18b801f0209094e4e18829139d0276514907f13f101ae129806b003e02c4869882f0f461a6427a82bf26420272129c06b003e02c427a854f02461a6418b926f05524b140ca92be80d7007c05890d31056222c41787a30a9e048c03590db20fa2892035c317003e041403541c3803e02c2035c06b003e02c427a854f0d32434c96290bb264220ac29180b51116327c83e8c9d038647ac5a741c38ab60f4c5b5406b862e007c03581058d7646cc058406b8ab20c5c00f806b016213d42a781230d32434c962926f264220ac0ca85230552222c83e8105257e312c1c88b52820b2e047c08c4880d70c5c15f801f016213d42a781230d32434c3f192c524de4c84417819505521e8c03592bf013b312c8f58cf880d70afc09e86b10591007e00f8105013a01ac81c89e880d7070c129834f03760274035801f020a40e41b042d7a29e03ea129c1c3013a01ac00f810520722f7c0ce8d1920da22541888f992566094c5a18915122e525a129d03904a62d2449294968387007c0829039013a070c8878c1c8393070c8818b4883871cf460e409d813a0d040e1809d00d64f2c4fa41c3813a01ac082801f2796070c2828557093e15bc5a98abf03aa3c1c89e8d5108de30d41f98c38838704140ab81c3013a4f2c035801f2072155c5a9893b126e07548a790e12705070e04e93cb00d6041400f81bf04a62d4c49b815303aa3fe204ec01f22ca02740e48197062e01ac625834b0db245e434085532012327a04ec01f22ca027464f8553039201ac8bc8c4a813b04140ab85570392065c0dd831700d6007c282849f0ade06fc12982d7131e312c645834b0386121c36c86812016350c06d812d158a009c04e8d6a838713fc1a5819703760c5c656956108f20eb4a2081c320d245b43d58f990fd2202c41193732a16147c2898405067206dc32c80ed21ed07260e48105003e155c51389cd07231cf455f41c9820a007c2ab81c907220ccc1ed93b88723007c08281c90722102c8b28b82881714142ab849f0ade2afc0ea873d1e0e327c656846f07e702d4214870b1a5e36421c8cebd07b644f20e4c01f020a14141c883f3039223e45c188f70e7a23b20e4c01f020a155c55f815303aa1cf48a78991131e4e0c09681c9288d0fce693868707b71cf40ea8b828723041400f835707220f6c2488b830e7a164a1edc1d509223c1a1c8c01b003e04140df8391020a055c00d801f03aa47ac4c78ff8872314142ab8b8311ee1cf43758eff1e821a7c4b887330d8a190c38c42538a0a0e0400d89212ab21c3c69341939f42224a035c463003e041481c916303260f6c082801f0722055c282856f093e453408688d322c6346c2ab92b500d61bc481c83f3068224a449285bd1d4e094c7e58255117e14eca6782131e9218e4141827287e726444c78c9f0b7a47d465683b30912199420743db820a007c1c8856f0aae4ad4035846320722d244e688f916d60c5c05a810d0de23b249608255299e4df417e8d9a8723118c00f810520720e448b18192872301ac00f8105207214142ab83db07220d041a78c01130202d476481ad12fe36946c9858b1b450e46035846316c62dac23f839087b7007c035916308c6041481c8c1d1706327c0cb92b31f321fe45e28e1280d7007c378810500d63dec804848b1d7a04b43cd870f07ea538c29d834680d7118c00f916305ae04140df86f12072127c03583db06820d3c494892517f240bc60483ad08f2033482f87ab0f5e208c44d94f487b7118c00f916305ae04140df86f1093e23dc47c8b63205e) (ReplayFast.packedGroup 6 0xa6c5e140d3803e4a943fc87fb08263ef440c8415108a48e427a8cb08047054c75281a901a616eca748347004614ac78640d38a12488c06980c918fe006c0d48575003e3fb471c892d07a614ac1a182a908260d9421786dd087e279c4ec907d0d26222c3ef881927a60b5221fc6dd003e0a6c5c68bbb176a41f48988885097e3b3a217cea11441104e00f892d0ff21ff47cc8fbd0efe104c21789e720fa2882217c01f125a10bc83e8bcb1952228464c442f803e301c5c688a117fd104e49685230dba06dc73a8a2087a7006c3df85a70b5a16cc209412b82560ac48b543ad8d023a3a103c20705ed0d8e3588e5a827706a4901409d812a0eb4432883f1db20f4c04e8363027610bc05890d313d2545c5c74363944e545c5e8409d82a6007c1ab809d096214f40b581d1065211145bb409d87a6219441f8fbd1f3220f42a48567003e0d5c3a4809d06520d8c4fc8a2913be067480192751c1e1b8c89d831f021e287438386811a66142480687f5083a327a1b1d51710ca20fc7cc854909f62e8c5e990031c1e259c89d810f06c605b204ec3d310ca20fc7de8549013a545c5d18b9328562f4a1e9d4a1244603241e98c7f10ca210440c883d103a13ec21f8a291176286c9d189ed195e411450e84cd1fda45bc64f443f87a64e8c91180c918fe21944208819107e3ef441e881d2a2e13ec5c98bd31782382c822847b23e10f6e1c38e72875b02541d68153003e0d5c1ed843f06522ddc223813b82a61b1c94e83290276006c6658131181e45643888cb8888f12c429e81d1088b0a2c515443f803e0d5c0b584b1085e02c400f840b033a4b1460a442f82a61b1c94e813b003643842848b6c8817007c62144058e9a39c21edc01f19790eb600f83d327460eb451143d3803e0d5ca509090875b007c4c18c19294232fc2aa8d0f0d2632cc7f68c9f1da61fe48444391a44a09da04ec09d13d90d8e64f868120c5073682286930fe21b8436f86bd09821c0c2e0884c839330c430741478dea14acac38509026a4392090c9f3186e434461940cf8aba40348498e270d864492061c55520fd02560678095018615248c28a7e819f033c04a8121069e2932090c12127463f545364121803e0d5c06781df012a490c52540cf803e32da062c6c702be2d140e74095812a03147fa80c2818b025406286f10186152455b86c727aa268c2909064818b007c1ab81bb03be047c5588ab910ca424425886c715021b6ca4e4095812a030c0628a4d10ca21244008841101e20fc7cc883d103a152427d801f06ae235446b8ab714fe28ac93a90030ca602b4019810f21f23e0c296853b15424e945368d6d1c2602c45b6850715261bfc23b83ad08c22a6c22c84050c9e111c0718387268a18241e640c5812a528452640c3803e2aba04acab7149a007c234406b8fee1fe43fd881d1f7a2064705845b097e1334822401f8722007c1b18a1d0a9e12640a381c90d76065c2b6806b13ea284c37481cd22ae21ac8368c8d2002204c0a78095063e409c150406b872201ac0a381c9003e0d8c50e834f2202153c35d8197018a105445888af115622b44d189f50a1a055c19481cd22ae21ac0618f99029a285c0da81b70242033a1c8d3a300d70d8c03589e886c7051c0e4801f06c60f6c205839107a602c2205c54f0aa6324a1edd3a306c6051c0e4806b1b8a30021b1c1470392007c058854f07220d8c9d183d3926a24e41ed831f173d0d8e0a381c9003e02c42a7839100d60d8c5ef4391881632321b1c1c9018a01ac00f8363125224942228ec886c7051c1a78197018a01ac00f855b0c9e3024960824b019a20c414c8d0a839303148b28a27018a45940a383631896007c058854f0392327c05a8bc5155107260e48147032e03141b18c4b069606ec00f80b11ace0ca40ab850d1322263c0619561178a342a1b1c0c522c611720e4c06b1839056e8368b3e828f07240a3815b16a60674374834d1a3222543f4833904823e6400f80b10a9e03144e692b3191a49d45b5829919f9056e0e4843f028f051c1c8815b0e3e0f4c1b14391862253a41c843d3a0da24dc49d8d8c86c701ac43c8929124a1ca20adcf81028f056ca48836313ea051c14d8b9e828f24d400f81470161056e0ad836386c605c406243638e3e01ac1e9832110f2528406241c9818a45940e483628723511c7f49496839307245c18991131e36320e4c0c500d607221b1ca27003e02c45e28ab7131a051a162c54f0721070e66d90971d4d031616280c5069e03fc0cb86bb0ad6070c24c854f06c622cc45b842f13ee1ba40e6915710d6204c7cc87e9029a053c04a9003067204847284363858a03140e1854f01fe10bc1b18c4908171aec2054363885e0b1406281c301fe323449f893d06c60c7c5d0442f858a031407f842e881707344358f9901c649d21b1c34f032e42e47788ef306c605340a786850d2a1fdc3fc8fd10e4e404c7cc91930bd6032c05986e722d10f6e27a834f032e1aec9498f930db23f0c1af81210226053c34286950dce1fdc3fd87272026206406593230dad03161ed8b8108160f6c5d983db058a031438f887d081f524462440c5a746007c05883db058a1c7c035835714de04f408d80c487b70f6c162840b081e0c7c231847f29be0d34598447f803e2cd2231c3db081610fe03593a31691103e00f912f0161)) (q (ReplayFast.packedGroup 6 0x1c1c340863b09d646c425e8d15253a0e041878213042a547c100839f04e1035e07f801f0046058c1ab878721f243040e6854910ca20fc7cc8195036a043c190884910020d9414c851901621d3c860815f03ca51dc0e7801b1a824bc406b8e0d038224720e6c02306424d8c43c41c182be43e40ac852d2a06547a07fc01f06ae03fc011816303824e643c38b7a8383007c1ab874f1eee008c0b1878703be070207fc0ff0046007c0e69491197907369d1840a81ff007c1ab874f0046058c07f816b1c06441c0ef40ff803e03fc01141c1988a047c5a841a5861e38f416d82191c5903fe07f949118320d6c65f40ff86ae007c011816301fe311465f8fc121822df207fc02302c6007c1ab835b17ba306407f90c1168d05660ac81a51521048601186810d52238405840d380460c8426d814516b2402a04ec865107e3e642a480230642058c00f835724f204640a2821a812b412434082c50161008e04e84130046007c1ab81e10242219441e8f0309f602541768ad91f760c4418f81450382073204ac413033a008c00f835703c204841aa80d3013a219441f8fbd012a055c194912b038240741298e0f2a2e2cea209c023003e0d5c0f08413023e04841aa80d3012a055c19481c117420c7c294441380460d544e18b312a2e0272202cb3d230a2cc21edc6810d2222440584355a746034a0e6c35703c2047c4ee40d3813a13ec1aa80d31a022b62069c1cd01a62f7a1aac355039b034c04a8157013a219442488011082206441f8ed909f60c5c7ea90d3039a4fac927834f021e0f6c05885090972157c34084b70daa0e0435b929d16da312a1edc01f06ae2f6c1ab80d3013a3f540e6834f10ca212440093eb1c260c5c4208819012a007c3a48cd1189a380c7388693030229ec26041cd813a219441f8ed921a60c5c069809502ae210440c8fbd1f3220f47e8854909f6008c00f8357016214241ed8d192856400c0e6810f0abe12e425b868107021b5435b929d16da2e0a1edc02316a507365ed8b8481a70f6c06981cd012a055c04e8023003e0d5c0f0840508260d3c60e93d50d8e37c4336929d003610be12592c11d920ae47538973223d104e432883d1e06417c064824b25824dec50444058046007c1ab81e107b61bc406981cd012a055c04e88651082206412592c11d92425c15b82b90a6e06b4202834f183a4f5474889710622192c88f86810d4a1794260827528be4c642508f572b05101614c801f06ae381c828874d06223a421edc0d3039a008c00f83570e9e3ddc1ed834f03c2381a1edc357183e078408f40d3839a02540ab809d10ca210440c84fb062e3b8c927810f01a602c4284855f097212dc34083810daa1adc94e8b6d0241034e04a81cd1dc602c4284801f06ae1d3c7bb809d249e043c43288491002384c14c8fd5069e0c5c0cb883f19821a4c71f80d2839b008c5a481cd012a055c04e8865107e3b647cc854921a60f6c9ea86c701624a7424f850911a6157c66b85fb12e219b43528d1b2ab238c41df839b002a42821edc09d10ca0c5c0e68841103213ec00f835707b60e5691c868107290f6e0118b82872b0bc476441cd839a0d560118b48839b007c1ab9091013a0c5c011833109f607348988b80839b02747ea831710ca210440c883f1f7a13ec0118b8511f623f41aa81cd2139027604e871f0241027604e801f143d0d7e00f8b7a85ab1c3c4e993ce81a715547cc87dd1f7a06dc38180ad0c7642fc0fb8f2d05aa12dc1549074813b034c011801f06ae078404a809d02ae0ca409081c18dd63a445044121803e0d5c01181e1003e0d5c83c409d8046007c1ab81e10242047c069809d012a31141a583290d9e2f2a090c0d30046007c1ab81e1012a0ca459b831f1be5034e04e8023003e0d5c0f0809501a6065c090816b239e4f64205834b068e342a090c11f003e0d5c6128cbf1832311c7718cb30a12007c7718cb30abe0c5c0cb8f9306be445c26184cf0fee1fe43fd86811e063e644079559201607049598387021e327c0d8900901ca03841e78c86813b008c00f835703c2025409082b502ae0ca415790cb013a508418489850de254f412a41218046007c1ab81e1013a034c00f812127b20e521e9c4a901610e5637891cf1bd64a346d58347819a4f42090c01f02420a6c5e64121803e306418b819706ae0d943fc8f992566338c64f40d3803e008c5bd409d86ae42445bf811f197d008e04a809d004604840698549230a27d2090d51701a615248c28b9e81a752849d180d310ca210440c84fb02420c5c18f89d08243007c63f801b244606a435d815324721a0494785091152043409089dd116a27ac47392031c7228343df83950975048634989e881a74e8ca5086bb2a2e31fc00d922310ca210440c84fb01a62e4448693e7236648e45e386810a1238e47f684bb07b62ee2069c865107e3ef441e8fd10a921b74a118693234641c44b1868311fe24045c486551716195c2848e9f0b41008e04e80950046034c18f801f13b24e8c5ce93d91919034e00f871f00460ca41ab84048047007c0118317063e2e32011c6bb02a6007c8368023126624c45ee91b3187a43845ce801f236630f44f9829b06ca1fe43fd87fd1f3220643bf88e7185a3dec61992b3032a074406480dd0241008ea509223019231fc00f802301a60d94217912f143a) (q (ReplayFast.packedGroup 6 0x3d742378cf50a0a40fc08c8dd90ab60c741538e5d1a5636040e1897f1b4203b44e489c3137e154c0ce823d020e06d20e1cebd0c2a185c40f404da7c632145af87430dda563c2ad86f12032336c1b084b3038619147948e7f0bd238040268d811c5a174c2708e3d05fe0c0c1b8825d067d0d863a18f5d08de141481f93e3190a2d7c3768cf52b1e351c2ad856f0de24064a838cdb096625fc3228ea71cfe3684700929b1b02207ca3783c9138e02d45b0425384a60d7e00f8bee84a700a40ac80d502c60cbc00f8b5d02c6094c1adc13d2189094e1298355863a39c2129c16302320664a50831d1b9e2d7c642831d0232094c178c01f1405094e6e785050ab6007c6f98e690b16309c374825312fe366c0778d2b1aed094e7348dcf0d761bf432789051cda02b40d887990f3a3f4480d8ee518061c8c0b483cb10b9066e00f8c2682b300a40cd815904a63052176caad1cf904260b182a702110bae0568a488213373c08482d79b9e393c09c8f69008e35dc0768d9a858b0da4138c3671c05094e014819b02b2086e02d8cba83bf01e409e811b1bb105660ac8b4902b2016c5c0415982b2306c0eb8fdf032a077c837807882b3075c7ef819502b2077ea9581de833700a400f8bef0336007c8d48c728337007c5f98c7700b71a4c08c8cf310ea1e3c8de40298052016c0cd821b19ba2dea127c55f02ae234c12588bd25ae3aec9cd826e843700a402d80d4842b3bbc6b2419b8052016c5574159a58a01e202dc15900b6007c68f8b5c80b7016c0588d1f03321aec00f894f12a62fbca4b83112365066600f8c7480b7075468f801f129e254c02d4159813a1d0c1538a4d01ff075c1ba40a3849e09d204ec01f151500a604e802901aa028c5258b4716fa2d440ce80c3111a0cac3d0882d21a601e407f80d30aba272c9598b6881ff2d1c5a88b7d0d261f92069c50902ae3c3480586c30cf60c22051c15f155e0cac692945b03a653a429680dd01a6006c03c80a31dba13bc07f8cbf182e2f2c35d831b236503fe2a780ff0dba495c5c68bf70d761a4482140ff988e51a460c40d5803e31b202dc1531fba0b5a014c09d00520a9c02d8b7f16fa05645a3405b813a00a41538d09156629ac0ac8ab08053007c6378bed151231c400f8b5b2616317c84f80c9140206a44a58945128e252419886930046343c422835318ca221444687f11fda043440e87a10f02315c68e80b5256611d49dd802901ea06640cd805b0ea9027607f80d5013a14045218a510d76290452780c3111a20b48698079132e222c40c87a1033a4acc5238dc1148a239c51f409d83ae02747ef819503be01e409e86b1042a4b14537421594da1a748ea41df83ae353406e801b25ba3f7404e815f054e14140cf8ca51ff2485478792ed034209b43178277050a1934361830e81ab035400f8b5c81ab007c0af80d512ae255463b8bf1151a525c35d81d506223f7407d91b3229e31a206ac36101a9056e35d91b281ab007c539899f003e2994061888d105a434c54385050aae127c3d0819d119623340af856f1f8a4acc0878a85272a39bc6e087210d8619ec775916b01a903fe07f82a72a5614045278a511482056635d86dd04960cfc15c8331003e008c3498353108a1fbc4428f1d1fa21c8c2728e4702434c0c4b940ff803e2d7400f8f811515035e95880dd2609034e2848ce7014502760ec832b02ae2de4ab2891080471a4c01140959c6a01e2011c55520b1007e01185030642058c06b809d003e2194090884120364e8c04a90ed15b2052492888d91ef202c4087855f01a610ec7ed900b0702136494e93a5150627e204ac01f10ca2124400883f1f32152406b809d0d42008c19080950dd6473c3368669003603fc893927506ca02c405682992572437a04ac09d2746007c432883f1f32152406b8023012a03fca489003224e043c058843b080a1e445b340ff813a4e8c04a8b52818b346c283842c803f027400f802306424e8c89a80fe813b008c06b85030642027437586c7239e19b40ac8549018a056c56c92510162077c5ec852113c1077e37591cf0cda006c3348ec911a6425c75381c1223d056e0ac80c5012a2d220acc01f182a035c00f80230a06046407f8197029250d47a994191e1602b43c6878f05323c0c7cc81bd036a038c2a989f31186284207fc09506bd027604e80c5004603fc8768c1c81ff027406288651082206404a80d70046140c190801f06ae2d341ca815a818b21944248801107e3e642a48023012a035c1908f73023239ec07f8e13205606c40ca80ed1d92270a04ec01f004602545bd8fc11979025600f83570046058c04a80c5012a056400f809d06ae008c0b190c1064221e204ac357003e008c0b190f90a5a057c06b80950d8e0bac94e81cd80364e9204ac0d706ae007c011816321f214f43a6809505e10706352907282b3007c1ab802302c60564062c1e5003e0d5c515802302c603120acc357003e008c0b190c10046007c65e9491188503fe432883f1f321524818802281af035c011801f06ae1d3c0b189b681af035c00f802302c60d5c3c390c10046103c66040d7803e0d5c3a7802302c626dc07f802306422194424880106ca0a640b18519016220fc7de8f99107a1f9c2a4801f06ae057c3c390f902b2430429681950a7a06d40db810f015a073406b86e322ba) (ReplayFast.packedGroup 6 0xb6657e8ac9161226e45958d2305af0a6c56e41b1825245941618afb158e06c458342c38586094c0948d1f15f60b4e3928b26858704a468f8ac684a74134094c2530ef204a2129cac916122bf40d8c34b1cf904a609481b104a62c8a149c4971d09094e6728209a6da0c9c0b54129959204a458441f79df6124474241df83ee077caad8c7483ef2d745c1834d16a5077e1a78351184d071e6db81c71b4106c657e8a3915922ca443b8b2a82bb0a04a5c41519e3617ba083cce908663c1a06ac0371065027624c87ad12be149204acc230d2230a2012c6c91171008e629838918b1006604e80250046025406a8c1502ba058c08381510e8600647018dd9190a33941768d2b06a236044f08073170d00660ae810702a21d0c2b78163021e046c03c85570a0a4e544499555054e39743d282ed1e5a0d4400c8e2d170e08bc6c040198bc60e0424f8fa707ca4e0404292d500323e1c364867882a34cbc5f0410782c6065c0d8815100f204f4083854f1b7e1d0c1b681b50b1627ac6e587991baa03ac18c41518362058c2ab850502a106c62b7810f023601e42ab8505272a224c153824b067e19ec73787430de2541c0ac946a82bb065c2aa815d03623acc0da879d0a06406c8758323170d06c60a48197021e046c03c8029272a27843408845110a22347818fd10f42462c91591a3256603245ec865329362f5a0aec1970aaa05740da87991e063f448c580c9054e092c75b829282bb1bf4087811b00f204162ab939503be39ba04ec105004a008c04a80d5013a057415381190292065c7a9932f26e21e9c0568c450d021e3c7cc81b50aa630cc327905b0f81057608c81490d761e9c153878d0f1e3c0c7e88f992316436c12580c911b9041601290b30045027685981b102320574153809d0e861bb46ec938702324dc4340810519d1027618e932f13ee0274842415d8a0a155c08c816302a30a9c12581510e861bc476483711bb2541c77f915102b9035660e80250046025406a81190292065c18e805b1ea61e9c65f80ad0f1e3e643ee82a7036a154c64d864f04ee07dc16c86811e5a1f0206ad0b301aa06c687f807881ab04640b185570a0a03543a18cf51bb232141538ce51cba0c446958d81013a277c11e82231d0e38f42fc81c882bb4e3413640d594520c7404e82a7210902760cb85031ea6038c0768e10812b0094011819901aa007c5f7809521fe02c204ac095265e066a04ac1630a0a155c08c92c125f21a049b84023812a008c012809d25be01e204ec0950046009404e815d0656305465e86bb18860d44670886b141e39943cc82c3063606c410489d901c61cd20aecab314fa0d4417693591cc9027604a8023013a0cac08490970a120a9c125815d19ca0e04aac824f8e1e25ca0aec32b054e093a084c32b180902760118aae812b0354011c0250046025404e41059e5a4a5a04ac109012a1d0c68f872514fd02563a18d1f0ab629c404a8f5d134e094c54f810523ea368455293b902b9094e3a18d1f0c9e122c2438715152e2a94340821514c104263a1855b19b6406432581090d66077e33d92c082131d0ca8386f10ab615bc2828159054e092c51a8bac820b4b0c4d3409d8332027408482f10ab6065c00f81df020a2f545f586bb19c2153c8f08799036e2fa495980ad18f22f9a0efc01f17de077c0cb801f184e2a9c62c41df803e309c8ab8ce109861e64368912d03873e3c6294109803e2fbc178819702124b140584159893e34ba084c8d30de2055c2ad801f12a6253c0848c5923ea31848648ea70e36092c35288c71d91042600f894f12a6127c3788f1f037e04243408159205e31820acc01f042a2e9a084c94f0082314a026c76d0b7901061fa812d1ef5008e0128041009a140453680410212008c03c86b1027a048c93f8dd68047155c28289a500460d444ce8151854e092c19f82b925f22264981826e82132ad40cb92c500f215540148109262e1aec422888d11161e8440c92b3036a29dc0878f7b14ea239c52a4109832e4b1403c81970aaa155c3498845111a092c3d0833f036a0ae4574404d804a01042808ab680830d7c00f81990e8e0274639801f008221fc00f8029184d01062aa80410162048c1f94041832e007c2ab81b9008201340ac89fa808306e40cb80410aae01340ac8108808306e428681971a4e3af4ab28557003e0104026817b128205420acc49f0a1a15bc0ab914d0aae01040bd8f0d0b76376a084c01f189e1a4c84192b2809b010427f8311226101062aa8693108a034c446810f1fb100a667092fa804b00a40ac8253009a3054014815904a601345bd802902b2094c026811902c6009404a804102c60d6c012c15f0aea04640b194a1004a01046ec8b5f190a4f8c1538e5d06ea34ac6c0810913b208bc11e8e2d1c3a3a1a084c6ed270e127c03980ed00ea241c5ce8da1175e3244131804705a6346c283914d0cf21c52020c36b06d24b740208a1e804b0d5418e8a1f26ca0db4a74815f02c6042416b9375060a0c240128ead270a0a144b9826f1e5a5562020c1631b7e37ac09c8047008250a46c8404d8ade156c3a1804d020e141467a8f5d207e27042378b4d03be2cfc0ce8ce506222cbc0e18c0316861e7495941df9382351c3789507168602d46978da0820f058c0ef404d8e86058c04a81191bb232145af804d0e86)))) (q (q (ReplayFast.packedGroup 6 0x3a141ad83e30b8e3a1a23fcda106c238b401580b70ede1dac3b2844908fe36dc13f84e31c7911fe12e8e491c5a3684a2c87bd043a11fa244c0910c42376431f80331e2d11fe1618e8a883738b46c0802b0782029c2bb841b1d0a0f8c74382370a221ee43b882d91b6e4b3c9a58e8a883738b42e68d81005603bc211839501823a2c3b787b51d3608dc2ec8f2a866b39240f58091088e151419a8db7259e3a2c31185eb0bde19643e488571e222134319838d0d7e08ec342877c866b171404884470836151401b8d451a923d3c3b7876b1e2211241c6824725122e64312883d0fea0cd473e44779cba3684742843f884203c401b845d0182165c3b5844904c24d04724440f87820d7c2e5872d081e201c22e844701c6218474280911b6e10fc72444618e5a201c43085cb014e15dc2238a59011e1182234c4c704621ee43dd8771106e3d3c231c63308c336dc9678e8a88bb00dc07884212462030222dc45b043e092222dc6231a6207f222cd2cf050236dc71e821f1c2e1ec40fe4447806e530c1c5443f87de0a247438a591d1510b602c84139c8636da207c037084a1cb478980c086b70d84053857706b63a1c28887b10f7211243b882d91b6e4b3c13d8e8b0bde39221adc361014e15dc12e8e4906b602dc3b787b5269a08747b28e3c86b703842498db708be0d6a205c0ef08424d3a202ce2d1b0200dc212872d114e202410e87731c7a0b641fac27f1b6d0fce72480910bdd0c261848e2c8713024401b80f107e60e243b58e8708920f742f78e8a8527368401b8e5d014e15dc71683090f721dc414983f381e205e4060430983fa131c10c83091d0d0f762f98ef88793188472443c3850a36da1d1d21b14250e261e2838887430a0c6db439581823c542b24389884217149a743618122023c1b042518aee125c74280ef0846284a121c5df23b907de1e583c71d0e01f473f41798846108474480451cfd04a62118b12814f2c8c4dc81791cba071c74281f702520cc41c483e507de39fc74380a71b4200fc0638015011a09447018e4904861f243da839504d638b411881fc872b3a1c72e826f1b9239c411d8adc814f07dc0bc8e5d038e3a141c483e51cfe0fbc74385c50912006c1e081290662351c6a580ad01c64ae47018db70b02017c1258e4904e609b404882430bc2010c6e487c91e8a39c442b862d047618cc37880a71d150e260bc81f702520e546d0803f018e094470183a5099239fc4648b13161a0e2458f439582f239740fb8129015a038c6db805f049609b4021808683ef36041ca8da1137207dc1e081791cba04a46a38d4b038e039c7428e031b6e12242c0809b261a031c73f824b0016011c02480df1bb238b413781a9294208bc315865112c217747a541f782520cc40fb844b074226d44d9824b1c920e8c6db809b261a031c73f80470712232450e43a380ae4a240499482874305e472e83a102520cc40738db701364c3433e80c71cfe3a2c0248e2d045e07f43d884490496139472443a19eba3a141d181c71cfe26d44d9838914390e566c081791cba04a4076802b0662092c724809104863c6c05b4253815a3a2413b842504a50d0635d834086c331046db435f88461094742831987ca39fa0bcc17916450b366db824984fe38f20bcc1290492097497a82cd1b0205e4285824904d236841338e2d04ba39240488129066216341f283ef048639fc74387c90ba61ed49a4821f046a38f473882f9067d0b36124825d02524bd40bc850b049209a46d082671c5a00d412e8e49012204a4198858d04861f243e587b50ee2144416c8e871b6e0f8c13f8e7f1c7a08740fe4179849209a46d082671c5a00d412e8e49012204a419882cd02f20c6456e435b84fe3a2c24a8e3c863336047168237043a0c262ea90351c790b4e4d58a2d00ea2b4a166c25d25e905e60448e77030205e47388dd912860b341d082431cfe14bc3e4424982520c2497a812906120b4c1e083191b0209241328e2d0a16392474483311a8e352c2c688470f921ed43568237043a08cc1ee8e3d1ce20bfc19f82fd09d909267248e890662368413a809104921f24788872d1cfe47dc79685571a2e0cfc791917686330f047248e8902520cc418c8c8f04ca00fc6db8e2d018e024ca4482490f921ed41aa92f525010d560c081791ce237641668802863339247448da104ea024412487c91e221cb473f91f7268e3d72169c3091c923a240948331063236841328b711c5a360401788470f921ed416988a48633392474480ad012209d41248f190f9639fc3b884252a990c261258128860b3a2c181c2891b6d0bb64dc8b0d00ea28e216cc08f01c202da122cf2f08924a2412182451b6e00142cd86230422390c74542d38c2a08da129cf191cfd06c603981b0834b00fc9b7412982522c8c70181d704a6397473e81a515fa2c241a68b2a834b057cabd936b220e1b1c145816b061a069456e42539c06075c57e8b091cfa0d34595957b05064daa0e3c0f101d603cc0e341b180ea2eba094c1290362094c4db855b16e62c248b28ac905da28e49cc8b0115ea524c29183c284a704a4169825303622b2416c83030c2a3eb474343038ab64ee473e830306a22bf2181cb01137a2c6c7498ae085b328c43928a3c85a7094c57d82d3158d0b0e1408e3c83630b0c0d882d885db146c57983511615) (ReplayFast.packedGroup 6 0x174c210844682f3012c050804504d236840bc8b12811b38b405080a70aee0114025849707ca39fc1bd83491d0e171c249844b078211bc1348da1006a079c1b0825d1c92116474585eb0c46116c6db87bd0f921f343da8f11109a20e40f6838d0cbe1a345cc86e50d7e21bc41e82c70939011672e8045011904a6797820c808b0b341e080a1008a4d1c73f804b04d6368401b81291d0e17141bd846f1cba029c2bb8261066904a60228e5d0142012c1308d6f1c9209ac73f8da102523a1423b83c1071104a605080a70aee0d22022ce5d0142012c71681291d0a061c6d08035038e39fc6b780451d0e0f04263823126961ee43dd8e8b0ee220dc7a78db50825071e7168035038e012c2e9842108ba03041e0876f0f6a0c220c3ce5d02523a140e38e2d0142012c6478db7030e3a1c2e3823103ee0f041318e4901260a843e987cf10ae11246ef860a83ef3a1474380a10096011473f83c51619061e05081291d0a38b472e804b0982029a094ce2d1cba028402580a70aee10ac6d0803502520f041f78e870b8e11a2094c0a70142012c2158045052639fa081c18103c9028602580a104ce02846c0804b014e38b40818e85025236841b083a3078211fc73f85d3081504a605082690095049e2268b1682073604716802f0142012c1348da1059a11fc73f85d306b502866c08e5d0142040c135804a8207360472e8103014302846d041039cba360402580a702060f040468e2d1cba15dc0938e8708061442081ce5d1b02029c1288e85038e07dc4d9404b9d12012c6d08103025105d6044808700c638f411484d48207029c2bb810306923a1c0258da11d1209441e0835f07ca118473f4103846a012c6d08d810056061c74482cd02ea36dc070889f136a109473f83e31d0e092411f8f2d1ce2096417382db05b239246ec8e630ed6040c3a8424981c226aa0bacd81030e05d474383c9045609221e4c2cd07823a240ba8e870b82029c2bb92cf1d1618cc42988350bd6186c249844b0cb50b3605382518aee125a0bac2351b02061c0258da11d12029c6a38d4b04fe094471e83e307d639fc21289b515aa01cc1138e03146639c40ba93ee846b012c6d08d811d12029c12881870096368474483c10836101473f412982523a120c3ce5d0096368474481871d0a071c21189b4830f061c6c08e5d0096368474480a70aee09dc9a38e7f081e125a0c3c04b1b423974050c0ed1371012e0258e89014e15dc12d82651c9238b403e8c8f007e031c5b880a1030e3a1416683c91d0e087c161823487933a140538d6f07c239fc233841f162211ec4da42cd9356120456a4187830e12fa03ec2651c5a096c72485771b0201f474282370d5a1ec422482cd04ca38b435687b108923cbc12d8e49259e3a2ca40824881a3172431f404b809600fc72e80a70aee031c04f826f095212c4046ce85038e26e2025ce5d1d123604025825f009239240538577018e023404d8db701ce015c02a89b50f961dd4068844b08e6124c742404b9b023a2472e8e2d045e1ab43dc8767100e00bc053857704de027c063804b1cfe16dc74283c91d164b3c24b8db7078233aa1e4cd81045e1ab43d987d10f623cbc1e442358b8e3a146db8e8b089a3abc4338857099a08d4a4484d595f239c2266c5eb0c160f046e644c98b8e17b46da885310aa3cbc3d9821100023a6a260c2631c9235bc73f84c11a523a2a260c03f1a8e352c26083c107c20fc4264822d043239c471e830102ee13b2264d299114e1ecc2408f66898300fc2318219010e018c71e4463a5321ec422487bd1e4a36da215ce2d1cba15dc1a48e87046211bc31d80ad04c639242318e8b259e125c6db83c107ca024c73f929912c2229c3d885431732112441f8247102a189c215446386923a1c2e3823108c60f041f286331cfe21543d9929888c70d247438231091e01142258e7f1d5e33fc94c44038b8e08bc01787b90f761d9c41b8ceb08c5049e7168e5d024e39fc2e98577092e0f04237822f005e18ec056934d12c2229c3d887b90a862e6479784490ece20fc67588151b6e10ac96784031d1617bc8a483d91c91061e01f8d471a960d247438235043e39c471e81772286018c0c3808707be49ea25fc25b1c9217341a48e87092e0f041f28e7f08b207f474587bb106e18ca259cdc91c0500ee1c5803b1bb112c601f8d471a960d247438225047638f4738806302ee021c1ef83ed24f512a62bb835905a23a121acce5d1d124d1c73f85cb04be392424b83c107de12a47438db700aa3c142248e3d0f9e018c701829f1b920d62257c03f09a912ae20f88a687470e8c2408baa89533a2474385c104be392431083e71c7a0a2c74586330bd6124c429844b2a4d0f9e2f6860b106e1f0a1ecc2851c790f268a48e3d0786039c15042379c5a36046a38d4b046e08741198e3d1ce2124c24b948505fe0ecc93d42cd80aa36da03ece2d1b02352c23784ab1cfe012c1668237043a08cc03e83e707b238f47388f3505fe0c0468342cd8b9a360401786ad0f721eec3b3875f106e0f2416685d91d0e0f2c4ac860b1c7a17ac25442cd9b0247741e0807b00ae016416643c98902096c1e4863e895738b42e68d81078e107c2db88a7100e08744308e3d0aca12a61408e8a816f02dc24080be891b00ac16c876319d511fe7168da11b0200ac1e0847f01de)) (q (ReplayFast.packedGroup 6 0x3a1c11880318202368421e89751cfd001671680031d0a39747458001000e011420a80051c7a08640188da1087a098c73f8e49114e0f042314031806a03c443180c0800b3d9400040038002000c0038045087236842198e7f006e397420a80051d16049c74385c50062392404880bf088e1dbc3b583c10eae1124123859b02fe38f4112875a8063000c016c261000100160008003008a10e46d084331cfe00dc20a800504c23922002c09102a202fa001c001008a10e46d084331cfe00dc72e84151c5a174c001876f0f6a3c4499a83088007000c7458001008a10e46d084331cfe00dc72e84151e9e02fc6db80910075000e0008045087238b46d084331cfe00dc72e841500063a1c11884c70bd61ec43dc8f2f0ee23d3c05f8db7000a0244724821107b1000e0008045087238b46d084331cfe00dc0038e5d082a0fbc18487b10f723cbc3b88f4f017e36dc00280911c920a1471e82192481000672e8045082a3a240928e870b8200b474280011b4203c40018e8b006238f411285ed1a7e012a001c5c114b20e54430800300af1dc405e4001805a3a1474481251d0e170472e8045082a00040188e3d044a17b405b804a80770a24724403180ae3a22000ce89005a3fac0928e5d1d0e001c000804303de0114018809b00be009c02f8e8b00861054043936f0782501c01d80df1cfe04ac796402d9d12049474385c11cba00040038045082a04a46d081791d16071c71e82250bda00b472482891b6e07b60718d3e838f0a1c13941799d1201140038001024a04a46d081791cba3a1c20a8a5910b63cbc0bf8e3d044a08320bfc043255505e60038e5d081e0c62094ce891d0e105421a8129086e170472e841502f238f411285ed005a097c7244179808607bc6a38d4b00c60a2c2fe80870106055c24283df07da560c00d84ed1dce39f444483011e8a33940ef41299cfe3a247438e5d1d1605e471e822514b204a442d417980863a2472e8063010e020c1e0803b8b82058452c823b10be39c4788817f007504960008007008a04940bc85f3024e388c2214179824a001c0228e8b02f2110c1f4861482f33a2472e81251b42001c00085db0086011420a83ef02f238f42f881871b6e023c071865d017a08843b98e710ebe24ac2b285c91d19061e02f808682f30fbc81a4125800e00042ed8e891cba011420a825f1c9218847b18e3d024a049c7428add044239c4495938d290e3a348068dd92aae17241d3863f1cfe217c78885ce824f0fbc1ee41259cba0004003825f0bb63d8c71e812515ba00c4110805f096639c2092c007198612ba080c0f1006a3ecc263404b9b6e0a24724802d8c4249dc3e140019d1239740168e85008a38b42e68415009638f410c80011d1602dc6db82891c92188431f885b10be11243da863d0006229205bc0eb0cba0a847988594800308642e6856510b6217c79787b524820004452404b9d1238b42e68045082a012c02bc28b050e36dc72486211e120152025c02d00620a1413740319d163a140228db7283a049a016c2771d12397471685cd000e011420a8d451a9200fc21a8e7f007a00b47438231114a229c33387b10f6e1eec1e084a71e5e1e243af8a590c8218fc74586fd0a9a188430e861f0d2239248388e8d0512221444686b11b6e1fd441682bf1c2a381471e8101024a018c0b18084805b38b401e8e891cba17340168e3d043222943d887bb1e5e11243af85651d1600c4724863d000a4d4a018c2890c3236da016c063095d001e003804b1b0239740228415005a3a14079826b1b4200ac060876f0ed61d94224803100ae3a1c11e83cb12ee12342164057808a012c0038e5d1b0200b41358da10056105474280f301821dbc3ab876b089200c402b8e492682166c05b8e3d00b2088c10840b78be618a42f081ef014f0a2c046cff31d960b3a02bc00704c2012a018cda11d1609841f9402d808a105421984391cfe368401880ed01821dbc3b587571e22112471d8e871eca38f402c822322923a2c02b8e492682166c10840078096360472e8045082a3a240468da1005603b4060876f0ed61dcc3ec87570eca11243af95511c92029c22185e700a2001c6d0802b008a105407680c10ee61d7c3b5876f0eae1124aa88e490b2a0a1c71e822319da0c0a003ce891cba3a2c2b2914914b216642e48e3d1d0e3a342fc82e927164d7439886111ce2376415f8e63078208e4003802c814f10540538e8b00af0a246db8057050e38f4111820a814f15948a48a590b9638f47438e7f0bf254e2046ce5d1b02023474280f3137102367448045086a39fc2e5804b1b02105412f8e490c4202347438f3b1c75023602580451cba36040468e8b0143176c795408d886a39fc01885cb082a159442d885f1e5e3c448a4838b1c7638f41e0942f1d0d012e6c08e5d008a1054716802f045e012c0468da101da03043b887d519e1023672e8e2d045e105421c843d1d0a39fc1e388a68097011420a8e5d1d1238b42e68d81005e08bc45287bb0ebe159474587b108923cbc0468db700ae01540258e48811b38b472e8d81045e00bc45287b11e5e0a2c6ae8e3c80970a1c1058e3c808b012c0228267011a3a140bc83c11c5a012c050804504d2368401a8361014e097405b8e490ede1dac3da8835030e39fc6b78e870b8e4d2410f8e3d05023a2c14e83f4830f) (q (ReplayFast.packedGroup 6 0x360400180351d1601246d0827301da34fc1814049844a3a2448485c10bda07a4024825f00be392438a8e8d0c421f0ca068bce8007360474485c11cba000400f8e2d00ba00bc0018e848077015c01d8e3c81072ec4792847d016e36da01dce891cba00040418d4b1a8e007c30a83c1012236049c483e907e23a1473f841f09562e9c5db8e2d237200ec9f740918c2a0f0472e80010106007c04880a1012f00d474540919cba3a24716826f005e1ab43d887b91e5e1d9c8a48ceb0609020e10c8223044238b46c08e710bb624ac9c68dd91d1a18541f483f11cfe12ec1e9406782520d6202fd38b05d21cc46ec8e711cc60c4c0b384cb064901766c08e890b823974000801f1c5a00bc28887c50f7609dc07388371b6e182ca75947080af015c033805d1b4238f474482591c92188404b8d810122010c74385ed13ae36dc02f808707820d7c0b08082812f0a9c000801f13aa096405780e11c9236dc04b808385063a2a02ece3d00ae019c6d08e891c5a09d4a5787b11e5e09ec041805d1b6d020e13e92411d15015e0338da11c7a3a240538d810106015c0488e87045209c473840918c2a09641f48e490ea639fa02bc0671c7a015c041cda1014e360474480b9010609647388e490452024431082471d0e1f2430a8f1107820fa43968e7e817336847448e2d04ea087c13e827b1d0e3a2c6db93890eee3a12053cd4b1a8e087411582271c5a3a1c73882e50bee17d470183672962079204dc01f1471024e6008b1318b23f5464b408f974e007c56e408d98da007c5914067854e38f400082651c5a019ca5c821d1b02020e0818e0280cf007c5d3405784e252e2025d17f03a100c60188daa808b010c2df403781be00dc79b403b80c205dc041817306f100de03380de806b3c9c8a4403181ce3582016c02d1afe08e4735402d847a08ec6bb40058bf20bfc1808612800703cc3e24001800200b41338003000200b47168005050238f410f8d291d0d001e716821d05850016716802d000600040228415000a360402b8e4904d2368401a80070ede1ed474d81fd0b8e39fc74383e91fe500167168003000200b40228415000a38f40188e8500ae392401b8da1000e1dbc3ab8d5c806f01640178415087a39fc2e983c7071620243b4807b01d20e82018ce2d005a011420a8433087239fc6d085d300ae392400392a7269900b60018001008a1054744802d1d0e17040258da1007600c41408e3d045239c401b84430bce09649c684891c9100de0018001011a360401d804300620114744802d1d0e012c6d08415050609f46db8e49011e18f43e587711eaa00dc18c8174806300040018e89005a00c4743408d805a3a1c0028e3d008a00040018e89009636840158415011a36dc04780e101721dbc3ab83fc811b00041418002807700b47438003000238b401d821f058500ee022800100063a240168e87009600ec6d0404b80960994716404b850238f410f8031850238f42f6827d1c9218844eb83a0805b3a240018001008a17cc0028e3d005a36840468ef900960004001827d1c9202440228415005600c2046c0450002000c0028e3d005a368474484151c5a015ca668e4880af000413e80028097360409383e9088500ee20a94af0f721dc40038672805b17cc744841504ca38b413e8e490c42012c0ae821d1b020a0c6db805d012621643e4803b007a00b2025c2651c5a09f472485f3050636dc70b87b10d5a07f46c0803b9c4639fa002c00305020002001c0010006099c0028e2c805b3c443da81e706f6174c1c7875503fe129c07e8115057e04fc6ec400580063a2c0008045082a09a412e8da11c920d8431194c9000d000e7458e890002011420a80051d0e296442d84490006096472485ef012209946d040039d16011420a8a5910b6112479780011c5a000c72487bd1b6e09fc71e821f2901001e01a8f548007011420a8a5910be1ed47168001000638f410f94af04b63682002ce891d1600040228415000a09946d080071b02518c12c8e49012217bc3e58771017e00cc01b8dd91cfe4e2c1d383e90aba22440444007800209946d08045082a00ac12c803a800b3a247458001008a105471680051b0200b46d08035000e00eea658e48806355c405f4007808a00047458e89000a001c6c0402d9c5a173420a80071c9200b42e68f2507820fa473f8565007a20141c540079c5a173430d841504f609e46db8e3d0be24e247428565089a549c42d40059c5a17347458001008a001c72480050b9a105413f802d9b6e1ef43e6875f0ac9001e2e68003000b38f410e851c800709e4000ce5d00063a140028e87005a0004022841504d6368407882611c92024405e876b0ee211243ea884b0542089411d8e3d1ce20be46484005805a00140018e850002001c72e826b1fe636841e083e9087e39fa016ce2d1cba00b4743823100063a140008045082a00c2016ce2d1cba01140008005007638f410c80031d0a10540168e490096368401a80f101821dbc3b587b508923a6c2cb93408097397401d8e3d043217cc20a843d1cfe229c1e08ff0807717cc2ea862903e2029a016c005000201140f985f30baa18a4144808c800b000c7428e5d1d1600040228415000a00b4724826b007500b601680048077188c6d0934101e2024402b87ca800b000c74280011cba011420a8e2d000a) (ReplayFast.packedGroup 6 0x57c01288d50d423a9c4d18575019203740e28aa1089e11549dd83ff153615840fe84a505621a9c8df41fd9a3a1e2c22041f7934607dc98a41f9864e30120fbc48308f62a4c9358aa083e70744148911f04020b520f6c17f264a043c17a40c5893e1a8406241e98dde244a0f3c6dd033a528c7c4943106720aa4340863b0482413a0f1c8e100f102062878080838f0e7c7ed41919596046c5274007800e20fa0c3d1ab00f1026e04d8a8a82ff06446ad416789f605cc3408167012905e63368b1682ef13c40fc417583e6497444441738a8e20420b7c663177e006a0b3c1350a1254fc80683871ce630820b2c37f093603ba0b0c49f0a1204d40a8944c820704d4081415d821e04d47d1807882a3141c1cc413f961a26e4176848302c904a67078078824f505c57341258d5604562838dc682071574213410195ce44ec24180751082203c80d816481fb19b406e91e881030ca40ab81310102063a079d36b051655ea078cfd300f103be371819d0fe903b600c8b0881d30c5c77840e7803e2b22072c01f1625038e08d858481c30c5c1a793dd1da9021602c8c7280cb1a641a040618a0a3e9c042806100ca3baa068c5030d76047434c85148183140c19088292ad22234268816e817f3e0461340bd8dfa1d1a05cc9ef003e26ba05bc9c5003e26a2053cb57003e2b02050c4f702363ff47e2409796562b2457e932f1471001e7de800681234b74770406b85360334035836481072bb45898a390a962c7a03dcc9f16d6338461a4067803e2caa02cc01f1651015e3ce87a31056223c7a8809c80571b7435d8d4f2089001e2a690708007153434884f51a0900060038e8b00ba000413f8e3d000609ec72480571b01001e02e8283000300ac7428d8100ba36dc02c802f0002007c0038e8b089a28044ff8ec32849001e6c0805d1b6e016401780068057360402e8003000209a46d0802b1b6e0164017801f00ce3a2c4ea825d04ce08dc72484150f7a3c6c6f1406780ba00bc6c080078002007c00189d504ce001a02cc0590005017672e802f1b02000c02e806701da03cc6d08e851c0610e40f080dd0925019e01782f10001017672e802f1b02000400f8db701ce280a017c2a7005d01660708058805f39740178d810002000c0338e87047a01ec1458e8b179215244ed80ed01e63684742857d04d60174a75883f1c5a0f0473f8ed90e96434c4b0407d829213f48c4407b9cba36040338e87047a36dc07389da80cf000c2ea8f63005d01661348da080af09a46d0849504ce38b2017c2a71c7a3604000801f1cba088c04b8e3d00ae360472e822300b2000400f80671d0e17b403d8e8501e60f2c017407b84460164000801f000601ec07681e31b4101ee1528210805f36e4001897700f63684017826b1c59015e6c08e5d0446000400f8db701ce01f4743806700ae3a2a03ece5d1b02039c1118001003e180a033cd290005018e00f8b0c80bf0bfc93d405d8872125a028cc7d1906325c2388ca6807b02c458f4005807a0014028405587060e146e8403d807a362a028cdad01ca395a01ecd9901d6367a002c0f101c636c2001c003000a0a1c001800507863a240018005007a09e472e8e8b0002007c028825f1b42015473f94ab1e5901562e580e31c323cc41514051850e097c6d08001003e3a2413c8e5d1d162e9c1428db701c60a8c3e8883b1e023a1c11e8a591b0210541af8252807b38b47448051000a000c01e8277015a2f2400085491cba17341438e8b0c36007c6a28d49053e3ccc12587d30fa22e7c3da883b033a1b8c6d48dd31cc215943cc8417059500f602a8e891c5a39741438e8b0c3608b411782311ce23604743832b0bf20be47118e7f007a0174742841f1e8e4a5c715405d87de022202ace2d050e09dc000801f174e39740f8822d045e39c46c0806306020a1401f8e7d0e724cc417f88f31112077a028c00504f2000a002ce490002007c744800300a239741398005051636dc02a806708923a1c3e7829f047608f47388d8100ba380a002c0511d123924002805f1cba18840f58001003e351474580671d0e17042f5807d17922424799829f0fa61f3c3e88857109a20d4122883b0c161b7c757819d0aca13e479f407d9cba08ec11e8e711b020cac022800280cf000c780805f84de014615380058002007c001805f00a2019c7388ba71cba352c6a38a031c06040c6c0823d01e63a1c74285db0009019e000801f1cba000c5d3823b1e023a1a028c05f1d1239243108001003e000c13f8db700ce09946d0875300aa39fc3e6805114061d7c17480b501a23a32033c00300be39c4000801f1e024f7ca5b8fe705c6019a02fc00304de0a0402f40679922309a02fce491c5a09bc13a8e8b0002007c74485cd000609fc02f8db7174e39c402a82330f92380c6c087b506aa079202fc001003e3a24310800304fe36dc63687bd0f9a380c3af81030c7e105403e402d805a3964727823f1ae501760c0914280af0a948a4404980ea358201dce7901de367201ac2f11371000e02b8e891c7a397401d8e87044a000c01a80430092368413981ed1b6e0a240c38e8b07820d7c0b040499cba3a1c1128e89000600d45e485c100ce097c7428e49010618841e083e6806b39741128001003e38b413b84c9053e0f043e98f250eae38546db40039cba0894000801f0bda))))) (q (q (q (ReplayFast.packedGroup 6 0x1de03b83d4811715d47db81f32a3e074429b808a822f1e1413b4069a29e2dd2021c043005e074c7ee8153024a453c1194043805e074c0a981cf1fba4b7419594e90086453c0f94043805e045c19581d325ba53a4021814100261672021c1d302a6073c684832b25ba0dcc03491c51fbe14f47be818d0312143c9ba82bd1e1e169c108860d008609fc3cb8b8e822f00bc0a981d30656073c96e94e903e6074c0a981cf198a04c408b412583a6054c0e792dd065653a40f94117865638bcaa3402f824a15dc08b801f03ca00bc73d8fc9184d049600f8117151500be08b801f005e2fba08bc125035242b408b4125805e045c82681f9096a210480d8125023239ec0a8814326c62e820a8d3630471052e7bd855d201a12f426c839d0e764724395845f29a5049601781f9022e413425a883f1f7a3e6441e87e702d615247ba81250552052c60d81a717bd052e1b480f2824b1b1c0af8f8b061e0dac1064117822e52840fc81251cf627d425a8841203604640a18e7b173d04960fc8117005e15d4092814b03521bc484f909706860d1415b82b926160714144828503e6006c25a8841203607f403c867f0156088408781508443157c0e380530e4216f430a84d683fb210480d811b02a349c45c7414b83f2045c0178bdf033a307465a802f03f2043c08d80790abe2e3c25a8841103213f42a48de70f2248e48af8bf8822f07e425a88412036052c08c8117144a050c5e7414b822e00bc60d411783f24d8c08b833103f200bc0dd930b183a12d441f8fbd107a3f4400f904123460d4c3f98c09124e248c0fe4125805e27a208bc1f9005e045c11c84b51082406c60d81191cf6050c5d0411783f24d8c0178c1d047e07e427e802f022e05fc5ef4117805e2e3c087802f03f23f3403c84b5107a3f442a482a7022e3ab45ef913b23461e44340865317f205441104117822e044425a8841203620fc7cc883d1fa203745ef89271246302489d91a31a7236a4092814b015e002211fc1f9005e4d8c4f4423993ee39ec4f54235893e0e4a0fcc1f9035242b40fc81a91d9208d40fc81a9213e032411c89a7157225b4432909d0d2601e441e883f0a46147c36d8cf3093e2074a9b810f153e15747bd9093152e4f145524239956a428c11a4237800e219211ac02f14de29c4432883d1fa2468c41f8fbd2082231446081f9066206ec00f835326161fcc53381fd824a21120fcca7f03f2413455a92ad03f907e653f8ab7134608d40fc81fd033a54dc2af802f0a9208dc54d8865107e3e6480181b7021e02b432782a720161c849ae8276846f152427785070af6210440c8a930d76239c52e41f9846a07f411b81f9255a2ae20fcc1fd033a54dc2a492ad153a1aec432883f10823e647de88192006043c7bd81f911ce297a11bc1fd255a269211ac1fd04673b6c03c4231824613720fec02f14d907e683f8a9483cf12d441f8f991cf621b462441cd815a22044d0402f83f2057c017857703ce1b1c94e90f91f0614b40e641f9805e15dc3c3857703ca41e20fbcf19072107b6296902083cf15dc017874d1c0600bc2bb81e482e70acc19b41258d1e1a0c42840e388f637da062d4e905ee0bcc10082b103e60882022c6e3232622547cc87e91f7a079a017c327018a41340178ab5179e289403989891316007c363815f1f160acc0798223004a12d410088410646011480d8169026e038a017c0c503d20c9c0629365054e07b425a8841203620640b9815f29d22ddc7c582b105663e0c0128213005e006ca8f8b9f0402446493883232a3a0114617810f024a01e20f6c54914fe07dca1e883d107e1f9c7cc8fbd054e3f148ae81a7021e1a04154832705e505ce062817303d306a491b4173864e268c27e82a713ea067437184b51ede05fc0b9883d015a043c09386810fce1b2a0f1c287050a51fa09bc6ab026e0bda079cb7705820db407941a7833a36a4371870705d60cea06ac2c520b901162de9011239e18d4314826e805f067425a883f1f7a20f43f384fd0a9215dc7b786e303da02b438380450c7655dc01740c58aee07e4a5081a7096a20f47e8881d107e078c06285490d42057c19380d512162f4411486bb223e074406e8b33177a07a45cf86e90e46067422741e982be0c9c350890b0452447c0e880dd177a0324a74857708aa45bc1ff8bb70ac207a40fe82b10d4d0356193815f004a53a435084b51082406c40c81e3223249c4087811b05ee02c4101843b12ba1032062c577034e12d4420901b103220fc76c8f99107a3f4440e81f903c613f42ba85490d42057c0b8832729d2289c45588b113ea1aec374819d0e4608a44ed911f064644640e886d72472282c06480dd0bd6170c0628a17143a1954227916f0f5a53e434280d483f315dc0fc40ef8aaa03ba093c547024d08be18e91ba81a30c74068405580aa10420e3c6a5038d08b621e8242845712142c34229a9d222f2113c32919a5088e7b58cca844323cc148421f8b521e5210ec4a30c6108662a28842842316e415d420d82be433a105c5571cdd07fe48d94d283c71a0435481e283d30c9c0af94e9004a07a20f9c0dd0036474a023c20105ee011c13641c58df648ba0d3cab703f2219441e883f103a3f440d385490d7607dc46a88d7033a1ba439186530d420c9c0af8025054e4d947538371038a3ab40f941c591ae) (ReplayFast.packedGroup 6 0x44e2a4807909e203d42bd803900de04a44378b530a9220fc76c84f1095a0e1c3408f9900de044a094c06f16a6043c01c873f0a9201e42788191065a03d42bd883f1db20554420880f103220f47e8849900de15dc2b3819d17061ba435d87f50e46055c1ff8653054e04a45b58481016a50ec0a18b6f1dbe4a5403880c91bed04a608781570ca623e427880cf015a04a40a18edf280e01c45b784511bed050e59c8b630c2e01dc819412982ae23e4241847b16c62dbc2878124822706740d9926d015a1f045b54109802e34d201cc07900de00e415f81231a1a530443740959152055c19580250c9900e62a480f50072044c09480950dee1b1c80785210cda302204ac0950aee0422094c16d02274e8c01cc0f500de152401c811317c22d2c88a8c1f02d61b1c60591ce822704a4089803901ea15240a1816b02a31b1c8e785210cda2f620a1c0390252044c0a88078822700e403c84f10a9215ec41f8fbd00de050ca60915c8073044c0b382a70072152403c84f101ea15ec41f8ed9012a0cb40aa8841101e20640ab936519ca00940b981b50bae256c36382b104260714087813102fa0b845ca8fb70335071610982b1131650fc10182f7113a340c340824d004e020434583a3179e40cc64441b5812a069e1968ce50aee1d12089c07901ea025419681670226065c2a484f10af620fc76c81550aee159c0ab802502e60a9c67287450bae256c1588213127653bca1f810f04062274681824d050e009c8e7868b0db6106461a419b804e02b463d411389e215242bd883f1f32065c0598fbd107a20743f38f030932159c70d817f0dc605944b38d751b521a0434d8689021e044c72680af05e60aa419d81eb048e1f243e58755109a101c0a783b11e41059e0b3819980de2e020b3c06f02522d4a04ac07909e203d404a8ea3031a06640b38a6f0aee01bc0ee93f48333025407a807909e215dc751818d032229bc6408a62832315dc0378dfa831b210480d883f1f3220f47818197023605248c594d729f1025604a806f00f2059c52094c111c1025603c84f100de15242bd883f1db23ef40c68e05012a2d520c6c06f0322046c4148a4281eb01e407a81991a1a06320ccc06f1db627020c6c0f513d1062676d816d80de2d2207ac07901ea059c27885490aee432c7d7816c82ef01e427885490aee3a8c41f8ed902ce05b61968155055e3484814820f20ee3f9c0ab84df05de0a1414385ff04f223cc1b8874504ae09849e78eba82cf01bc2bb90dc82ab07d40f782ee82a33a8c41f819702a230ec5f18fbd0a9255b20a8cedb17c1050e0378b3f12da2d5207ac0f513e904ee0378a4f1cf62d2a07ac0f500f241347078a2482570b9477a40f593ea03d488a8a26824b158411540f580de2732067c6a10c9e0c1c345827704e6080c12685bd1e52009205cc06f1f3502566668a4e80df001c857802e800f001c021819880a708d41dd9110800f001ca50802e800f1c7c021801f129e001a017c1250086066a003c125008600bc2ba801f00a6001c6158c7703522b9c41f8f99012a127c284806f17e6427486d807f0db6043c0678c9e80df0254021801f000e049461585770e9201ba04ac043003e001c63b8125185600bc6358d0f29de2fcc087815306520abc0b99244800f014c2bb80430e9200bc0a98575003e001c28480950352488c63f80c9003638e40a18c630d76219423d883d107e212440e88150f0602e40958c551ef6316c05a916f232e03d41d5838700e2341c1fc8677097504ae24f8d95267a04ac62d40b990ca21243c18043005e31fc00f8c6308f6006c91180c902a6152415a813b037e316c05c8ba8828700bc9118c7f003638e406481a90a12010c2ba801f15ce428c41e881d00de2fa40a18be51ef601fc5f34143893e365499e8be702570ffc2ae8e270df214fa037c02f18fe006c0218153056a04ec0df806f0aee007c9d9848f1d0902e605a90d501ea441411e8f94812b014c0218125005e007c61493a92146059c5ea4007808600bc00f809518fe006c00380b918d2219441f8ed921a601bc5f840b9800e00bc63f801b0086007c851814300de2faa003c043003e31cc021802f18fe488c064801f276615240bb857b107a207405c86dd000d02e600f8c5d02da45c462840078a92001c2bd40958086049400f8c29012a4ea482b40538086007c503802f025614240218153003e02e49118c7f0192006c4ff8a0510ca428c71c883d13c6207415a813b22aa27f46ca89fb27e2014a095c043003e04ac50341438dba08da095c043003e28149698a1c8173010c09280b880ff1524382406f810204ac0a9822703e6547c273807f00dd031634080c4824b0674021802f0a92007c0928bef140654dc432823118b220fc42080b11f32206428481b5021e40347bd868118a635945d3412589f60674021802f003e04945018865107e3e6476c815118e640e40588155021e050a0aac549003e49b443781b3095a316434080ad1ccd050e040812b0652254c4a7815502850546021801f140613ec0178e0f264a259c1ed80b10aba31620a1cb1d004d00063a68000824b007c0218125005e15dc0e1814320721bac058854909f6007ca1285791082203c40c8a0318a62e9c2799033075a31620a1c6150e9e3a1a0a0c1c320f504960218577003e1d3430a81c31d0d)) (q (ReplayFast.packedGroup 6 0x92c153801500660cb400c4033865628dc5938b250622140c1938021a5462bac3298032802b002c00a8039065602042a4824b067e4bd4153831125460be4329828d0192008403e8b3b149e2d2c3c8811916ca4b94283952080fb01f455a4021804225a44324021804201f453888651bd21a4c4be8840802b002c00a8ae115be0c9c1958acf110e28b200ac32b04960cfc153800b062200545968acb14761aec0a49137161e0c9c95182f905f60bf45778653051a331c064807926524b1c58c821916290056193801482031a447f08df4802b0cac12582a700160c449518653002a2b340808abc802b151c00a810312d24b9a081ca2f020313ec019c6931a7900562a3801480432e14528805b1699005651e8033137900360108015001a007412a400b8dee328c19386c7201e19b4329800b065603d402680c7962e2b24a1c89b880171bdc65190970dee0c9c1958f7727aa0da4884824b0cda3b1c97a833f003606b417c82b9051a246406f800b190a2eb49b492f1266e031a019c073006503d660a8aaf04362c8a071cb8d14b62b6c02d8bca81030a9c04040d3a5f23cf497b40cfa12e085c12592f5067e0ae4090824b0a12549480583811e5a013c136826f012a533c6fc40999ca6388472f408184964b049f882df05ba0b6c80584bd04de09b4283822c80ff38246f282251bd900ce27e81490ec24b9a018c06f00fe2e04026849f00fe02042a4887101321424067819d0062219441e881d006605ac66b91cf0756194c64e91f32a6e19b450c4033833a00cc65040cf813202042a4887100fe013406a8cc08133064403f8ab50292498460d4081989201fe040807f0062067403780992a6e273204cc06f16d502060378b5300ff01fc0698031255a300403f80d315ce20fc7cc8da9107a20743718127255a02642a4841d084630746ba816b098a473c329866d08a6302203fc04d019e14240698031093e2b9c41e881d186a01fc0b58cd7239e0eac32991f30cda020203fc03101a6033c61a804d0a1201fc8518bde80ff01fc4fc40cf819e034e026819101a60356196895b02ae05cc09a923b0a1215cc24f85ff028e473c1fb86c71f0e561c05d866d0d5604540b0808681a7069c0c840af8f8e3c3c084818e810301fc4f84033aa6e28a2018c03101aa02bc01880f5032e040c01980e30102040c057816b006203d4019804d0aba152436385210e760404195913301a504063368a7881c705ac2a48150815f02bc01880d581ea21940818be1107e3e64026855d2a8a2a04195905301a502be01880af2146312a057c03102062f7a018c103015e00c4026850902d615cc2ae849f0656055c36385d712b6473c06987c7201219b4a264031820602bc01880f5006605ac2a48c1b1cf61b1c8e78521142902be018811701e900c60268111255a040c01980f5013204040b58f7500de01342ae857302d606bc2bb81dd1b821b8c0cb85490ace1b1c29091cf024a21a424184f9107a20fc420857f02fe038c99287e702ca3e64407810f0d0236a425e80ad015e0e1c1cd812906d2022406a814b006104a626d85c90ae653a49ba891f055208742fe833b0b7a07ac31e86210ce21f2442683af0c0e0f32092c66d17e904069568c1c81eb040c026855d00de04045aa8b3f10ca4d8c349883f148603d46794101820601bc0808b4b009a152409d850910ca20fc4208f991032400c0878f7b201a2d943408d65167504060808111009904060818033009a15740378dc1255a2d040808a40822f44546604103809a157424f81910a12040c44881352b121a8c7bd81a70ae60cb491d86c719ae256c1fb8f870c0242d41df41138c1230ba019c03313e903d6087832b01a500ce02680330a1213ec2a48113222a5114071883f1f32157451488b5065603d49d880d281eb055c1959589020603d2089c06f1702013401981118a1213ec071403393ea00cc0888e7b0322306a088c033156903d60b980bb804a50fa019c0f509f6511441e8f03107e3ef47cc87e7033a105402684a70dc636a4956913b02fe00cc34181132316044405d833b055a1f6c3b88de2822700cc371883f1f7a3e6441e87e7033a02ec34b833a81eb066405c84fb009a10540378dc1227605fc340810f01ea0aa417986150c2e3a1c1b58dfc81eb0674432883f1f323ef441e87e70dc623c2067c197019d038e9928fb102fd033e53f81e717bd02066ab84b4809b00e4826804d01ea01e427885490af620f441f8ed921a6033c0c68c1d14da24a4670832b02ae02045ef40cf809a062403c408184960a9c96092f510620ae4114404d807201348268176809b01e427885490af620fc7cc8113009a21ea03dc27704e6080c7b8404d8226065c2a4807909e2064419680f50af620fc76c81551082203c40c883d007201bc08780e3209a24ec3508157004a0a9c1148b9f00ee30bc28780811dbe01c409480cf00f6045c9888203009a30e2067c93b019e04940568c39019a37da094c93b090211ec03d81251871038e0878113032e152403c84f103220cb407a857b107e3b640aa8841101e206401c806f222a4134350815713220a9c012822917a201dc645850f1dbe01c40718081193e045c9888203009a32b2071c9910ac2033c056822b2ac2038c656407789e2120c819860900ed0136377804c8227044c0c8832d19c9) (q (ReplayFast.packedGroup 6 0x10c05c81d301e900b60018ce5005a1d1201fd3a3003100b603f8cbb001a02e40ee800300fe0a9c4ad803f00a2035403c854f02ae05cc2eb94e9004a1a4462186e302ba374c7f2812b015a221401687e703063364a1f8203033a34542ee82f680a305ac8e7828b143e2dec60a8347063636ba01fc95b04261b1c2eb800329d20a9c86586f70496033c9ea82b9056e3e3476386b1254a19b42d48f45040a09bc1368d29012a0ea401f9319013238a424992e10476014474a407f8172077400680778062013415393a3019d011e8658f7706da033a006c0b9008e075c0ec800d00ee4e8c57e8a3900fe0204595407f824a26f203bcb29008e02e40ec8a39064600340eb8077165601fc57e808182022b2203fc2a70102029488480b9001a011c0ec81d70006339451c8077165601cc2c5807f0ca60a3c10980df241a02247d680d6810302e4006804703b2075c1538a3900ee2cac998865300ff468c0818c03112d01de4d489bb137a26b40a486bb024a0c8ca91822f211626bc03c810f0209011e0018c05001b000c06380b9000600340ee80f316ee01dc00d8b2900fe2c8a00dcb7703c63e0c00d8f8b02be53a436382b3044602ec1008647008e04dc9ab826e80ff01fc57e4077a92a4f52006c0b903a600344dc8003012e035403c8b2915922c8c0408ae710822064a77880f00ee20fc7de810f0d2215340ab852b0a6a1b6c29c87010c762bf4586938f2b063b7c4b58b12801b256c10982a70bae000ca7486c72196003437b93d505720adc125866d1f1a006c12a820504da09bc9878e991c6e2bb206bc6151af1031e3a08ce48173000c9b2409782d602068e786530cda01f60638b22808b15540228018805f057400c400d8dee0032005c5450ef9000e193802f017200bc001800b15a2025c1048ae10d7601f43a18081054e03fa040d0a9157501f61048ae10d76140c1938acf06222b7c371869319de21dc03e8d3d00f249f455d88730ca61abc289855103ae057c40e81cf01ae11bc56a80c915ae122c8c68ad2805f0374040800315ba0c9c005904d003200bc0888e7b1f3904465c3906b1661037600580030102025c06e832b14b5037606e802f209a0cac5309115147d03761958a5481a3413400c4097865628b2001c327054e025c00180b98222045a04bc0030222025c19580030222002c06880dd0032152443880b881bb006460e8e7b156d03466218a7f16a63ee45ef409780de0062001c32b00060344088800b0e8603fc04b40d182220cac08c80d11646000c088800b062213ec4dc8b2b0d7623ac4748a3915da01cc66380790abe1bb409380dd162e11ec5cd88411032203c80d86d5027e05a434085072241049e0af8ead03a20af466793851f8e3a9a068c36b1646057c0e78fdd062213ec59586bb137228e45768cc700f2037458b847b1736210440c880f20361b54068813e82330464195811116561aec56490a9147104964ca932f135104660058afc82234134001c0030102044419381178aee0062088c2090101000e15380028203477c0a4934280070c9c0058081000603fc3248afd165639f41a88ac880072ca4188800b01020dac3a0832b15fa2cac5768693000601e4282855711c6067c51c887700fa2b2443a80911f7a4bb40d0935b0e0502060408327065603d2040c00b01010346340952c81030c9c0188afd165201fe9568aec8067013c0fb400b864e0a9c00586f1001a0cac826831129423b2412592c103564a8c17e82f9051a045403f80330e8602040f68ccf0c960442019c0c903ba4b3c1ba80d1049e07740ca852d223e4bdc2778507011204040198119022e2cdc0d88e10822f0b4408b411994b61c2408bc1cd0e55040655d8a2d05a63842068c07901a2013459b8b8d21fe296a03fc24b00164b0417c828d05fa4a8c76494a10de20034195807f0e86020408081ec80ff092c1468ec90a5a06ac96094a103ba0dd403f824f0a5a447c97b8507281e0df49bc41158c9e25cc78f407fa94207741258079216e04f441892cf1a5201fc3848083023636f46dd82251b8504463408079027a1acc15c833f04c251cc5298acf21022cba080c67b1dfa1acc92d864b0556069413b40d1945a2b845678cc715b500ce4ec899913a241ac4df402189f63e5a00acadf1676297c87f8b9080170c9c19580150066092c19f82a700160c44a9592a305fa0be4329828d014a020403c81010042034460d402180422cb2080ca3b1572056c5374015801654ac019824b067e0a9c005831106560c9c95182fd05f2194c14680a5010201e4080810314e2005451e410380f20404a8e8b2120a9040627a88de810315bc24f85050d5e117c01b4033a10e002a010cc1f21fe2e1200ac079027a4862005c00b002a00cc01092590031008601980151a12002c5928b2704960cfc153824b146e0c442818021054e092c188808105b601e4137854d0c760402019c0150016040c0378b2904960a9c684832700de0c449518653006613f44b48d5a820701bc6848a3d165a2b844de8ae71082206480d8d3909a2239492c8af080fb1aec47240338a8e28bc27d932726250056005824b054e0054019833f062201f4081801901020b6c03c826f04da153c31d80ad02022df48118ab082031aec36e810082070c4465f8b7f156642cc0a48c191a260204659407d8016) (ReplayFast.packedGroup 6 0x2c0c572821513610006008849f0a12055c000914d03f6127c28481571a964532000c00f0a12127c0ab85710d9216b481c855f008a004400982a9000200c49c382bd0972005c00e81091f5202bc06f82f903c215dc2b78eeb1fc64a6c2fd829704b600cc01b8019003500de0ef8d82806707842c5803503be00ec6bd4031801a055c284849f021a1bc436485af04aa0ef410b84ec80031b242d7800d02ae142424f857509da0ef400086f1021a0952000c00d02ae127c28486c90aea13b41de80870026004481c85b10b5e16b49c3818b16da0002009c15711a1004619581570049003e36485b10b5e16b42d181570a1240e42af849f001e004475d84b92a4a1c6c09693870a622e5c8a685ff077a407c185930f271a09da008c00f0006157c00885310a4d0046006849f0a12055c8a686c909da0ef42fd85ff001e15c42d885af0abe004413b826f013e009c09684b722e610c40438f5b061e0a5408580370a7e0754385805c802340e42af8044801f40e42af80450c9e000c00681570a12157c24f800f04c6004ca9280110749004e007864f001a055c284855f093e1c3c3868d4b1d3a453474c9172801f193c136800f0c9e000c0ab85090abe127c25c9525006600468a6853103f61c5a007c00d0abe1c3c3868d4b0a12127c0ab857101561b242d885af229a13b429f9173077a02a4847400d8072055c24f8509001a1b2427685fb0ae200c481c80110026157c97681a10266071c25c869f007e06fc95a8fa7001e3bec6be804304ea1c3c7258e331c823a5c24a8da68087092c7f740398a120044009855f25da068409981c709721a7c01c4031826612e434f81c70abe055c8a792b5037e004c008804319aa00c2021c49f0a12055c2af92b5037e15c4248403f8bfe00e62de8ea70145008637581c0801b157c0ab800d06564d4200dcad115c21fac55d400d8a1204cc9eb40058de637fa001c00500061e94001801b29d200140af80b903a641340108a1f054e00340128039164625ec621819d00321a841148bc900f602b402880790d52103488f86a7040604dc158920280631bbc97f40218006006c05c81d300860a9c0068021007200c435d8afd0dd200fc41e88411fa2206480d87230ca6011c56e9271005a043c062404781720014021803f1082406c407881903a613ec576831d277a01e42af92390d0204fc56e8507224249c201fd31f28922e6c5868b1308f649ac58b4031800a010c7b040218036010c4dc401b8172077401f801b004200c435d815700060094a74800519ca0a9c02390390d4201e42a78a1f16f625ec621819719c24784435822900f61e6465380c9015a06cc087804b0406097c3f0404b85aa0bda023c0b903ba00fc00d802101a20012018c005209a32f2010c003000a0a9c826804d0abe40e4022854909f6219441f88411f322064023802116a62d2459c90030636389491c402180621aec27d8197222a2f7c5cf831b11ce008461786811c4a40249368c34806300c44e6404790ca210440c883f1f3213ec2af9039008a152460e8c4b17062f4451381a320060c6c71281b71c9e20848ff40458a123cb40d0935d2a49006e01f80b903ba2c8c002904d09f6011403c903913722cac35d8ac915fa2bb400d86d106a221ac2a28fad0a2e03245898ecb162d0116002904d0a86006a01fc003000a02e40ee8157054e3b242969541042e1bc4672803f0a1201140ac92d704521c3c1c09524808b001412593a3054e045201fc0051d9214b400181572a824b0412593a3054e42dc41882290026533c5d64039955e010c51c400d800a3b24006874325f900c688a89f4805b0c8c4108d3880372cac564887115f9005600a84e90776222200acecd08da14ec02540058172001400d803103b2075c59d8a5f054e115c5e9932f17424e8c12592c1002a0ae415b802c8063001400d8adf01722f2c03781dd15be01dc5e5401b8172006c0eb8005167202e4002801b03b200c422b803f00060a9c2bb8039008a02945e84045800a006c0188457007e2e7a01cca5514c20d4402240318172006c0eb800515760764516845715c221dc1538ad12746092c9608acf05720adc117802d82424c0403c401b8006301405c803103a6001401680430036038a018c003180a001401680b903ba00e40188bc88073432c02380790072343c5c6402d800a2b72006c00319c9001605c802d03ae00145c0800500fe02040448c49265e3302002c09700fe020405c802d001a000c00282a719ca16242c1809900e6076419192631c9e39a46bb807901d63e9c75f409983ae2d4a002c00d012e01fc039802d0172000c0a482a719ca162c04c80a100f24bec781918b019200140568da926761e7204cc02d001a025c040807f08ae312c0a4819700e60c8c2818d390d761744a728e110f1a044c61c80c91fa23adc762407f817200b40ec8ab5005a02e40eb81d9149a02e4006802d03b2020422b8ab700fe29fa04bc0b9005a025c0eb89cc812f000c05c800d005a15dc0ec81d70102022404b81490132289c4fa80a5805203c204cc9f722ae28a204bc9a7132e26944ce8eb319c2043c44280190fd602569aa915c8113115c0164081805a0034843803f8aee00fa03fc3510052061a00dc2a70006006a016c003005a3012028c11b06ee53e2016c2a7005a000c00d802d001a)))) (q (q (ReplayFast.packedGroup 6 0x11402580571472010416b805280af007c0488afc80a7007c6918afc8097007c0288b29163e01140298057003e0104022804b003a1a64074404b8022012a02bc053003e28e402b817129da2b2202bc01f14722c7c00e831509ee0192029c5590532193c12588312581014600f8077008a1b74028809b19de0074048809e80a3011400f85590a1a02f42c68abf08de2b241a790fc801300bc011800300ee019c5848009003201440228085161215643a38abf16ba0ca40348eb319c21fac08788850129014602280850dba2c242a785590ad6026c08d805100a6309c0ce80571f89014e022808501360144584809b010a156402286bb214e1d1c1888fcf0b190146584811b090e122c6308c530b6a2d749318c27055e427c19f82850d760b248534009800601dc584854f005e008c2ac841500ce0114028809b02361aec08e8071010600240298b5d0c9e023434081c31205023688f87150b163f7a041cb090d76153c08e801d0de205c45ae83ad104d014e0228b09023615ac0294071808a15ac584809b0d76153c08e801d0236156489e848b03b605c4029cc270dd2014c938808e80a706742a7878f0e3a3b64327809c80a3000c0118077005e019c028800301d901465848415008a004415f8053009600260cb81bb0d76153c4a8894d093215ac61381df0dd2455c8f08ce11a5a46540a7814d0f32032c44a80b30fd2204c3ac80090fb61d742cf8627055a0cf2011c00300ee00bc03380450ad602340428083161231642a780b501321aec27a80510a1a014c0cb93a3184e1ba48ab91e119c234b48ca84cf18c2202c3cc80c9112a06cc369810f07fe0fdc760807118a6264c01183ce80a7014c5ae4051961202d404d80a1184e01440b88b5c80a3065c028808e814302d42a78499033a4cbc374888329f22d7462987990ad231840af88a28133019c001802f011a0214076808380ee0114041809901c2007204cc04501060d3c00f93a315fa33843fb80888107007c0208ac90136020c048817115f90246190801f05ae0d72041c01f0082020a046c00300ee00bc0338045011a026400f8ac91626028404d81d50121028636e8cef003a007c6a9809e81331bf4017800316122d7400c874706de026c9318068811b000c0468045013201da04fd3a315f9026600f834f228a025e18f8adc811b000c03380451612316400c80b514d201a203bcb1f003e319a034d3a3184d019e001803480a70034881404195920104881404580ce31d2017c003011900360068041005e01340378979008a0232017c00d005e014c00180be80a70034026c00316b900be2bb8041001a01345ae87430e822e040178d10809b075402687410e7a253c0428053003a2dd40ea8153026212840a04053929e07540a980c3111a20b48698c670aae01a2026c5771b1e0062020c00d0037000c584400d86ae007c00d8b2b15920034020874f003e23a40264041803e2b74006816b003a0d5c01a808502a6007c474829b0e9e1a4c0ea8077239e3f748a781cf05060d8a006c01f0e7a003400e86eb02a623a41ab955306521a848e780531f3e01040988206801b007c39e8b2306ae0c5c0068b1f006a3a8c4248801003e0b5c1b24093962e4f14586401b8036007c564801f1372024600f8091202a2bf2048c01f069a3464045c89b100202269f48adc80371c7c00f8357159207543a6401580360052043c01b0175020600d943e80ff006c0ba407b8036024203cc01b085d01de00d80fa80db006c4f2405f8036547a02ec01b0c99014e00d8222809b006c6c6404b80363b5a023c01b2405011600d859c8087006ca16404180364e8201fc01b0d8100ee00d90108073006c7534037803616f2013c01b004d00ce15f80188063414c25c402b8a8e13ec01540218d8e07c40fa815f061d007600e800317dd007600f8aec8037006c00189528037007c47540178cd61ad2009c6b726ed003e2358f590b1603f2006c6eb001a127c28495870d8e15cc0ab800f1ed6004c2bb8b6d239e19b4096830d0ca65134045807c801f4134009800f1611004e82691650119003e00786eb2b0e055c009801706224134006849f0a12335cac385770dd640e456e8afd09f6006c56481a31ac61b6457f85450d023eb48048092803715dc01a8e5527d2024c3ff8053200a2c5c23d8b9a802f0034ac386c702ae4a7400b84b902f6003c57e834b16ea2b2200bc6c7253a0082009c5bb0b5650b2008c94f003e23a2007d0390abe003428486f1001e092c5d68115068a14cc0ac400f84961bc40ab8509068a14cc00e8fb70656023c00686f1068a425c7a28157093e1424299801d09da0eec00d88d300023a9c29d855f0e361a942de86390ca640e4022827519b606a40d681c9021a0cac188800f0022007c00b8d8507f6004c58b401d85fa0cfa00dc06d00bd005e1958509093e3e1c0c08f072aa5004e00f8299287e004c23c8b0c8027007c05b901713790046195801100263c1caa98f8d0e99004e195817b0302533c7bd82131b0a00d423c8c5280230cac3328c60801f234c00090971d4e1bc41a2853b0abe1c6c35285bd0c72194c81c804504ea02b43408cdb001a06a414c832b062211bca67943f0cca1d34020800f003e2d7463080f70069003e0078013006a004457640139636405c5614011842a03dc053400f960a) (ReplayFast.packedGroup 6 0xa1413f821e8017008c00086c7001601a400a9377007d00560008023001601a49ea8653009a019c00a80070292134c0138041080211d400d81971049009e03880150ab201ec022858e8017008c00d804d03460cc4000802300ce005400381490a06012400180390ada498c058902d00de0114282855725f600140878cf71e06061407781bd245602041ff80c9001600fa00ac003004600e400086c70a1a055c00d8079002a00fc9bb8a8f00d22e5c1eb805f00e90056000802300360154001803900f20134033819702ae012436380cd00c6457403490cb003a343c10a8015007a010424f85571dd604340df88db0052009a031c885242e222a011c00300da008c026811f008a007c0318afd03460d2c36c8eab0d021a4400e95150079018e033804d023e011400090cb27aa0074329866d00a201ac02a4053872e018a014c3b700c500661da8062802753a4043400380ce000c00091650096014a001c00300920004015804d0006001c009883d1e060004375801b23160334547803e802700bc25a801a80170ee466f40038106007c026806700021bac39e802f009613ec003814906423ad44b28afd00c6092c1a2819500321a0400593d52812000a005c02f09f60004033803500524c440058013162d006612580010dd60d140ca92f500ce004438d80770c96191401a8019262205e2041d10f000101f62ab85051862354434388ee80f301f403c402d832e54bc87984c31f09003e016800e80ff019c23a80b500da007c02d801d03d201a46e992630d0210a42c2407d8aae0f6c349801c80ef1584327807680f7122c031404b80620004375800d03764ffc54780038ca6000a014c0670052012c07240798d2202c203bc6eb0e3501d61d9806280e3142c031402980520102037c06d003a016c5fd801a809b039c026405180a200fa01acb13003e0102001c003006900a6001802880db000c042405f80063e3a02cc00327bd013e00181e08093000c4a740458006076a020c00318b100fe0018c608073000c639403780060cba016c6c702be44fa015d44b006e1cf40274015953200e4020400f8006003c5848015000601b40078c72802b00ac0168015007e02c2016c04500dd00ae037804500de155c2828063000e0f4402a400f80de011400386c7002a0164037800f003e018c015807508f2030458f802d0092017c6be400f803e01bc0078b1680b301b402c404582be14340ea836f008a5442037c06d00de000c3a787870652304a037c00316ee1114001806d0e9e55ea036d1eb008e47ac036802e808b15cc0e78045039501b6031910b00da000c0dd8077001a150c003879100a901b688591eb0376018c017800d000e01b4375906700aa007c3c885450c9e2c4a036c003221606ec0068007064201b430a832f1cd501b600f8fac8023000c0084015800642bc00a8c2680d3000c6134015a15e0052031c0630006314a022c5370089019600181e480c3052423d91532455017e2c58d8080af000c5d340558006023a023c003008d014e00188f4802f0ee400b40378ab600da028c01f162d013e2ee816e809712040174047805e01bc58440458e5e43a2020c123007900d6017803500fa007c630943916b900e623a8038807f498c00340398aa602d454c892f021e205c0c940378e7a4ce2019c5050aae4be433d87c7041500c6001874e805b155c030402b803e26e2014c02f0902280a00cc03f201d005600f8afc801342bc00040078006026a000c003000200245848019000200245f7800718e6428c0224007800200245f78b09002a2a2c019800720d62d7200ac00100122fbc5848033008a000435d80150d02002458484fb288a210440c93df0da90056000800917de2c2400a8549000e2d749898edb107e319c7cc8030802b0004076800980022c240228009000e2d74584911500d100260008b09008a00440178067001200a45ae8015240a04bc35485052ab2013c0af807b008e07cc02f81ed223e084c2c58055005618a4571866e80570a5412e8296802b155c2b58c730e8e2afc545802b184e4bec7e88d45234603bc329802d0d024e54674804f025e07cc00a8db708a23182016d15d111a222c7b68819005a2e9a015cf5d0aae14140af806d213e1aac0ff81851fce0364674804f025e01fa014c02f000200240338b09008a00ac639802900d100ae0dd85570a0a2c2490290390d52043c54581db265e309c75d810720c231644778a9906663182000c0350002008e00f8096800300040228577004600ac00f834d069e2bf45648fe702be468414292cb187d00ae00f92a10111008e00080450aee007c00e874d0d7600ac27d93cb211a2ca457e8b1f0de2157c0118a570daa1a0438b4023803e4f2c57e802b16520d3ca508ac88003007c022802f0046000459485570e8e00dc55f8ac927820d3c04540378372007c00085570a0a28e40ed832120da2bf465186f92746092c960820b056e4be409c930311324bb413a4001803e012c57e80110aae234c01b80412072000400e831700a200e475d4051800240e43408ef1053201e201bc01f00962bf446986f100221aec2ab8505093e15bc51c93a31f822b240d4815f213e034c33f834501921a0435283ff0c6e514401b88732192453440e80928097007c9e58aed2072024451c4023805e008c00f80511652)) (q (ReplayFast.packedGroup 4 0x3972002c005000200f439e806d0012019c00f8001000642bc57e80c100e60152002c01100021cf400985570a0a127c0048067000600d4190815f0d8e00540078eeb000a014423a8e69119e01541e8805300320202009c013002b058c00190af006600dc7c540138006459c2ab850502be1b1c010800501023bac02a83d1003100260018049001201a4023800100363e0c015803f0072004c00392630b0a14142ab805b003a057c363807f000a3bac02b804107a2459c00c803b0085004e00180470376002e006836e80130024001c00b0006004c033803100023ddc0348015177e00fa00ac04d0346002c0178003002600e42a3800128720184329800700964daa009c00300160134036804f023d002e005802300b2008c000800b062201340338015007e033400b8025007a006c0cb800300724e8c002916700d2004c97d8145230d0096000801b009a019c0cb8049000600e4348802d104e007400393a302ae42f40348173004a004c15486e31ba64574056888500ba1f9caa18674802f0134033804123ea006a00ac0010046019c005800300721b1c00a8041003602d454793770a5605ac0348dd30d020f6c34886cd008a02c403e8dfc802b002c188802300920004363848708122a3c33680db002e466c0b58465007613a484c830d0562) (q (ReplayFast.packedGroup 1 0x73c06480010012001c0178f8300a211ec87888490f0603e402a4005800606ec002800b000d0016002800f8002000c00480672af64dac14180550536) (ReplayFast.packedGroup 0 0x1403380030376003c006806502be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34472 : (runProg 6 (evenMask 217) (s34472,get4 s34472 0) p34472).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h16 h30 h56 h60 h64 h72 h78 h84 h86 h87 h91 h94 h95 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34472 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3619,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u86 Z926 86),(R Z4863 u72 72),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨(R u45 Z1892 45),(R (R Z5628 u56 56) u120 120),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2617 113),(R (R (R Z7368 u16 16) u30 30) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z182,Z3866,Z182,Z182⟩,⟨(R u87 Z1181 87),Z5010,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2064,Z5805,Z2064,Z2064⟩,⟨Z2946,(R (R Z7782 u30 30) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z411 1),(R Z4263 u84 84),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1395 91),(R Z5147 u78 78),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u43 Z2251 43),(R Z6288 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z3179 u64 64)⟩,⟨⟨Z608,Z4704,Z608,Z608⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5308 u56 56) u120 120),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2476,(R (R (R Z6855 u30 30) u64 64) u94 94),Z2476,Z2476⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3683,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z994,(R Z4896 u72 72),Z994,Z994⟩,⟨Z1956,Z5709,Z1956,Z1956⟩,⟨(R u49 Z2688 49),Z7432,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z3980 u72 72) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R Z1224 u22 22) u23 23) u56 56),(R (R Z5038 u56 56) u120 120),(R (R (R Z1224 u22 22) u23 23) u56 56),(R (R (R Z1224 u22 22) u23 23) u56 56)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5837,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2979⟩,⟨⟨Z477,Z4452,Z477,Z477⟩,⟨(R u60 Z1432 60),(R Z5182 u78 78),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2310 45),Z6436,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3226⟩,⟨⟨(R u45 Z633 45),(R Z4745 u72 72),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1778,(R Z5371 u84 84),Z1778,Z1778⟩,⟨(R u49 Z2505 49),(R (R (R Z7008 u30 30) u64 64) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3760,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1042,Z4924,Z1042,Z1042⟩,⟨Z1991,Z5741,Z1991,Z1991⟩,⟨(R (R Z2760 u22 22) u56 56),(R Z7556 u64 64),(R (R Z2760 u22 22) u56 56),(R (R Z2760 u22 22) u56 56)⟩⟩,⟨⟨(R Z273 u22 22),Z4069,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1309,(R Z5064 u78 78),Z1309,Z1309⟩,⟨(R u43 Z2213 43),(R (R Z5871 u56 56) u120 120),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u107 Z3037 107)⟩,⟨⟨(R Z510 u78 78),Z4554,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1514 u94 94) u95 95),Z5238,(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨Z2329,(R (R Z6592 u30 30) u94 94),Z2329,Z2329⟩,Z3300⟩,⟨⟨(R Z748 u16 16),(R Z4771 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1837,(R Z5402 u84 84),Z1837,Z1837⟩,⟨(R u49 Z2523 49),(R (R Z7180 u16 16) u95 95),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3816,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1128 86),(R Z4951 u84 84),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2038,(R (R Z5770 u56 56) u120 120),Z2038,Z2038⟩,⟨Z2827,(R (R Z7703 u30 30) u94 94),Z2827,Z2827⟩⟩,⟨⟨Z354,(R Z4156 u78 78),Z354,Z354⟩,⟨Z1341,(R (R Z5087 u78 78) u84 84),Z1341,Z1341⟩,⟨(R u107 Z2235 107),Z6092,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u45 Z3113 45)⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4628,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5277,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2363 109),(R (R (R Z6770 u16 16) u30 30) u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3339⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R Z4827 u72 72),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1873,Z5606,Z1873,Z1873⟩,⟨(R u113 Z2555 113),(R (R (R Z7298 u16 16) u30 30) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z933 u84 84),(R Z4870 u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u109 Z1918 109),(R (R Z5634 u56 56) u120 120),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u60 Z2648 60),(R Z7383 u16 16),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3875,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R u87 Z1190 87),Z5016,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2080,(R (R Z5812 u56 56) u120 120),Z2080,Z2080⟩,⟨Z2952,(R (R (R Z7793 u30 30) u64 64) u94 94),Z2952,Z2952⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4299 u56 56) u84 84) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R u91 Z1409 91) u95 95),(R (R (R Z5153 u56 56) u78 78) u120 120),(R (R u91 Z1409 91) u95 95),(R (R u91 Z1409 91) u95 95)⟩,⟨(R u107 Z2272 107),(R (R Z6316 u30 30) u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z612,(R (R Z4714 u56 56) u120 120),Z612,Z612⟩,⟨Z1742,(R Z5345 u84 84),Z1742,Z1742⟩,⟨Z2480,(R Z6885 u16 16),Z2480,Z2480⟩,Z3417⟩⟩,⟨⟨⟨Z35,Z3708,Z35,Z35⟩,⟨Z998,(R Z4903 u72 72),Z998,Z998⟩,⟨Z1965,Z5715,Z1965,Z1965⟩,⟨(R u113 Z2708 113),Z7451,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4032 u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1254,(R (R Z5043 u56 56) u120 120),Z1254,Z1254⟩,⟨Z2175,Z5845,Z2175,Z2175⟩,Z2991⟩,⟨⟨Z484,(R (R Z4456 u56 56) u120 120),Z484,Z484⟩,⟨(R u91 Z1442 91),(R (R (R Z5188 u56 56) u78 78) u120 120),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u109 Z2315 109),(R (R Z6460 u30 30) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u109 Z660 109),(R (R Z4751 u72 72) u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1782,(R Z5380 u84 84),Z1782,Z1782⟩,⟨(R u113 Z2509 113),(R Z7056 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3764,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1067 u22 22),Z4931,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1995,(R (R Z5748 u56 56) u120 120),Z1995,Z1995⟩,⟨Z2777,(R (R (R Z7604 u30 30) u64 64) u94 94),Z2777,Z2777⟩⟩,⟨⟨Z300,Z4080,Z300,Z300⟩,⟨Z1316,(R (R (R Z5069 u56 56) u78 78) u120 120),Z1316,Z1316⟩,⟨(R u43 Z2219 43),Z5984,(R u43 Z2219 43),(R u43 Z2219 43)⟩,(R u107 (R u91 Z3045 91) 107)⟩,⟨⟨(R u43 Z519 43),Z4571,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1518 u95 95),(R (R Z5243 u56 56) u120 120),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u45 Z2333 45),(R (R (R Z6599 u30 30) u64 64) u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3313 u124 124)⟩,⟨⟨Z772,(R Z4776 u72 72),Z772,Z772⟩,⟨Z1853,(R (R (R Z5408 u56 56) u84 84) u120 120),Z1853,Z1853⟩,⟨(R u49 Z2527 49),(R (R Z7193 u30 30) u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1137 86),Z4985,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z2046,Z5777,Z2046,Z2046⟩,⟨(R u87 Z2831 87),(R (R Z7735 u30 30) u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z360,(R (R (R Z4174 u56 56) u78 78) u120 120),Z360,Z360⟩,⟨Z1348,(R Z5120 u78 78),Z1348,Z1348⟩,⟨(R u107 Z2239 107),Z6148,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z586 u16 16),(R (R Z4660 u56 56) u120 120),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1669,Z5287,Z1669,Z1669⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6779,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3359⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4834 u56 56) u72 72) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1879,Z5610,Z1879,Z1879⟩,⟨Z2575,(R Z7333 u16 16),Z2575,Z2575⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3656,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z960 u27 27),(R Z4878 u72 72),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u109 Z1931 109),Z5641,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z7397 u16 16) u64 64),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u1 Z200 1),Z3880,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1197 87),Z5023,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R (R Z2098 u72 72) u120 120),Z5821,(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,⟨(R u60 Z2958 60),(R (R Z7811 u64 64) u95 95),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z460,Z4426,Z460,Z460⟩,⟨Z1413,(R Z5165 u78 78),Z1413,Z1413⟩,⟨(R Z2294 u124 124),Z6364,(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3196⟩,⟨⟨Z616,(R (R Z4720 u56 56) u120 120),Z616,Z616⟩,⟨Z1768,(R Z5350 u84 84),Z1768,Z1768⟩,⟨Z2484,(R (R (R Z6923 u16 16) u30 30) u94 94),Z2484,Z2484⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3719,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1002,(R Z4910 u78 78),Z1002,Z1002⟩,⟨Z1976,Z5723,Z1976,Z1976⟩,⟨(R u113 Z2718 113),Z7474,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z256,(R (R (R Z4036 u56 56) u72 72) u120 120),Z256,Z256⟩,⟨(R u91 Z1283 91),Z5049,(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨Z2179,Z5855,Z2179,Z2179⟩,(R Z2995 u124 124)⟩,⟨⟨Z499,Z4534,Z499,Z499⟩,⟨Z1466,(R Z5197 u84 84),Z1466,Z1466⟩,⟨(R u109 Z2320 109),Z6552,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3248⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4758 u72 72) u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u43 Z1804 43),(R (R (R Z5386 u56 56) u84 84) u120 120),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u113 Z2514 113),(R (R Z7139 u30 30) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3774,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u86 Z1076 86),Z4936,(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨Z2012,Z5755,Z2012,Z2012⟩,⟨(R Z2781 u120 120),Z7647,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z323 u23 23),Z4100,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1323,(R (R Z5077 u78 78) u84 84),Z1323,Z1323⟩,⟨(R u43 Z2224 43),Z6016,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u107 Z542 107),(R (R Z4575 u56 56) u120 120),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1588,Z5263,Z1588,Z1588⟩,⟨(R u45 Z2337 45),Z6684,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3317⟩,⟨⟨(R Z776 u95 95),(R (R Z4786 u72 72) u84 84),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1861,(R (R (R Z5414 u56 56) u84 84) u120 120),Z1861,Z1861⟩,⟨(R u49 Z2531 49),(R Z7256 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3546⟩⟩,⟨⟨⟨Z141,Z3854,Z141,Z141⟩,⟨(R u86 Z1144 86),Z4990,(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨Z2050,Z5782,Z2050,Z2050⟩,⟨Z2893,(R (R (R Z7740 u30 30) u64 64) u94 94),Z2893,Z2893⟩⟩,⟨⟨Z369,(R Z4192 u84 84),Z369,Z369⟩,⟨(R Z1355 u94 94),(R Z5126 u78 78),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u43 Z2243 43),(R (R Z6200 u30 30) u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u109 Z3141 109)⟩,⟨⟨(R Z591 u16 16),(R (R Z4679 u56 56) u120 120),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1673 u94 94) u95 95),Z5296,(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6801,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3378⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4852 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1883,Z5615,Z1883,Z1883⟩,⟨(R u49 Z2588 49),(R (R (R Z7344 u16 16) u30 30) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3672,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z990,(R Z4887 u72 72),Z990,Z990⟩,⟨Z1949,Z5646,Z1949,Z1949⟩,⟨Z2681,Z7406,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z213 1),Z3885,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1201,Z5029,Z1201,Z1201⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5830,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u60 Z2962 60)⟩,⟨⟨Z471,Z4445,Z471,Z471⟩,⟨Z1427,(R Z5176 u78 78),Z1427,Z1427⟩,⟨(R u45 Z2306 45),(R (R Z6416 u30 30) u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3208 u94 94)⟩,⟨⟨(R u45 Z625 45),(R (R Z4735 u72 72) u84 84),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1772,(R Z5366 u84 84),Z1772,Z1772⟩,⟨(R u49 Z2492 49),(R (R Z6973 u30 30) u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3741,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1006,(R (R (R Z4917 u56 56) u78 78) u120 120),Z1006,Z1006⟩,⟨Z1985,(R (R Z5734 u56 56) u120 120),Z1985,Z1985⟩,⟨Z2731,Z7507,Z2731,Z2731⟩⟩,⟨⟨Z269,(R Z4044 u72 72),Z269,Z269⟩,⟨(R u91 Z1293 91),Z5056,(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨Z2204,Z5862,Z2204,Z2204⟩,(R u60 (R u43 Z3002 43) 60)⟩,⟨⟨(R Z506 u78 78),(R (R Z4539 u56 56) u120 120),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1490 u30 30),(R (R (R Z5204 u56 56) u84 84) u120 120),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2325 109),(R (R Z6576 u30 30) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3262 u95 95)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R (R (R Z4764 u56 56) u72 72) u78 78) u120 120),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u107 Z1827 107),(R Z5395 u84 84),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2518 113),(R Z7146 u95 95),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3800,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1122 86),(R Z4946 u84 84),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2021,(R (R Z5764 u56 56) u120 120),Z2021,Z2021⟩,⟨(R (R Z2809 u23 23) u56 56),(R (R Z7655 u30 30) u94 94),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z344,Z4116,Z344,Z344⟩,⟨(R Z1333 u30 30),(R (R Z5082 u78 78) u84 84),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u107 Z2229 107),Z6052,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u107 Z551 107),Z4588,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1630,Z5271,Z1630,Z1630⟩,⟨(R u109 Z2357 109),(R Z6730 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3325⟩,⟨⟨Z822,(R (R Z4794 u72 72) u84 84),Z822,Z822⟩,⟨Z1866,Z5601,Z1866,Z1866⟩,⟨(R u113 Z2551 113),(R (R (R Z7264 u30 30) u64 64) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3557⟩⟩,⟨⟨⟨Z161,Z3861,Z161,Z161⟩,⟨(R u87 Z1175 87),Z5005,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2056,(R (R Z5792 u56 56) u120 120),Z2056,Z2056⟩,⟨(R u113 Z2924 113),(R (R (R Z7770 u30 30) u94 94) u95 95),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4240 u56 56) u120 120),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u91 Z1388 91),(R Z5142 u78 78),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u43 Z2247 43),(R (R (R Z6260 u16 16) u30 30) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u109 Z3150 109)⟩,⟨⟨Z602,(R (R Z4694 u56 56) u120 120),Z602,Z602⟩,⟨(R Z1677 u94 94),Z5302,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R Z2457 u16 16),Z6843,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3392⟩,⟨⟨(R Z904 u22 22),(R Z4858 u72 72),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1887,(R (R Z5621 u56 56) u120 120),Z1887,Z1887⟩,⟨(R u113 Z2605 113),(R (R Z7361 u16 16) u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u86 Z927 86),(R (R (R Z4864 u56 56) u72 72) u120 120),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨(R u45 Z1899 45),Z5630,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2626,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),Z2626,Z2626⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3868,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R u87 Z1184 87),Z5011,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2067,(R (R Z5807 u56 56) u120 120),Z2067,Z2067⟩,⟨(R u60 Z2947 60),(R (R Z7783 u30 30) u94 94),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4272 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u91 Z1400 91),(R Z5148 u78 78),(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6296,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z609,Z4706,Z609,Z609⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5309 u56 56) u120 120),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2477,(R (R Z6862 u64 64) u95 95),Z2477,Z2477⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3684,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z995,(R Z4897 u72 72),Z995,Z995⟩,⟨Z1959,Z5711,Z1959,Z1959⟩,⟨(R u49 Z2694 49),(R (R Z7435 u30 30) u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4000 u72 72),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R (R Z1225 u22 22) u23 23) u56 56),Z5040,(R (R (R Z1225 u22 22) u23 23) u56 56),(R (R (R Z1225 u22 22) u23 23) u56 56)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5839 u56 56) u120 120),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2982⟩,⟨⟨Z478,(R (R Z4453 u56 56) u120 120),Z478,Z478⟩,⟨(R u60 Z1433 60),(R (R (R Z5183 u56 56) u78 78) u120 120),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2311 45),Z6444,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u45 Z634 45),(R (R (R Z4747 u56 56) u72 72) u120 120),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1779,(R Z5372 u84 84),Z1779,Z1779⟩,⟨(R u113 Z2506 113),(R Z7010 u95 95),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3761,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1063 u22 22) u23 23),Z4926,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1992,(R (R Z5743 u56 56) u120 120),Z1992,Z1992⟩,⟨Z2768,(R (R Z7569 u30 30) u94 94),Z2768,Z2768⟩⟩,⟨⟨(R u86 Z283 86),Z4070,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1310,(R Z5066 u78 78),Z1310,Z1310⟩,⟨(R u43 Z2214 43),Z5964,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u107 (R u91 Z3041 91) 107)⟩,⟨⟨(R Z511 u78 78),Z4568,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R Z1515 u94 94) u95 95),Z5239,(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u45 Z2330 45),(R (R Z6596 u30 30) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3306⟩,⟨⟨(R Z749 u16 16),(R Z4773 u72 72),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1847,(R Z5403 u84 84),Z1847,Z1847⟩,⟨(R u49 Z2524 49),(R Z7183 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3817,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1131 86),Z4980,(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z2041,Z5772,Z2041,Z2041⟩,⟨(R u87 Z2828 87),(R (R (R Z7704 u30 30) u64 64) u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z356,(R Z4160 u78 78),Z356,Z356⟩,⟨Z1342,(R Z5116 u78 78),Z1342,Z1342⟩,⟨(R u107 Z2236 107),Z6116,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u45 Z3115 45)⟩,⟨⟨Z565,Z4632,Z565,Z565⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5281 u56 56) u120 120),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R Z2381 u78 78),(R Z6773 u16 16),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3352⟩,⟨⟨(R Z828 u72 72),(R Z4828 u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1875,Z5607,Z1875,Z1875⟩,⟨(R u113 Z2556 113),(R Z7302 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3652,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z957 u23 23) u27 27),(R (R (R Z4872 u56 56) u72 72) u120 120),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R u109 Z1924 109),Z5636,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2651 u56 56),(R Z7386 u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3876,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R u87 Z1193 87),(R (R Z5017 u56 56) u120 120),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2086,(R (R Z5813 u56 56) u120 120),Z2086,Z2086⟩,⟨Z2953,(R (R (R Z7795 u30 30) u64 64) u94 94),Z2953,Z2953⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4300 u56 56) u84 84) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u91 Z1410 91),(R Z5156 u78 78),(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u107 Z2273 107),Z6332,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3185⟩,⟨⟨Z613,(R (R Z4716 u56 56) u120 120),Z613,Z613⟩,⟨Z1754,(R Z5346 u84 84),Z1754,Z1754⟩,⟨Z2481,(R (R Z6892 u30 30) u94 94),Z2481,Z2481⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3710,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z999,(R Z4904 u78 78),Z999,Z999⟩,⟨Z1967,Z5716,Z1967,Z1967⟩,⟨(R u113 Z2712 113),(R (R Z7459 u30 30) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4033 u56 56) u72 72) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1275 u27 27),Z5045,(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z2176,(R (R Z5848 u56 56) u120 120),Z2176,Z2176⟩,Z2992⟩,⟨⟨Z488,Z4464,Z488,Z488⟩,⟨(R u91 Z1445 91),(R (R (R Z5189 u56 56) u78 78) u120 120),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u109 Z2316 109),Z6476,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3238⟩,⟨⟨(R u109 Z663 109),(R (R (R Z4752 u72 72) u78 78) u84 84),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1784,(R Z5381 u84 84),Z1784,Z1784⟩,⟨(R u113 Z2510 113),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3765,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 (R u86 Z1070 86) 87),Z4932,(R u87 (R u86 Z1070 86) 87),(R u87 (R u86 Z1070 86) 87)⟩,⟨Z1996,(R (R Z5749 u56 56) u120 120),Z1996,Z1996⟩,⟨(R u86 Z2778 86),(R Z7622 u64 64),(R u86 Z2778 86),(R u86 Z2778 86)⟩⟩,⟨⟨Z302,Z4082,Z302,Z302⟩,⟨Z1317,(R Z5071 u78 78),Z1317,Z1317⟩,⟨(R u43 Z2221 43),Z5992,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u60 Z3061 60)⟩,⟨⟨(R u43 Z521 43),Z4572,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1575,Z5245,Z1575,Z1575⟩,⟨(R u45 Z2334 45),(R (R (R Z6600 u30 30) u64 64) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3314 u120 120)⟩,⟨⟨(R Z773 u95 95),(R Z4779 u72 72),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1856,(R Z5410 u84 84),Z1856,Z1856⟩,⟨(R u49 Z2528 49),(R (R Z7229 u30 30) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3825,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z1140 86),Z4986,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z2047,Z5778,Z2047,Z2047⟩,⟨(R u87 Z2832 87),(R (R Z7736 u30 30) u94 94),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z363,(R (R (R Z4176 u56 56) u78 78) u120 120),Z363,Z363⟩,⟨Z1349,(R Z5122 u78 78),Z1349,Z1349⟩,⟨(R u107 Z2240 107),Z6152,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u109 Z3134 109)⟩,⟨⟨(R Z587 u16 16),Z4676,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1670,(R (R Z5288 u56 56) u120 120),Z1670,Z1670⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6781,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3372⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4836 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1880,Z5611,Z1880,Z1880⟩,⟨(R u49 Z2576 49),(R (R (R Z7334 u16 16) u30 30) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3668,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 (R u87 Z979 87) 91),(R (R (R Z4879 u56 56) u72 72) u120 120),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1939,Z5642,Z1939,Z1939⟩,⟨(R (R Z2678 u84 84) u124 124),Z7399,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u1 Z206 1),Z3881,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R u87 Z1198 87) u95 95),(R (R Z5025 u56 56) u120 120),(R (R u87 Z1198 87) u95 95),(R (R u87 Z1198 87) u95 95)⟩,⟨(R (R Z2099 u72 72) u120 120),(R (R Z5824 u56 56) u120 120),(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,⟨(R u60 Z2959 60),Z7818,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z466,Z4432,Z466,Z466⟩,⟨Z1424,(R (R (R Z5168 u56 56) u78 78) u120 120),Z1424,Z1424⟩,⟨(R u45 Z2299 45),(R (R Z6368 u30 30) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3205⟩,⟨⟨Z617,Z4732,Z617,Z617⟩,⟨Z1769,(R Z5351 u84 84),Z1769,Z1769⟩,⟨Z2485,(R (R Z6924 u16 16) u95 95),Z2485,Z2485⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1003,(R Z4913 u78 78),Z1003,Z1003⟩,⟨Z1981,Z5727,Z1981,Z1981⟩,⟨(R u113 Z2719 113),(R Z7478 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z258,(R Z4041 u72 72),Z258,Z258⟩,⟨(R u91 Z1284 91),Z5050,(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨Z2201,Z5856,Z2201,Z2201⟩,(R Z2996 u124 124)⟩,⟨⟨Z500,Z4536,Z500,Z500⟩,⟨Z1477,(R Z5201 u84 84),Z1477,Z1477⟩,⟨(R u109 Z2321 109),(R Z6565 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3258⟩,⟨⟨(R Z693 u16 16),(R (R Z4759 u72 72) u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u107 Z1815 107),(R Z5389 u84 84),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2515 113),(R (R Z7140 u30 30) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3489⟩⟩,⟨⟨⟨Z87,Z3793,Z87,Z87⟩,⟨(R u86 Z1077 86),(R Z4939 u84 84),(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨Z2017,(R (R Z5757 u56 56) u120 120),Z2017,Z2017⟩,⟨Z2787,Z7650,Z2787,Z2787⟩⟩,⟨⟨(R u87 Z340 87),Z4104,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1327,(R (R Z5079 u78 78) u84 84),Z1327,Z1327⟩,⟨(R u43 Z2225 43),Z6024,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u107 Z545 107),(R (R Z4576 u56 56) u120 120),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1593 u23 23) u27 27),(R (R Z5264 u56 56) u120 120),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u45 Z2338 45),Z6696,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3318⟩,⟨⟨Z809,(R (R Z4788 u72 72) u84 84),Z809,Z809⟩,⟨Z1862,(R Z5417 u84 84),Z1862,Z1862⟩,⟨(R u49 Z2532 49),(R (R (R Z7257 u30 30) u94 94) u95 95),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3547⟩⟩,⟨⟨⟨Z158,Z3858,Z158,Z158⟩,⟨(R (R u86 Z1145 86) u94 94),Z5002,(R (R u86 Z1145 86) u94 94),(R (R u86 Z1145 86) u94 94)⟩,⟨Z2051,(R (R Z5784 u56 56) u120 120),Z2051,Z2051⟩,⟨(R u49 Z2902 49),(R Z7742 u95 95),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z372,Z4229,Z372,Z372⟩,⟨(R Z1356 u94 94),(R Z5138 u78 78),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u43 Z2244 43),Z6216,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u109 Z3143 109)⟩,⟨⟨Z596,(R (R Z4680 u56 56) u120 120),Z596,Z596⟩,⟨(R (R Z1674 u94 94) u95 95),Z5298,(R (R Z1674 u94 94) u95 95),(R (R Z1674 u94 94) u95 95)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6820 u30 30) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3380⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4854 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1884,Z5616,Z1884,Z1884⟩,⟨(R u113 Z2602 113),(R (R (R Z7353 u16 16) u30 30) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3675,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z991,(R Z4888 u72 72),Z991,Z991⟩,⟨Z1950,(R (R Z5648 u56 56) u120 120),Z1950,Z1950⟩,⟨(R u49 Z2682 49),Z7424,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3886,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1218,(R (R Z5032 u56 56) u120 120),Z1218,Z1218⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5831,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,Z2963⟩,⟨⟨Z472,Z4446,Z472,Z472⟩,⟨(R u60 Z1428 60),(R Z5177 u78 78),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2307 45),Z6424,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u45 Z627 45),(R Z4738 u72 72),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1774,(R Z5367 u84 84),Z1774,Z1774⟩,⟨(R u49 Z2495 49),(R (R Z6992 u30 30) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1007,(R Z4919 u78 78),Z1007,Z1007⟩,⟨Z1986,Z5736,Z1986,Z1986⟩,⟨Z2734,Z7526,Z2734,Z2734⟩⟩,⟨⟨(R Z270 u22 22),(R Z4046 u72 72),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u91 Z1296 91),(R (R Z5057 u78 78) u84 84),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨Z2205,(R (R Z5864 u56 56) u120 120),Z2205,Z2205⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨(R Z507 u78 78),(R (R Z4540 u56 56) u120 120),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1491 u30 30),(R Z5206 u84 84),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2326 109),(R (R Z6580 u30 30) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3263 u95 95)⟩,⟨⟨Z724,(R (R Z4766 u72 72) u78 78),Z724,Z724⟩,⟨(R u107 Z1828 107),(R Z5398 u84 84),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2519 113),(R Z7174 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3810,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1124 86),(R Z4947 u84 84),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2022,Z5766,Z2022,Z2022⟩,⟨(R (R Z2810 u23 23) u56 56),(R (R Z7658 u30 30) u94 94),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨(R u87 Z345 87),Z4120,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1335,(R (R Z5083 u78 78) u84 84),Z1335,Z1335⟩,⟨(R u107 Z2230 107),(R (R Z6068 u30 30) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3105⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4604,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R (R Z1646 u16 16) u30 30),Z5272,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u109 Z2358 109),(R Z6732 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3326⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R (R (R (R Z4795 u56 56) u72 72) u84 84) u120 120),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1867,Z5602,Z1867,Z1867⟩,⟨(R u113 Z2552 113),(R Z7292 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3560⟩⟩,⟨⟨⟨Z164,Z3862,Z164,Z164⟩,⟨(R u87 Z1177 87),Z5006,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2058,Z5797,Z2058,Z2058⟩,⟨(R u113 Z2928 113),(R (R (R Z7774 u30 30) u94 94) u95 95),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z379 u16 16),Z4249,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u91 Z1389 91),(R Z5143 u78 78),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z6268 u16 16),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,(R u109 Z3151 109)⟩,⟨⟨Z603,(R (R Z4696 u56 56) u120 120),Z603,Z603⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5303 u56 56) u120 120),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z6848 u30 30) u94 94) u95 95),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3393⟩,⟨⟨(R Z905 u22 22),(R Z4859 u72 72),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1888,Z5623,Z1888,Z1888⟩,⟨(R u113 Z2613 113),(R (R (R (R Z7362 u16 16) u30 30) u94 94) u95 95),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3635,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u86 Z928 86),(R Z4866 u72 72),(R u86 Z928 86),(R u86 Z928 86)⟩,⟨(R u45 Z1905 45),Z5632,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2628,(R (R Z7375 u16 16) u95 95),Z2628,Z2628⟩⟩,⟨⟨(R Z189 u72 72),Z3873,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u87 Z1186 87),Z5013,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2076,Z5809,Z2076,Z2076⟩,⟨(R u60 Z2949 60),(R (R (R Z7786 u30 30) u64 64) u94 94),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4276 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u91 Z1407 91) u95 95),(R Z5150 u78 78),(R (R u91 Z1407 91) u95 95),(R (R u91 Z1407 91) u95 95)⟩,⟨(R u107 Z2269 107),Z6304,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z610,Z4708,Z610,Z610⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5312,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2478,Z6869,Z2478,Z2478⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3688,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z996,(R (R (R Z4899 u56 56) u72 72) u120 120),Z996,Z996⟩,⟨Z1962,Z5712,Z1962,Z1962⟩,⟨(R u49 Z2699 49),(R (R Z7444 u30 30) u94 94),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4016 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1226 u23 23) u56 56),Z5041,(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5841,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2989⟩,⟨⟨Z480,(R (R Z4454 u56 56) u120 120),Z480,Z480⟩,⟨(R Z1434 u27 27),(R Z5185 u78 78),(R Z1434 u27 27),(R Z1434 u27 27)⟩,⟨(R u45 Z2312 45),(R Z6448 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u109 Z657 109),(R Z4749 u72 72),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1780,(R Z5376 u84 84),Z1780,Z1780⟩,⟨(R u113 Z2507 113),(R (R Z7015 u64 64) u95 95),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1064 u22 22) u23 23),Z4928,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1993,Z5745,Z1993,Z1993⟩,⟨(R u86 Z2769 86),(R Z7596 u64 64),(R u86 Z2769 86),(R u86 Z2769 86)⟩⟩,⟨⟨(R u86 Z292 86),Z4071,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1311,(R Z5067 u78 78),Z1311,Z1311⟩,⟨(R u43 Z2216 43),Z5972,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u107 Z3042 107)⟩,⟨⟨Z512,Z4569,Z512,Z512⟩,⟨(R (R Z1516 u94 94) u95 95),Z5241,(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u45 Z2331 45),(R (R (R Z6597 u30 30) u64 64) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R (R Z3311 u120 120) u124 124)⟩,⟨⟨Z752,(R Z4774 u72 72),Z752,Z752⟩,⟨Z1849,(R (R (R Z5404 u56 56) u84 84) u120 120),Z1849,Z1849⟩,⟨(R u49 Z2525 49),(R Z7186 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3818,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 Z1133 86),Z4981,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z2043,Z5774,Z2043,Z2043⟩,⟨(R u87 Z2829 87),(R (R (R Z7733 u30 30) u94 94) u95 95),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z357,(R Z4168 u78 78),Z357,Z357⟩,⟨Z1343,(R Z5117 u78 78),Z1343,Z1343⟩,⟨(R u107 Z2237 107),Z6120,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u45 Z3117 45)⟩,⟨⟨Z573,(R (R Z4636 u56 56) u120 120),Z573,Z573⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5283,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨Z2382,(R Z6777 u16 16),Z2382,Z2382⟩,Z3353⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R Z4829 u72 72),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1876,Z5608,Z1876,Z1876⟩,⟨(R u113 Z2557 113),(R Z7314 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3653,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z958 u23 23) u27 27),(R Z4874 u72 72),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨(R u109 Z1925 109),Z5638,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7387 u16 16) u64 64),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z194,Z3878,Z194,Z194⟩,⟨(R (R u87 Z1195 87) u95 95),Z5019,(R (R u87 Z1195 87) u95 95),(R (R u87 Z1195 87) u95 95)⟩,⟨(R Z2096 u120 120),Z5816,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2956,(R (R (R Z7796 u30 30) u64 64) u94 94),Z2956,Z2956⟩⟩,⟨⟨Z455,(R Z4306 u84 84),Z455,Z455⟩,⟨(R (R u91 Z1411 91) u95 95),(R (R (R Z5161 u56 56) u78 78) u120 120),(R (R u91 Z1411 91) u95 95),(R (R u91 Z1411 91) u95 95)⟩,⟨(R u107 Z2275 107),Z6352,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3189⟩,⟨⟨Z614,(R (R Z4717 u56 56) u120 120),Z614,Z614⟩,⟨Z1755,(R Z5347 u84 84),Z1755,Z1755⟩,⟨Z2482,(R Z6900 u64 64),Z2482,Z2482⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3713,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1000,(R (R Z4905 u78 78) u84 84),Z1000,Z1000⟩,⟨Z1970,Z5720,Z1970,Z1970⟩,⟨(R u113 Z2713 113),(R (R (R Z7460 u30 30) u64 64) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z247,(R (R (R Z4034 u56 56) u72 72) u120 120),Z247,Z247⟩,⟨(R Z1278 u27 27),Z5046,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2177,(R (R Z5849 u56 56) u120 120),Z2177,Z2177⟩,(R Z2993 u124 124)⟩,⟨⟨Z489,Z4468,Z489,Z489⟩,⟨Z1451,(R Z5192 u78 78),Z1451,Z1451⟩,⟨(R u109 Z2317 109),(R (R Z6500 u30 30) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3239⟩,⟨⟨(R u109 Z664 109),(R (R Z4755 u72 72) u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u43 Z1789 43),(R Z5384 u84 84),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2512 113),(R (R Z7109 u30 30) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3769,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 (R u86 Z1071 86) 87),(R (R Z4933 u56 56) u120 120),(R u87 (R u86 Z1071 86) 87),(R u87 (R u86 Z1071 86) 87)⟩,⟨Z2006,Z5752,Z2006,Z2006⟩,⟨(R u86 Z2779 86),(R (R Z7634 u30 30) u94 94),(R u86 Z2779 86),(R u86 Z2779 86)⟩⟩,⟨⟨Z309,Z4084,Z309,Z309⟩,⟨Z1321,(R Z5072 u78 78),Z1321,Z1321⟩,⟨(R u43 Z2222 43),(R (R Z5996 u30 30) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u60 Z3067 60)⟩,⟨⟨(R u43 Z525 43),(R (R Z4573 u56 56) u120 120),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1576,Z5246,Z1576,Z1576⟩,⟨(R u45 Z2335 45),Z6640,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R (R Z3315 u120 120) u124 124)⟩,⟨⟨(R Z774 u95 95),(R (R (R Z4780 u56 56) u72 72) u120 120),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z1858,(R Z5411 u84 84),Z1858,Z1858⟩,⟨(R u49 Z2529 49),(R (R Z7239 u30 30) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u86 Z1142 86) u94 94),(R (R Z4987 u56 56) u120 120),(R (R u86 Z1142 86) u94 94),(R (R u86 Z1142 86) u94 94)⟩,⟨Z2048,(R (R Z5779 u56 56) u120 120),Z2048,Z2048⟩,⟨(R u87 Z2833 87),(R (R Z7737 u30 30) u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z365,(R Z4184 u78 78),Z365,Z365⟩,⟨Z1353,(R (R (R Z5123 u56 56) u78 78) u120 120),Z1353,Z1353⟩,⟨(R u107 Z2241 107),Z6156,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z588 u16 16),(R (R Z4677 u56 56) u120 120),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1671,Z5290,Z1671,Z1671⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6788,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3373⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4837 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1881,Z5612,Z1881,Z1881⟩,⟨(R u49 Z2579 49),(R Z7337 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3670,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 (R u87 Z980 87) 91),(R Z4881 u72 72),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1943,(R (R Z5643 u56 56) u120 120),Z1943,Z1943⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z7401,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z207 1),Z3882,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R u87 Z1199 87) u95 95),Z5027,(R (R u87 Z1199 87) u95 95),(R (R u87 Z1199 87) u95 95)⟩,⟨(R (R Z2100 u72 72) u120 120),Z5826,(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨(R u60 Z2960 60),Z7835,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z469,Z4438,Z469,Z469⟩,⟨Z1425,(R Z5170 u78 78),Z1425,Z1425⟩,⟨(R u45 Z2300 45),Z6380,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3206 u94 94)⟩,⟨⟨Z618,(R (R Z4733 u72 72) u78 78),Z618,Z618⟩,⟨Z1770,(R Z5363 u84 84),Z1770,Z1770⟩,⟨(R u49 Z2490 49),(R Z6926 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1004,(R Z4914 u78 78),Z1004,Z1004⟩,⟨Z1982,(R (R Z5728 u56 56) u120 120),Z1982,Z1982⟩,⟨(R u113 Z2720 113),Z7502,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z262,(R Z4042 u72 72),Z262,Z262⟩,⟨Z1286,(R (R Z5052 u56 56) u120 120),Z1286,Z1286⟩,⟨Z2202,(R (R Z5858 u56 56) u120 120),Z2202,Z2202⟩,(R Z2998 u124 124)⟩,⟨⟨Z501,(R (R Z4537 u56 56) u120 120),Z501,Z501⟩,⟨Z1480,(R Z5202 u84 84),Z1480,Z1480⟩,⟨(R u109 Z2323 109),(R (R (R Z6572 u30 30) u94 94) u95 95),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3260 u95 95)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z4760 u72 72) u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u107 Z1818 107),(R Z5392 u84 84),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2516 113),(R (R Z7143 u30 30) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3491⟩⟩,⟨⟨⟨Z88,Z3794,Z88,Z88⟩,⟨(R u87 Z1082 87),(R Z4941 u84 84),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2018,Z5759,Z2018,Z2018⟩,⟨Z2801,(R (R (R Z7652 u30 30) u94 94) u95 95),Z2801,Z2801⟩⟩,⟨⟨Z341,(R (R Z4106 u56 56) u120 120),Z341,Z341⟩,⟨(R Z1329 u30 30),(R (R Z5080 u78 78) u84 84),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u107 Z2227 107),Z6032,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u107 Z547 107),Z4582,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1598 u23 23) u27 27),Z5266,(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u45 Z2339 45),(R Z6715 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3321⟩,⟨⟨Z810,(R (R Z4789 u72 72) u84 84),Z810,Z810⟩,⟨Z1863,Z5598,Z1863,Z1863⟩,⟨(R u113 Z2549 113),(R (R Z7259 u30 30) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3550⟩⟩,⟨⟨⟨Z159,Z3859,Z159,Z159⟩,⟨(R (R u86 Z1146 86) u94 94),Z5003,(R (R u86 Z1146 86) u94 94),(R (R u86 Z1146 86) u94 94)⟩,⟨Z2053,(R (R Z5785 u56 56) u120 120),Z2053,Z2053⟩,⟨Z2916,(R (R Z7747 u64 64) u95 95),Z2916,Z2916⟩⟩,⟨⟨(R Z375 u16 16),Z4231,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1358 u94 94),(R Z5139 u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6220,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,(R u109 Z3145 109)⟩,⟨⟨Z597,Z4688,Z597,Z597⟩,⟨(R (R Z1675 u94 94) u95 95),(R (R Z5299 u56 56) u120 120),(R (R Z1675 u94 94) u95 95),(R (R Z1675 u94 94) u95 95)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6824,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3388⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4855 u56 56) u72 72) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1885,Z5618,Z1885,Z1885⟩,⟨(R u113 Z2603 113),(R (R Z7354 u16 16) u95 95),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3680,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z992,(R (R (R Z4890 u56 56) u72 72) u120 120),Z992,Z992⟩,⟨Z1953,(R (R Z5649 u56 56) u120 120),Z1953,Z1953⟩,⟨(R u49 Z2686 49),(R (R Z7425 u30 30) u94 94),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u65 Z225 65),(R Z3976 u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1222 u22 22) u23 23),Z5034,(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5833 u56 56) u120 120),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2965⟩,⟨⟨Z475,Z4448,Z475,Z475⟩,⟨(R u60 Z1429 60),(R Z5178 u78 78),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2308 45),Z6428,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R Z3210 u94 94)⟩,⟨⟨(R u45 Z628 45),(R Z4740 u72 72),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1775,(R Z5368 u84 84),Z1775,Z1775⟩,⟨(R u49 Z2496 49),(R (R (R Z7001 u30 30) u94 94) u95 95),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3758,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1008,(R Z4920 u78 78),Z1008,Z1008⟩,⟨Z1988,Z5738,Z1988,Z1988⟩,⟨(R (R Z2756 u22 22) u56 56),(R (R (R Z7538 u30 30) u64 64) u94 94),(R (R Z2756 u22 22) u56 56),(R (R Z2756 u22 22) u56 56)⟩⟩,⟨⟨(R Z271 u22 22),(R Z4048 u72 72),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1305,(R Z5060 u78 78),Z1305,Z1305⟩,⟨Z2206,(R (R Z5865 u56 56) u120 120),Z2206,Z2206⟩,(R u60 (R u43 Z3007 43) 60)⟩,⟨⟨(R Z508 u78 78),Z4545,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1492,(R Z5207 u84 84),Z1492,Z1492⟩,⟨(R u109 Z2327 109),(R (R Z6584 u30 30) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3293⟩,⟨⟨(R Z746 u16 16),(R (R Z4767 u72 72) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1830 107),(R (R (R Z5399 u56 56) u84 84) u120 120),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2521 113),(R Z7176 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3811,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u86 Z1125 86),(R (R (R Z4948 u56 56) u84 84) u120 120),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2028,Z5768,Z2028,Z2028⟩,⟨(R (R Z2811 u23 23) u56 56),(R (R (R Z7659 u30 30) u64 64) u94 94),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4140 u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1336,(R (R (R (R Z5084 u56 56) u78 78) u84 84) u120 120),Z1336,Z1336⟩,⟨(R u107 Z2233 107),Z6077,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u107 Z556 107),(R (R Z4608 u56 56) u120 120),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R Z5273 u56 56) u120 120),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u109 Z2360 109),Z6762,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3327⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R (R Z4797 u72 72) u84 84),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1869,Z5603,Z1869,Z1869⟩,⟨(R u113 Z2553 113),(R Z7295 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3564⟩⟩,⟨⟨⟨Z165,Z3863,Z165,Z165⟩,⟨(R u87 Z1178 87),Z5007,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2060,(R (R Z5798 u56 56) u120 120),Z2060,Z2060⟩,⟨(R u113 Z2937 113),(R (R (R (R Z7775 u30 30) u64 64) u94 94) u95 95),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z406,Z4251,Z406,Z406⟩,⟨(R u91 Z1390 91),(R (R (R Z5144 u56 56) u78 78) u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u43 Z2249 43),(R Z6280 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3158⟩,⟨⟨Z604,Z4701,Z604,Z604⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5305,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6850 u30 30) u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3394⟩,⟨⟨(R Z906 u22 22),(R Z4860 u72 72),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1889,Z5624,Z1889,Z1889⟩,⟨(R u113 Z2614 113),(R (R (R Z7365 u16 16) u30 30) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3639,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z929,(R Z4867 u72 72),Z929,Z929⟩,⟨Z1913,Z5633,Z1913,Z1913⟩,⟨(R u60 Z2636 60),(R (R (R Z7376 u16 16) u64 64) u95 95),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3874,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u87 Z1187 87),Z5015,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2077,Z5810,Z2077,Z2077⟩,⟨(R u60 Z2950 60),(R (R (R Z7790 u30 30) u64 64) u94 94),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4296 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R u91 Z1408 91) u95 95),(R Z5152 u78 78),(R (R u91 Z1408 91) u95 95),(R (R u91 Z1408 91) u95 95)⟩,⟨(R u107 Z2270 107),Z6312,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z611,(R (R Z4713 u56 56) u120 120),Z611,Z611⟩,⟨Z1731,(R Z5341 u84 84),Z1731,Z1731⟩,⟨Z2479,(R Z6877 u64 64),Z2479,Z2479⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3707,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z997,(R (R (R Z4900 u56 56) u72 72) u120 120),Z997,Z997⟩,⟨Z1964,(R (R Z5713 u56 56) u120 120),Z1964,Z1964⟩,⟨(R u49 Z2700 49),Z7448,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4020 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 (R u86 Z1229 86) 87),Z5042,(R u87 (R u86 Z1229 86) 87),(R u87 (R u86 Z1229 86) 87)⟩,⟨Z2155,(R (R Z5843 u56 56) u120 120),Z2155,Z2155⟩,Z2990⟩,⟨⟨Z483,(R (R Z4455 u56 56) u120 120),Z483,Z483⟩,⟨(R u91 Z1440 91),(R Z5186 u78 78),(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u109 Z2313 109),Z6456,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u109 Z659 109),(R Z4750 u72 72),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1781,(R (R (R Z5378 u56 56) u84 84) u120 120),Z1781,Z1781⟩,⟨(R u113 Z2508 113),(R Z7026 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1065 u22 22) u23 23),Z4929,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1994,Z5746,Z1994,Z1994⟩,⟨(R u86 Z2770 86),(R (R Z7603 u30 30) u94 94),(R u86 Z2770 86),(R u86 Z2770 86)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4072,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1315,(R Z5068 u78 78),Z1315,Z1315⟩,⟨(R u43 Z2218 43),Z5980,(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u107 (R u91 Z3044 91) 107)⟩,⟨⟨(R u43 Z516 43),Z4570,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1517 u94 94),Z5242,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2332 45),(R (R (R Z6598 u30 30) u64 64) u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R (R Z3312 u120 120) u124 124)⟩,⟨⟨Z755,(R Z4775 u72 72),Z755,Z755⟩,⟨Z1850,(R Z5406 u84 84),Z1850,Z1850⟩,⟨(R u49 Z2526 49),(R (R Z7187 u16 16) u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3821,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u86 Z1134 86),Z4984,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z2044,(R (R Z5775 u56 56) u120 120),Z2044,Z2044⟩,⟨Z2830,(R (R Z7734 u30 30) u94 94),Z2830,Z2830⟩⟩,⟨⟨Z359,(R Z4172 u78 78),Z359,Z359⟩,⟨Z1347,(R Z5119 u78 78),Z1347,Z1347⟩,⟨(R u107 Z2238 107),(R (R Z6136 u30 30) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u45 Z3119 45)⟩,⟨⟨Z579,Z4644,Z579,Z579⟩,⟨Z1668,Z5284,Z1668,Z1668⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6778 u16 16) u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3357⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4833 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1877,Z5609,Z1877,Z1877⟩,⟨(R u113 Z2558 113),(R (R (R Z7323 u16 16) u30 30) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3654,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z959 u23 23),(R Z4875 u72 72),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u109 Z1930 109),(R (R Z5639 u56 56) u120 120),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z7390 u16 16),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z195 1),Z3879,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u87 Z1196 87) u95 95),Z5022,(R (R u87 Z1196 87) u95 95),(R (R u87 Z1196 87) u95 95)⟩,⟨(R Z2097 u72 72),(R (R Z5819 u56 56) u120 120),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u60 Z2957 60),(R (R Z7807 u64 64) u95 95),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z459,(R Z4312 u84 84),Z459,Z459⟩,⟨(R (R u91 Z1412 91) u95 95),(R Z5163 u78 78),(R (R u91 Z1412 91) u95 95),(R (R u91 Z1412 91) u95 95)⟩,⟨(R u107 Z2277 107),Z6356,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3195⟩,⟨⟨Z615,(R (R Z4718 u56 56) u120 120),Z615,Z615⟩,⟨Z1756,(R (R (R Z5348 u56 56) u84 84) u120 120),Z1756,Z1756⟩,⟨Z2483,(R Z6920 u16 16),Z2483,Z2483⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3715,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1001,(R Z4908 u78 78),Z1001,Z1001⟩,⟨Z1975,(R (R Z5721 u56 56) u120 120),Z1975,Z1975⟩,⟨(R u113 Z2714 113),(R (R Z7467 u64 64) u95 95),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z249,(R (R (R Z4035 u56 56) u72 72) u120 120),Z249,Z249⟩,⟨(R u91 Z1281 91),(R (R Z5047 u56 56) u120 120),(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨Z2178,(R (R Z5853 u56 56) u120 120),Z2178,Z2178⟩,(R Z2994 u124 124)⟩,⟨⟨Z495,Z4520,Z495,Z495⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5195 u84 84),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2319 109),(R (R Z6536 u30 30) u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3242⟩,⟨⟨(R Z665 u78 78),(R (R Z4757 u72 72) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u43 Z1792 43),(R Z5385 u84 84),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2513 113),(R (R Z7128 u30 30) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3773,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 (R u86 Z1072 86) 87),Z4935,(R u87 (R u86 Z1072 86) 87),(R u87 (R u86 Z1072 86) 87)⟩,⟨Z2008,Z5753,Z2008,Z2008⟩,⟨(R u86 Z2780 86),(R (R Z7643 u30 30) u94 94),(R u86 Z2780 86),(R u86 Z2780 86)⟩⟩,⟨⟨Z318,Z4092,Z318,Z318⟩,⟨Z1322,(R (R Z5075 u78 78) u84 84),Z1322,Z1322⟩,⟨(R u43 Z2223 43),Z6008,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u60 Z3068 60)⟩,⟨⟨(R u43 Z530 43),(R (R Z4574 u56 56) u120 120),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1582,Z5260,Z1582,Z1582⟩,⟨(R u45 Z2336 45),Z6676,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨(R Z775 u95 95),(R Z4782 u72 72),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1859,(R (R (R Z5413 u56 56) u84 84) u120 120),Z1859,Z1859⟩,⟨(R u49 Z2530 49),(R (R Z7248 u30 30) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3545⟩⟩,⟨⟨⟨Z139,Z3833,Z139,Z139⟩,⟨(R (R u86 Z1143 86) u94 94),Z4989,(R (R u86 Z1143 86) u94 94),(R (R u86 Z1143 86) u94 94)⟩,⟨Z2049,Z5781,Z2049,Z2049⟩,⟨(R Z2834 u120 120),(R (R Z7739 u30 30) u94 94),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z366,(R Z4188 u78 78),Z366,Z366⟩,⟨(R Z1354 u94 94),(R Z5125 u78 78),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2242,Z6184,Z2242,Z2242⟩,(R u109 Z3139 109)⟩,⟨⟨(R Z590 u16 16),(R (R Z4678 u56 56) u120 120),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1672 u94 94) u95 95),(R (R Z5294 u56 56) u120 120),(R (R Z1672 u94 94) u95 95),(R (R Z1672 u94 94) u95 95)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6794,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3375⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4849 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1882,(R (R Z5613 u56 56) u120 120),Z1882,Z1882⟩,⟨(R u49 Z2587 49),(R Z7338 u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3671,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z982 91),(R (R (R Z4885 u56 56) u72 72) u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1946,Z5645,Z1946,Z1946⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z7405,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z211 1),Z3883,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R u87 Z1200 87) u95 95),Z5028,(R (R u87 Z1200 87) u95 95),(R (R u87 Z1200 87) u95 95)⟩,⟨(R (R Z2101 u72 72) u120 120),(R (R Z5828 u56 56) u120 120),(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,⟨(R u60 Z2961 60),(R Z7841 u64 64),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z470,Z4440,Z470,Z470⟩,⟨(R u60 Z1426 60),(R (R (R Z5174 u56 56) u78 78) u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2301 45),Z6388,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3207 u94 94)⟩,⟨⟨(R u45 Z622 45),(R Z4734 u72 72),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1771,(R Z5364 u84 84),Z1771,Z1771⟩,⟨(R u49 Z2491 49),(R (R Z6931 u16 16) u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3739,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1005,(R Z4916 u78 78),Z1005,Z1005⟩,⟨Z1984,Z5733,Z1984,Z1984⟩,⟨(R u113 Z2726 113),(R (R Z7503 u30 30) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4043 u72 72),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u91 Z1292 91),(R (R Z5053 u56 56) u120 120),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨Z2203,(R (R Z5859 u56 56) u120 120),Z2203,Z2203⟩,Z2999⟩,⟨⟨Z505,(R (R Z4538 u56 56) u120 120),Z505,Z505⟩,⟨(R Z1489 u30 30),(R Z5203 u84 84),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2324 109),(R (R Z6573 u30 30) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3261 u95 95)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4763 u72 72) u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u107 Z1819 107),(R (R (R Z5393 u56 56) u84 84) u120 120),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2517 113),(R (R (R Z7144 u30 30) u64 64) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3795,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1083 87),(R Z4944 u84 84),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2020,Z5763,Z2020,Z2020⟩,⟨Z2804,(R (R Z7654 u30 30) u94 94),Z2804,Z2804⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z4108 u56 56) u120 120),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1330 u30 30),(R (R Z5081 u78 78) u84 84),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u107 Z2228 107),Z6048,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z4584,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨Z1625,Z5268,Z1625,Z1625⟩,⟨(R u109 Z2356 109),Z6725,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3322⟩,⟨⟨Z813,(R (R Z4793 u72 72) u84 84),Z813,Z813⟩,⟨Z1864,Z5600,Z1864,Z1864⟩,⟨(R u113 Z2550 113),(R (R Z7263 u30 30) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3553⟩⟩,⟨⟨⟨Z160,Z3860,Z160,Z160⟩,⟨(R (R u86 Z1147 86) u94 94),Z5004,(R (R u86 Z1147 86) u94 94),(R (R u86 Z1147 86) u94 94)⟩,⟨Z2054,Z5788,Z2054,Z2054⟩,⟨(R u113 Z2921 113),Z7761,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4238 u56 56) u120 120),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1359 u94 94),(R Z5141 u78 78),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u43 Z2246 43),(R (R (R Z6257 u16 16) u30 30) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u109 Z3147 109)⟩,⟨⟨Z599,Z4692,Z599,Z599⟩,⟨(R Z1676 u95 95),Z5301,(R Z1676 u95 95),(R Z1676 u95 95)⟩,⟨Z2435,(R (R Z6839 u30 30) u94 94),Z2435,Z2435⟩,Z3390⟩,⟨⟨Z883,(R Z4857 u72 72),Z883,Z883⟩,⟨Z1886,Z5620,Z1886,Z1886⟩,⟨(R u113 Z2604 113),(R Z7357 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3682,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z993,(R (R (R Z4894 u56 56) u72 72) u120 120),Z993,Z993⟩,⟨Z1955,Z5652,Z1955,Z1955⟩,⟨(R u49 Z2687 49),Z7429,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z3979 u72 72) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R Z1223 u22 22) u23 23) u56 56),Z5035,(R (R (R Z1223 u22 22) u23 23) u56 56),(R (R (R Z1223 u22 22) u23 23) u56 56)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5834 u56 56) u120 120),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2978⟩,⟨⟨Z476,Z4449,Z476,Z476⟩,⟨(R u60 Z1431 60),(R (R (R Z5179 u56 56) u78 78) u120 120),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2309 45),Z6432,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3211⟩,⟨⟨(R u45 Z631 45),(R Z4741 u72 72),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1777,(R (R (R Z5369 u56 56) u84 84) u120 120),Z1777,Z1777⟩,⟨(R u49 Z2499 49),(R (R Z7003 u30 30) u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3759,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1009,(R Z4921 u84 84),Z1009,Z1009⟩,⟨Z1990,(R (R Z5739 u56 56) u120 120),Z1990,Z1990⟩,⟨(R (R Z2757 u22 22) u56 56),Z7552,(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4052 u78 78),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1307,(R Z5062 u78 78),Z1307,Z1307⟩,⟨(R u43 Z2212 43),Z5868,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u43 Z3011 43)⟩,⟨⟨Z509,Z4547,Z509,Z509⟩,⟨(R (R Z1513 u94 94) u95 95),Z5236,(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R u109 Z2328 109),(R (R Z6588 u30 30) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3294⟩,⟨⟨(R Z747 u16 16),(R (R Z4768 u72 72) u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1833,(R Z5401 u84 84),Z1833,Z1833⟩,⟨Z2522,(R (R (R Z7179 u16 16) u30 30) u94 94),Z2522,Z2522⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3813,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1127 86),(R Z4950 u84 84),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2032,Z5769,Z2032,Z2032⟩,⟨(R Z2813 u23 23),Z7680,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R Z348 u72 72),(R Z4148 u78 78),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1337,(R (R Z5086 u78 78) u84 84),Z1337,Z1337⟩,⟨(R u107 Z2234 107),Z6084,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u45 Z3111 45)⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4626,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5275,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2361 109),(R Z6767 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3328⟩,⟨⟨(R Z826 u78 78),(R (R Z4798 u72 72) u84 84),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1870,(R (R Z5604 u56 56) u120 120),Z1870,Z1870⟩,⟨(R u113 Z2554 113),(R Z7297 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3566⟩⟩,⟨⟨⟨Z176,Z3864,Z176,Z176⟩,⟨(R u87 Z1180 87),(R (R Z5008 u56 56) u120 120),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2062,(R (R Z5803 u56 56) u120 120),Z2062,Z2062⟩,⟨Z2942,(R (R (R Z7781 u30 30) u64 64) u94 94),Z2942,Z2942⟩⟩,⟨⟨(R u1 Z408 1),(R Z4261 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u91 Z1394 91),(R Z5146 u78 78),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6286 u16 16),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3163⟩,⟨⟨Z605,Z4703,Z605,Z605⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5306,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6851 u30 30) u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3395⟩,⟨⟨(R Z908 u22 22),(R Z4861 u72 72),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1890,Z5627,Z1890,Z1890⟩,⟨(R u113 Z2616 113),(R (R (R Z7366 u16 16) u30 30) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3618⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34472 ok34472)
