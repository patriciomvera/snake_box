import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s32997 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293455) (lf 9445534703238575964208) (lf 57349)) (node (lf 94569275629700) (lf 819734305072136208) (lf 94569275629700) (lf 94569275629700)) (node (lf 66524816023593) (lf 7084369475098456277038) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827033) (lf 8560027915313891016712) (lf 1827033) (lf 1827033))) (node (node (lf 84122371432583) (lf 3227973) (lf 1062950674377441336) (lf 84122371432583)) (node (lf 128104447385737) (lf 837753097467363352) (lf 128104447385737) (lf 128104447385737)) (node (lf 105015911309471) (lf 12214435894) (lf 105015911309471) (lf 105015911309471)) (node (lf 140752589668560) (lf 6051198666989325418510) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 7600842271574581174410) (lf 3342721) (lf 8707908152260916215888) (lf 7600842271574581174410)) (node (lf 105015240155307) (lf 95668115193886) (lf 105015240155307) (lf 105015240155307)) (node (lf 40136939708425) (lf 950356287525617672) (lf 40136939708425) (lf 40136939708425)) (node (lf 1049465172316979368) (lf 747687702123823140) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 31337759285257) (lf 14227767363) (lf 31337759285257) (lf 31337759285257)) (node (lf 64325255864371) (lf 11274715176) (lf 64325255864371) (lf 64325255864371)) (node (lf 113813078204559) (lf 116010288382000) (lf 113813078204559) (lf 113813078204559)) (node (lf 9224480056519836713138) (lf 8560054953404329705510) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1204363) (lf 3260709) (lf 1098975073886765104) (lf 1204363)) (node (lf 100616656707719) (lf 8265042144118633463824) (lf 100616656707719) (lf 100616656707719)) (node (lf 34638710399027) (lf 864791188308672564) (lf 34638710399027) (lf 34638710399027)) (node (lf 5973385289) (lf 7674611221371986198536) (lf 5973385289) (lf 5973385289))) (node (node (lf 7379454317793767399558) (lf 3391829) (lf 8781713129760258621496) (lf 7379454317793767399558)) (node (lf 10994736874783047434250) (lf 7379535382582227583000) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 35738222010417) (lf 927843783054819386) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990891) (lf 8560117990604973473806) (lf 1990891) (lf 1990891))) (node (node (lf 11879456911) (lf 900803493189935128) (lf 11879456911) (lf 11879456911)) (node (lf 131404458746023) (lf 8264961087021922041886) (lf 131404458746023) (lf 131404458746023)) (node (lf 119311039013061) (lf 1004407180038225934) (lf 119311039013061) (lf 119311039013061)) (node (lf 16846250155) (lf 9445498667844487168036) (lf 16846250155) (lf 16846250155))) (node (node (lf 3959676955) (lf 83572547584016) (lf 3959676955) (lf 3959676955)) (node (lf 64324987297813) (lf 1008898681950797864) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510223439) (lf 950363986925699122) (lf 6510223439) (lf 6510223439)) (node (lf 70926621122665) (lf 936839987327369254) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 1351813) (lf 3326251) (lf 828760191998033970) (lf 1351813)) (node (lf 31339370061863) (lf 774706007527112728) (lf 31339370061863) (lf 31339370061863)) (node (lf 1126004372998078634) (lf 105561169854516) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 778333) (lf 828737102253850632) (lf 778333) (lf 778333))) (node (node (lf 1417361) (lf 3162467) (lf 1044949469739221052) (lf 1417361)) (node (lf 130304007577771) (lf 1008889885857775640) (lf 130304007577771) (lf 130304007577771)) (node (lf 140750441922736) (lf 113262583201856) (lf 140750441922736) (lf 140750441922736)) (node (lf 15638241477) (lf 8560027921910960783380) (lf 15638241477) (lf 15638241477))) (node (node (lf 12013756563) (lf 123158389948512) (lf 12013756563) (lf 12013756563)) (node (lf 4362477585) (lf 105563719991326) (lf 4362477585) (lf 4362477585)) (node (lf 1663051) (lf 950363985986175012) (lf 1663051) (lf 1663051)) (node (lf 131407344681134) (lf 9445534696641506197540) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 105014032031887) (lf 7084306408210998558736) (lf 105014032031887) (lf 105014032031887)) (node (lf 135802505339063) (lf 11543707700) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709085524113) (lf 1044957721847988286) (lf 123709085524113) (lf 123709085524113)) (node (lf 17249034477) (lf 9445525692740786323498) (lf 17249034477) (lf 17249034477)))) (node (node (node (lf 13355835527) (lf 3178813) (lf 8560145031993947045938) (lf 13355835527)) (node (lf 89464347826477860678582280) (lf 8264898033328603856920) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 35738356211743) (lf 15033172020) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510321741) (lf 1152996279987961864) (lf 6510321741) (lf 6510321741))) (node (node (lf 113809185431691) (lf 3506545) (lf 8560172060188781084734) (lf 113809185431691)) (node (lf 61026184060967) (lf 92369580261406) (lf 61026184060967) (lf 61026184060967)) (node (lf 1026937276696404162) (lf 1008922871206674508) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15638257831) (lf 9002839851673342902292) (lf 15638257831) (lf 15638257831))) (node (node (lf 2080579607) (lf 954870336271843392) (lf 2080579607) (lf 2080579607)) (node (lf 32439284441139) (lf 864785697729937448) (lf 32439284441139) (lf 32439284441139)) (node (lf 12249124504285802504266) (lf 950356289807319082) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 8657936433) (lf 1153011673150750756) (lf 8657936433) (lf 8657936433))) (node (node (lf 6510092305) (lf 7600842263873569800208) (lf 6510092305) (lf 6510092305)) (node (lf 35737953558581) (lf 123156845822028) (lf 35737953558581) (lf 35737953558581)) (node (lf 102762974726248130400632852) (lf 1153052361456877678) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3219847) (lf 8560145027595900534826) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155655) (lf 3358995) (lf 7674674293757002055728) (lf 155655)) (node (lf 125355869642884) (lf 837748700628860944) (lf 125355869642884) (lf 125355869642884)) (node (lf 94300641436780481776877608) (lf 7600923345159537033262) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1728711) (lf 6272640657369000624136) (lf 1728711) (lf 1728711))) (node (node (lf 110511187370119) (lf 3375433) (lf 7231979461982978293816) (lf 110511187370119)) (node (lf 128105521160329) (lf 954846689523826712) (lf 128105521160329) (lf 128105521160329)) (node (lf 864796144299327662) (lf 116560447045686) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 876647) (lf 747675607495917582) (lf 876647) (lf 876647))) (node (node (lf 1140973577) (lf 878297594512916496) (lf 9003083079038570184784) (lf 1140973577)) (node (lf 97318524477583) (lf 900806791724957726) (lf 97318524477583) (lf 97318524477583)) (node (lf 57729259970569) (lf 828737104602660872) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 8707610890496253411364) (lf 1925227) (lf 1925227))) (node (node (lf 101715094462613) (lf 1597560) (lf 101715094462613) (lf 101715094462613)) (node (lf 29140480991253) (lf 102265856147496) (lf 29140480991253) (lf 29140480991253)) (node (lf 8191291231262545068174) (lf 950367285326413872) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 66528305913909) (lf 8560081975002093977638) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 1089541) (lf 3211559) (lf 8781505959779352690736) (lf 1089541)) (node (lf 127005875364007) (lf 1008885487811264528) (lf 127005875364007) (lf 127005875364007)) (node (lf 67624059232307) (lf 1008906378532012084) (lf 67624059232307) (lf 67624059232307)) (node (lf 8120967257) (lf 792708305234821128) (lf 8120967257) (lf 8120967257))) (node (node (lf 1171595) (lf 3473751) (lf 9445831945212029468728) (lf 1171595)) (node (lf 96218878664843) (lf 837753101628162072) (lf 96218878664843) (lf 96218878664843)) (node (lf 70922862567473) (lf 12482871354) (lf 70922862567473) (lf 70922862567473)) (node (lf 1876069) (lf 1044913185855340558) (lf 1876069) (lf 1876069))) (node (node (lf 114910844559503) (lf 1008913529116033048) (lf 114910844559503) (lf 114910844559503)) (node (lf 8781505959783715651750) (lf 7379535385880762466334) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119310502109321) (lf 950352989795991572) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726061) (lf 7010555471708161441828) (lf 15906726061) (lf 15906726061))) (node (node (lf 1532059) (lf 6715326490739862650896) (lf 1532059) (lf 1532059)) (node (lf 31339772796967) (lf 1008898683561574440) (lf 31339772796967) (lf 31339772796967)) (node (lf 5436448841) (lf 1044957721445335096) (lf 5436448841) (lf 5436448841)) (node (lf 113643749955258445950943320) (lf 1098969576328626214) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 13221798021) (lf 3244337) (lf 8560118010396182773810) (lf 13221798021)) (node (lf 57728185999399) (lf 7084261376612771282968) (lf 57728185999399) (lf 57728185999399)) (node (lf 9224227823600260169882) (lf 13422362676) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584825608356753915930) (lf 8560117987306438590472) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 43431850270731) (lf 3178857) (lf 1153035862406725692) (lf 43431850270731)) (node (lf 11879686309) (lf 8265096191712208519192) (lf 11879686309) (lf 11879686309)) (node (lf 1614019) (lf 123158187999296) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 7231889370199221420052) (lf 15906676901) (lf 15906676901))) (node (node (lf 46732801155093) (lf 878307492130979886) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751783081) (lf 109961766567966) (lf 106114751783081) (lf 106114751783081)) (node (lf 15772278987) (lf 1153044111160246308) (lf 15772278987) (lf 15772278987)) (node (lf 7449976913) (lf 8560118002699601379364) (lf 7449976913) (lf 7449976913))) (node (node (lf 999903581552459918) (lf 756683910288834576) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 105015642841239) (lf 100067101835318) (lf 105015642841239) (lf 105015642841239)) (node (lf 1008921229322158224) (lf 1153044113307729988) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17181917420) (lf 8707664936990316838954) (lf 17181917420) (lf 17181917420)))) (node (node (node (lf 1122313) (lf 3309885) (lf 9445588747533616136242) (lf 1122313)) (node (lf 128104447402149) (lf 837764098891923480) (lf 128104447402149) (lf 128104447402149)) (node (lf 34638576082975) (lf 7822257256844736544822) (lf 34638576082975) (lf 34638576082975)) (node (lf 778271) (lf 8781505937789120135176) (lf 778271) (lf 778271))) (node (node (lf 113810124972175) (lf 3252619) (lf 9445669818923978719294) (lf 113810124972175)) (node (lf 34637770743847) (lf 864785697058848798) (lf 34637770743847) (lf 34637770743847)) (node (lf 1026937276495052932) (lf 983116) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15503777959) (lf 936830091722719252) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671562903) (lf 109964249628744) (lf 10671562903) (lf 10671562903)) (node (lf 92487031301390908245950482) (lf 7084333443002902364200) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 61028331806735) (lf 950363986388828202) (lf 61028331806735) (lf 61028331806735)) (node (lf 7047094321) (lf 8707718976887310499876) (lf 7047094321) (lf 7047094321))) (node (node (lf 303139) (lf 837748699420852240) (lf 303139) (lf 303139)) (node (lf 35737953558553) (lf 13825835086) (lf 35737953558553) (lf 35737953558553)) (node (lf 134704738771093) (lf 8781289765007005958152) (lf 134704738771093) (lf 134704738771093)) (node (lf 3350935) (lf 9003056036550084984874) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490073) (lf 9002839867066505691184) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 102264245534736) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 101717107875993) (lf 109962840309806) (lf 101717107875993) (lf 101717107875993)) (node (lf 2023647) (lf 7010510420318724866056) (lf 2023647) (lf 2023647))) (node (node (lf 92919001391241) (lf 3375437) (lf 8560226100085774745656) (lf 92919001391241)) (node (lf 8560118005452542083208) (lf 7084369463003828371480) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 860289795624386718) (lf 864793388137316410) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 106994141370981130044981282) (lf 8781442890692871716878) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5435957263) (lf 107212048007184) (lf 5435957263) (lf 5435957263)) (node (lf 131403519221903) (lf 1008893184392462366) (lf 131403519221903) (lf 131403519221903)) (node (lf 99135754527527676485877768) (lf 1004417075240370184) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7181262891) (lf 6567806592340562624548) (lf 7181262891) (lf 7181262891))) (node (node (lf 119309428007049) (lf 684626311687372816) (lf 119309428007049) (lf 119309428007049)) (node (lf 33538930286613) (lf 7822284270745919422504) (lf 33538930286613) (lf 33538930286613)) (node (lf 1712209) (lf 1062965522348212272) (lf 1712209) (lf 1712209)) (node (lf 16443662549) (lf 7674647266661679644710) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 2483200005) (lf 3326247) (lf 9445615768031868780592) (lf 2483200005)) (node (lf 1035923583082487942) (lf 113259361976336) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 105015911276715) (lf 900822184887795764) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120901657) (lf 8781442887394336833544) (lf 8120901657) (lf 8120901657))) (node (node (lf 11476787339) (lf 3473755) (lf 1071961172301299772) (lf 11476787339)) (node (lf 102816082649227) (lf 8265006119719660945432) (lf 102816082649227) (lf 102816082649227)) (node (lf 96718788228421268288241712) (lf 1008908579166224442) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7047258149) (lf 8781505941087655018510) (lf 7047258149) (lf 7047258149))) (node (node (lf 114910844559497) (lf 878307491057238046) (lf 114910844559497) (lf 114910844559497)) (node (lf 8781505959233624260750) (lf 837756400163045406) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128107132035209) (lf 1004393987374891044) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449960527) (lf 6789203550022498926628) (lf 7449960527) (lf 7449960527))) (node (node (lf 12550627475) (lf 711647911062257680) (lf 12550627475) (lf 12550627475)) (node (lf 93696104730989123407855654) (lf 837765199745728558) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5436448785) (lf 129756532932668) (lf 5436448785) (lf 5436448785)) (node (lf 113643749955258445145505848) (lf 8560226090190170095654) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 2617368583) (lf 3391797) (lf 855781789896507442) (lf 2617368583)) (node (lf 57727649128485) (lf 7822131139562495524888) (lf 57727649128485) (lf 57727649128485)) (node (lf 173727132655674) (lf 622644) (lf 173727132655674) (lf 173727132655674)) (node (lf 1728715) (lf 9445561702846107680776) (lf 1728715) (lf 1728715))) (node (node (lf 43433863553039) (lf 3178861) (lf 1153049056546455612) (lf 43433863553039)) (node (lf 1062946280693907620) (lf 123155503644696) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 46734412161093) (lf 109959216463944) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 8560081965106489327636) (lf 1892455) (lf 1892455))) (node (node (lf 10268876947) (lf 109964249595956) (lf 10268876947) (lf 10268876947)) (node (lf 97318390276241) (lf 8265096195010743402526) (lf 97318390276241) (lf 97318390276241)) (node (lf 44535388921925) (lf 1004403883113906214) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449944113) (lf 9445561718239270469668) (lf 7449944113) (lf 7449944113))) (node (node (lf 4362330137) (lf 927836090902626320) (lf 4362330137) (lf 4362330137)) (node (lf 135802505322663) (lf 12483657786) (lf 135802505322663) (lf 135802505322663)) (node (lf 1745107) (lf 1153044114113036368) (lf 1745107) (lf 1745107)) (node (lf 8658034785) (lf 855777391849996330) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 40134926016521) (lf 3277119) (lf 9003056040948131495986) (lf 40134926016521)) (node (lf 101716168335497) (lf 954857689203769368) (lf 101716168335497) (lf 101716168335497)) (node (lf 11732417495893667069982) (lf 864791192066850870) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1843297) (lf 9445615746041636225032) (lf 1843297) (lf 1843297))) (node (node (lf 113811198697611) (lf 3449251) (lf 9445777905315035807806) (lf 113811198697611)) (node (lf 61027123585067) (lf 954857689606422558) (lf 61027123585067) (lf 61027123585067)) (node (lf 13893181639) (lf 1008922872817385556) (lf 13893181639) (lf 13893181639)) (node (lf 8121032745) (lf 1153002877057728532) (lf 8121032745) (lf 8121032745))) (node (node (lf 12282159251) (lf 113262784528460) (lf 12282159251) (lf 12282159251)) (node (lf 102266796662930) (lf 819747494782468136) (lf 102266796662930) (lf 102266796662930)) (node (lf 100949364644900102929432590) (lf 1062965521945559082) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577380158383141290032) (lf 9002947946860493013028) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 1351717) (lf 954842291477315600) (lf 1351717) (lf 1351717)) (node (lf 66524279136281) (lf 15033794656) (lf 66524279136281) (lf 66524279136281)) (node (lf 1098997070630109332) (lf 6125057697579801018376) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3178761) (lf 9445831937515448074282) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597573) (lf 3293473) (lf 936845484885508144) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 864770301345923088) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 101717040758936) (lf 116559910174766) (lf 101717040758936) (lf 101717040758936)) (node (lf 2023575) (lf 9445480638052814864392) (lf 2023575) (lf 2023575))) (node (node (lf 6198790635083801870468) (lf 3440975) (lf 8707908139066776682552) (lf 6198790635083801870468)) (node (lf 58827831894059) (lf 8264961083723387158552) (lf 58827831894059) (lf 58827831894059)) (node (lf 4362592317) (lf 105565599039546) (lf 4362592317) (lf 4362592317)) (node (lf 1876163) (lf 7674647253467540111374) (lf 1876163) (lf 1876163))) (node (node (lf 44533509398537) (lf 107212048367632) (lf 44533509398537) (lf 44533509398537)) (node (lf 105015105904783) (lf 7084369466302363254814) (lf 105015105904783) (lf 105015105904783)) (node (lf 110514274869385) (lf 1004393985898496014) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726059) (lf 7674611236765148987428) (lf 15906726059) (lf 15906726059))) (node (node (lf 7969822186296669536392) (lf 684626313297985552) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 64325255864341) (lf 900812289551695912) (lf 64325255864341) (lf 64325255864341)) (node (lf 44535523155985) (lf 1153044111965552688) (lf 44535523155985) (lf 44535523155985)) (node (lf 8121147447) (lf 7674674288259443916838) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 10000343173) (lf 3195179) (lf 9003056039848619868208) (lf 10000343173)) (node (lf 26940786663461) (lf 1008885489422041104) (lf 26940786663461) (lf 26940786663461)) (node (lf 138001528610987) (lf 105558217064500) (lf 138001528610987) (lf 138001528610987)) (node (lf 15101272265) (lf 7010564463514253410312) (lf 15101272265) (lf 15101272265))) (node (node (lf 11611021451) (lf 3440993) (lf 1044942872669356092) (lf 11611021451)) (node (lf 1053937981860438154) (lf 7822320290746845429784) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 141300197695665) (lf 109964048269376) (lf 141300197695665) (lf 141300197695665)) (node (lf 7852564517) (lf 6789140490831622602772) (lf 7852564517) (lf 7852564517))) (node (node (lf 82814444134824463330082835) (lf 13087522846) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4362477615) (lf 7600923336363444011038) (lf 4362477615) (lf 4362477615)) (node (lf 8560226109437932765320) (lf 950357388916310052) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 131407143362735) (lf 7674647265562168016932) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 1302559) (lf 86871082516496) (lf 1302559) (lf 1302559)) (node (lf 101717107957911) (lf 102266124582964) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510223377) (lf 140751649374268) (lf 6510223377) (lf 6510223377)) (node (lf 2056379) (lf 9003074048749571244070) (lf 2056379) (lf 2056379)))) (node (node (node (lf 11208302727) (lf 3522871) (lf 1062947375842558002) (lf 11208302727)) (node (lf 31339370061833) (lf 756688303771942936) (lf 31339370061833) (lf 31339370061833)) (node (lf 35738356244535) (lf 1008922871206674484) (lf 35738356244535) (lf 35738356244535)) (node (lf 1663131) (lf 1044909887320457224) (lf 1663131) (lf 1663131))) (node (node (lf 81604190059559036492267526) (lf 3408241) (lf 1099009158747635772) (lf 81604190059559036492267526)) (node (lf 26941189349391) (lf 7379454321087469649950) (lf 26941189349391) (lf 26941189349391)) (node (lf 97926681115941660810297348) (lf 123158724870216) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927719) (lf 7674647256766074994708) (lf 7449927719) (lf 7449927719))) (node (node (lf 117108257235077) (lf 954870335600754742) (lf 117108257235077) (lf 117108257235077)) (node (lf 797232803100295312) (lf 123155906297886) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 59929625468997) (lf 1004417077253636134) (lf 59929625468997) (lf 59929625468997)) (node (lf 8657936489) (lf 1044925280483246116) (lf 8657936489) (lf 8657936489))) (node (node (lf 6510092319) (lf 783705503489703952) (lf 6510092319) (lf 6510092319)) (node (lf 9076626847213796245654) (lf 109962706485320) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1744981) (lf 1153049056546455635) (lf 1744981) (lf 1744981)) (node (lf 1729453183464112192) (lf 1062942977796046890) (lf 1729453183464112192) (lf 1729453183464112192)))) (node (node (node (lf 79791760605864921497911300) (lf 3522881) (lf 9445831941913494585394) (lf 79791760605864921497911300)) (node (lf 97318121808009) (lf 7600842268271616311320) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115691372719) (lf 900819989085880374) (lf 106115691372719) (lf 106115691372719)) (node (lf 106390194929471084095537232) (lf 9002947931467330224136) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 113811198828687) (lf 3187075) (lf 9445804926912800079934) (lf 113811198828687)) (node (lf 61026049777679) (lf 6715398556030482104350) (lf 61026049777679) (lf 61026049777679)) (node (lf 13893165191) (lf 950349690455752712) (lf 13893165191) (lf 13893165191)) (node (lf 128108608430249) (lf 9445777882225291624468) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 6715326495144419672198) (lf 1597516) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1089973376620322962) (lf 92364077432872) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 131405666967751) (lf 1153044111562899498) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846332147) (lf 9003074047650059616292) (lf 16846332147) (lf 16846332147))) (node (node (lf 88255274414891845003001860) (lf 7379517363785671557136) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 31339638497305) (lf 864786790262145070) (lf 31339638497305) (lf 31339638497305)) (node (lf 974919) (lf 6789140484234552836104) (lf 974919) (lf 974919)) (node (lf 3326217) (lf 7231925414389403238448) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 90117) (lf 3408145) (lf 828759092486406192) (lf 90117)) (node (lf 125355869667493) (lf 100065222246416) (lf 125355869667493) (lf 125355869667493)) (node (lf 66524816023577) (lf 100067235512366) (lf 66524816023577) (lf 66524816023577)) (node (lf 1777863) (lf 8781388844198808289288) (lf 1777863) (lf 1777863))) (node (node (lf 92918464454791) (lf 3293509) (lf 1071957873766400056) (lf 92918464454791)) (node (lf 101716705222793) (lf 864774695634239512) (lf 101716705222793) (lf 101716705222793)) (node (lf 105015911243935) (lf 113261912113206) (lf 105015911243935) (lf 105015911243935)) (node (lf 1153045214564909264) (lf 6567779558648170446862) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 7600842271574581174406) (lf 878285499884830736) (lf 8781695128555888640080) (lf 7600842271574581174406)) (node (lf 97318524510351) (lf 819741997224329246) (lf 97318524510351) (lf 97318524510351)) (node (lf 57729259986953) (lf 1004399483054063624) (lf 57729259986953) (lf 57729259986953)) (node (lf 1049465172316979368) (lf 7010510435711887654948) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3825410057) (lf 14228676692) (lf 3825410057) (lf 3825410057)) (node (lf 33538661834789) (lf 100066832859176) (lf 33538661834789) (lf 33538661834789)) (node (lf 131405532717199) (lf 122607358148656) (lf 131405532717199) (lf 131405532717199)) (node (lf 2007157) (lf 6567833615037838524454) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1597579) (lf 3309861) (lf 1153018270220517424) (lf 1597579)) (node (lf 127005875314855) (lf 900799098364952592) (lf 127005875314855) (lf 127005875314855)) (node (lf 34638710399019) (lf 900819985864507444) (lf 34638710399019) (lf 34638710399019)) (node (lf 8120901717) (lf 8560054936911655288840) (lf 8120901717) (lf 8120901717))) (node (node (lf 7379454317793767399556) (lf 3473749) (lf 9003074058645175894072) (lf 7379454317793767399556)) (node (lf 10994736881380117200906) (lf 837753098675372056) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 4362575929) (lf 954865381221695546) (lf 4362575929) (lf 4362575929)) (node (lf 1925315) (lf 9002839848374808018958) (lf 1925315) (lf 1925315))) (node (node (lf 14026940559) (lf 900803493190197272) (lf 14026940559) (lf 14026940559)) (node (lf 131403384938639) (lf 819742001653530654) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107132035269) (lf 1071979316391034894) (lf 128107132035269) (lf 128107132035269)) (node (lf 15772246187) (lf 6567833613938326896676) (lf 15772246187) (lf 15772246187))) (node (node (lf 1302683) (lf 6198817656675055681552) (lf 1302683) (lf 1302683)) (node (lf 93091568007182266614972436) (lf 11274911784) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 53331750412305) (lf 1153019369732333618) (lf 53331750412305) (lf 53331750412305)) (node (lf 70926621122617) (lf 1044926379994873894) (lf 70926621122617) (lf 70926621122617)))) (node (node (node (lf 1613957) (lf 3522863) (lf 7010591508201761865778) (lf 1613957)) (node (lf 26940786663433) (lf 6420178589958019465240) (lf 26940786663433) (lf 26940786663433)) (node (lf 1126004372998078618) (lf 12885426228) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 761931) (lf 7010591485112017682440) (lf 761931) (lf 761931))) (node (node (lf 1417349) (lf 3228003) (lf 1062963868517138492) (lf 1417349)) (node (lf 11611234469) (lf 83570937397272) (lf 11611234469) (lf 11611234469)) (node (lf 140750441873584) (lf 954868682172563520) (lf 140750441873584) (lf 140750441873584)) (node (lf 15638241445) (lf 9002749779680795328532) (lf 15638241445) (lf 15638241445))) (node (node (lf 7748434236364146507923) (lf 13087637624) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11215908654132681310224) (lf 900806791993557022) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 5302231115) (lf 1004407181514620964) (lf 5302231115) (lf 5302231115)) (node (lf 131407076245678) (lf 828752495416639524) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 105014031999119) (lf 7379454313390888255504) (lf 105014031999119) (lf 105014031999119)) (node (lf 101717107859607) (lf 1409076) (lf 101717107859607) (lf 101717107859607)) (node (lf 123159329751240) (lf 1062965523287736382) (lf 123159329751240) (lf 123159329751240)) (node (lf 16846332141) (lf 6789203553321033809962) (lf 16846332141) (lf 16846332141)))) (node (node (node (lf 11208417415) (lf 3195197) (lf 8707718984583891894322) (lf 11208417415)) (node (lf 97318121824421) (lf 756688308335345688) (lf 97318121824421) (lf 97318121824421)) (node (lf 35738356146207) (lf 983092) (lf 35738356146207) (lf 35738356146207)) (node (lf 6241820749) (lf 7674701293364533772296) (lf 6241820749) (lf 6241820749))) (node (node (lf 87420906365063) (lf 3195253) (lf 8707746012778725933118) (lf 87420906365063)) (node (lf 34637904994319) (lf 783720903766032414) (lf 34637904994319) (lf 34637904994319)) (node (lf 954873085387358340) (lf 14227767372) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16577847527) (lf 9445561709443177447444) (lf 16577847527) (lf 16577847527))) (node (node (lf 3691192343) (lf 1008913531800387648) (lf 3691192343) (lf 3691192343)) (node (lf 63225610018867) (lf 94569275260968) (lf 63225610018867) (lf 63225610018867)) (node (lf 12249124504285601153092) (lf 950357389318963242) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7315529777) (lf 7231979450987862016036) (lf 7315529777) (lf 7315529777))) (node (node (lf 1297089473536049176) (lf 8264925050528321617936) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 31339772813353) (lf 11543707724) (lf 31339772813353) (lf 31339772813353)) (node (lf 102762974708232082422267924) (lf 6789041405042750504968) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3252619) (lf 8707718980185845383210) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548871) (lf 3277077) (lf 8560118009296671146032) (lf 548871)) (node (lf 1368103) (lf 7822257235954015617040) (lf 1368103) (lf 1368103)) (node (lf 94300641436780481642561560) (lf 8265006131814288850990) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 2023635) (lf 6494001586253917896712) (lf 2023635) (lf 2023635))) (node (node (lf 110512261111943) (lf 3408201) (lf 7674701319752812838968) (lf 110512261111943)) (node (lf 6789194545579406164104) (lf 1008889885857579032) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 864796144299327646) (lf 1008906380142968886) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 942183) (lf 765690006005432334) (lf 942183) (lf 942183))) (node (node (lf 26939175854089) (lf 107212047810576) (lf 9445804936808404729936) (lf 26939175854089)) (node (lf 131403519221927) (lf 86866519293982) (lf 131403519221927) (lf 131403519221927)) (node (lf 57729796874249) (lf 1004403881100640264) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449976939) (lf 8781397866791225835556) (lf 7449976939) (lf 7449976939))) (node (node (lf 101715094462601) (lf 5829855753602429288464) (lf 101715094462601) (lf 101715094462601)) (node (lf 64324987412517) (lf 7379562412976084877352) (lf 64324987412517) (lf 64324987412517)) (node (lf 8781650092566125297806) (lf 1004410480854859824) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13724918087124272316468) (lf 6789203551122010554406) (lf 13724918087124272316468) (lf 13724918087124272316468)))) (node (node (node (lf 1409359877) (lf 3227943) (lf 9002866888664269963312) (lf 1409359877)) (node (lf 127005875298439) (lf 79172890886160) (lf 127005875298439) (lf 127005875298439)) (node (lf 33539064422427) (lf 100063611633716) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510288921) (lf 7010555456314998652936) (lf 6510288921) (lf 6510288921))) (node (node (lf 1269899) (lf 3490135) (lf 936853181466918972) (lf 1269899)) (node (lf 129204361732267) (lf 102264782405656) (lf 129204361732267) (lf 129204361732267)) (node (lf 8657575997) (lf 8265096210403906191418) (lf 8657575997) (lf 8657575997)) (node (lf 7315726437) (lf 1062927584633257998) (lf 7315726437) (lf 7315726437))) (node (node (lf 11879456905) (lf 107212585238552) (lf 11879456905) (lf 11879456905)) (node (lf 8781442908838841073806) (lf 837756397210255390) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128106595131529) (lf 950357387842568212) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676909) (lf 8560081973902582349860) (lf 15906676909) (lf 15906676909))) (node (node (lf 10671579283) (lf 6862900443329807499280) (lf 10671579283) (lf 10671579283)) (node (lf 34638441930791) (lf 123156577386536) (lf 34638441930791) (lf 34638441930791)) (node (lf 44535388905489) (lf 122608297689148) (lf 44535388905489) (lf 44535388905489)) (node (lf 113643749955258445950943288) (lf 1153012772662378534) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 1105927) (lf 3162419) (lf 8707691962986127622194) (lf 1105927)) (node (lf 57727112241161) (lf 7379409281792660979736) (lf 57727112241161) (lf 57727112241161)) (node (lf 35738222026805) (lf 113254932774964) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827019) (lf 8707691939896383438856) (lf 1827019) (lf 1827019))) (node (node (lf 17043571204103) (lf 3211625) (lf 1062977062656868412) (lf 17043571204103)) (node (lf 130304007577765) (lf 954846691940007960) (lf 130304007577765) (lf 130304007577765)) (node (lf 1630403) (lf 12885884992) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 6567833605142233874452) (lf 16443547845) (lf 16443547845))) (node (node (lf 10182836929063844724740) (lf 13087653934) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 97318524493969) (lf 86869472280606) (lf 97318524493969) (lf 97318524493969)) (node (lf 13893197963) (lf 950352991003951142) (lf 13893197963) (lf 13893197963)) (node (lf 7449976881) (lf 8707691955289546227748) (lf 7449976881) (lf 7449976881))) (node (node (lf 999903581552427150) (lf 92368640737296) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 135802505322675) (lf 12215222326) (lf 135802505322675) (lf 135802505322675)) (node (lf 123159329702032) (lf 1071972723750453328) (lf 123159329702032) (lf 123159329702032)) (node (lf 16779215084) (lf 7010591503803715354666) (lf 16779215084) (lf 16779215084)))) (node (node (node (lf 40134925950981) (lf 3162431) (lf 8781532982476628590642) (lf 40134925950981)) (node (lf 101716705222823) (lf 864785696656195608) (lf 101716705222823) (lf 101716705222823)) (node (lf 34638307647519) (lf 837769594302578742) (lf 34638307647519) (lf 34638307647519)) (node (lf 1843423) (lf 9002866866674037407752) (lf 1843423) (lf 1843423))) (node (node (lf 113811198713999) (lf 3375481) (lf 8707908142365311565886) (lf 113811198713999)) (node (lf 25841409253391) (lf 900814494077878302) (lf 25841409253391) (lf 25841409253391)) (node (lf 1630279) (lf 116562057658446) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 1044916484390223892) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10268893319) (lf 927851487487967304) (lf 10268893319) (lf 10268893319)) (node (lf 92487031319405306755432466) (lf 8264925063722461151272) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 100949364644900102929465414) (lf 950367284923760682) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8657707057) (lf 8781505953182282924068) (lf 8657707057) (lf 8657707057))) (node (node (lf 319523) (lf 864770297587728400) (lf 319523) (lf 319523)) (node (lf 66524816023607) (lf 1008922876307046484) (lf 66524816023607) (lf 66524816023607)) (node (lf 134704470204565) (lf 9445372551661757775880) (lf 134704470204565) (lf 134704470204565)) (node (lf 3482023) (lf 9445777894319919530026) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1106053) (lf 3522841) (lf 9445561724836340236336) (lf 1106053)) (node (lf 88859811120685952419553314) (lf 864770298393133072) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 106115288604825) (lf 1008901980485681198) (lf 106115288604825) (lf 106115288604825)) (node (lf 1826967) (lf 7674593206973476683784) (lf 1826967) (lf 1826967))) (node (node (lf 110511187435657) (lf 3391821) (lf 8707800052675719594040) (lf 110511187435657)) (node (lf 8560118009301034123400) (lf 7379517368183718068248) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1581121) (lf 7822284280641524072506) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 9445525677347623534606) (lf 1892581) (lf 1892581))) (node (node (lf 44533509398543) (lf 927848735286345744) (lf 44533509398543) (lf 44533509398543)) (node (lf 105015105904807) (lf 86869472083998) (lf 105015105904807) (lf 105015105904807)) (node (lf 99135754527527676485861384) (lf 1044951121154342920) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040960235) (lf 765702100633337892) (lf 16040960235) (lf 16040960235))) (node (node (lf 828746454143238280) (lf 6862873421732043227152) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 64325524332597) (lf 8265006128515753967656) (lf 64325524332597) (lf 64325524332597)) (node (lf 44535523156041) (lf 1071972721602969648) (lf 44535523156041) (lf 44535523156041)) (node (lf 16443547861) (lf 9002812839971183280166) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 4630683653) (lf 3457321) (lf 8560226095687728234544) (lf 4630683653)) (node (lf 1035927981128999046) (lf 8265096187314162008080) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 105015911276699) (lf 1008908577555300404) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101272277) (lf 9445525674049088651272) (lf 15101272277) (lf 15101272277))) (node (node (lf 13624270987) (lf 3318163) (lf 1098982770468175932) (lf 13624270987)) (node (lf 129205167055019) (lf 864774699392434200) (lf 129205167055019) (lf 129205167055019)) (node (lf 106115691389105) (lf 123157785346106) (lf 106115691389105) (lf 106115691389105)) (node (lf 7315693637) (lf 8781695092272004923406) (lf 7315693637) (lf 7315693637))) (node (node (lf 936845489248256136) (lf 1008893184392323102) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1450033) (lf 102265185058846) (lf 1450033) (lf 1450033)) (node (lf 128107668906121) (lf 950352990869733412) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449927759) (lf 801730897652367396) (lf 7449927759) (lf 7449927759))) (node (node (lf 12550627467) (lf 7822131135164449013776) (lf 12550627467) (lf 12550627467)) (node (lf 93696104730989123407855638) (lf 1008901985586118702) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510223433) (lf 129757338239036) (lf 6510223433) (lf 6510223433)) (node (lf 113643749955257345633878072) (lf 9445669805729839185958) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 4765048839) (lf 3359031) (lf 882803388063383602) (lf 4765048839)) (node (lf 31338833158153) (lf 8264852997332330070040) (lf 31338833158153) (lf 31338833158153)) (node (lf 173726931304500) (lf 1008919572671742004) (lf 173726931304500) (lf 173726931304500)) (node (lf 2056403) (lf 855758700152324104) (lf 2056403) (lf 2056403))) (node (node (lf 43432789794827) (lf 3244397) (lf 1071986461069115452) (lf 43432789794827)) (node (lf 1433647) (lf 10201530392) (lf 1433647) (lf 1433647)) (node (lf 55531042086981) (lf 13422395464) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449944167) (lf 6789203541226405904404) (lf 7449944167) (lf 7449944167))) (node (node (lf 14295408787) (lf 123158389325876) (lf 14295408787) (lf 14295408787)) (node (lf 106114751766673) (lf 954849990474891294) (lf 106114751766673) (lf 106114751766673)) (node (lf 59928551710789) (lf 122606687060006) (lf 59928551710789) (lf 59928551710789)) (node (lf 8657952849) (lf 855774093315112996) (lf 8657952849) (lf 8657952849))) (node (node (lf 6509813785) (lf 1008900884195442704) (lf 6509813785) (lf 6509813785)) (node (lf 7010591510958326464662) (lf 12886310976) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728707) (lf 1062977069569114216) (lf 1728707) (lf 1728707)) (node (lf 8658034753) (lf 882798990016872490) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 40134926082057) (lf 3350935) (lf 9445777898717966041138) (lf 40134926082057)) (node (lf 128105521160359) (lf 94568201519128) (lf 128105521160359) (lf 128105521160359)) (node (lf 106115691405495) (lf 105565330604086) (lf 106115691405495) (lf 106115691405495)) (node (lf 8657838173) (lf 8560226073697495678984) (lf 8657838173) (lf 8657838173))) (node (node (lf 96217938911367) (lf 3473785) (lf 8781713133058793504830) (lf 96217938911367)) (node (lf 61026049810447) (lf 94568604172318) (lf 61026049810447) (lf 61026049810447)) (node (lf 15503794375) (lf 123159530176596) (lf 15503794375) (lf 15503794375)) (node (lf 7047028777) (lf 8560145015501272629268) (lf 7047028777) (lf 7047028777))) (node (node (lf 10671546503) (lf 116561319460940) (lf 10671546503) (lf 10671546503)) (node (lf 133053390700723) (lf 837761893560385576) (lf 133053390700723) (lf 133053390700723)) (node (lf 114912858300615) (lf 1071972721200316458) (lf 114912858300615) (lf 114912858300615)) (node (lf 1990771) (lf 8781695104366632828964) (lf 1990771) (lf 1990771))) (node (node (lf 10773132748219717271556) (lf 1008885487811067920) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 35737953542185) (lf 1409144) (lf 35737953542185) (lf 35737953542185)) (node (lf 1098995421161226388) (lf 6272631650169745866760) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3211529) (lf 6789203556619568693296) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138823) (lf 3178789) (lf 1044931877553012784) (lf 1138823)) (node (lf 100617059377319) (lf 105562780467216) (lf 100617059377319) (lf 100617059377319)) (node (lf 864792845495894168) (lf 1008901982096457774) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 9076798002143725928598) (lf 6789167505832317108232) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 7379382255801213173892) (lf 3490127) (lf 8781695115361749106744) (lf 7379382255801213173892)) (node (lf 58827831861259) (lf 819738703118647320) (lf 58827831861259) (lf 58827831861259)) (node (lf 35738356228145) (lf 7822320309438543102010) (lf 35738356228145) (lf 35738356228145)) (node (lf 1925351) (lf 9002812826777043746830) (lf 1925351) (lf 1925351))) (node (node (lf 5436219409) (lf 13087408144) (lf 5436219409) (lf 5436219409)) (node (lf 131404458746027) (lf 7379517371482252951582) (lf 131404458746027) (lf 131404458746027)) (node (lf 128107132035271) (lf 950352989393338382) (lf 128107132035271) (lf 128107132035271)) (node (lf 16846282987) (lf 8560054952304818077732) (lf 16846282987) (lf 16846282987))) (node (node (lf 972878684850667656) (lf 7822104113566684741648) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 33538661720085) (lf 7822320299542938452008) (lf 33538661720085) (lf 33538661720085)) (node (lf 53331750412361) (lf 950360688390766642) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577880247) (lf 8560118003799113007142) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 11074084997) (lf 3244331) (lf 9445777897618454413360) (lf 11074084997)) (node (lf 31338833174565) (lf 123154966773776) (lf 31338833174565) (lf 31338833174565)) (node (lf 102816351084699) (lf 927847081589604404) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272217) (lf 7674647250169005228040) (lf 15101272217) (lf 15101272217))) (node (node (lf 1417355) (lf 3473761) (lf 1062957271447273532) (lf 1417355)) (node (lf 1053944578930204810) (lf 8265042148516679974936) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 106115624272048) (lf 1008911876090331200) (lf 106115624272048) (lf 106115624272048)) (node (lf 6778560549) (lf 738671706776043540) (lf 6778560549) (lf 6778560549))) (node (node (lf 10134659219) (lf 1008913530189774888) (lf 10134659219) (lf 10134659219)) (node (lf 3288719377) (lf 7822284265248361283614) (lf 3288719377) (lf 3288719377)) (node (lf 8560262138234951729288) (lf 1004403882979688484) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 131407344877774) (lf 8560090981101837107236) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 2080563215) (lf 6420223621556246741008) (lf 2080563215) (lf 2080563215)) (node (lf 135802102669491) (lf 105564659515444) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709085573321) (lf 140746079068220) (lf 123709085573321) (lf 123709085573321)) (node (lf 16846315707) (lf 6789194546121779052586) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 13355786375) (lf 3178809) (lf 1071954575231516722) (lf 13355786375)) (node (lf 57728186064937) (lf 6715371531134182948888) (lf 57728186064937) (lf 57728186064937)) (node (lf 35738356244527) (lf 116556286296116) (lf 35738356244527) (lf 35738356244527)) (node (lf 2056347) (lf 1062924286098374664) (lf 2056347) (lf 2056347))) (node (node (lf 81605370723237347941498886) (lf 3441009) (lf 1153052355081388092) (lf 81605370723237347941498886)) (node (lf 61026184060971) (lf 7822176178857304195102) (lf 61026184060971) (lf 61026184060971)) (node (lf 125908377215173) (lf 13422755912) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040927463) (lf 9002812830075578630164) (lf 16040927463) (lf 16040927463))) (node (node (lf 14295408773) (lf 1008913531129298998) (lf 14295408773) (lf 14295408773)) (node (lf 864788446912544912) (lf 10604183582) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 100344827939109294114947140) (lf 1044957720237375526) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315726417) (lf 1062939679261163556) (lf 7315726417) (lf 7315726417))) (node (node (lf 4362280977) (lf 7084333429808762830864) (lf 4362280977) (lf 4362280977)) (node (lf 9076653869361651826838) (lf 13423181896) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327135043605) (lf 1153049062116687976) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248821441) (lf 1071950177185005610) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 79791760605869319544422404) (lf 3547567) (lf 855785088431390776) (lf 79791760605869319544422404)) (node (lf 128104984289445) (lf 8264925054926368129048) (lf 128104984289445) (lf 128104984289445)) (node (lf 106115691372703) (lf 109963377180726) (lf 106115691372703) (lf 106115691372703)) (node (lf 141302345441489) (lf 9445669789237164769288) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 6420178585566483398790) (lf 3219847) (lf 9445669822222513602628) (lf 6420178585566483398790)) (node (lf 61027123585039) (lf 6862972508620426952734) (lf 61027123585039) (lf 61027123585039)) (node (lf 15503777927) (lf 1004392885984198664) (lf 15503777927) (lf 15503777927)) (node (lf 128108474212521) (lf 6272640672762163413028) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1253401) (lf 1008919579315667022) (lf 1253401) (lf 1253401)) (node (lf 33538930286643) (lf 954855485616848936) (lf 33538930286643) (lf 33538930286643)) (node (lf 114912858267791) (lf 801737496265637936) (lf 114912858267791) (lf 114912858267791)) (node (lf 16443662515) (lf 9003083054849314373668) (lf 16443662515) (lf 16443662515))) (node (node (lf 10773348927598900822020) (lf 819734302119346192) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 66524279119913) (lf 954858784151732270) (lf 66524279119913) (lf 66524279119913)) (node (lf 581655) (lf 738665109706276872) (lf 581655) (lf 581655)) (node (lf 3162383) (lf 7674647272159237783600) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 155653) (lf 3457297) (lf 7010591507102250238000) (lf 155653)) (node (lf 1026915284316102788) (lf 7084387473004291375120) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 66524279021593) (lf 7084387489496965791790) (lf 66524279021593) (lf 66524279021593)) (node (lf 2023641) (lf 9002749773083725561864) (lf 2023641) (lf 2023641))) (node (node (lf 110510650499207) (lf 3342661) (lf 1098979471933276216) (lf 110510650499207)) (node (lf 128105521225897) (lf 900803493190074392) (lf 128105521225897) (lf 128105521225897)) (node (lf 105015642808479) (lf 8265096208204882935862) (lf 105015642808479) (lf 105015642808479)) (node (lf 843877) (lf 738668408241160206) (lf 843877) (lf 843877))) (node (node (lf 7600842271574514024582) (lf 878288798419763216) (lf 9003056057440805912656) (lf 7600842271574514024582)) (node (lf 131403519221931) (lf 837756396002246686) (lf 131403519221931) (lf 131403519221931)) (node (lf 57729796874309) (lf 828737103797354504) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108541313192) (lf 7674593222366639472676) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 84628054252196339615170568) (lf 123158389522528) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 33538661834773) (lf 7379535391378320605224) (lf 33538661834773) (lf 33538661834773)) (node (lf 131405532684431) (lf 950363986791481392) (lf 131405532684431) (lf 131405532684431)) (node (lf 66528306159669) (lf 6789194543922755797030) (lf 66528306159669) (lf 66528306159669)))) (node (node (node (lf 1597587) (lf 3326245) (lf 8560145030894435418160) (lf 1597587)) (node (lf 127004935774343) (lf 109960827043856) (lf 127004935774343) (lf 127004935774343)) (node (lf 33539064487979) (lf 100060658843700) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973385241) (lf 6567833598545164107784) (lf 5973385241) (lf 5973385241))) (node (node (lf 1138699) (lf 3539285) (lf 9445795916415010439224) (lf 1138699)) (node (lf 90068884532267569981440010) (lf 7822257240352062128152) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 70922862567481) (lf 1008908577555447866) (lf 70922862567481) (lf 70922862567481)) (node (lf 1990851) (lf 855761998687207438) (lf 1990851) (lf 1990851))) (node (node (lf 97316511015049) (lf 900827138058944536) (lf 97316511015049) (lf 97316511015049)) (node (lf 131404458745999) (lf 100066161770526) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912455598217) (lf 1153044109683851278) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941613) (lf 6789194542823244169252) (lf 1941613) (lf 1941613))) (node (node (lf 1269907) (lf 774706006990241808) (lf 1269907) (lf 1269907)) (node (lf 1499191) (lf 113260972589096) (lf 1499191) (lf 1499191)) (node (lf 5436465169) (lf 122607895019576) (lf 5436465169) (lf 5436465169)) (node (lf 66528306077753) (lf 1062940778772791334) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 11074183301) (lf 3178801) (lf 7231952437086679138354) (lf 11074183301)) (node (lf 57727649128487) (lf 711652307498156056) (lf 57727649128487) (lf 57727649128487)) (node (lf 1126004372998013082) (lf 1008916274136809524) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 778315) (lf 7231952413996934955016) (lf 778315) (lf 778315))) (node (node (lf 94567664795780) (lf 3309923) (lf 1071971067906097212) (lf 94567664795780)) (node (lf 130303739125925) (lf 10201169944) (lf 130303739125925) (lf 130303739125925)) (node (lf 565315) (lf 116561118134336) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 6494001592850987663380) (lf 16443613413) (lf 16443613413))) (node (node (lf 1220629) (lf 1597612) (lf 1220629) (lf 1220629)) (node (lf 97318524526761) (lf 7822320294045380313118) (lf 97318524526761) (lf 97318524526761)) (node (lf 7181279307) (lf 1044951123033391140) (lf 7181279307) (lf 7181279307)) (node (lf 7449976937) (lf 7010591500505180471332) (lf 7449976937) (lf 7449976937))) (node (node (lf 999886538786652302) (lf 756683907336044560) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 135802102669479) (lf 837769597792239670) (lf 135802102669479) (lf 135802102669479)) (node (lf 114912791167120) (lf 1071972722542493758) (lf 114912791167120) (lf 114912791167120)) (node (lf 17248985325) (lf 801734196187250730) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 13356032135) (lf 3244349) (lf 8781505960878864318514) (lf 13356032135)) (node (lf 101716168335525) (lf 92369177608216) (lf 101716168335525) (lf 101716168335525)) (node (lf 34638576148527) (lf 7084387493895012302902) (lf 34638576148527) (lf 34638576148527)) (node (lf 794719) (lf 8560145008904202862600) (lf 794719) (lf 794719))) (node (node (lf 96216999387271) (lf 3277173) (lf 8781532989073698357310) (lf 96216999387271)) (node (lf 61027123601455) (lf 94568603615262) (lf 61027123601455) (lf 61027123601455)) (node (lf 1026930679425286276) (lf 123153356161100) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911015) (lf 855765297222090772) (lf 16040911015) (lf 16040911015))) (node (node (lf 3691241495) (lf 107215269593152) (lf 3691241495) (lf 3691241495)) (node (lf 32439150206995) (lf 11544100904) (lf 32439150206995) (lf 32439150206995)) (node (lf 12249124504285802504260) (lf 950360687853895722) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 8657903697) (lf 7674701308757696561188) (lf 8657903697) (lf 8657903697))) (node (node (lf 1297089473536049168) (lf 95667175669776) (lf 1297089473536049168) (lf 1297089473536049168)) (node (lf 31339772813337) (lf 1409100) (lf 31339772813337) (lf 31339772813337)) (node (lf 134704738771141) (lf 639585917903945736) (lf 134704738771141) (lf 134704738771141)) (node (lf 3293443) (lf 9002893906963499352106) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 155659) (lf 3293461) (lf 8707691961886615994416) (lf 155659)) (node (lf 30239724216359) (lf 8264979093723850162192) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115288719529) (lf 864786794020339758) (lf 106115288719529) (lf 106115288719529)) (node (lf 1728663) (lf 6789149491433807593480) (lf 1728663) (lf 1728663))) (node (node (lf 84122371432581) (lf 3424585) (lf 8560145035292481929272) (lf 84122371432581)) (node (lf 8560118009301034123428) (lf 83570937200664) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 864796144299262110) (lf 123157516910646) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 843843) (lf 6567833601843698991118) (lf 843843) (lf 843843))) (node (node (lf 44531361898505) (lf 878307490117713936) (lf 9445831958406169002064) (lf 44531361898505)) (node (lf 105015240155279) (lf 927828389891833886) (lf 105015240155279) (lf 105015240155279)) (node (lf 99135754527527676485877828) (lf 116007604027400) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315742763) (lf 9445480653445977653284) (lf 7315742763) (lf 7315742763))) (node (node (lf 101715094446217) (lf 6198790635077291409424) (lf 101715094446217) (lf 101715094446217)) (node (lf 64324987412501) (lf 864783492532666408) (lf 64324987412501) (lf 64324987412501)) (node (lf 8781650092566125265038) (lf 1044951123838697520) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13724904574675183108148) (lf 801731997163995174) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 2483101701) (lf 3260711) (lf 9445588746434104508464) (lf 2483101701)) (node (lf 819750800968704134) (lf 9664299024) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 67624059232299) (lf 12214255668) (lf 67624059232299) (lf 67624059232299)) (node (lf 8120901705) (lf 7674638242969750470664) (lf 8120901705) (lf 8120901705))) (node (node (lf 1400971) (lf 3539287) (lf 1044939574134423612) (lf 1400971)) (node (lf 102815948431499) (lf 7379562404179991855128) (lf 102815948431499) (lf 102815948431499)) (node (lf 4362543153) (lf 954865383637680186) (lf 4362543153) (lf 4362543153)) (node (lf 7852597349) (lf 1071934784022216718) (lf 7852597349) (lf 7852597349))) (node (node (lf 14026940553) (lf 13087473688) (lf 14026940553) (lf 14026940553)) (node (lf 8781505959783715651726) (lf 7822257243650597011486) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128107668971721) (lf 801722103908155412) (lf 128107668971721) (lf 128107668971721)) (node (lf 130307833233580) (lf 9002803831672416895012) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10671579275) (lf 7084261372214724771856) (lf 10671579275) (lf 10671579275)) (node (lf 34638307680295) (lf 11275272232) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510223437) (lf 127557509644348) (lf 6510223437) (lf 6510223437)) (node (lf 113643749955258445950812216) (lf 8560145025396877279270) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 1006706695) (lf 3195187) (lf 8781478939281100046386) (lf 1006706695)) (node (lf 31339370061861) (lf 711652309108768792) (lf 31339370061861) (lf 31339370061861)) (node (lf 1423172670715281460) (lf 123151745384500) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 2056415) (lf 8781478916191355863048) (lf 2056415) (lf 2056415))) (node (node (lf 25840603766799) (lf 3309929) (lf 1071984262045827132) (lf 25840603766799)) (node (lf 15906250925) (lf 116558433779736) (lf 15906250925) (lf 15906250925)) (node (lf 1663171) (lf 927851479636213832) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 792714902304587796) (lf 16443547813) (lf 16443547813))) (node (node (lf 10182981059645083369476) (lf 107214597963828) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 106114751783057) (lf 10603823134) (lf 106114751783057) (lf 106114751783057)) (node (lf 15772246155) (lf 950356289538883622) (lf 15772246155) (lf 15772246155)) (node (lf 8657952873) (lf 8781478931584518651940) (lf 8657952873) (lf 8657952873))) (node (node (lf 8191210140077751713934) (lf 900814493138354192) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 100617327796375) (lf 864793394579767354) (lf 100617327796375) (lf 100617327796375)) (node (lf 696403) (lf 1099000918584492112) (lf 696403) (lf 696403)) (node (lf 17181868268) (lf 8707691958588081111082) (lf 17181868268) (lf 17181868268)))) (node (node (node (lf 22541666230281) (lf 3211583) (lf 9002947954557074407474) (lf 22541666230281)) (node (lf 97318121824393) (lf 94568201158680) (lf 97318121824393) (lf 97318121824393)) (node (lf 96111964126363120197550110) (lf 102266795671606) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1827023) (lf 7674728314962298044424) (lf 1827023) (lf 1827023))) (node (node (lf 96217938911371) (lf 3408249) (lf 8781695118660283990078) (lf 96217938911371)) (node (lf 61026049810471) (lf 94568603811870) (lf 61026049810471) (lf 61026049810471)) (node (lf 5302198343) (lf 123159127523406) (lf 5302198343) (lf 5302198343)) (node (lf 1908841) (lf 1062930883168141332) (lf 1908841) (lf 1908841))) (node (node (lf 12282175639) (lf 1008916280780783688) (lf 12282175639) (lf 12282175639)) (node (lf 133603213631667) (lf 783718702192640040) (lf 133603213631667) (lf 133603213631667)) (node (lf 100948774286038799349235726) (lf 950373881993625642) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13577380159482921353264) (lf 9002866882067200196644) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 352291) (lf 900799095143563280) (lf 352291) (lf 352291)) (node (lf 31339772715033) (lf 14228488276) (lf 31339772715033) (lf 31339772715033)) (node (lf 1098997070630109380) (lf 6789068426640514777096) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3514795) (lf 9003074050948594499626) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3490079) (lf 855780690384879664) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 7600923328666862616592) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 105565532897448) (lf 95665565302830) (lf 105565532897448) (lf 105565532897448)) (node (lf 2023623) (lf 8560036922513145774088) (lf 2023623) (lf 2023623))) (node (node (lf 110512261177481) (lf 3457357) (lf 9002947957855609290808) (lf 110512261177481)) (node (lf 8560118009301034107016) (lf 819738700165857304) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 35738356260921) (lf 8265006138411358617658) (lf 35738356260921) (lf 35738356260921)) (node (lf 1925349) (lf 6789203537927871021070) (lf 1925349) (lf 1925349))) (node (node (lf 3288473609) (lf 954870333050617872) (lf 3288473609) (lf 3288473609)) (node (lf 96218744414351) (lf 10603626526) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912455614661) (lf 1044957718224109576) (lf 114912455614661) (lf 114912455614661)) (node (lf 16846266603) (lf 7010528450110397169700) (lf 16846266603) (lf 16846266603))) (node (node (lf 972861642219094152) (lf 7084234350616960499728) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 31339638464533) (lf 864783495485456424) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750412365) (lf 1071979318672736304) (lf 53331750412365) (lf 53331750412365)) (node (lf 134706416615636) (lf 828753594928267302) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 4630814725) (lf 3522857) (lf 9002947953457562779696) (lf 4630814725)) (node (lf 1035927981531652230) (lf 954842293893496848) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 138001528610995) (lf 12482723892) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564368585) (lf 6789203534629336137736) (lf 14564368585) (lf 14564368585))) (node (node (lf 13624500363) (lf 3375457) (lf 1153025966801928252) (lf 13624500363)) (node (lf 837765199746654346) (lf 105563317338136) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 141300197744825) (lf 12483231802) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315693605) (lf 9003056021156922195982) (lf 7315693605) (lf 7315693605))) (node (node (lf 1204243) (lf 1008893184392585246) (lf 1204243) (lf 1204243)) (node (lf 35737416622121) (lf 7379562407478526738462) (lf 35737416622121) (lf 35737416622121)) (node (lf 8560262142083443769540) (lf 950356289404665892) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449731119) (lf 7010564478907416199204) (lf 7449731119) (lf 7449731119))) (node (node (lf 1269909) (lf 8264852992934283558928) (lf 1269909) (lf 1269909)) (node (lf 105015777091763) (lf 11678351406) (lf 105015777091763) (lf 105015777091763)) (node (lf 53331750363153) (lf 130856044576828) (lf 53331750363153) (lf 53331750363153)) (node (lf 2056435) (lf 8781695105466144456742) (lf 2056435) (lf 2056435)))) (node (node (node (lf 9597689991) (lf 3408183) (lf 936846584397135922) (lf 9597689991)) (node (lf 57728185999397) (lf 711652312061558808) (lf 57728185999397) (lf 57728185999397)) (node (lf 173727132655668) (lf 113257751363636) (lf 173727132655668) (lf 173727132655668)) (node (lf 1728667) (lf 882780298319200264) (lf 1728667) (lf 1728667))) (node (node (lf 43432789794823) (lf 3342701) (lf 1099008059235991612) (lf 43432789794823)) (node (lf 26941189349415) (lf 756691602306826270) (lf 26941189349415) (lf 26941189349415)) (node (lf 46734412128261) (lf 8265096218100487585864) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047274567) (lf 801722101559345172) (lf 7047274567) (lf 7047274567))) (node (node (lf 10268876933) (lf 13087211572) (lf 10268876933) (lf 10268876933)) (node (lf 106114751733905) (lf 116558836432926) (lf 106114751733905) (lf 106114751733905)) (node (lf 51132727140421) (lf 950363986120392742) (lf 51132727140421) (lf 51132727140421)) (node (lf 8657952817) (lf 882795691481989156) (lf 8657952817) (lf 8657952817))) (node (node (lf 4362330129) (lf 94567664648208) (lf 4362330129) (lf 4362330129)) (node (lf 9076653869361651925158) (lf 927851485944463432) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990867) (lf 1071984268823871592) (lf 1990867) (lf 1990867)) (node (lf 70926620958785) (lf 936842186350624810) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 79790579942186610048679940) (lf 3375425) (lf 9003074055346641010738) (lf 79790579942186610048679940)) (node (lf 128104447402121) (lf 11543969816) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115691405487) (lf 900819986133090358) (lf 106115691405487) (lf 106115691405487)) (node (lf 8657838169) (lf 8707800026287440527368) (lf 8657838169) (lf 8657838169))) (node (node (lf 113810124955783) (lf 3506553) (lf 9003074061943710777406) (lf 113810124955783)) (node (lf 34637770711055) (lf 11544018974) (lf 34637770711055) (lf 34637770711055)) (node (lf 13490512007) (lf 14228062292) (lf 13490512007) (lf 13490512007)) (node (lf 66527500509225) (lf 8560172037099036901396) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 12282224791) (lf 123158389325900) (lf 12282224791) (lf 12282224791)) (node (lf 133053122240658) (lf 864783491727261736) (lf 133053122240658) (lf 133053122240658)) (node (lf 131405666967755) (lf 1098994318964588586) (lf 131405666967755) (lf 131405666967755)) (node (lf 7852679219) (lf 9003056033251550101540) (lf 7852679219) (lf 7852679219))) (node (node (lf 10773348927599102173218) (lf 79172890689552) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 35737953542169) (lf 819750793317351470) (lf 35737953542169) (lf 35737953542169)) (node (lf 778329) (lf 6493992579054663139336) (lf 778329) (lf 778329)) (node (lf 3227913) (lf 801737494722134064) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 1062946276330930224) (lf 1204359)) (node (lf 96218610196615) (lf 900799095412162576) (lf 96218610196615) (lf 96218610196615)) (node (lf 105565532782744) (lf 123156980039726) (lf 105565532782744) (lf 105565532782744)) (node (lf 1777753) (lf 765686707470549000) (lf 1777753) (lf 1777753))) (node (node (lf 7379454313395251101828) (lf 3539279) (lf 9003056044246666379320) (lf 7379454313395251101828)) (node (lf 10994520702000933650442) (lf 100065759117336) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 4362592313) (lf 900822188109135930) (lf 4362592313) (lf 4362592313)) (node (lf 1990887) (lf 7010591488410552565774) (lf 1990887) (lf 1990887))) (node (node (lf 10035389090457605750792) (lf 878288798956634136) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 131403384971407) (lf 819741998700740638) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912455614601) (lf 1004399483456716814) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943819) (lf 8781415881189735350308) (lf 16040943819) (lf 16040943819))) (node (node (lf 972878684850651272) (lf 8264825971336519286800) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 64325524299813) (lf 8265042157312772997160) (lf 64325524299813) (lf 64325524299813)) (node (lf 5436465225) (lf 1004403883919212594) (lf 5436465225) (lf 5436465225)) (node (lf 16577781943) (lf 8707691956389057855526) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13221568645) (lf 3260715) (lf 9445804919216218685488) (lf 13221568645)) (node (lf 22542605918217) (lf 9664659472) (lf 22542605918217) (lf 22542605918217)) (node (lf 138001260109995) (lf 954868679756480564) (lf 138001260109995) (lf 138001260109995)) (node (lf 14564270233) (lf 8560090965708674318344) (lf 14564270233) (lf 14564270233))) (node (node (lf 1187973) (lf 3490145) (lf 1098986069003108412) (lf 1187973)) (node (lf 1053944579064422538) (lf 900803496411463704) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1153027620231119024) (lf 105561169952832) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906709733) (lf 7010501419716539875348) (lf 15906709733) (lf 15906709733))) (node (node (lf 12013707411) (lf 13087604776) (lf 12013707411) (lf 12013707411)) (node (lf 4362477609) (lf 8265006123018195828766) (lf 4362477609) (lf 4362477609)) (node (lf 8560262142083443769480) (lf 116009483075620) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 131407344877742) (lf 8781451909986754379812) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 4228112399) (lf 756683905725431824) (lf 4228112399) (lf 4228112399)) (node (lf 105015777091751) (lf 116559775957044) (lf 105015777091751) (lf 105015777091751)) (node (lf 114912858284177) (lf 140752454680636) (lf 114912858284177) (lf 114912858284177)) (node (lf 16846250171) (lf 792726996932493354) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 10134610055) (lf 3211577) (lf 1098976173398392882) (lf 10134610055)) (node (lf 57727649128457) (lf 7084306412609045069848) (lf 57727649128457) (lf 57727649128457)) (node (lf 35738356244511) (lf 14227767348) (lf 35738356244511) (lf 35738356244511)) (node (lf 1126021966727823514) (lf 1071931485487333384) (lf 1126021966727823514) (lf 1126021966727823514))) (node (node (lf 81605370723245044522893318) (lf 3457393) (lf 1153055653616320572) (lf 81605370723245044522893318)) (node (lf 34637904994343) (lf 8264898036627138740254) (lf 34637904994343) (lf 34637904994343)) (node (lf 117111478853765) (lf 1008919572671742028) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577798375) (lf 828743699323617300) (lf 16577798375) (lf 16577798375))) (node (node (lf 954846693886673028) (lf 900827140743299136) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 864788446912512144) (lf 94569274703912) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 12249052440094493458500) (lf 1071979318001647654) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 7315726385) (lf 1071946878650122276) (lf 7315726385) (lf 7315726385))) (node (node (lf 6509764625) (lf 7379481334988652527632) (lf 6509764625) (lf 6509764625)) (node (lf 9076653868811560468630) (lf 113261241024588) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762974726248130400632900) (lf 1153049062921994344) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17248813248) (lf 1098971775351881770) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 79791760605869320014209030) (lf 3178821) (lf 936849882932019256) (lf 79791760605869320014209030)) (node (lf 101716168319113) (lf 95667712540696) (lf 101716168319113) (lf 101716168319113)) (node (lf 106115691307167) (lf 1008906378532192310) (lf 106115691307167) (lf 106115691307167)) (node (lf 123709958062288) (lf 8781695088973470040072) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 7600770206283894702214) (lf 3416479) (lf 9003056050843736145988) (lf 7600770206283894702214)) (node (lf 91277957943850287122137102) (lf 7084333437505344225310) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1646665) (lf 1004393985495842824) (lf 1646665) (lf 1646665)) (node (lf 128108541542600) (lf 6494001601647080685604) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1677893641) (lf 1008922877850550356) (lf 1677893641) (lf 1677893641)) (node (lf 31339638579237) (lf 1008898681950601256) (lf 31339638579237) (lf 31339638579237)) (node (lf 131405666967695) (lf 950357389721616432) (lf 131405666967695) (lf 131405666967695)) (node (lf 16577880243) (lf 9445831934216913190948) (lf 16577880243) (lf 16577880243))) (node (node (lf 95119098552453) (lf 7822239221555506102288) (lf 95119098552453) (lf 95119098552453)) (node (lf 66524279119897) (lf 11677368366) (lf 66524279119897) (lf 66524279119897)) (node (lf 103367511432038938879508502) (lf 7010501413119470108680) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3211535) (lf 8560090987698906873904) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 90119) (lf 3490065) (lf 7231952435987167510576) (lf 90119)) (node (lf 125355601207428) (lf 7379535378184181071888) (lf 125355601207428) (lf 125355601207428)) (node (lf 94298575369917379513745432) (lf 102266258800686) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1777815) (lf 9445471630853560107016) (lf 1777815) (lf 1777815))) (node (node (lf 92919001325703) (lf 3162439) (lf 1153022668267028536) (lf 92919001325703)) (node (lf 128104984289417) (lf 83567984410648) (lf 128104984289417) (lf 128104984289417)) (node (lf 7084410014100092207262) (lf 954863184614424630) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 876645) (lf 8781388847497343172622) (lf 876645) (lf 876645))) (node (node (lf 1187857) (lf 878294295977984016) (lf 9003074071839315427408) (lf 1187857)) (node (lf 105015240155303) (lf 864777994169122846) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535120437257) (lf 950360685572194312) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108407095464) (lf 8560036937906308562980) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 84122774184073) (lf 15033983072) (lf 84122774184073) (lf 84122774184073)) (node (lf 64325524299827) (lf 8264979106917989695528) (lf 64325524299827) (lf 64325524299827)) (node (lf 8781650092566125297862) (lf 1004407182319927344) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 66528306044981) (lf 792724797909237798) (lf 66528306044981) (lf 66528306044981)))) (node (node (node (lf 873778601320824964) (lf 3162407) (lf 8707718983484380266544) (lf 873778601320824964)) (node (lf 100617059360903) (lf 927820693310636048) (lf 100617059360903) (lf 100617059360903)) (node (lf 33539064487963) (lf 954863182198259764) (lf 33539064487963) (lf 33539064487963)) (node (lf 6510288969) (lf 6789194527430081380360) (lf 6510288969) (lf 6510288969))) (node (node (lf 2885804043) (lf 3359063) (lf 9445804923614265196600) (lf 2885804043)) (node (lf 102816082665643) (lf 8264979098121896673304) (lf 102816082665643) (lf 102816082665643)) (node (lf 4362575921) (lf 102262635069498) (lf 4362575921) (lf 4362575921)) (node (lf 1089999768121016514) (lf 936826793187835918) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 114908697059465) (lf 107212584878104) (lf 114908697059465) (lf 114908697059465)) (node (lf 7010555477762724118670) (lf 7084387480700872769566) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128107668906181) (lf 950349691261059092) (lf 128107668906181) (lf 128107668906181)) (node (lf 1639370194860933196) (lf 792723698397610020) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 1269899) (lf 711647909451644944) (lf 1269899) (lf 1269899)) (node (lf 34638441930803) (lf 116559507521576) (lf 34638441930803) (lf 34638441930803)) (node (lf 53331750395977) (lf 950363987328352312) (lf 53331750395977) (lf 53331750395977)) (node (lf 70926621024313) (lf 1071947978161750054) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 13221666949) (lf 3211569) (lf 7674674294856513683506) (lf 13221666949)) (node (lf 31338833174537) (lf 6862900447727854010392) (lf 31338833174537) (lf 31338833174537)) (node (lf 1126002723126591642) (lf 109959216431156) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 680011) (lf 7674674271766769500168) (lf 680011) (lf 680011))) (node (node (lf 1171471) (lf 3342691) (lf 1098992666072973372) (lf 1171471)) (node (lf 15906218155) (lf 113259898847256) (lf 15906218155) (lf 15906218155)) (node (lf 581699) (lf 1008911877701107776) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 7010510426915794632724) (lf 15906676933) (lf 15906676933))) (node (node (lf 46732801122323) (lf 107214061076526) (lf 46732801122323) (lf 46732801122323)) (node (lf 106114751783085) (lf 900806794946347038) (lf 106114751783085) (lf 106114751783085)) (node (lf 5167996939) (lf 1044957720103157796) (lf 5167996939) (lf 5167996939)) (node (lf 8657952877) (lf 7674674287159932289060) (lf 8657952877) (lf 8657952877))) (node (node (lf 999903581552459926) (lf 8264898028930557345808) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 105015642841255) (lf 100067101474870) (lf 105015642841255) (lf 105015642841255)) (node (lf 123159329751184) (lf 1071979319612260414) (lf 123159329751184) (lf 123159329751184)) (node (lf 17181917428) (lf 7674647268860702900266) (lf 17181917428) (lf 17181917428)))) (node (node (node (lf 7305658333200028598407) (lf 3277117) (lf 9002866889763781591090) (lf 7305658333200028598407)) (node (lf 92919941079177) (lf 783720903363379224) (lf 92919941079177) (lf 92919941079177)) (node (lf 34638576148511) (lf 837769591349788726) (lf 34638576148511) (lf 34638576148511)) (node (lf 778319) (lf 8707718961494147710984) (lf 778319) (lf 778319))) (node (node (lf 96217938927759) (lf 3309941) (lf 8560226103384309628990) (lf 96217938927759)) (node (lf 61026184060943) (lf 819749700785061918) (lf 61026184060943) (lf 61026184060943)) (node (lf 8412670170696942895236) (lf 15033172044) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781927) (lf 882786895388966932) (lf 16577781927) (lf 16577781927))) (node (node (lf 10268893331) (lf 13087801408) (lf 10268893331) (lf 10268893331)) (node (lf 92484965266054652776169490) (lf 783718697629237288) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1695823) (lf 116009885728810) (lf 1695823) (lf 1695823)) (node (lf 8657903665) (lf 8560145024297365651492) (lf 8657903665) (lf 8657903665))) (node (node (lf 1297089473536000016) (lf 819734300642934800) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 66524279136309) (lf 1008919577772163150) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311307415701) (lf 7674485120582419595272) (lf 119311307415701) (lf 119311307415701)) (node (lf 3318163) (lf 9445669807928862441514) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548875) (lf 3375385) (lf 8781478938181588418608) (lf 548875)) (node (lf 30239724199943) (lf 837748703581650960) (lf 30239724199943) (lf 30239724199943)) (node (lf 106115288719513) (lf 105564793733166) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827015) (lf 747672308961034248) (lf 1827015) (lf 1827015))) (node (node (lf 110511187370117) (lf 3457353) (lf 9445615772429915291704) (lf 110511187370117)) (node (lf 8560081976655523119240) (lf 10200973336) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 864796144030826654) (lf 12214796342) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 942187) (lf 792711603769704462) (lf 942187) (lf 942187))) (node (node (lf 3288473615) (lf 900827137522073616) (lf 3288473615) (lf 3288473615)) (node (lf 131404458762415) (lf 954849988058710046) (lf 131404458762415) (lf 131404458762415)) (node (lf 99135164195684672269221896) (lf 950373879711924232) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449960491) (lf 6494019616045590200356) (lf 7449960491) (lf 7449960491))) (node (node (lf 119309428007061) (lf 774702708455309328) (lf 119309428007061) (lf 119309428007061)) (node (lf 33538930286629) (lf 7600923341861002149928) (lf 33538930286629) (lf 33538930286629)) (node (lf 8781650092016033906830) (lf 1044957720908464176) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724918087123332661300) (lf 7010564480006927826982) (lf 13724918087123332661300) (lf 13724918087123332661300)))) (node (node (node (lf 4630585349) (lf 3309863) (lf 7674728336952530599984) (lf 4630585349)) (node (lf 1035927981531660455) (lf 8265069165716397735952) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 34638576115755) (lf 864793387331960884) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973286937) (lf 8560081958509419560968) (lf 5973286937) (lf 5973286937))) (node (node (lf 1663115) (lf 3359067) (lf 1062953972912341052) (lf 1663115)) (node (lf 129205167038635) (lf 864774696439644184) (lf 129205167038635) (lf 129205167038635)) (node (lf 8657575993) (lf 116560715481146) (lf 8657575993) (lf 8657575993)) (node (lf 7047258181) (lf 1152999578522845198) (lf 7047258181) (lf 7047258181))) (node (node (lf 14027202705) (lf 107212987334686) (lf 14027202705) (lf 14027202705)) (node (lf 8781505959783715618958) (lf 8264979101420431556638) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311039013001) (lf 116008409333780) (lf 119311039013001) (lf 119311039013001)) (node (lf 1957999) (lf 9445525689442251440164) (lf 1957999) (lf 1957999))) (node (node (lf 12550660251) (lf 7379409277394614468624) (lf 12550660251) (lf 12550660251)) (node (lf 93694038668630720082395158) (lf 95669054767150) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53331750395921) (lf 127558314950716) (lf 53331750395921) (lf 53331750395921)) (node (lf 113643491687329514818043960) (lf 9002866883166711824422) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 2617319431) (lf 3227955) (lf 9002839868166017318962) (lf 2617319431)) (node (lf 26940786647049) (lf 7600770210677578252312) (lf 26940786647049) (lf 26940786647049)) (node (lf 1423172670715281460) (lf 8053686324) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 1826971) (lf 9002839845076273135624) (lf 1826971) (lf 1826971))) (node (node (lf 43432789811215) (lf 3342697) (lf 1099005860212703292) (lf 43432789811215)) (node (lf 15906218149) (lf 1008889887468552216) (lf 15906218149) (lf 15906218149)) (node (lf 1613893) (lf 1008916274136842312) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 7010555462912068419604) (lf 15369543845) (lf 15369543845))) (node (node (lf 10182981059645284720644) (lf 107215269134388) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 106114751766697) (lf 8265069173412979130398) (lf 106114751766697) (lf 106114751766697)) (node (lf 1053955576127045770) (lf 1004399485067329574) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449944145) (lf 9002839860469435924516) (lf 7449944145) (lf 7449944145))) (node (node (lf 2080579601) (lf 94567664287760) (lf 2080579601) (lf 2080579601)) (node (lf 135801968418983) (lf 102266125090874) (lf 135801968418983) (lf 135801968418983)) (node (lf 679955) (lf 1153037517043269712) (lf 679955) (lf 679955)) (node (lf 2105473) (lf 8781478934883053535274) (lf 2105473) (lf 2105473)))) (node (node (node (lf 40133852274697) (lf 3244351) (lf 9445669812326908952626) (lf 40133852274697)) (node (lf 128104984289447) (lf 927836091439497240) (lf 128104984289447) (lf 128104984289447)) (node (lf 11732417495893935570990) (lf 8265006136212335362102) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 1826975) (lf 8560172030501967134728) (lf 1826975) (lf 1826975))) (node (node (lf 113810124955787) (lf 3424633) (lf 9003056047545201262654) (lf 113810124955787)) (node (lf 34637770743823) (lf 927836091842150430) (lf 34637770743823) (lf 34637770743823)) (node (lf 98531217785703672605851654) (lf 13825409102) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121032777) (lf 1098959680723976212) (lf 8121032777) (lf 8121032777))) (node (node (lf 10671546515) (lf 13423370312) (lf 10671546515) (lf 10671546515)) (node (lf 133602945163411) (lf 95668786282536) (lf 133602945163411) (lf 133602945163411)) (node (lf 100949364644900102929465358) (lf 1044951123436044330) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577380159482652917808) (lf 8560226089090658467876) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 417827) (lf 79169937899536) (lf 417827) (lf 417827)) (node (lf 66524279136297) (lf 123156846018656) (lf 66524279136297) (lf 66524279136297)) (node (lf 972894631594852500) (lf 7674512142180183867400) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3547567) (lf 9445804915917683802154) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3277089) (lf 882802288551755824) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 8265006115321614434320) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 105565532897432) (lf 11677564974) (lf 105565532897432) (lf 105565532897432)) (node (lf 1630359) (lf 8781397851398063046664) (lf 1630359) (lf 1630359))) (node (node (lf 110512261243017) (lf 3359055) (lf 9445669815625443835960) (lf 110512261243017)) (node (lf 1400875) (lf 7822239225953552613400) (lf 1400875) (lf 1400875)) (node (lf 35738356260913) (lf 864793391090106426) (lf 35738356260913) (lf 35738356260913)) (node (lf 1990885) (lf 7010564466812788293646) (lf 1990885) (lf 1990885))) (node (node (lf 5435957257) (lf 1008913528579162128) (lf 5435957257) (lf 5435957257)) (node (lf 131403384971431) (lf 6863008537417445982238) (lf 131403384971431) (lf 131403384971431)) (node (lf 128106595147973) (lf 1153044109281198088) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726091) (lf 7231889378995314442276) (lf 15906726091) (lf 15906726091))) (node (node (lf 972878684850667668) (lf 7379382255796850196496) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 64325255864357) (lf 105564391079976) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436465229) (lf 1098994319367241776) (lf 5436465229) (lf 5436465229)) (node (lf 2023543) (lf 7010591501604692099110) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1122437) (lf 3162411) (lf 9445669811227397324848) (lf 1122437)) (node (lf 1384489) (lf 116557896908816) (lf 1384489) (lf 1384489)) (node (lf 105015911211163) (lf 900825483422728244) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564368537) (lf 801715504489578504) (lf 14564368537) (lf 14564368537))) (node (node (lf 1187979) (lf 3408225) (lf 936856480001851452) (lf 1187979)) (node (lf 1053944579064430763) (lf 900803493458673688) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 141300197744817) (lf 900825486644019264) (lf 141300197744817) (lf 141300197744817)) (node (lf 7852564549) (lf 6567779561946705330196) (lf 7852564549) (lf 7852564549))) (node (node (lf 3422724115) (lf 1008913529518686238) (lf 3422724115) (lf 3422724115)) (node (lf 3288719401) (lf 864777994974527518) (lf 3288719401) (lf 3288719401)) (node (lf 7969930299079227113608) (lf 1004399484933111844) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 131407411798191) (lf 7231925407792333471780) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 1261716) (lf 711647914015047696) (lf 1261716) (lf 1261716)) (node (lf 101717107957927) (lf 100067101294644) (lf 101717107957927) (lf 101717107957927)) (node (lf 5436416017) (lf 140746078969916) (lf 5436416017) (lf 5436416017)) (node (lf 2056427) (lf 9445777892120896274470) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10134560903) (lf 3506487) (lf 1044932977064640562) (lf 10134560903)) (node (lf 57727112224777) (lf 86871619387416) (lf 57727112224777) (lf 57727112224777)) (node (lf 1564735) (lf 13825065012) (lf 1564735) (lf 1564735)) (node (lf 2056395) (lf 936823494652952584) (lf 2056395) (lf 2056395))) (node (node (lf 43433863667727) (lf 3285391) (lf 1153051255569743932) (lf 43433863667727)) (node (lf 34637904994347) (lf 7084306415907579953182) (lf 34637904994347) (lf 34637904994347)) (node (lf 97926681079912863791333380) (lf 116561655005256) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274535) (lf 7231925398996240449556) (lf 7047274535) (lf 7047274535))) (node (node (lf 14295441557) (lf 1597492) (lf 14295441557) (lf 14295441557)) (node (lf 864788446912544936) (lf 1008893186003435550) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 59928820162629) (lf 1004407181648838694) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449747505) (lf 936838887815741476) (lf 7449747505) (lf 7449747505))) (node (node (lf 6509813777) (lf 11543904272) (lf 6509813777) (lf 6509813777)) (node (lf 9076653869361651925142) (lf 1008916279237279816) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728659) (lf 1099005860212703315) (lf 1728659) (lf 1728659)) (node (lf 8657838145) (lf 1044928579018129450) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 79791760533807327459983364) (lf 3440961) (lf 9003083062545895768114) (lf 79791760533807327459983364)) (node (lf 101716705222821) (lf 7084333434206809341976) (lf 101716705222821) (lf 101716705222821)) (node (lf 106115691405471) (lf 8265042165009354391606) (lf 106115691405471) (lf 106115691405471)) (node (lf 8657838161) (lf 8781587002582412951560) (lf 8657838161) (lf 8657838161))) (node (node (lf 113811198697607) (lf 3539321) (lf 9003083069142965534782) (lf 113811198697607)) (node (lf 61027123585063) (lf 783713200071098398) (lf 61027123585063) (lf 61027123585063)) (node (lf 15503843527) (lf 15033368672) (lf 15503843527) (lf 15503843527)) (node (lf 108807751456828358694338600) (lf 9003056024455457079316) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 12282159239) (lf 13087211596) (lf 12282159239) (lf 12282159239)) (node (lf 133053390676114) (lf 900812289283096616) (lf 133053390676114) (lf 133053390676114)) (node (lf 114912858300559) (lf 1153037514493132842) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577896691) (lf 9445777891021384646692) (lf 16577896691) (lf 16577896691))) (node (node (lf 10773348921001831055364) (lf 9664102416) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 66524816023605) (lf 837765192095268910) (lf 66524816023605) (lf 66524816023605)) (node (lf 974937) (lf 6567779555349635563528) (lf 974937) (lf 974937)) (node (lf 3293449) (lf 7010564485504485965872) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597575) (lf 3227941) (lf 1071953475719888944) (lf 1597575)) (node (lf 127005338443943) (lf 7600959357463881646096) (lf 127005338443943) (lf 127005338443943)) (node (lf 1531963) (lf 11677925422) (lf 1531963) (lf 1531963)) (node (lf 6510288981) (lf 7010528434717234380808) (lf 6510288981) (lf 6510288981))) (node (node (lf 7379454317793297612932) (lf 3375445) (lf 9445777902016500924472) (lf 7379454317793297612932)) (node (lf 10994736881380318601250) (lf 7084387477402337886232) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 4362592305) (lf 109963645616186) (lf 4362592305) (lf 4362592305)) (node (lf 1892547) (lf 7674674275065304383502) (lf 1892547) (lf 1892547))) (node (node (lf 9731956873) (lf 878307490654584856) (lf 9731956873) (lf 9731956873)) (node (lf 105015105872015) (lf 7822239229252087496734) (lf 105015105872015) (lf 105015105872015)) (node (lf 128106595147913) (lf 116008006680590) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943787) (lf 9002776810074652622884) (lf 16040943787) (lf 16040943787))) (node (node (lf 1269787) (lf 684626316250775568) (lf 1269787) (lf 1269787)) (node (lf 64325524299797) (lf 109962437656616) (lf 64325524299797) (lf 64325524299797)) (node (lf 44535523123217) (lf 116010422599730) (lf 44535523123217) (lf 44535523123217)) (node (lf 135805928259766) (lf 855775192826740774) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 1220741) (lf 3309867) (lf 9445831940813982957616) (lf 1220741)) (node (lf 57727112241189) (lf 6198817661073102192664) (lf 57727112241189) (lf 57727112241189)) (node (lf 855786745484361882) (lf 1008911876090232884) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1008925627771322520) (lf 9002812823478508863496) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 11611021445) (lf 3514795) (lf 1153029265336860732) (lf 11611021445)) (node (lf 11879686315) (lf 109961363914776) (lf 11879686315) (lf 11879686315)) (node (lf 140750441922744) (lf 12885524544) (lf 140750441922744) (lf 140750441922744)) (node (lf 16443580645) (lf 7674584206371291693076) (lf 16443580645) (lf 16443580645))) (node (node (lf 12013723795) (lf 109964250415176) (lf 12013723795) (lf 12013723795)) (node (lf 3288670225) (lf 864777997927317534) (lf 3288670225) (lf 3288670225)) (node (lf 8560262142083443753096) (lf 122606552842276) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1076488969238724782) (lf 9002812838871671652388) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 86441664369572064459407374) (lf 6862945479326081286160) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 105015777091735) (lf 123156845822004) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709085573265) (lf 1044951124778221630) (lf 123709085573265) (lf 123709085573265)) (node (lf 17249034485) (lf 7010555475006696325162) (lf 17249034485) (lf 17249034485)))) (node (node (node (lf 11208351879) (lf 3277113) (lf 1153019369732145202) (lf 11208351879)) (node (lf 57728185999369) (lf 7379454317788934766616) (lf 57728185999369) (lf 57728185999369)) (node (lf 35738356211759) (lf 123153356161076) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510321749) (lf 1098953083654209544) (lf 6510321749) (lf 6510321749))) (node (node (lf 87420906365067) (lf 3482023) (lf 7674728344649111994430) (lf 87420906365067)) (node (lf 26941189316623) (lf 756691606870229022) (lf 26941189316623) (lf 26941189316623)) (node (lf 125907571875973) (lf 13825065036) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638257863) (lf 7010591491709087449108) (lf 15638257863) (lf 15638257863))) (node (node (lf 1237015) (lf 107215269232704) (lf 1237015) (lf 1237015)) (node (lf 864788446778294416) (lf 837764099965665320) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 12249124497688531386436) (lf 1153044111294464038) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8657936465) (lf 1098968476816998436) (lf 8657936465) (lf 8657936465))) (node (node (lf 6510092313) (lf 783705505100316688) (lf 6510092313) (lf 6510092313)) (node (lf 1515577) (lf 116559775957068) (lf 1515577) (lf 1515577)) (node (lf 102762089264516544363790356) (lf 1071986467847127148) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3187075) (lf 1153014971685634090) (lf 3187075) (lf 3187075)))) (node (node (node (lf 79791760605869320014209028) (lf 3195205) (lf 1044936275599523896) (lf 79791760605869320014209028)) (node (lf 128105521160357) (lf 819738698689445912) (lf 128105521160357) (lf 128105521160357)) (node (lf 105015911309487) (lf 100063611813942) (lf 105015911309487) (lf 105015911309487)) (node (lf 140752589668568) (lf 9445777875628221857800) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 7600842263877932630150) (lf 3383707) (lf 9445777908613570691140) (lf 7600842263877932630150)) (node (lf 97318524510375) (lf 8264925058224903012382) (lf 97318524510375) (lf 97318524510375)) (node (lf 57729259987013) (lf 950352988990685192) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108541542568) (lf 6789149506826970382372) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 3825410069) (lf 14227767331) (lf 3825410069) (lf 3825410069)) (node (lf 31339638579221) (lf 92367030222888) (lf 31339638579221) (lf 31339638579221)) (node (lf 131405532717255) (lf 1004403883784994864) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315699) (lf 765703200144965670) (lf 16846315699) (lf 16846315699))) (node (node (lf 125905692598437) (lf 8264961079325340647440) (lf 125905692598437) (lf 125905692598437)) (node (lf 35737953443865) (lf 6863008546213539004462) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777875) (lf 7674584199774221926408) (lf 1777875) (lf 1777875)) (node (lf 3244303) (lf 9002812845468741419056) (lf 3244303) (lf 3244303)))))))
set_option maxRecDepth 524288 in
private def p32997 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe046f791791cf1477e14b8e3b0f1e477c8b1826523c3474472351df85a61e3c71691d11c8e099470982e105be39dc6f3871f0162476616182b8902f235c40b51d186f6395a8bcc04509531b3410442978f1e38b414b8def008a12a410486c30d9245e473948c3876a398a254c2971bde04f402282370f1e474471091d90952391c132827f2386384c8b18e73074a470436b9111107220ec34e86a10d4a1dcc3bd87bb0fc21f8c73c882911861ab410a91730016012c6f38691004e1c3c0d98e77088a0c9439e44a9852e37bc25491110ef6466e8cd8e7889534744710878f23ae470441b87df10c2477c72b8393095239e238ac7150e2e1972254c78f095238b28efd1d11c421e3c8eb91c110721f8441488370fbe21f41d282971bde395c73a81ff046e1e3c71683931cf21d7488a8e730db609a4709912f22e2084410984fd0bb217ac000800b0d0a477626c8e6ca3b71c4c39e51d79c42475c71651d9a3a20a5c6f7813d231e0dc473c83a52386466c72351d7a2c60b5c1e38e62a387388411b878f2385474614b8def027a0b148e8918f06ee47563bf87caa3a30b1473a8e5703fe1e3c7168431087a10ec15382ad055e47443bd8e790726391c13f91d38eba39ca8e8c78f1c5a395c73184970f96473e8888e63027a01146878d11239e4744266865ca3a31a9c013822b0d4e009c3ce817707b5473e888813d008a1e3c7168d0f1a22099420683b907761044709815d05ba17a44a4861b0d4e13ec0134297852e388416191cda29e1b3473c839f1cad46c673a8041233d0a5e14b83a52362472473c83991c8e472e13f8e730f1e38b48bd914ea3931b343bd8209002e0dd28d8c78f1c5a46c4723827f238f39cc1679178a38b20dc3ef918b90c212a63e28451095239ea14bc297046e1e3c8c591b11c8e470e132827f1c26458c73986d7042620a43f0883923830a7c8dfc70d059e39d28d8c3911cad462e8c591b11c8d462e14b82370f1e099413f8e1322c639cc36b821310521f8441c804104121b2473a8bc18e1a0a7a3c7c2c92316391c5e08def0f1e46c61cc91b0a37b20a48dcc8fb10711e3e3c78263237146ee17f82b6a3730b248dbc041040146d609b8366a2fb0ba48be8e20a36706a4221517d85a60bdc17a917ca36339e4366914ea35f113414e91ada34621828d5d11702951e3e3c78e790d9a0b248a7c04104111e3e70982c90f1e39cc5dec27b234929ae2518a6a8f1f0b248c58e470f4a1ab45e08def04921b5c3c786f709fa453c3c18d0f235217cc5de51a98992012436784e4a29f17642ed8e6d11c7132402486cf09cd1e3e164918b1c8e1e943568bc11bde232c3f088e30f1e176c8a751a78e320aea8a7ce6d101b01248a747e78fce20328d2c6c30405468e47c8836a34339d48cfc6c90411467641488fb10992f0602282c92316391c10486c30d9a39cc73c8bc123370e4c72b4bc19cf21e945e051998e8a39da8cbc00906d1465631e853ca32718d42f8519191d222028c7c77b06ed462e020918aa31b0c0415a518b84ee08028c4c0490d9e081221bc4370cb9461e474881ea30b1c8c05a82baa3071b343bd8377002e08228c0c13d06ed45fe16f82e122fb379c73b80b10e3e0ae28bdc6c922f31d7473a517786e20dcc00b8697041145d6319867ca2e707b402882eb0429040e36d912e8203040400d8102a2e31dec3ca4a279bfe395c1cd8dee943f287c2db85a9144d287e8b88a270b2e287a8b8c5b10b4a33328b7ce571cf61294723516d834a06a41bb516b93ea2a340378c46944f289c2ce8a1c9dd73bac760839f1eb13bae1ce83a11dd545a602786d704292d8e5b186f317b1459e149828b0d861bf2447c0b50cb91fb638c82bc8fd723bc47888768e0f1c1c56c86f1168d17ee47988f50fd61fb444788110a2217ec0c2516591be223a8b1ce131c5a0b5471051618cd618e42e0867ca2bf2c2456fc6ef1625038e0718d8a8e0f1bcc3778ade8e0b1c1c3498704a2bb19ac2e886330c3544e612282391c01362e0d181c48a4f19b489c45178a4e145c30d4d899b16362430d515ba2b61da43b19098a2b7402c3ad900ca2b3453439d5157888e1ef63de87bb0d4d455689981cd22a706b4013453f8dae085a29cc53f0c0614e28a8c4c90bd61b2c274514f8d9e08228a5c2d3019a452a8a6c71d0e3619728a5ca4301a2293a8a4c1a5034e009a8a3c63d0335451645b914391fa22828a0c5430ab944fe2a5858e91371fb444d513d8f7244ee1538444a27313c42c6513789e219ac2dd8588a26b1ee43e547439c16389c1248e2e8e831c7c15e44418e861a6c3a0419d856a0ae40d487210e4619720c9c19d0c0e064a21fc4410cb610fa899c16f03560732898c323046944be35f86fca25b1a6c349912b81821cb2894c7290e561a9a893c1af038d44961b083b2a247058c0a48184a24313142d985ad09ad447e31883f10f5944763a787492195446688c911d16ae075451c511d83b207844db5119967e331c0eb8a188c83190459f8cc703a62aca320d11916ae074456745f58b9a17d432085e0a237068c0e34c71a23a446c63883e5188144765598a9b07c22a3288dc3f507d230aa88cc1df03b2295288bcdef02fe391a88ace771cea1d2c71640ab815602bc32e5113808a0822178c1ed05e2108c14f5111827a0dd2887c1e903ed) (ReplayFast.packedGroup 6 0x45ec3c782930db61a2c72381ff22fe458c7098e21046e002c716883710721f7c3f08845105245cc6f38e5709420d0c083868c8d1745ec3c782931c8e45fc8b18e131c5a1a2436c8e7711861a2c1d283a9075638ec731884d106e1f7c42287e30942395a426d17f1c4207b48e082a1083e029c1b98de70d420c9490047e39c8e384c34583ab1cc60ea471d83a522f61b6473b86d103fe45fc3c79163046e002c7168343020e47c4346c32517f2483400e80fb08ee1cf435083728d1745ec4618e130db239dc345878f0526391c8bf91631c4207b411b800b0d1a001c00680a70422379c41388290fbe1f8472b8845107221348e08369083e108c71d8e63064a2fd4900801d0d420dda346d17b118607f470986d91cee1b4434686890d0a391c0ff917f0f1e458c71081ed046e002c71687e3054238ec41b88390fbe1f84422885b10fa20a41088001009601446f38bf51cc6126c8d084071bde05ec09e815d22ce009c2ec84fd099247725fac1ff22fe1e3c8b1917b046e002c716832517ea12b41a18bf9020e11ec07d51a1828a45fc3c791631c4207b48bd82370d120a8441b87df10b6391c0058e2d09364842461c041242907fe90c91a103fe38ec4618021002a45fc3c791631c2638840f6917b046e09fc73982090dae1a5c109921b874a0dd290cc8c3002a48563c7917b05261b0c10452139cee0c946f351a19186029400a917f0f1e458c71081ed234107fe46180a5002a45fc3c791631c4207b40ff91a190521f8441c82a10e1a46820ffc0a50fc607fc8bf878f22c6384c71081ed22f608dc716821322e60ea41d68de71c8e398c13f8325232f476473947e3a2fe1e3c8b18e131c4207b48bd823700161a2434586d7054239cc41c883b04fe1f843f18e471052213c1d491970421482647f88ea918702948bf878f22c6384c71081ed22f608dc46182cf1cea1c3405482a11bce47ce41d91e522e5230e8bd823722fe1e3c8b18e2103da029434482a1106e1f7c4228e2d1cae384c36b8e7304fe391c25091f3068507fe72b921303fe391c904802122fe1e3c8b18e2103da48548e0841f0846230c1b852159c2645ec0ff8e4704fe39cc36b917f1c4208dc41c87e1105245cc0548de6a42745fc3c791631c42002c71d8e57084a2fdc0d987bd8f72111a0ffd17f0f1e458c7098e21001638b40ff8e3b07522fd472b842509422fdc5fc8473087d07fe8bd920903fe0294010917f0f1e458c7098e2103da08dc71692131cae128490a837106ee0e9434e821310521f8441c87bd0542485e3878e76a42b395c052917f0f1e458c71081ed0016107c8d75213a2f648240ff917f0f1e458c70986d10db239dc3de8e56a423445c20347bd804245fc005878f1c5a12845fc87bd241f482c1bb47bd804600840d987bd088a11cc906c37524171a8439e5209a2fe1e3c8b1800b175d45fe161917f0d86453a902c00b083e113c72b517fa40a45fc8bd878f1c5a39cc1499207862e4762902c2c30f1e02b415c87190e3e4452900c6db0e7947ee16991f900a2398c8fd8214a2ff0b0c8bf51e1904e23e44228342a2ff480438f91e122fd4806900917aa4071dec73c517fa2f645fc900c27f1ce61e3c71691d98ea239da8bfd17b04fe39cc1328e130dae07ac11b800b0f1e38b48ec8de700a20b7c10a88270fbe21848bf831b1cc6395c24b844ea3b31c7c058831d23b145fe161917ea3ff23a4432517f80161e3c716917f175d47f602286cd058608220e1c1c301f547ee36c831b1ced47e616981eb0756084c10886d900a239dc18e8de6a3ef1c8432e51f591d2234a8f9c0a923e3043c6f3517b808245ea425c8f91095204e211844c8fdf1fbc40948e78f1a05343f388e6a3c7478c3c651ef8d86081a8bdc2070d8645ea8f6c3211cc547ae3648206a3d320dc3ef88610899479e37086fea3c717642ed84e91cd9477e030861aa3af132427451cb8db61c028e2c8d711c9460e02f8230887b02c43a0437f8dc239ca1b1c6cd0405002e1bf836306fe10f400586cd236e39e47108e57084a0e4c71d91df1c8d0dfe21e800b083e47148e58e4706fe38ec8c18e790732475a8f0c41f015a0aea8ebcdef008a04f4104869706ed472e8e591c5887a002c1618e21238a38ec8eb8e471cae477e20f84231cc60ed41b983710ef604f473c839f1bdd475e8e28e3b087a002c20f91d39cae0e441c98def239f39e48e6c13d231d471621e82c30016388446ac4251cad1fa63f488d4a33723e4413443d8f1e38b40f581ed03de384c7108e3b238a0994723919b03fe395c1c88393094237bc73c813d231e1dec15682af054e10c421e843b239d466e0f58e13238a099472391cd1bde011410486cd233547160f68e21236f0b0c8db400b80161e3c71691d30d92080c10382c5002e011472b8e211bde0e7c1c28e791c761dec1ba91d7238a47028e9c00b06c639d43c78e2d0d86474a8e1c0490d9e081a8c5c6cd06c7010410342978db61bfa005c2971c7647848f382c323ce09fc73982651c261b5c8ef82971c7608dc71091c323820d8c41c87e110520854005918b1cea1aac8f1518ba3be479c71091c1106e1f7c14b8e3b0f1e38b472b8387231639e28f3c041052e38ec10486cd1cf20e1c72b51e58fc620aa8f1cbc10e1a2104463c6910fd2231a8bdce730f1e45ec716437f86fe)) (q (ReplayFast.packedGroup 6 0x2c6ff81e90d7200c40fd881f11d2219427486c10d8e39cc73a845308aa1d1421184931cee398c187848889d3176c73685d9004a005c27451778e1a1c9a898c4b3061a0d725b9c2bf0575239627a802690fb1dcc0058dff03d21ae401881fb1042235c472878a887713142ed84d8827f38b40058dff027e08e47098237076e094473986e10466018c032801d1a1e344421d8374909b07a4053829d107623a440f81fa88771a5c3be861b083218f4381413f9c5a04fc1db887d083e10ec16991771c422dcc426800b1bfe1a7437286e11cee39cc358913096e7107c02f8b731bcd45de716813f10fa10ec18b8e77222a1d447398baf8d7a09cc8f3443b876e10ec5d7822d046a09cc3729196a263002c6ff81e905b61c3c14f883b11d2207c0fb8031222237ba5d7c3b715ef00741ba443b883e0edc688869d046a018c02f8de716e63884218843b06d6398c0e682e3037a2bda5b9c00b1bfe07a416c80a7053a20ec474881f175d21f609f83b716e644c434e887d0469454639f81b90ace0372898c3b706e52fee34d86a1046a00741bc4b73827e0edc5fd887d16e52fee09f83b70d3a0dca5b9ce2d027e0edc4a3823304e62fec710884d9cae0edc5b9881b11f220dc42680a71bce44c418f914f9cee398c178c70f05e12fee7398e2d240e04fa426c00b1bfe07a4150884d0e1e108c8f68e76928f0b4c4a38bf58036008411a869d06f1251e1698bf5046a007402f83791bce1a8416c894697eb0b4c34d86e5057a39dc16d8e20827f38b4709813f05a60b7c8b182e105ba379c73b8e6301621c7c21882bc827f04fc47c881b175f395c5b9c00b1bfe07a424b8e790ef62dcc73a86b503ea07dc51380351cda1b2c2f5879496e71dec42d800b1bfe07a46878d110d8a230c0f981f7144e1aec35891111cda39cc1dd84c9008e17ac28b84e691871b140058dff005200d40188e6d1bde13242f584e8892f07a435c839d03e904fe7098e2d027e20dc413800b1bfe07a41d288c304221b4434486d9000e014473b8de70542388438f831d0e7904fe7098e2d027e0dc41ba877b1cf2002c6ff86b9083e07a45b98e210862398c72b8497073a2b540fa4b73906e209c14f829d0d12001c10a413f906e38b40058dff03d2005c012813d1bde00c409f8b7306e61a5c3b9877b1cf21ae41d081f91042235c472800b1bfe0e8435c91e296e7107c0058dff1bde00c40f4829f1c4210c47318e57144e125c56a81f2827f002c6ff813d1bde00c441b88271c2638b40f486870d12084c10a800700a2379c09f841f109a38842188e631cae289c24b81f915ab207c47488d590ca1132426c1e9053904fe343800b1bfe04f46f78031027e05040108e2d03d234441b986970d3a1df43bd8e79074207e440f88e910ca21341478b6716e62354710870f1cee0c947318467038e2b524a3c2bd1c4121360058dff07421c246878d11109a0af4710870f1cee1cfc2c2861b0dfa145c31a8e6d0bb62fea426c00b1bfe00c40f4868703f2207c474886511aa38843878e77053a0c944268e6291ab0c647318e57092e1152461c00b1bfe07a41d283b71c2608e4109487d803a0dc242dc3b9027e0dd23f0c6c1082a10741dc83bb031e1f7e28b861b0dbe1c0a3c7c6350c351a3e370800b1bfe07a40fd81f30d5208dc37f468d80ca08ca345c04722a10dae0058dff1cae289c1c1839d1c7639e41db81ff8ef64442005c78f1c5a45ec0ff800b04d2471a14dd1e90545002e8bf8e210d16002c72b41b1836606c4013400b8f1e38b48bd81ff04ca391c250917f1c42002c5dd836b1c7610945dc843f08e611d414d8bae86d71e3c716917b03fe099472384a122fe38840f6800b06d6398c16b842323d20a7a1b5c1ff22fe3884005878f1c5a1a341e3829b85b60b6473b8de70dca017c89841ff8f1e38b472b84a722f61e3c14d827f1ce638b43ae8e75059e45ec14d827f1ce61e3c11b917f1c42384c8b186d706d621143ef886103fe002c5dd840d240a45da1b5d17f1c421c3473a86c9229e45fc8df8e2083ff384c71d917b046e45fc71081ed0f1e458c14d827f1ce61b5c1b588390fc220a410983ad1cc645cc6f38e2d10b61a3c8bd81fd22fe1e3c8b18e2103da384c11b829b04fe39cc36b8e3b06d620e43f08829042a012c0ff800b128e395c013842517ee06c43de485ba2fe1e3c8b1800b175e384c8bd823722fe38840f6878f22c60a6c13f8e730dae0dac41c87e11052084c1d68e6322e6379c716868f864a47621b5ce1322f60a6c13f8e730dae45fc3c791631c4208dc00588d506d51a2e38691b086d707b414f829d0d1e001c0068215233a0daa14dd17f0f1e458c7098e2103da45ec11b8e4705261b0c345829b1c760ea410988290fc220e48a7917f1c4207b446a91c085371a2c723917f0f1e458c7098e2103da45ec11b829b1cc60eac10988290fc220e446191c1109b108c72b468d8d1a2eea14dc29b118521160f68827106e08543f1c00705411a365d7847908ea45da14dc29b0f1e0b3c88a429ba2f61a2c3c782931c8e45fc8b18e131c4207b411b86db05360e94109882710521f7c3f088451072470420f868d1bce029c3f1468d874a0c945fa801d241d0a6e8bd878f052645fc8b18e2103da1a348e0885b0536213242dd17f0f1e458c71081ed0d1a1f8e8df82a08d1b) (ReplayFast.packedGroup 6 0xe3c0fa881d11f6217425184072302445a29fc2bf1c420a6c70980291c8e002c6ff823b03d20b3473a86b51cae0e3c0fa881b11f2209c41b853f1cc6207c474886510c20d3c1a28a27083e1222513c0291c8e128c0058dff071e1132422c2ed108921860058dff03d200a47238e570d6a0e3c11d81f51042235c40587090d42218420f837910fb04d409e886e908b1b64422486f801637fc6f780311c8e0e3c8d54861801637fc0f48e471cae1ad41c7823b03ea206c47c8827106e14fc731881f11d221941519197014e379c090883d22de113a41ec4b706b914fe1d5917a853700a4723800b1bfe395c1c782cd1cea1ad4384869b057e38840f4853f03f607d400182371056398c24a8423053520ae18383c7045d14fe72b8709001637fc0f4881b11f220dc41582a3083e14fa415c81f11d221940148e47001637fc72b838f0d36029c6f3805f06121a3e11a83c71cc61254409453f8e12002c6ff81e905460a8421182d31cc60f1c5fd44e98052391c0058dff03d207ec0f986b1047639cc3478e1288df0194118414183d208ec17b8212827f002c6ff82ff0602384c731823b23f100a609f814108de13a41da80290926395c1db8e13074a107c29f87e1857e388229fce63001637fc0f491bf11f22184228446f9a2213a41da8029077204fc0a091270972103c2498e57076e384c73183a5083e45f429f8e210fc221bc41c88fb10da11ba3f0ca6715c6074c3408bb28a7f13a41db8e13076a398c8be8d1100520ee409f912715ea06f46f3830317690dae36287c6828313a4014836d07760ee409f87e10016289c72b841f0a7e002c6ff8def0062289c0f48d0f1a2207ec1b586b91ce6050473c47e1827e20f41668d111a1e04fc014883d105639b48f18e2109d20edc70983b51cc645f472b83a5083e002c6ff81e9237e23e440d887d06d639cc14287e090fb002c6ff81e900060a7441c88fb10da21f28f1c6c722ff1c64396482b907a395c27483b71c260ed4731802906da0e940058dff03d2133c35d8035105638848bf881b11f246fe413883722f545fe72b800b1bfe07a40fd81f706d60e7411b8e731cf21af48df486f801637fc0f482f1053a39dc05383111bcd20ae27483b71c260ed4731917d107a395c01483a5083e04fc0058dff03d21c6401f80ad10fa031415c886f02420c144748de71cee20ac8bf483d907a39d28dfc7950dfe1c142f486df0a6d20f627483b71c2600a41da83b9027e395c1d2883d233b0afc574c1a90f72111241ece6322fa00fc0058dff1cc6107c0f48d1110fa21c446b883d1782388405680c50242449c6f38499037a2ba243ec03f233a0314054887ca33b048443ecde70932145e0de846c82831afc0a044e9801637fc8ce91d91cf21ae4014841f03d2395c8df851710fa39d409f84e9057e3884386919d23b239e472b91bf001637fc35c8029083e07a400182a3107620dc47488f9103e21840fa844f046e124c20a44e990fa46748ec800b1bfe13a40188def23aa4442274d19d09d246fc72b44e9801637fc8ce91d91cf21ae4014841f03d207ec40f88e910ca13a471084311cae398c24c844e89d3206c47c883710fa39d40058dff0052107c09f81e90e1a2f0415182d309d2029c7318de709664776090835aa38f468c40d487d8052471c0d4887ca3b31dec1ba44e985de0ba42748de700be384a8e3d19d23831dfc1ba48839166220a43ec13f059a21f28dfc00b1bfe0e749018374a343466c40d5197801637fc0f482d3061e485c14f51858d2e239e350872c86d7002c6ff86b103d20daa43ecd0f1a2219740db871722221a5c39645178a7e07ea1b5c1fb03ee0dac28b47df89e614f229fc81f11d221942294517847e384a274c2d305d2384c135822c82830a143ef4029827e002c6ff80290926395c29f8e73050a05041dc83bb0a2e39e41ce84e88a2f1dec8c7916d232d13a60058dff03d2343c68886b908aa2194474881f03f600d438285171cd9050672b800b1bfe0dcc1b887730ef604d40a0813d1cf237bc51386b9006213a4473453f827e00a425c8e7b001614fc1b983710ef604f473c8def144e1e8443e453f801637fc358813f0052395c2598e6303d20e941db8e130dae08fc29f881b11f2209c41b9185042e45ec0288e210162379a29fc00b1bfe07a40fa853f03ed46160058dff03d2209c41b821322f60b4c17b8e210e8239da014c00b1bfe07a48c283a5076a0edc7318e13005214fc8d08e730d621b5c11f81f7103623e441382170426014416982e905ee379c710843d1ced46868c283bb077204fc6878d11050a468473c877b231e1afc09e87df8f2a107431b87df0bdd4686014800b1bfe0e7472b453f801637fc0188def027a463c72b839d1cf100a68c283b71c260ed473183bb07720e9409f800b1bfe07a46878d11233a0ddc8c786970d4a39e435c853f03f607d40148035047e39b4739851709c914fe350800b1bfe07a440d88f9104e468473986d7047e14fc109805105a60ba46f38e21236302c415e51a18d3a1a5c14286fea33b05048cbc13d036d46160058dff03d20dcc1b8877b026a04f473c8def0d7200c41d081fb1042235c405814b02f6105a8bfc6d900a208628bdc2e908460a7c14e8689000e0862274c0211a1e34448bd84e91c4145ee15f8b73230a47da274c5db1cda))) (q (q (ReplayFast.packedGroup 6 0xa472384950016145c14880dd0f4639d434288131c411e8e2528237095e207c47488650f4638842118a268f4700a40058517052239cc06e91bb0e3e4662342c7192375145e11b826f1c26395c06e917d0052391c1d584a5001637fc0f484af103623e441391bf0426388436c91f91cee0ad638f82b6827f04fc73180dd0052391c0058dff03d21a1411d8255056a384c7398e2106fe379c17780a71cae12542118a69053a0fb441c88fb10da145a342c4a5170104fe2528e631cae04fc3428e210f460ad606e80291c8e002c6ff823b04aa384c73986e105691a160148e47092a03740058dff03d2108c5af823b04aa384c739837f1bce0bbc053829d107223ec4368685074a145a342cb5f178a0fbc5e7413f8d0a395c0148e471cc612540bd84a501ba08dc1a484af1036207447c88fb104e20dc42e8407027e0e941d58e211c26108c1788bb11cee0bbc3728de70fc3017c11a46859cae00a47238e63092a129406e8bcd0846388434282370f4712bc40d881d11f223ec413885d027d1a160148e47092a03745e684231c42002c6ff8b610d0a08ec15b8e130d360ad2342c495001637fc5b08bcd0476108c70982ff1c4113a635e86e104de1bfa15ac2ff056a006c118413f82f6129473180dd0052391c688813f056a0adc00d80150042008c05886a10e3e0de46f38e77074a05b417d840722aa2ec422e8ae2894b00a48e98e4688670f1c370826f060e08ba06ec0dd0fc10a6e1e5879e81bb0a6c014800b1c26391c6ff823b1cae0e3c257881b11f20a9473b80dd22de207c47488650052391c0058dff071e1152152c70f10890376152834f1cae00a4723800b1bfe0e3c14d8e13047612bc40e88fb10ba13a429f8de7061a03740bd8d0f1a2210cc2518407074a2ecc8a642a59cae00a4723800b1bfe0e3c14d8e13047612bc40e88fb10ba13a429f8de7061a03740bd82a505da39dc2528e7b024220f2252c00b1bfe0e3c252840b0f461e9c73c8e73086b1afc14b42a59cae391c0058dff071e08ec274853f1bce0c345b7429b8052391c0058dff1cae0e3c0f484350536095473986e106fe20ac6f38e63014e0bbc342429b8052391c0058dff071e03740bd84af1036207447c88fb106e217414d82a5060e0c2c8a742a5801637fc0f488c3045e007402f869d0dca0de46f38e77083e029c38782f3054910d60148e47001637fc72b838f03d208dc1a284af103623e441b84350dca21bc3fdce771bce1a3e38782f3014e0a8221ac0dd02f6395c11b80291c8e002c6ff838f095e207447d885d0536206c47c87fb106e0d141a781e9046a0074025805f1bce029c21a8e630d1e0bcc73b8371083e0a8c384873c8d1f029c0058dff03d20a74150841f0e121c3c24391511ced10d6053845705de218214dc0291c8e002c6ff838f074a0f1c20384951cc5037621a8e1301ba017c184829b057e38840148e47001637fc72b838f095e207c47488650d1e21be02f88c3053600a4723800b1bfe0e3c257882111ae202c40d88f9106e1a7434f82230dca39dc387887d0052002c6ff81e906f2107c15180a5001a009c01f886e91870a6c0148e47001637fc1c784af103623e441b8231045a1b941e3914e86ff0c24370826f23050a6e0148e47001637fc11b825506fe08c206ec4351c260a6c15f8e211bce037416982f30e7f39dc343c6e50e79037615f8e21014e10d4709829b0052391c0058dff03d2395c1c7868710c20c1c1e384af103623e441b87fb05420a74387841f1cee1b9439f882b046a159c1a7804b01ba06e424344af801637fc0f484ae90c3002c6ff81e91cc6108c14e883b11d2207c0fa86b5059a39d2343c0291c8e002c6ff8e57071e10d470982bf1c4207a411b82551ce61b844158e630d0b125421191ae886b0afc71080291c8e002c6ff823b09d210d46f38bf90a7f014417581e90a7e0854342868903ea471c533453f83d2209c41488f911f6206c41c81f50d0e299a274c00b1bfe08ec0f48e630756395c1c791bf11f2206c257c1f5092e07cc35a8e79118639d221ac0291c8e002c6ff823b04160a6c15f8e211a1e344443084af09d239dc2198e7b0052391c0058dff03d2395c8b7838f059a39d435a81f5103a207c47d88e910ba2194227841f0a7d10ce1868a77088212342c1843508661972274c0291c8e002c6ff823b03d21c3c17686d9108a084c47c8829103623ec41c82a1000613a45fcc38f1cad29de1868bf8895f0c34430820b053600a400583a5095e46ac53b8e7717f34804148844101d220f253bc0291c8e0afc71082ed17f229dc2518e5697f300a472383e507d22fe28d5c861091d39b607d805d0c3512be73d8861074a00a4723800b1bfe08ec14d82bf1c4212bc73683e5222e45ec20f8e572356473e0ff8e78a3572b5424b486791ae219a8bdc13d06e139b672384af061a002c6ff823b041629dc52e82ed0522480473b4bb38866070424348618052391c0058dff047612dc1a783531cae0e3c52c80291c8e002c6ff8e57071e08ec6888681137a00a4723800b1bfe08ec0ee8b7c8a7f00a47238409080e1e8c8e79116853700a4723800b1bfe0b3473a8e570536384c11d853f074a002c6ff81e90d6a00a4723838f03ea207c474886510c2107c51348618d422182533c0a705d60a82430c00b1bfe07a435a80291c8e) (ReplayFast.packedGroup 6 0xdc04c51bb8d3a1bfa2f6c5d10f2617b28d7c66f0346038c8d5c1b702b6054c8ccc0b7004d465e30c8196a32719b4278861a911b0e641d08f4290d719bc43548818a3e186a413d1f511011f963f2888c8a1f13b48a0850f104e224a8c6c20d1f5545fe415850c8fd71fac258517d8f6e1ed435351758cb61f2a8b7c8f11119213e474884ea2c70fbc8a8c7990f61177e2e685de9c2f19bc70b514f8cd619fa893c4d121fd449627685108fcb23c446d4011802222cc3f2511784be381a88ac1931f5f06540b684149cf7185c0ca4e759cea23ca73cc66b1c2f18ec33f4e039cfa380c11f8e16912f23fc44b4e778db61cea73ac76f11bb237c46e4e2d9f1e3ebc1c58f028bdb136c2f64e218cde449a3a1cf8904be1d0a421c87b1085384e68887ac87ab1e0c3e343d387a618641ea4dff82ae05b431b8196903f19bc40f4def8afa04026f3c093228d34468a188ec9a1f0234040802697f71e243d640df8cde068c0e280e301be049c422819497f317448c94bf58c7a065a429c8ff10a521be0d1866f02d218ec88d8d8b0cfe12d443781b6979f02a40134bcd8e261cb25e2c7ad2412214a453c8ff114e17f243cc87b10f12eee05480c497671e641f3912497631f6c33f4b618c5a1bbc3d84b5f88e612ea5aec1a310d9189e31385b30cf11c06370870095cb02ac0134ae381022b5605b884494ef03b40134a6b8cde11dc8934a698cb61f1a513c39d1e81251e3dc87c691ab0bcc80f45f18ba217c2461c5d10bd922f645f88bc81471c4c17840a18142004c05148a18d7a1c02445c75d20fd21f61f283b290df066c0548055108921b6337847b02ea071a071c17301c521ae0d680df0389216643d885890cb1c6415c486182ae06da42ec46520d121160aa8151004d20f6278853c906f144c415c8a1104f23f4445481f890205d4893481582d2065a408c8bf10291fee45e88bf11e91f8e335917483ef00d40fb47e18c6a17ba3d1c82711f21fc239fc6e90dce186a384c71f0e791a36374868c8d0b10541e2846f8c361ba4237451780b208c2252c8bf102103760148e3b001603746ff44719096206a226c6e108671af437f42f18d7a1cb216bc2c122fd0a9635f86fe800b07a41b3800503f503761c18e568053002c6ff81e90052391c06e8e2d049a10cc252844d103623e441382d71c260bc42388e63054a388418c91fb1bcd0a962388e6305e20b5c7098433094a113440d88f90052391c0058dff01ba38b412682a50a7e484a238c2f105a60b5c7098433094a113440d88f9106e209c0148e47001637fc06e8e2d049a07a41d591f90426084471086890fc50bc60148e47001637fc06e8e2d049a0b5c145851722c610cc2528b6685af10cc252844d103623e441b80dd0052002c6ff81e905ae398c1e3847117f62fd417882bd1bce38843478e770dca08bc900829488e30b5c7318433094a113440d88f9106e002c6ff81e906260c8418f87fb1c410bc602f84af052a08b216bc0291c8e002c6ff80dd1c5a093421982d7074a251c24d84a5089a207447d884706860bc45b38295095e47c2178c0dd1c5a10cc16b83a5128e00a4723849b094a002c6ff824d089a206c40e88f911f620dc423834308e238843428de706460bc2342c0dd021e38b2238c43301ba1a1216bc0dd08660b5c2388e210d0b0c5c88a82bb8e3202b416382ba88e30b5c16980291c8e0374716849b086612940058dff049a113440d881d11f223ec41b884706860bc419191f085af10cc25285171c42113440d88f9106e0b5c178ce7705e2395a16bc6850052391c0058dff01ba38b412685171c420b5c24d8433094a113440e88fb108e0d0c083881b11f221ac41b81e90d0e39d438682a1014e379c02f80fb037211c2343c6e523b51a1606e8e2d0a2e388416b800b1bfe10cc252844d103623e441b81e9014a0a84384870f0e7d145e056843301ba1d0415e8719222905061d586d9028112be37087e0889b00a4723800b1bfe0374716824d0f4510ce20f80291c8e002c6ff8e57071e037471684a1049a2b5425742b78e320ada06ec0dd1cad04fe056918c81bb00a421980dd094a12bc40f88e910ca391c251845481bb10cc09f80dd0052391c0058dff03d2107c2188e211cae0e3c257881b11f220dc8cb844d1cea1c3428b82a2889b04fc2188e21001637fc72b841f0052391c1c78433095e206c47c8837232e03740f4844d053a145e05280a70a2e379a219c13f0052391c0058dff0476095470984331ce5113609f84311c42037401482d3089a006c0548de705e60bac73b8e130dca0f1c11a444d85a6395c28b8de705e611343898e768a2f391c09080c5002600fc07d8477222e064c535444d85a60bcc1758e770d0e384a1e6c0ad057104fe0148e47001637fc5fc813f0d0a145c249841f1cc603740148e47001637fc68881a91cae113443288e9103e1e8c11d82551c2639cc1e6837f1bce07340de8ae48d0b145c09f882b046e1a1241cd1ff103d1a16249841f0d0a1e8c40f88e911aa395a342c0291c8e002c3428dfe9057037441580291c8e002c6ff868516b920ae0148e47001637fc11d82551c2639cc3708233003a0dd4409c6970dfd1e8e2578e568d0b0e541cb91cf1bdd145e0058dff1cc603740148e47093a2fe45dd413f9cc604fc72b84a5046e12bc40f88e910ca)) (q (ReplayFast.packedGroup 6 0x28e41b0833b20014ad632f85e1228622dc3328a3d03ba16bc56152b3990a4a4c0ee8a37195a4a563cc8a02a5274a645668cad8cbe384a642d2970f5a23ac4298c851c26198c6734c8595923214655c1631765326e0e78b5098d307740eb8a510b7223fa4cdcc691956074c4cd8c9b133132ae4d989b1193716b447f4c6993fe28a4519879925592cc694a9292965b19ac340865d0a9e2a962bb8d8b0921282e3e48725034a175c0108a0b195a2aa43128aa5196219ac5d886810cba18e42c88541194e3274331855a954b074c0ee8b31256e283a505c7c70f0606942eb8021256a4acc6348aa50c62447c47a84a5243e326c65581d303ba2cb450592b78cde071432e80e90a9d326e0d285d7004219ac5d886810cba18e42a78c9b0b7e01bc50552b58f3231b2959c6231c26198c65452ab882606a401f815d004204f495584b508ea4a2a947ca8d251e2c4a958c623255f1e24956c6631c254aae209803f02ba04f40d492a98f72110a953c6ef22fd4a9631186630f121e6470952a389a2177a54bc7992532073c50149fd952e073c4fe4b53959633c40e98b52a5432a5c0e98b1ea53f1e64644529d83a62c9294dc7ad0ff71fec33252998f322a7294bc79919194a5694a8a5503ae2b3a94ac1dd039e2d5a949c99f136e074c51c52918efa4442945c7b925154a3e0e789f4a4a31344928528d814e0b6414e528b888e1f24432c2c710c94a261c19078a50f11d489d5285839e2d4a941c2af0d4d4a060e3816f24ff00fc0ae527d8cb606da93dc31905a149e604b841102da451a3f0c4dd02b61f8293bc6e1046949d600a809aa4e711e425e52718c42156a937c0b1004d49b635e87cca4d7214c407526980b246fa27fc4ff0f5d499e26890b6a4cb1014378833f00da0982931c6f90df61a9a930c7130d4d497e1a484bca4bb07ec92dc8851049496636384e4a4af1e641f387ae835b06b407781c4a4ab1774929d1fb0ac94946331914123f61772927c5dd1a221ea2926c80911e9492e1f387aca493185429e524782da066a922c08702d60652921c6f107f61eca920c093032548fe02184e2a47b13b447751f98cbe187c2d384d123f148ee0e6923981da03cc01352378dea458a91ad149036d48ce034811c90d705a443580e3108948c6048819a8f030db43c0522f8d9e475a916c1691b1548ae30c819aa45305a40cd522782d647a2912c4f10b8d037e0b480dea447195c3e552218d3a1e5241bc4d10cc620dc2ef4e139c26178290fc16307ca061290ec04309c9486607a8d8aa42f05d46c5521584461e743755213807a026a908c1a90f724832907c055013548363e487c70cba1b1438b872ca41318ac0a488fe8bfb02ac06245118bfa459428852078c661a0a415c51310561772902c037018a006c04d4583a29a160c2a7515187e24542901c4f10b1147fe01e84e282e305dc0b85145a28a17722adc4d10bbe156c8fdc895114523fe32f878911fd47e62ef9143116e19928b4c0e322d145fe33184d122fe177a8e8c89b11c146d605e84e4a2d302f409180b71b1645560b78026a273181c6c551238d961392014d1d100512f0668885dc94cf1ac48874901835206da47fc665228a1782454c16f028510a621488a891fb450c2ef48ab802222aa47dc6c109c923c647887a891f31bbc28948f18bf21432477c5430ad523a602384e491bf1b0427048d7807200f42f748cf80b6186a0b8c171004d213616c884c8bf718bc2fd48c58cde4552460c625224522361cf888c83ef1aec0fb413f857e04fa45fc1eb14cd22ce1219138916307bc8da487b849645a233cc1ed178108460f5821086d307bc1b4436783de0d9a10ac1eb042908660f58218842707ac10942a183da0a8214ec1ed05390a8e0f682a2853f07b414f44d7898a135a26cc4c509b1178e2e685e283eb07a40fa41fb83d207ea2b6c6670ad917862e685e08bbb17342ee46658cca19e20dfc669037d15c633385708ad7199c2b5456f8cce15ba0fcc1e903f107ce0f481f2906b21ec41a4809917e2022403c8bf100d1fd647487f490ff23ec43f486391f6218a40ec8fb1039225646f8894900b237c402483391be20ca457c8f111dd224e47e889290a323f442848a991fe22a209cc8ff027121ce4398900915b21cc467488590e6221240cc8b31031200645988008fef22cc3fb487191ae21c242fc8d710bd202e46b880a8d2323e434844ef91f213ba348c8c10d2122ae46286908c9322c432448a9915e19222fec8a90bf9221e45685fc901322ac2fe44ef910e13ba09cc809027147d636b821783d6085a313c6650c4d216e3bd885aa3e3068c89fc169038d447e3cc911e8fc317443f04bb18cd62ec2347c1ed0d1d038e33780e29b1719bc6c54e3b8cda44fa270c4c909c1139e26484e68f0317543c041438bae050a340c66b0d0119f6335867c8be717442f945ef8ba217ba2a7c4cd0a9d138e26484e289cb132427245898cda1622341c66b0d05162e336858a8b0f19b42c3458d8cda16322c7c66d0b1d00a60148e3a839719bc0e541c58cde07120e3c66f038d44ce3379132a3db02f405b91e9804e21140b381948cff19ac31c867ea3c7068c0ba8485039b19bc0e6511b8cde446a8edc4f30c35474e33780e3016e047c013816f1b15473e27885bd0a79471e07381af0906072633781c8a37f) (q (ReplayFast.packedGroup 6 0xec214cc2992565214625a87c70f06131c646881724ae1e3633185739a221782263c4b50f8e1e0c1ef87d118d2266a1d8c3df19ce1f442b98799195a338a1d1c65722fa1ce42c541e3882600fc0ae81a50bae00943368053096612d40f187390aea0c8432e828f03de45f20f1c591082600fc0ae813b0bae19b4029847d096612d420692ab22f6051411b84c70b1e150432b87c70f921e0c39282bb0d8a0cac3ca820b04e61ddc30d861d03c631743488c5083c7069433685d7096a48340608591074619c40f143a3834a19b42eb84b5241a03043e487250f8e1e0c2c8845707be1e341d183b10d221e86565928514690ec65618a2b039e2d2a1d1c7250f42338c1d1836119510e8e3cc83b110aa214c428914311d60e8c2f1925703d200d435d81f71046220c37784d68f43164434888170b761e8240bcac9193628ca3d0ccd70fb228dc56686ef00de38f23c6c59119023224348c6630ac247ec2f0457387be1e342b98b231536073c50045738d2215ca3c6c9fd163d1a4654b8b248ae7384c3318c80898f1644209803f02ba06942eb80250cda014c23e84b3096a1034955917b028a180c27584f709e215cc8a7865d0f6a45f40f7828f04160c4c26387c3225218be33a862f041e4ae462491f918a118be6228c5918be2a2c626862f254d19d65138bf10ac71f44277cb5b03a62b4a263c4b3096a115c1ef87cd05a21e0c1b48bf1098e18a427785630fa223fa2b1c6290fa21e643d688eb10a61f641d844ef8c521f4447f92a0898f0b441d7caf303a629ca1b4cc610533083c14c862925690a6654681d31625083e95d8c6283df1afc93641e39662078c0f2c1d703a626820f1c7d10c5231a447f89b280a700fc25984b508261034955917b028a124c11b815d003a00840128135034a04ec10787b50f6e0af424881b9038a158c3e18673075e1a4c368912d01fe159c33a88c100a630d48eb81e303de0a640f28f0f13ee046c78c857d0eaa3c720f2c6b7046e00d40fc8821102e471460a8fc51f7a07943ba81150f1638743d082891fad0a6678b8c7d1fa507be11b81ef05321ae460a9053202e1dd40fa8821102e47140f2878b022a1e8472a828921710a667aa84251e6d07be35b81ef084a305459641ef8d6e1b4414c8ff51e4e1dd401a81ef03f10a66368829903da1d9c3aa8f590db63d720f6c1ed03ed0a66410881703de1dd40f2811b20aa15f455241ef90361adc26281ed0d220a645fe41e3846e2cbc0f781e3084a40847af90bd03ee208440b81e502361d545a941e39fba3c7c7f286bb1829014e25984b50826124c0298ff121ba40fc5fb907880a70f7c11b8f2d0eea3c846dd8db720463d8435c81f5103620844258817238a0da40f281e30f1a1e2c3cc8163022a18940c28e61101e09c404d88a71f5613f4263805309dd3c8663e8f2f1e422fde2128bf7067627a2796d05f1e8231f635c8c1583ea20e422a48c19182289e60a8c7d144e417a63ec38707163d8260acf7d25124372460c8c1165e305481083831e5930563b5875516a60e0c7bd857d1ee12d4e863857d21b12cbe7ff87670eaa41c436d9076918323041c3839d165b3c8c3b387551e761b6c79e48c191823fd43b390570db62a963aa905a91830e2c79387d90f1221ce60f833b14791f666448361195d19d6209815d0042103425a84b3003a009410787b525561edc15e84910ac619cc1d7912d028a19d433b87d10c520f7c3ec81dd146e280c3c4879919591f663148acd25321e24656467793ee07745474675881a104c259815d003a0084012820f0f6a1edc9558491096a0af42b18673075e44b456981dd14790ebe35386930e561af411a83ae8ce71b2495f45638f9a1e5434986cd0d7e08d416883af851e474c062420f882605740d2813b0bae008400e840d25564adc25984b508ae45ec0a283df092608dc3e387c90f061c9436282bb0f2a1a743508235165a19742a0854f154a4ab495e8b2f041e19dc33a8673075e178445188950ac2329c63f8c1506c23f1c7fd82d51f210ebe5658b5303ba07140748a34841f32c45678c8b19e2306c672862502c60d8433185e1113e228c4528853112a1fbc1d785610ac62304107811709aa134403c87d910e61fe2597c41302ba069425a87c90f8e1b1495f83df081a051495580210bae04ec8bd92ad257a4adc3ca86a10cba153c596801d0d3a08d43c184b308ae1f445978ce1194a2b0463e862302c62ecc42b8853094a23ac460925700d21bb41474b2fa56e1974552920d01824b02553ca991642073c4ff4a0d965e2a9c0e78a0c9d330d8474c89b5133a28cc0b086630bc22ecc42c88a49d3316c474c810f1ff54b066598a3b183a32341b085b106763fea95fc2cf04114af63e492b70f8e1b143ca86a10cba153c59692bb151a317c0e981dd162627d407481c4a5771f4463052b393e62c440e78a8aa55b175c25a87c9034a4adc01087c70d8a1e54350865d0a9e1ddc59684b307be4acc3e492b70cba1f1c36287950eee1e0c95652b5a56a1e6465692b99512074c58752b594fe074c58152ada56e12440e280e90b02186c30e92ad25724ad462d52b9a52607744fb52ad98b2313462f929725594ace2eb81a5256e00849598a0aa56f19bc24852b3965a1f1c3c184570cba153c24881c501d2160430d861d256633d495a8c8b1836) (ReplayFast.packedGroup 6 0x14c1ea8b23039e28041aa87db09810ec6206805307aa0ec464443d5834606da1d8c053082610341d88b0314fe19d40db865b07a919d68b0867487ab308c3ed83d50d02164431187c90e4a0ecc6124675839e279a1d8c7890c46014c209840d0fb606dc340867f0cb616443e487250cea05241d88b1b163a1e8633184d124a618ba33aca93152a0ece33184d124a90ec60db865b0f8e1f2433f81490d8a1e5435084e107621cb406081cf076627e426886ef1de9191e2338bb28c7f13fc0e78a0689df1f243e687b50f2905e609d8178876307bc91086fc80a7104c029863f07621f6c260834f06aa00fc277463f83464a021d8c03f08260ec41aa834f09df13bc06245e395a22d640e78a3a89df0054010815c8763104c1d884ef19ed0ec6209805309821f3c9558145081a0ec42f145f58f1233ca1d8c40d028a104c1ef8629076217d431f929d252518fe3148799195a23022fac7891181178e2ad856b99e61e24630455b99663234630867508ce2d62281c6290c7d13fe2e684ff113e22948a188a70fde23b40c285030f5d13ae65981d316650ece58e81cf13f50da602391d683c703ac099405380a611f425984b508ae104c20692ab22f605141ef81e306d22ec4340861d0c7213ac1d985f90b22323c6318cb519ea33bc66d836119d2198c2a1917f0ab614043ae90008a03198c2a1917f0eb2156a1d9cc8f0f422d6c6318cb519ea33bc66d866906c21734276856b076513ae340814509d614045668a9d0b9a2a3c55f8a57158e1e24377866902ca13b440b456b90b2221a280c1450d0213ac2c8917b0a0232240b18c5d195e335c3ec8b5519d62ecc33484ed10ae226c40486471b4635ec3aa856a8a03051434084eb0b2226cc0b189fd0a021e2462b86ef09da45fc628450182c613fc8a188ed0dde1eba27fc5cd0bea178c2808185101e1fbc45388f709fd14062808509102d27f66248c9f0f122ecc42a91430c5e334a4d9c5cd185a31ec6418b250f1213b4377866702c2205e45388eb0f5d13ae2c885f90f324a7c63d86ef22fe32021b4c1e300a611f425984b508ae104c9558145081a0f7c275836909de1f4440b8799253e4a6464185a12411205e40b88c1959a074c5aa48178c521e2446047a182ca058c52a436999ee05141b48783191a19d631f8b5919e632cc0b28bb310aa450c3178ce68c7f188c3188ac88c5f198c2f045418a5a146c30d4369a2f605141ef87cd0f8e1ed401f83a302ba0074012813b0c5e150410f912d051e1e841b4462f8f6e1ed4326865303de498c8be863f0ac71b7c36e861a8a8344a433a44eb98c2104c029847d07632a3c1d7c1d31629078e02984b5082600fc0ae801d0746078c1d883af0f8e195c1ef840d08260514955847d22f612d414484b302ba00741b4854118c219dc060812d012a131c275862f0b6631222a0ca270ac615043d0cb310f12205a1b4c369144e158c3d08095154e26cc1b08a0c936741c43b38ffe898f131c2c447a1813615060608674875f104c25a803f02ba00740f183b100a611f40a2840d07be1e0c1d7836887632ec43408639025a026a1d7c78303c601a4209805308fa12d4206814507be0ec4060812d012a1a042a083af17dd15fe32f85e08a8315042bf87a12532230455d8ce70dde2142460c7d119591e862a087a10dde214467387d10b664822428c5a9106d1e862a08cd90fa232b490487990b5a31d22bfd29f14e215fc66a81d3168915fe37787af0bf616a42d98ce08a8315fc2a086290c6218b455d457f8c3e18943108aba8a832b2c3158cf0898f0c942c343b1882600fc0ae801d03c6026c27884b5074604ec2eb802100a603143d086c50f2a1ddc8c9861d082600fc0ae801d03c6026c09d85d700a612d40d283a309e2008406287a10d8a1e543bb91930c7219b43e1865d0a824aac392878308fa10340a2857f1662131c1d88a0d102e26cc3b286908f4312cc25a87c905a249ec32b831b0b1d15fe2eb87c30d8a1e543bb91930c7221420f1c413096a00fc0ae81a5074604ec2eb866d00a611f4259840d028a078c075831f051e1bb40f7857f0f8e19743ca85770b021ddc34088c10c3515fe20984b5007e05741d184b300a6078c18f828f03de1bb407583250276175c012866d08fa1034955917b028a195c3da87b722fa1e5493184f70dba139c2c3861b0b2218742bf87a093db27bc58581cf150d266e4f68a85039e2c223d0cb15151e073c4fb457f944e15fc3d089fd1552266c50749fd93fa266c54d8ac3157a0d842688837022a3fe24feca2b1402288c268836120d61d547fc499b839e2d2c4cd8b468aff27f42bf8789146e2d54505c1cf159927f66548caf193e2844555899b80de20da2bfc57f06c22c9450181cf153915fe7ff875520ed0e8e33987c90f9a1ed414cc6cd0f29078e209803f02ba04ec029847d096612d420692ab22f605141ef81e30d0204cc1d1828f0642162c32b85490f8e1e0c14c857f1336282c4d986290c46205a4d9c4b50f8e1e0c22b83df098e32124cdc3df08ae0a642598563191a205c50686231d320ec22bfc4b302662cc21d1c4b303c604cc20984b50d0200fc0ae81a50bae0094336805308fa103495581450dda09cc0f783a30f8e1f2432e87950576475c34e832b0dfa15fc29b88c18c3a214659883df096a1f1c3c1829910a2))))) (q (q (q (ReplayFast.packedGroup 6 0x380246ec8dd0476094c70a48dd9c9208f47cd48bb91ba22ea55dc4fd0df92ade79a81bd1d052aa636386cb0f992a9e3778b76941f283c128824504ba37c2507ca0f04ae08fc7054a0f941e37d2551c71f07992a865b286f116c52a6e0be807a952f3cd42118f10952b08fc0fa4a9385d20a7a540c121025e16224f4c62913d129de11f82451e4d283650685b30b5a25a2506c96d0b3a25ea4d5d091212e1d64849489b941a226c0ee81d3135528d60f786fe856b0c1415a47fb8ff61ec2519cf89075a4092507c24b1df9281e13c820093fb317c65883611915266e4cd89b31e7e0e6475b49b3872e0e5476d499ba09e3b4c1d08f3092a31b2410148bd8c66453a315c6dd0f3d140e2dc85ad133113ae2098a8f09d6266c10744eb933631844d98053081a22f42648503160646bc2754503936627f4589899b18c218ac45e805303ba269c50388b9115e454437688b71126133c5858661141e2c244a88095239e2c342819140941f266c63089fd13662c4c3158a07117222bc56f9150940f26cc4cd8a0f18c127f602988bd0992266c63081dd235e27da45ec99b18c2077445e89f692ab1984332494d8f7e197247ac799185922f620680531366253450388c30f0617bc0ad899b18c218ac4aa911f11ea22f44fe8a0f9616282e33085ad0cc925564aa8b1301c62152503c9b300a6281c4aa8b13235e27d2503c40d00a626cc4a689f700a618d44cd8c610c5626cc4a889fd140e22e4457915f22a1281e58586610b4e19924fec0e3017a255c42a494d929a2c0c8d789e692a318d45848951235d27e607a80ef004d27b602280490bdd27a63e885ad253526ce4cd8c610826074c547499b80a6265e3198bb09327205c88d81a302b605cc5e781c8924744a43e447af902e1ebc88d81a30392056c0b98a7692431cfc11a48e78a96009a460c7170a9d22a631a853c914b1a6c37e4891807e010c2f74859807e0f5242ad1492355202640b81cb039205cc8a947afa236205c0d1860702e607242f780a90086009a339c0410ce51b5605480fe89d707744f340cb88ee1302029c41309d62a3c27580cb00a631822add27d0f8d0ebe30386170a75014e275805307aa0eba281cb0b0b2a2c32275c7af0ab6215440481dd081a014c20980cb0a0613ac42c87cf03a60f5436a89b890b31e2432f81490bc2450c476911f03a621623d7c55b10aa197c40487890826032c2818053081a0f7c3d788a50f9e4a643d688f5117a199444885ad154522963d784eb0ab6215440484130196140c029840d07be0f5436a87d1113622464488a9c9137291c0eb899289d71ebc2ad88551012104c065850300a610341ef84eb153a1f445558891a5321e243d688eb10a6051c1ea8a56910f1a843ca44eb88ae074c3c481490cbe178444f885310b2058c5d983d509d521661ea8b2490ab156c029841307aa23021d1c0410745205e0d5816f038d204605e91989013156c065805308262024209805307aa032c5988413018229ca404c3d503a62bcc0608b308ab7032c02984130ab60f5459880c117dd1f6606180268ab7014c1ea80cb0ab6104c5648b51039e28cc0608bea8ab7014c48087890fb20524404840d0196104c2ad480fa4b6135a404c05307a91fbe0d588a88fb3104c0658ad0837f119c0b281470342215c40881be8f5f014c48046d586aa1302348c7f71199199e2be85c68c8f150c2b7464582e6455231fc0e7039118962df86808a8b33ac39a8c188a2349343d8450f8c72170429e44ff8a1e224444b81090ad9135631c85c10d05134e33384ed0a210ec63778c48833f03e40e440cb80a6104c1ea86250f5e188c065819f0fb61f640db86810cfe196c2c887c90f8e1c943c183b31335067e1ea87d913d9032e206841300a60ec431287af0c7e1e641ea83df0f120d84065814902c6067c31189010fb61f640db867f034a0dc469684ff143a073c5a1419f8762104c02986250f5e032c0b181490c7e1e24311879907aa0f7c331862f1c26227c3e788531766115c23384c1069e2bd2065c63f07aa032a0a3c1650c8d032e3c486230b9a1e643ed87d9036e1a0433f819f0cb616443e487c70e4a1b143ca87730c8a292c4908923132e2adc334816508ce198c5d9885510ae214c44991431022202447585650ac218bc0df925709aa134c2a28547028e032c36a88aa8c8b1a042c887890c460ecc526816508ce2ecc42988eb0dde495a31fc62307aa24041ef87db0fb206dc340867f0cb616443e487c70e4a1e0c3f7863f15420ecc551463f8c461e640a481630c7e2ca459584ff0c8a1a4231fc6230cd218fa3f7cb0513d2073c54047af80a61ebc3ecc7db036e196c06087c90f8e1b1447387948f5f014c1ea8b550826282c51b462599ea189433ac7db0d011896209840d00a60ec433a8a8d0c4a0f542c887db036e19fc32d8c47251e1f1c2df8783189e494462a467587aa19d23d0c1a5036d19d648087db176206dc340867f0c3a196c0d285910f921f1c1b887250d8a1e0c2708675157a0ecc5614675829219d465387a1193919d60a483611dae19d42688b4717b2073c0608a228ceb2f8c5a580c1039e28aa1d8c0531202104c20683b118d62a6c6438c2b029219d425a81b70cfe196c0d28c7906e21f243e386c509c231fc2688ee71dae0aec2128ec88ceb10341d884131536) (ReplayFast.packedGroup 6 0x43541cb8f5a928718141ec4941a1463de41c790d492771a7c34c86fe922b03044a249138c66230a075c4cd0d46132c34f85bf01d61622487c4c909961a7c34c86390b8214d429b80950dfd1dc65078e030496095c785427989de1f6c13c892d03a6261a13cc4ef0fb61f3c13c8771121e261a485c66d12d51dc63b88986920f4404819874b22051dc62648adf0d4a1a643ca87cb24fa0514060894312ae25e431485ad11fe260a13ccf4104f103ae075873d0b0d09e63b884ef0fb609e43e284c915be1a7c34c8413081e12d437f890f003e1a7c11986a5004a0dd448b898512fa254c49d895b0f121bc419f8a331ffd1dc627787db0f8a1f042648adf0f9e1a943398771028a06dc8b6891303ae245448c89071215244e0a2898512fa254c483c78913362f3c1c290848ee319cc26686a50ba600943b8896b0cba0ddc0da890f130a25f44a987891336241c770490f83ae246a483c37d1d851dc63368db70ee2075c48a89191216244c31185a111fd1dc63368917130a25f44a9897b0f1216946e6427989de1f0426685d3097209e40c981b51b8e197213ccf4100d213bc199872509922b7c3ed87cf0032133435184cb00461a7c00f81b9130e075c48a89190c461dc404e8279069203ec3f2c73d0b1d1dc632f89190992132c34f86990c7a025c37f89070a6a1bc42c8877111762f9a277c4c9128239e456f84ef1e3109e648c890f12261bbc3f2420584f2081278cc6a30d4a009434f86990f2a251c1bb83a31dae289c4a981d7121513be2648adf0d323d0427749418d4a1a6478c80c11e821f344a088bd0f29250649681d312813d06351869922553c6600c86a5004a1a6478c88bd0f2a05742ad4f199e32245c0e789289e33074c0eb89029cfb196c3e44a0f9cfa3ed411e8f7293d319844f4494d899213342e9894d118522ce5078f1911663c1c1278e149e7b1324265863d0a753cde16684c29e5f21942604f2d963a0b424b8c7b90f9125ae26685d312d306a43dc865c8b2b25a42ca85a712d525a64b8859b12d115be321856e95bf18dc56f4f21899a174c0d1865c9e3f132426580930c7a14da78ec59324cd3c665078e2f1e5608f47c44ed78d4e3b5c4c486a69e2f06d432e4f1183ae2432787c865088d3bd677a8f0f1e9a0e0c8414f0f86fa0dec7ae4ef59e7a41341c7905a9dcf11d42604ed78fa2261a769c97912de13444c14b73815a2dca3f2c59d224a1f943b840e181c2152c2c44be78c3e19925eacf2b20160e3c80d49d38bd6139a4e8c6db0e361a9a2dac9f71886075458a459f8cda19ac4e885b517ce167c5eb45b58b4616d45ea49d18cda19ac4e989d10b362732432c0ad10ca11d415d4ec98cda19ac09685c69d33004c00d80c49d07010c705c6c723ad26560eb89949b8f184c300819a9b77077452b4db78cda19ac2e34da9815a219243dc1eb10f5369609592689a6f016404c447188e234da6d1c66b0fb936561de8d7f8dc208ba696c2751a5935ee03c8d478fee208a68ac69b0e5911c62388d15049e351a238c25108e1356e298809c9aaf11e425d4d379a6e340c12b8d8e98eb355c2538c749aaf360c2568da49aa7016402a832a966b2cec2688b349aa326e422e8a1085f70bec5a04d3b9036468c3474d319a6235fc69b823b1a9d34c669d8d31049a354269dc241047234ea696c6e100b208ca691c70d054133ee643866f168211a464c447184ba33ea1b3c36708e207ea690d1ad08a53476372822e99fb307c3e88c1c99df017c1164c87990e33ba678ccf11a9e340c11e8d3699e333c411c824319f533c667e824f1a61302660480cf13b533be603866f08ba2c02670cd3f1b0608e46a94ccd807202725d9cbb3199a33bc6bf823b04a63382666cbb3046e34dc69d824104b234c46668cfa99df08dc11c824d049e35446668d0a99c308dc5d98d4f1a06333602c86e1046132d665a8ccd1a6209446ad4ccd848a08e46a34cb59a6e363c11f8d4e993f2dbc33682e58e6a2e92082ccb5193e0b940824c9f993e361a65acd231b8e0b8c6ca44298d4a009a213c42708511e2e35c87750f1532c61538446994f013c61142fb88ce3262082c2d305f60bdc68e81051a9d327e16982e705c234840828d56993b1b9411843ab8756084a64dc2ef014e0a82643c66f08c6116c5994c85809e085a63ec66d0cde31f2641c1230ccd31f60548c7c98ff1c3c1504c7d823e2fba63dc05105f2308a63cc059004d31d62518d7e98d71b6c33687130e7531a60c1807498471b6410a4bf7815203f25f7c05501f92b765308add147e07744d14a6194c2074c0eb898c94c329840e789c697c71b948c141058cda19bc058805f02092ece5d98da91afe094469d4bcf87220e547af4bb39766363c12a8d369767093412d8d4696c72d8c12a82531cc92d8e7b3825f1bf92d4e7b3839721dd2d2e12882571c4d061e0c38178968f00b488748858a4a46a23fcc079110a1fe25a2c47d0c7d2d0e1a684ba965f16b42d085b319992cb629586c1007a139a595c6170a3e06521d9c62107652ca60ab86370bde17c436580bd016e1394049922703292c7605682bc963700f4360852b09c92c2684990090eba4242162c7190d920b143964b038de21bbc5ce43e396060f8c1f28a6296072a341f68b7e94b70fec1f383fd14b52b7e0ab85ee91bb23747a48f07048e)) (q (ReplayFast.packedGroup 6 0x424e3829092a077014c1aa92e09bb3014c957433780e239ba0b0c16117621f6c31c833700a602840e7870525ce4b945124337976218e43ed92e11bb202843828337039e465a6ecc34f039e275a3c6c5250a460a54269c049245d05869748160866f427c0c18e7e82c3458431887db25c248fc34084c10c4a014c2c8870502c2449c5cf878d189105863828cd702c21bbc81d8dd90dde18c45d38ceb00e60cdc2698c1908f24a7a893c6ef224d4bae0bf81831fb94ba63ed812f0d014b9e0e789caa5cb1bd40398e7ea5c72aa427052e18fb6130a96fc6bd05ad1e363c481490f1a490a96ec6950d361bfa95ec7b9035211cc95e8fcca5b728ec19d8c1ca5b314c438241e38b7a078a8cfc045233d4b5e05480faa5ab1e743cd9128a5a7265c96152d1845a08bc031873ea14718ac2a04a0f8c6617c48918a0e9d4342340de8ea091af149446b84e4a13b428c808875d21394b3e3dc81a9259646bc8ec92cd928e1f2c25a82c708894b2e3dc84470886219425a87c88c8702d415e456589ea1e3a2afc55f0c861592964ccb308ce3232963c5cb0e0a2c22619c385084a30ca962c6050c0e0f62961d2bf0372178a960c29505161b8489752bf81822fc25cdc6f117352a9e3788aa691f7148c47d51138d9e444a95ec13d088520e641c81e8a573272c95ac1cf14c94ace2bb865ca55f0d3c26152ad8b964a0484a4d57868e355a927c6070c0a493c1ec5093959a29948498abea55713d4045853aa54f19ac0da80ab0cba03142df854ea543015404c529d959a134455f42038d9a0b241015099a1323d2c12b8e4aa53705fc7764b7d93e60cfc5be50a1a01a42643a890a0a5270afc93452818b524a02944c6cb0797010c8eb43c987960f2430d52858c021972940c5b114413356311862d19a949ee9348446a4db13d429e5269815a0312933c2ad0889495e3668206a4ab32cc2348c1c8be72fe42f9525389f2163a928c66d09e21e3a7b8c3fd1ee10ece39283b2a49f0884013524d81ee009a09dc1a30276446a925c0e91b1504ee0e480a902753ebe93c8faea44b14ec9128538a4831b1c1b440e189e20382913c79924954886136914580b202722d3c5a709a24514332520d8b16163c27885ca8be746a42f95209812618f47da91ec978b0f9c5e251d3816e379c049813286db0f9c95842b9881e37fc0d487b9120211cc5af8155088a110c05682bf06da03145a18da905721f2c34a8794914f18dc45351cf8f1217828dac0850a7946be88891d90d2e1a8439687ca81cb020c07251ad82ae440c8d5c8d703294666099819a950b0fdc2018a8497831e245e051978dde1bc44e14c6d88c211746364e039c062cca8bfc7350c8e47443b646478e6a191a8afc013002a03ea4c6c33d068226328adc33d16c932c60d487b9196145561bb83dca2a7054c0ad8026a2a306a423f913ca2771bbc316866309a21e249274fcda4fe06da6efd0811f9a10948254dd38f3231ca6c8cd911ba61d446ef4fe3835244ea7e4cfc91fc6418c21290ae9f9345447ec84211f914546217842320b144b626585d30c3502fe55a81cf143502e605c80bf004d44ae21986bd1a29447e67981d916a9440e56f86372246229a099c607244d0396072834b043a04cc03384f90b8544060b38142a1ff17fc3068196a1b318148cb50bd82d6019a7d7c63d01263ebc920509389a21bd487f494382da250c0cd5079a02e40842ed8ecc9cf7180c73d5013a026128c2569022a027404c2539086a0ef41dc251849d095a405283bd077200a129c83d5077893e1264801506b812624ec79e4e0388ba380a82dc53d0a6e415e36091d6a0a718dc7be503f80aa3fe601b809c92fb055c4be884492a7254c4224ff18c7a06540cb809708293f967f3906f084a43225fdc62317f51ece3d98a2f83aa078458847b393e607644d347ab8c7a2b7c0ab8525032901fe2d885ad0b2e28ba03ec64723a21dba000c07d000201fa2fbc7ab0bee1eca7eec5a90dde20da5e0c6630c462f0273ac7890c460cf43788e7524852f0637784d117821eca5e2c799178a051a7e9c16d01223f1e208819a9f8b03c471d4fb582d602240ca4f9183aa28da158c2b1054e03127becadf114e1e4c90e4f7b95be229c36591b49ef318ec096867c914f055c2f8488989063882289c5a90a25221e34a88868a1b19a42a184ed0a1a222444b88a7037615b2289c66309a218c45b086ef11da23cc8a191650bbe05f42894f55920200fc7aa4f738c7216ec33e4f718c6205249574f558f7244f422282b101893d360a48dc69e8305d4242911a931f263c0ea8a409e3316fc33e86030c0e162432c81c482e7198c951413b82e604ec0134a5f8de21bbc52f4e0388b22c926e6cdcd03aa07644ce4dcd94a607844c54b09a2b62c22428c62110a123fe31488fe906f188441b4dc78c4245fa5a2cb45181d2d2e12a8b4a9b4b05bc0e24bcf849e2d1a54ac6b115290e661cc8bce9657180c59549b386fa26ca2e7c63122a104e62e7813897cf197c5f349d38d96274a67dc26d1b492d161698cfa940f1b6c219418780ae061a0fbc03b140d07a60f481f6946705a45354a0f8c6617ba4cdc63b176117b631a85ec91cf16342c584f911cd1e3e2e8878e8b071974059858292f706bc0e2463f834618fa4adc1a3168925064a0895b07260e747a5495ba102) (ReplayFast.packedGroup 6 0x132c472488f8d8e0b42434c3fd07e23082432c5b1067645fa2fcc6630dde4a8c6e391430bf223b45b0484d89de286a40cc1d1017d152e8be854a8fcb23ac5b047d98dde30da05fc4ef017d1ea6142841c8f1b02ec0b846fb8b7e1f8a0cec88f0339180e3cc83eb0f59180635e86fc8beb1184646456b843a0a3a2aac6ef0b521dba2a8c0ad1991152e3e487c70f2244a2277c0c117a51156659845d1991109e0b8856482c342141cd8f4e815b05844cd80ac85731cfc119420b8d3e1a943cf912c83cf13342a5884482070a2c257829481cb1a7c26586a3099a1f92056c161015a055c0728145085102b607280ad02c224040db865b0f920aec0d2837103ce104c0d384ef17561bc40818705225618f47da87d882073be4868907318663faa072c0ad02c2103c0b68dff097e130c23c81e701ca082c081914701121552105d2e316061c1484f820b18b2449c622420b87f62eaa072c40f03ce130c15c8dff06aa49e42e592e3250243ec864909701ca0e4c1bd910d239a41ba0f3c4c3032606dc87f80370256193c32d85fd059a1f22056c161015a103c0f3890102a24b3a0f3c161015a103c2a8849302c202b4209840f17561bc496484b5097205ec0db81a506e2079c382863d1f6a09e48a480c317e1079e8128ef320c242b419f838508aa079c40c8868815b05849798427028a02b4214410382aa24548e940e598b2134462240ad815a12dc1998161084e0544979816d057248bc10580e50206451c0348c6117561bc41fd8261106623cc2fa85f68aab0d6405d855482070ae40a8816d245e040c1eb86050dce066c02c8ccd168608c2081c70516060ae40a8816d245e05548e683770d2e1a943da82070f962194113925518c22d4c84640e586aa0d24136927904c609bc92a923f0b964a0486f90e72116398c7b290ab0a120e3c62240ad81ca02b40b08427020602242aa80bb17e115560a2860112fa254c31186630bc208268a188ed24862eaa081c16101ca01a4056842702aa05149798b030e0a155495f85cb2502040c860909124ae0822072c0e502c2109c2a8c14525e610a69618c6084130e3c7b740e5815a05840b691470e0a2c0c07292bf0207172c940903321824414848839316f90396213816102da02b48a387051606055492b87c5257e172c94092c720663dbc860838f16f902b62a88161084e05540a881b501ca01a404b808702061ee40568447235e444405d8428815b05540a88145015a009c4be8fdd12d9040e0b092f3084e05140728069012e155404885cb010e154425d815502a206e48bd849104f217d442280bb015202b408182088aab31647ee8c4484134a04956906d218e0dec5df41038b961f148bc81031a5a0c8458488e700fe241c3778c7707ce3112081c28d02060caa072c55102c212ec21392f30aaa03943dc84750f9619cc14a828b0dc21af411a86fd02d6451a072c161084e055497980e50c7a451c30686130c2e05ac4c3905b23a61e3491286fb0df221148be80aa81cb058425d85510372124421392f30aaa4a5c0aa815101ca09e42b585cb02aa05440a28603017602a43d4919f04121b0c149832111ce26ca3d4ccd5052a1bb43d488ed228618bc5f546038b96009c099821d03360a2c8b382930c0619cc36d90bd01ee26ca072c915016e009c09980e48aab06d425d81510f7e47642aa8475088e47f414a828b25821be48a3816b046915563df815502a215548a3860d0c2605ac4c38ae48aab12ec0dc8491258245e436680bb0f2a09e434e8027043a459a2a8c161084e4bcc2a8884d010e1552432c15106ee211405d9184909b12ec93c8b5f02a221944a182210aab155405d860192fa1e244a9455599e61e245df455182c2109c2aa92f324f205540a88145109a12ec23c927916be05b40cd860310ca15444a185cb044618043e586570f6e1cf42c389b380fe4424883874b2069180630085ff0f8209e4055924e90cb0ddc1e3869d22cd1556979815116be463c93c81450aaa21360348cf31fba33622aad27902aa0544960894322f21b3411080bb08521e522a8c915016e493c7e9442782c249f40c981b7006e06940d384270f061f2c339827925ea154458187051dd63182213c161036e069c0d286590c9e064c01b90ff24fa24049798427096e04ac2fe834f059a0d1c97b87cb25d209e494485510b962c0c38290eb21c2155c873442782c206dc0d381a50cb2064c01b927d12024bcc33484bb25ea4bdc94b837125f21f2c8f58e8310ca09e497284270aa318f47da8026884f33542e58b030e0a40fc95687a91bae3bdc7ba90cf220a3ad487e8fe920e240e44d988eb00621aec2a88555084e213297cc161097624040dc849124fa06dc97a81a50cb2193c0c9803721fe495c3e292e50bfa09e416883190636452402d80890b1e172c581870500fe241a972d2e503254bde0c9803721b205b40cb86030c7a4b942e58b030e0a40fc04e858900b201fc1ec918f22094bd60c98037010e069c0d28279004d4bce56f92f18c6e055c4308f7d09921f847da9148a5df188c70952ed81524aba974cc8d08d63072973c63d01394b9648a80b71a1d4b4e16481f6a5874a5c679836d19194abe02a80faa45f0f6c1e9879b06ed424e0ab8adf0826064c04b803d2205058696992c302c21f6c5d8863925c6424c3ed8dd914e9))) (q (q (ReplayFast.packedGroup 6 0x134447c4c7580822d0a633c46918c9316634c86a50f2930de3c492269867197c8e74c27843a42f2078c0f12499309630a8066919721fc4654bfb88f2103492f4beb9ce63dbc11e8fb097c3089c85e40cf8f12033a572c60d02d62b925ccc4f70c352dd627e905296bf158c37f4b2982ae064a277c06b09dd29e6302922a8a271bc48b143fda5d6144a1b2c0ad197d057e0af8a5d07f62a0a0afc3fd080a2dd205bc02d0d6a07e2035c36516520764056806b07d60fdc5af406b83b202b41b28b29037201ac06080b717c101ae0ec8b2906ca2e645f586ef015a13f4673863b1fa619f47bd85bf00d6320453c8ce280d718b4334806b1946057c6504beb83b202b46284b5f989a309431d8fd2816f18ec7e980b6965307640e88bbe93a7011c4e94ae38442019a399c13d235d118623087328d0b11745c4436586ca07640568ba288ab1e241594401815a2e821b2c401173213f438286f506ca06e457189010182055419e820108aa1f74335863b016e25ac33e816d23da04bc0cd8d8d1166089c34244559bb637749084401973213f438284010dea0d940dc8455091631b420a908c8a1b1344286445583b202b40b68401173213f422a863b17d632a462891ad08962d7c671445583b202b420081b908aa32944c38c611652112c5af911e97d711740568ca8978b0114100413389da16740994bc1915e04e21b2c1d106ca19c405680c114d92efe0568ac4974f0fdc200840314b12e665cc91610ce202b46694b9b847a3d125ccc0c103b202b45f04ae392020634571812b18ea25aa53cc79914f2051a5bec6230f122f125afc78913012c260568c4c8f031e443c04a95815a2b024f8c243194d0d960ec80ad06c9260619e86f1056525fe55491d691e3011492b48ed80d205140c948ab8d821bfa43bc7350265144631883f10f32144243ac469181d1fae47291b48bf316a42fc47e580aa009a3d5c62d246d1e1e54a91a123e91e1634c80268e67118c5ff406b80d6319a398c6bb03f516d6055854e8adb017c07d45518b2648f2213c1a910c10d960e88ac085671fac2fb42098de21bbc5cc41bb8c7619f20d0c7e1084e454a0afc5cd0f3205945af41398f1217da099c76f23a215c206ac2850e09034e0a28194819f16a42a840bf87d60fdc2018a7e815b02fc104863b0cfa02b456f81570be2132436588d7032a06dc7be81a70fc204ca056c0ad00d6033c662406b819e02fc104863b0cfa02b40dc806b01a603547be929f027202dc6448caf18ba051c42987e519ad02de31d867d0cd606a448080c10f7225ac0aa8151235e2b8c05b812323da111c22181330336123c20a821d0566019c30492a68273033c05f82090c7603547be8f9081ab02fc104863b01aa2b7c0ab87e109922c2206ac0cf041245847c840d387be0fac1fb8c2715be055c0698adf2206055c01e819281a714940c9406b819e02fc104863b02da16d48d6815f017e082431d816d0b6a46b4067806b1fa63e42035c0bf041218ec0b685b5235a033c33e85910e0a18bc7c885bf0f56317466b8ba7067a18b45d38ceb12fe2604657854309da068422e844b096221d443b8897115e45bc2b688ef0bee449406a81bb01a61cc439987870f0a01a403588ab032a0d940a281388f5718ec33e866b0352240406087b912d605548ad812f2016406c6c684990cba4a9c81286950d361c8c1da915682bf0fdc0af8fd303aa27c2317c6ef173516d605f816d041218ec33e91610f56033c7c8415f88020fdc5bd40cf82be02b42da80cf1ba6310c89d8cb8819f02b40af85b50c5e033a3d6c1a91ea918be62183e718e5033e1048f7322c202b40af85b51ba6310c6398a1b19824ac40678145037e240464c45b582be02b46218789015a057c4b38623017e082431d867d0b22154465c9279172e490c47691430c5e2f4c0a280c31611057e05f820902be10041f583f70b6a0f7c31d8c2d189205b40cb819b028a01a47ee45b5817e2e0493c8c2c82bf02fc104863b0cfa16d42df85c116fa188c2e68669177e2f0437788f1185a315c0af879916bd16d63d68789015a06e42da47ad96fa198c31181d514064a544fb8e130f5a0514475890110a6051c5084b7d817e08240b68b7d17d61e24478c63b0cfa1704311859111e231225f5c0bf041218ec33e8b7d0b8216442a88bbf81822f6a5bec1d516fa1e244fb4b7d83aa02fc104863b0cfa16442a88a2503aa02fc104863b0cfa164493c8f730c4627dc51889cb067a39d4921873511ee275c4f2887922a2284422e844b09612d7e276851091e317e40a28f790329154633184d111e1082610481d50aa12d4e3ce91da96870b0c9344b099f6a48d2478c6ef0c5a23c2581c16d0822066253cc85314f108261048c608bc313c42de905a885311fc7f142098aa228ec58180ad017e25f467986230cc61e243ee8b09028a10a42f0927904112c26049863d037224047d7819508aa32cc646848b02ce0d841b89068960702fc4be83f719e62f0466c497d95be132459440bf815a02fc4be49b3819a26ca53cc8eb17f502fe0ea80be9367033c53c497d815a20644d08819018229d210dc21b051d25b62688acc8d0718e42dd8682911f46a444784e491e31774451914322ca23b447849538e46153a2ccc59922810ee61dc861a928718cc2f849078c7213c42dd853691cb) (ReplayFast.packedGroup 6 0x31c67185bb07ee305c311878919be1cd473a8ba32052104464083d50f32180c0a288eb25de225c2b7495781c6204247ac1db145921ae88184e28adb0c242b648658d76136492d81e88ff71f4c27745df806e026a2a8c55102e5168e0ed857181da2a2a267c7d301590ec6322861a81db03b406f8c6081db03b462181e1185903b62b8886507620f540ab815102aa051407681691b1647c45ae847d12ae31746248c2d10d6187c32f863d0b46199445b91430bbe133c63188f501521b544728055218e14ec1ef86ed0ff530b61ea895710d627da44cd0c70da921960768c56876303b462b83b10ae3037c10743b18b360f540ab83b117ce31721d8c3d502a205540b48d8b23e215c44ab886b076115c606388b5112e13b42cd85710e6a2ff423e894f24710ec60f089f681db255c0b48dd51b15037e0dd895701be315c2dd917e81bf266c621863b0376255c06f89f7068246ac62e8c630c46164473c87cf02d2362c06391f101da3fc46288bfd0e6a2194323807d0e4a226437888af170249e461684890c061e0c89a40ed9336310c31d81bb12ae037c4fb834118c6164473c87cf02d2362c0d18c49076213b443b8bfd01da03cc42281b6a357068c4304ff182d2362c7a080ed01e621147f8519f9b1619bc00f802304163d0407f517f837618ec06f81691b1617146ead02501de3ec244fc74b0eba37520d5c055006e06aa2a8c89f112e15428b3c7cf117945960d7865c86af0d5c060835ca2c71c742a75125834611dc892515b8f9e39e2234cb8908d22b825afc6c316bd2e0e5b789cb17562e240eb846515c22d745c150338db21c3c17690329e0b466c8d191730d1222fa5f5d15b1e0a092c5f5515b83e2095c5f55157a1b63f7c1768faaa28f30cc888877f0cb940a604b9146a04f48e418c8816a04b05ac90c481582d220541418194999b02b44af43db82da0f6c0cd8197162f0164666487781a221da582c33f14252bee0ea8b0495f326b40568a12816702cc07f446188c22bec58b845b15f12bee22c845f15f5334681290290e8a409a602c6f3144530060b588ce841308245d686f319a1118622e84608b6b16d432e4bff980a2bf42338c00875b10bc17483ad17fd2b960b38ae4a28345342ba854ea2770704959419d835210e40ce512d93362f4a798cf31223b4474860874521853cc686290cd0eb6434a0c2c3ed00da061275ad0871ec208ec7d54cd3828a0f52465c63702ae240456f88610326065c95b803d1d69223612982471e010586669888d02c1213e1ce8f3090570e1c77c45ab8b560e041cb8f328b573d0c1c5904086cf009c0d89266854716ac268882a801b00ac35685090bb6136446586f6800b001441d82a3000600341b34005a30e213c0025127831a449a642c02d190a4684887512780720a0c09292a0a24b06dc88fc03f0275443695e8900a21311dc25f510788fa12ea882c3470985439e0d790e6a1fb164434050e7890644f2240c48123e143868638844a1bf05d488d50c782d602248a350ab8622423e2be8440a11747cc45f505d864a11027f4c3150dc2460a64dc70d19353d962ab850709ad15062a087049ebf181c1e1868c8bb317643ca4f3f8d820f2a76dcf650fa61f446644c35870a108461a468d8d1a08cc031861a9dab14ac7f449e1822615a44f04eb789660d72286c5cd0a190e361c6905d1daa0e741c18eda871b3adc79f8f5f071a3cca79fc385073e3cfa75bceb71d760e1c7614ed5a0ba3b541c58eeea0bb0e841cd838920b941ce00d80150131204e14483c10c571b74409862aa0e306340db506d832214cc05050538a5a1c12827c6b9074200c40fc4f4f805e3d3c03c503f814e1a3c06d8801107d40d635881f8908320c44209033842a001c1504fe98d821c0a0cfc47d033d3ed631c8bb09f6321141ea45e1812618f42f04faf80aa1b527c8c0f923c53df61da83709b9b284c4d881d91451263e4c781db03a226923d9c7b3160e27ac0eb8c3e95632a2c4c881e1150526566e68a49132a2ac27bdce610a1242fa7bcc4f30a753dd6011801901893dbe365921c8a9315242c749db867e0cf44ed4f6599961f5c67b4dd788ea375a7aac6610ff53d3e6a381e89e430b443e591350f6e0af23fdc6290ff53c668e182070d8614ea3c2c785040d3c3e01d91ee82b318dc0ac91aa932747c40d183d5102e264a357c6af10f6135c43f88288357047c0548099004e4abc0d59100875709041d54ef99df23cfc82e838f209d3be677c8f5f06fa421277cc37b07063d3a77bc1a91e1d3bae3378f209dc32ccc0eb8a109dbb21ac1ea4eb9881e37fa75ac65b034a2b92739c1a317760712731c5870b1613e407d4e1380a20b7c10a409f80b2099c04f4e039e4a3d241228efe8393068c0e44ddb892602fc6384dd7868e12ea6d2d29d1589264e4c98fcc99af03a478c4cd5877a335214ec0a70539335618f82650459334e76e8ee1073a3ae2657d27916c9191e2cb864698db31b4701457f8c3e15fa0b9c62102e532b608f903e990f18f47da4b45990e2d12321c1ab1b49167639186428a0316742804855817a2152654c623195920ae310882a994b09bc1ae4ca38e72163a650c02500320572619c5d70baa0dd25c7cb6901ae2e3a548c629186521a64348a8307ce2a42644d08f0a12427a63bc6e30f3d03862de80e091f3)) (q (ReplayFast.packedGroup 6 0x3e2249fceff1dfa096c783487d847208fc43e492f9ca2392c3a38e4c922b19bc32e860d038d140e281899d0b622b0221ec6b5168d0c7631e808f032905fe18e843c827705fc20340458346011440b866f038e44fc303815d129a04ea487c6972375240e05689748fab3c444b147b183be24c2399c4132461165612d82551be909e60ec8964841721b41054093812609e4049801f0b2a24e43ed8bb10d02181c49f45959272165448a898712360774496459581262454399409392ce28344c480930b2a1ec408381db13aa24dc49489810c7a2a823d8ca0d0126261c487891a8b2b07542678975121e2442049ca0d12ce29cc04985950c7a2a844e7459583be240a049ca731312259c3ea8a0d09de29b431487d509922b7c04985951e7a1bb449783f712aa22e445785f70f621e243cc895892ab25545f38972925f03b44974a7392ce28340ef8ae714e624b2573c981139d240e0f08902954319bc1054a738c7a3f4c8354a7182d2379a537d14f0f7e3baa506ca0d09922b7c4b389d5130e29b60ef892c941b259c4c487d313aa28342e184c90fba3b4c87d49d592ce27543fd4a4183b624aa4eaca4113aa246c0ed892c9483030403549d58c7627523fdc9891272259c3fd81d5123527560b4919e939f07640f08904841705a410549cd864603fa2d3c61f0b4d269688d89cd1b151cce0b48732909f3be44d2884f0b55269677c83930b551cce011801f0e65263e0ea8916930305d4011801f1e8203fc6c5496b8352122a49fd11b1b1611f409186d491df0a047874733a3e2362c23e80fe8b2b164478f85948cd3194c326861a8c7f330439a8c0e8c5b1f445d545cd8612460a286c6ad0a1200ca23cc62d0b9a11e423e91ab0a1a3072316c5cd08f211ec23e8c0313ca307460c85b90c3e307c3e88be7117222bc61b8bfc8b9b3ed42e6847d1821173623e8c1f08fa11e44f285cd182e266c53e806f19a63f722e6c99708fa30622b7ce290a23043c6f2450d93ca077453e448190aa014a23cc0c101bd0ff60f586d9118d06766fd82431e01059614592770529037e0358bf1128a037c5e98edd1c2d037e4a28bc301be2f444f68b5d07aa3b744c98bcb22f629d41b08be522d20f942d69047096a41ba099c4cd1021037e07181a30cde1ee44b58901238e00fc408813b0bae04f40ce844680d704cc0b2806b07fa037c66b84810fb62f4c5f983eb0a1a11e45da450da38e039c4f68b6111d6214c916863f08ae29d45e8873317851206340894522d111e64f6856f09022fa2035c06b026611e433580df0a1a18ec0b4820b09fa45fa286c7db14ea43f45e9447980d604cc23c8bd31762181c73944798926453c303911b1b1617fc340867f0cd6171490880f909110ff63cc8bf282cb01ac5e5413380d619c44f6813315ce2f240568bc6826704cc57a8bf301be19c44f684ef0fb6266c31288bd0d0216443cc862d0dde05945378a710a1a29b20b2c6ef02ca19a44f683fd17ba2f7c276851087fb27b405641338266266c5e983fd03aa2bd21fec67107f904ce0358671131e2f4c09983fd93022692099c7db0b9a22f406f81cf15e62bc4573879915e627b41fe8aec80d72fcc33889ed00d62f4c5ae8af5015a2f92035c94517e611e45da806b15ea05d46c580df018e13f4099917f13ae076c53a413381be27b466b8be906721bbc39a813280d727b4249806a88f33d045f9847917a627b457a806b80d607544eb447993da1f6c4cd847914ea037c7da8bfb09822a845b28705069a01cc0508e7e90fb08ec80545cd94e62902288c5cd0a211cce0b1836110f915563c4879907ce32a2240c4ed0b260ce439a855523a223ba06fc93f1cc6037c4cd8bd3139e041c0ea8af5090206a43dc89010e66055493d49cfa2c2275a4c0c9ed139e02b44ea40df9cc6266c49f8e6322c22f4c4eb81d517a22fcc5e989ed128a2bd48f891ab08ae2fb406f8ff10f120fdc2258489130232ba4e6c0e7091124fe731912d1cc624fc4e6917f15d527362498bd913da01ac0ea89cc9cc72f6c53a8e6317a6458487ec1db13ad3d36188830f039139d68d0887a9cc73ed45ed4a738ce227b453680ad14e527b673189ed0f9e19fc5ed49ed9cc61f3c45e89ed17e639e43408a7517da2fa42df89d717ca01bc7ee8149178527b67a68e7513d93d3673187cf21f939d673187cf117a13b45f98bed17ca1bbc7a68bc293db39d453a44a993da12a2151c06f0545486629885caa3e705ac0cd51ed88f2145a8f1cf9b04a23e128edc88d1c1d474e7c38e8f05d63ef27c7c20d1f1d473e2eb85d10caa3f3268ec3bd1a3946d601c815ca35f0634345853a994332841ea47af88fa1eba8d6c90107aa12427c7c4651f1d39ce0d18e7322b700fc0db502989a239ba151c663054539d68ad8e6397e61f445f84e1783be29d26eaca7503a62bd266fc8bd00a53276731810099031b0490e4c5d8616327262bc61b078a0ae2624c41f06f12eee31b88c2887700dc0958bba806700cc21d4c2d80ae062c04c4bf9808613945fc91d6840b00ec1024ba3807a4962348c6f70d2201ea055c72d0f6e02aa301c60319d115be2b78b4d11eb124c3fd46038ade2d3424981d50ff628b22b7c56f158a23d40608be48adf25e42b78ce703c23b74516456f8c7619f42c88e170f9e05a424989791b1646ac8bf8c511fe2) (q (ReplayFast.packedGroup 6 0x2dc6b0824d184e31221bcc0b71ac235bc1bc83a78eba35c21bcc0b71ac209346138d671ade1ac40fa881d108e128409d8d4b06f233fc3f28d1b021e0d0c3a882d30d0e35ca1bccd6f016e35841ef81f10ba201a414a8cd702cb14247418d6a816f309c09d8d4b0baa174c1bc8d730dca256467f802d04a602dc24981650e261a9c35486bd0d8a07e46b78d7510421e9442f81830815059605b84930276352c1bc8d7312b233fc129802d02ca309c0f9882110be0f5c13783a71afd0f5e09d8d4b06f235cc4ac8cff005a094c05b8d67184e07cc41091c510ce217c24985d50bae35bc1eb8d6b089e35d43d2878b177a358a227c5d125110f5e09d8d4b06f235cc4ac8cff005a309c12981f31046220c6b8850915d635b44e68d1b009a04247a740b79ace128c09d8d4b06f235cc4ac8cff0dca17542e986090bfe02dc38986a70d7a1b143638d6f1aea35ac29d87a50a1232da05bc3d70276352c1bc8d7312b233fc129802d02ca359c61386510c1235c40f988211046217c43387f7150232946b7875b1ada273468d804d016e1bbc204c10900f102de227841f0baa175c2048bbd074a122405b43d786f235cc0b28440874f0e941eb437982ca04ec6a58379074e12541bf8d6f0f4e1d3c6b647a782520d7224ac3a706f2125439781651ace04ec6a586510c12346c2c7886d1ade1b8428b8cff04a61e9a436c6090ca21cbc2c78d1b074e0de424a81651ace09543d3c4a3171d0e9e1bc8165184e04ec6a5823704da09bc67f8d6f005a40d4411874f0e8a1fdc6b68d71074e346c0268183195d0e9e0948c6486f30e9c24a81b902ca309c09d8d4b0caa194c25b8d69088a06f468d837f1ade09543d3835506f11e9e0dc846916cd0e9e1d3872f0276352c328860904de0dfc2c787a6874f0e9c6bb44958e5e04ec6a586510c1212542c7837f1ade2bbc09d8d4b0c12194439784950b1e0dfc6b787451ae204ec6a581650c1219442c7858706fe35bc12a886d04da04a45d28c65859a0d6a5d2ccff07be195432986510c1a17fc25b819b122a060c52b486d82521954677835d10da2b8224ac165092a319424a81650276352c28b86e11ade09545d247a782ca04ec6a58d771b2a145c3708d6f04aa1e9c5d64d9582ca319667f8253174b2e9439a8b6e892b04ec6a5826f1ade1254577c74d1aed125609d8d4b04da33fc0b28d6707be195432986510c1a17fc0cd84a3030618fc25b891514ad0f5e0c18406874f1d346b74379815215b20b2c13b1a961954329860d06120c1c68d8d69039a11140b281bd1665059609d8d4b060e0c246b48d1b037a04ec6a585d50caa194c18384450bae359c6b484211ac60de41138165068e183418481cd0c121944185858f15de05941a683490c1a04ec6a583090caa0c1c0e68d1b061635cc2b48d6d15c209541298d6f19fe14c47fc41659ace04ec6a583071ad2125432a860d0612073468d81bd168102de6b4849507be182c3068d6307ae10841d38c64800333fc0168d61049a309c1ef81f1052a00046b880b7104605943fb804b00e9000609d8d4b0dc200b461385d11d061af46b586bb03f2208c3fb8abb0001059612683df03e207cc410881d10be211c2038343074a0b4c0b24d1d89fa142491f8d6a99af00b4613824d03e6208c3fb813b1a961d4465f8d730646346a65fc04d021601e2657c10900e904ee09d8c27871e359a09dc13b0752358c2ea83a5184d04ee09d8d6698bb1f9468d413b98ba208442f823b0ba2175c251813b080e34a40bd927e8277128c09d4ca99d061d6c6b84c5d847631260fa8c378ba21aec35a8d6b1d0635c2613c5d706e91f9601b85d30bae02a43f24c198bfe4a1260bc1d100e9300e3018cbe87ff0ffc5bf4bff8d261a5439e4bfd8ba219725efc01f004603ea427c3bf078219a22c0c5810b6216b45104581943a16e466743998cda18242c0865c82c305845ef83991d760e5c777482b905616ac77c4021803a008407d482b9056213a5f1c6bf0f292f7e0b08399071e0e4c7614bdd805a07cc5eccd4700f50a7e38782ed053d2f4603d85b700e910e610891bd0cf110de21c843692b309b44ac4bc986820ce44f14bc780de39ba4a4c47923e12426484894906762432484c339068224225dec409089e0e9462449cd8152048c2be805f13992ed630c8f5e974f0bcc81f4af388c22ffa4f0c2e713c11abe01786ae91f316a447c450189da1402407c035101d2bc6192908e95db021c6134865806a2192575c6b31ec91e2e1c5878a95cf1ad48bb45a78cc2169a560c3211a392a8608f92ec94e70a2483640338d6e00ca04fc03b013d28361398d948f031eec3c040e581ca024a075c0eb0125254e1648bbc92a30b3c4a840b5816a254a47cc62311f117e631185f880fb165c03e45018c4214024eac66324e126763118c368f031e6c3c0415f974e057a4c0c6e104ea47b46964973815a2c524b1c18100f5203e35d880f03d1256602c8c5c92ab122423c84909153010c74188a924b10c8e1918be2929b0b640538d2291a3234446991a3230e348c00181fa927f3d241258efe8e871d7c3a490a6848f091c49f874304b6096470a493f848e38347c2825d1f35091e123893f04860914724493f848e389c125900a848f090412482471c5d21f649f887d1c0609041248f2a927f24fc8f1824d04aa) (ReplayFast.packedGroup 6 0x46b2814d1a36014470982151ac207c616982f51d6e35a20a6c119007a05946b785d100aa02742928ca91ad904de2e985d7023200f402c8027017602da004c03102ca35bc35883a103f6208c44188211016206c8cd8119000235942ea85d70bb600cc27e8211046e09c46a5814d001204dc8fa921b1ac5059608c80011aca17441448b2d1ad600d435d816503e234a41718d750bb60e840fd882311061f9c01984fd042302840bd814e83e304642e88001092a35920b2c0c1016d04ee27e80a0823304646b68cff0422346c086804d005a0d4427e813b1af61aba09dc165023207c46b080011aca0a1409d435183e235840008d6501aa0592108c1f11ac2048467f816503e235841bf8d4b047a084401686af1036466c25780011aca0a141ae4211823235b40f88d61000235940b2828519fe02dc1a98117139504660f88d61000235940b28285023233fc01686550ca60844094837f2262352c6b4823d0d5e206c8cd84af06ba11145c1421183e2358467f80b70002359432a860d1a360844259835310bd084667f816503e235840008d65050a0d441ae82110f150d460f8812f1ac1084667f81f11ac200046b28165050a04641ae83d70fba35da0b2cd6f03e2358405b82111ada05946b9874506f108460f88d61122a02da0b2cd6f02ca33fc10881091a3508466b78165020e0464333416599fe00b412b86af10461fdc0f88d61000235940b28d73042201e4026804f1a36352c13586e50b9908463d38cfe82cb00046b28cff005a07c46b082570d5e208c3fb881b233608440b287451ae108461088d6d00f20134027874d1a36352c6bb8129095e09ac25c835c8423142c03c804d009e346c6a5826b06461d3c6b941f183e235b410887571ae508460f88d6d04221da46b742118db6113c67f81f11ada00b412786af1046220c2e886090bfe35c45758d6b0d82010c82d84e683e333fc016824f0d5e207442388230fee206c8cd81f109fa1e9c6b783511a3601340858075042222846a5421182f600046b282df04220d0c1d28493082d0d460f8835109fa04642be81230b910d4667f81f10f4e35bc27e886d1ae507c667f824f005a1abc41187f7197e346c40d919b023200046b2812303e235bc3338d7306b61d2c6a58baf1ae107c6127802d0d5e208c3fb8cbf1a36206c8cd87511ae627346a5804f10f60cec03c411999fe00b40f883511ac2093c35788230fee04644558d6f0f4e32fc1d38d1b051e27343a88d72874f33fc1a88d61023200b412786af10461fdc65f8d1b074e048c08a89c2874f0d446b08cff115635bc2e886090bfe14ec74183a69157358408c88ab11be35cc4c085bb0b8200b412786af1036466c46f8d7306b6352c0008d6504e61b8441187f7197e346c02f8233077a195430680a9038e03f24c0c86d1ac1237e127802d0d5e208c3fb8cbf1a3600046b288df1a96013c08a807891bf09cc19148ab89fa35844368d730db6113c05b81f105a122860008d6504e61c12436c02d049e1abc40d919b000235941ad8d4b04e61b84450874b1ae10d6e17089f0823317446b687691ade046427e850711be35aa08cc0011aca0464016824f0d5e208c3fb8cbf00f2346c0278d4b04e61b8419184331ae61d246b8435199fe02dc0008d6510da0d6c11b8285068a0d441358d6f1a96013c4558d6d122b1d6c1bc48ab805a1abc41187f7016e0b346b887a70caa194c32880790e8a04246b98d1b0afa417448a810082cb17440b2486d8bfe12e48a7435b99fe1954306835b06ba1e2c12b823d1ade352c1bf83071a36217e0e28d69021206f44dc478b805a195430686af1036208c8cd87f7095e346c0e2804d0212268c60b89c08d5f30dc88744af85a60c441848d73194e352a1ebc0b7047a352c1858d730e8e0de61668d70827733fc30485ff04ae08f46b78d4b0e0a1b8425740b78c1217fc05b837907ae04ec11b86af19fe095c11e8d6f1a961c14370835f0b8212be4558536827700046b2813b005a00c467f84af1a5104ee1eb8379016e00046b2835b06be0a0c67f8285027635ba1adc5ff025e19f209dc37902761ae405b80011aca0d7c1ad826b0f160b4c6a58e7503f11e9e2e88d1c8f170e746b346af86f202dc0008d65050604ac1af43d787ae0de43ee44af8ba212562eb840b831a46d2203c5090d5d0f5e09d87830ca61f1a1bcc13b0f0602dc0008d650ca612e43e3413b9aea04ec36285d50ba21e52171c5d50ba22f8a09dcd75016e00046b289ed1aee12e46b886b50baa17443ca86bf0d9601ac6b7813b1ad600d46b780b7000235944f68d7709722f4c30485ff16ca443c141826b104633fc29d8d4b0fee14240278bd703be01ea09dc0011aca195411b8257083a41c467f40b79ac202dc6b782511ace17440008d6516ca014c2538bd2816f27b46bb80011aca174405b8d4b04722d94029806b0fb902de6b380011aca1954329827316ca093c67f8d2d077a0edc6b484451ac60e0c2108bb8800307c409d8d4b184e359c05b8d61094209341bc86e107ae208440e885f108e102c1a182d3080e346c17382e31ae635a422782d117a62d944c08cff03060002227c5d50ba61af493044078dc2359c6b084a1095e460c1d28275080e060c67f440b9ac2102c68d81150fca33fa205c1070216044c67f8d6d006e016413a8d5a87af)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdd6337837506e230cc3bf9164848f21f4123803b23d5298e02091ee94b739847b0825721a10fce1ff815f07ea0fcc53149f182be31c21ffc15f151a0ffc62049e78eee1e7a4eccfdb05ce3a2a4eac4cb099a161c04949c384fe46924cac27d0985260635389638f6a1e443e3493da4aa2d6248ac2df1efd242e34e879d22a912a631b84a88abf16a4268855e901b18a433244a9901a12a446148f98e264802381c5630e0523be2a189d491d30b9425d48b180de2b62455c73f0a2d21b633f85c490bf23a457042e590be0d3c1a988b1096e0b9443688ab11d3075c5d548cb9bfe232a455c2e5069e2b82436ce7911550b9645884b705ca39e44588477069e2e2445884b705ca22f4474847b08ee21b41a38353069e068c33f914f247e1c1405086070d0206dc5d68d8b211e0b2416682bf22f6296c77a8ddf125e1d1c6448b9e85cb0d4c1a782e5139623b65d5877983ba2992172c347069e22c423d91ab11d211e423b84b710da0f5405d82c9059a00fc8bd81510f921f343bc8c590f2a2ffc0138ef5204a0b92474c34f1701238e34e920a91bf10fc8e08444919b16e42d689c4916322c41a9834f1199232631e90c7108a065a1cbd07b1ea623241cb83952166473477248cd8fb624f44e58bab03ae264c57048c9a0f63d4c1be9050916321b425f446988d22dba436c34f06a621b42078b5d11574ae4570486d90da0d3c20c48a1859a1f32436c4b323e20d3c4368ae08c5b18b45d6486d89720d3c20c8bad10da39e4316486d869e10645d684b91cf2217c0eb840090bf0d3c1a989ca90bb0b344b8484b9096094c12c8f2a9097402c1278f48904f23b447c4727904e1c9a3d3c9950f4e212c0ee81cf1679212e4ca81db0f4d1f9e2308af30fce11942358b268fcf319c58c47d7922623a44a147a7932a1e9c0ef81d113691e9e50b81d313591e9605880fe8f1730442318b488d5f15f42e2469180ea1e8c65345db8d62095c88745cd8d263452273c66d088112be09086d4892b12bc24a43bf877e186a0e1c05d038512be3e887d71819125660587d31835113e16889ec8893394c70e842f1c6d0f5e36b908a875705848c0882a874f417c5528ff485bb0b74707421787ca085a1c8c36110b9005e00e8017032e4b9c0c94379802e02721b1c3390682276216ec2dd1f450d4617582f31f4d0b7612b8f0081cf05d407381cc8463242c049421786c24102108c483247502e617080b883fb14948ff41f7913e36420f8cd3d04a236b20c0c18104a2093c689418199f209746a2416585ba0eaa0a6c28d10fa2d9208cc3bd063e33ba05cc6d90425003616d8c7e80130d6c170824323c100066b386550ca617542eb800d088a111c1ba83b508e600246b080011a6619cc6b88119000234cc02080091ac2359425085d10bae33fc05c815d1a5206041c88a82817318342ff819a801b17542eb8377001a0004699860b0c1a010405c83d902ca09a48f740b9800234cc3398d710082002405c8d60801b17542eb83771ac6359c0008d330ba200341c382991ae900362ea85d706ee358c0008d330ce635c402080091ac200346b280b9817202de13f91ee801b053467f80011a6601040048d6104b200348f780b6801b359c0048d61029a33fc0008d3302ca09a46a583a9022a00320b2c0091ac200046998673017235c20a6c0091ac2000469986731ae2046647780b98eba35ba05bcd6f00d2000469986090bfe470c6b5853b0a122dda006c0091ac2000469985d10bae18342ff84a106f62edc4f38c2103fa1ccc0ae8a7f030234a2004c0011a660b240008d33001a0d8c0048cff000234cc00691791a5200ac11b826304ee09ec6a58d651ade013c36b80b71ad614244b187f12336085c1d283a92392358a05bc001101a34ca006c009000234cc6ba800d016e08dc131827704f6352c6b28d6f0d5a1e948898d6f0dae33fc02786090bfe35ac29d802f0a121bdc46488cd23361fdc10b807b07ca311a05bc001178a34ca006c0011a6600346b28277016e46946b740b79a520004699800d1aca09dc8c48d6b0bb6002430685ff032a18242ff80090dda14ec67f8d6b0a1217440be8ab8801b002467f8d290056000469985d10c1a17fc1ef8181033202dc11b826304f6352c6b7804f0dae1ab43d2800d1ad6238c27e8690816f002467f8181000234cc2e891891ad6176c5664009800234cc0fb8001059234ca000c5d10bae00046b281190012102c694400982ca35bc08c80b70002359432a85d30bae1834018814d1a3607140048d6104a2043c357881b233608446a5827100b202e44d181bd0ea235a45608d728013046409586550c1a05340e28d1b001235d408c80b70002359432985d703e2352c1188307068e35a40de835123b211246368b4086a335a401881651ade1ac40008d65074a0edc6b1838903f6206c42588b10842359a118c059050617542e882310d261e520f8c0011aca0464141814d1a3600c40b28d6f047e1b5c02886af1036466c0f8821484231b5c709414d8fca046209bc03d1c150026004803102ca35bc35883a103f604dc08c80b70ba6175c1088d4b00b202e209bc00902560462004c03102ca35bc35883a103f6206c8cd8119000235940048d6b026e352c1088283029908460b28d6f0dae08fc08c881b233635847098c5c829b05946b786d7047e) (ReplayFast.packedGroup 6 0x302a010c12906ba1e9c03f817f0352218410585891d5e457c01083e509e218f493c80970b4a416c46f90b50cce0ab486d856d05ee3eaa2d2c129091d1626094835d0f4e162465e89b48b1304440848401a192398404b85ca84172bfc4f181d5181504a62f1817f084e376409490231a6632f419f8400825305fc2138dd905ca04a4757820b004206a425f840f057e237a105c473096633bc1648eb48253082c09483e58b961ccc864420ba16a06f45ac412988e6307425990c7025105fe6dc8dbd242104a61ac8129045a0b943208fab041a2c82099c037254104a64ff89c7045a4632071cf7b21a1027e04f8db90346038c8a786811cf2181c3198639036e446c0e2923f007e02a409190bf241e330c35780c51cc203e45f590db01d23f7c09480e78266039c8114133822a0b6c4ef8a3709a22772094cb5d08f23764677915681d31c848d840e786ba0b2416682371ec2435c21e8745103643448cd91a3194a344a071c09f034604a4074809300fe038c07389a502de2042073c0e70b4903a604f817f01c6492c074861702de04cc2c4809f02fe038c2de898707c905fe0bf8f9104164324399817f025220545e4902306ba49e42e185028e67333c2d4858082ff04a410590c9102a1ccc0bf49178b5228a240accbb0b62285a105c12904163324399c0f9245a1cca105c12904163324399cad10b87076c51d420b825205fc0ba85cb1b7247c491690250c7a03bc333927923262e641ae91830782082c8098c0a82ff12240bf90b484173eac86d922d22ae0b848d890230d460d744228814825304a44ad820b0b4b110486d846599da1cd460e420b841604a21f2cce710aa48fc66a90be8417256c07480e5249605bc4ab412980fe068c0cf812916ba4b6c0bf9023216a12cc1f2908682ff32cc6468465183904a65ae8db923e205a4916820b249604a48648ce70b2e33b2094c1690b8604a431e8a710e6605fa105c20b00ff171c864807f0b49082e8f8847d02d240940d6820b12ea304c4228ccf204618f42598196841705a40d69025041643242d889171f61082e0b481ad204a47c423e81a30b9618f410592db108a408c0cb88151d6d22c64588a4b00e228fa458c06d1161035e59a8c09019a035c50a4b35935a2ce40688afc942732ec0568cc6935f284c59a44d5917a48fc85f8e7909aa26bc0ed8cf899ab33cc2688cd8880310045d64cbd947230860568a288c83033460e409f99fe027c3208c21142613560e884d494272abc0e78a13197a2862509c0ad09de284a610c8bd0cfe4b8c6a390be935f335c51b84d1135d2abe55780ad156513560ea899909de13524ccc99f015a2662320c7a716b213bc3204545882e421a04fcd2919fe19fc8a78633247e42fc66a809f0cfe453c319923f217e35843128c2108821c1486d90d10a8a082405684d119b535866b081cf0cfe453c319923f1ac6337c6ec9087030648147304d638e0a02848688f7b041202b45114d618cfe453c319923f217e01ac6ec870521a208240568acb09a22af266ac67f229e18cc91f90bf0cea335484392e119f2060c7308131014237649024d47969a2d542688b48813f027c6a34d4ba32e288a6a3cda5039e351a04fc34d25c2027c8114d47947a35160568a2c99ab453c33f8cdf20a633521f2cad1191a0f946304c1398260cec5144d3395fe0cec4da4d299a3a2d6267fce791a522d6467b80ad09de33fa694cd291a29347668e8cf69a53266c68d8d1d815a339a68dc99b19ed34564cd8b589a2740cc7d54cff9452075465d4cdd8b9643222d2ca290b8e33742d290c8999f28a42e58ccf0b6e432267cca4d14a213445254cd79362076c5264cc3943e171486444d589aa22f491f90bf157a2b0c2688aca997b135445e923f217e32dc65e84d119852c165828b8c99ab1c1c868409f932e014c26a914f0d02414c8688707041202b45d6825d04a209147308f61013e3eaa657c59d23ed2cde757866721b50eb67f6907521ea0eb47dc4b35966a2cda5d9cbb308dd32a67ad837d20b1209e413817285bf0ba47de417f8cde11e423e84b525a2408c7d582df05aa0b847578fdf02fe436a25bc4b5096e400a644c17124a13216016807b1a8e176a63fc09301d20392633c7292252498c7bc4c5d880617e21d9c78307650ff61fe883090ef16943778876841719bc1054c49808621aa61bc23d190930a6328914091cf275447343f389260fca613c1290ccd2ed63068bb49843265c81d45db805a176a073c48501cd2bae0178aea9837017c66a4c17808623ea608c311025237ba055c0bb015530360c791ae95cb184c5724beb8cda44ea5ebc7b91ded20660bd8818978b01a45f54b998cda1e745cc4bbd8af6186a55cc4cb099a2ae25dcc34106722792108c3f5185106be0d78210976f2c742274baf8b42312a5d5cc8d1756083460e4ba582d602040cd4b9fa522186a5b8c4ed0b26371a24dd0b50936421a46ace8f11aa3ef21d4c3a916e12e3e53182d09713462c1684a9995160f8454c4b8386820cf44e34b81835a03d4013487789da21da5b3c2391ead2bce90685c695df195c3e34ad98e9e406a43bc33b10ed005600a82bc9583260c0134ab98b1e024a552c0a11ca12a3616683589503075c51b4a7f83b628da532c23f1c19182605a8436873302d432e40b380c2182432e83990165)) (q (ReplayFast.packedGroup 6 0x3d8406584fd0d7a432412788cd0df2044c5e680c301ae42fc26491d712c644a206bc5ad101d01fe3ab90da801b39848118f610ce2003486885cb09fa176c127802d10461fdc65f8751166d00367b09023182e42fc35d86710b9613f42c8824f005a1c945a38865101e206c411865f17ce466c8d187f7116e32fc4498eaf0ac2199c2a390db001a0d6c7ef8fab062a36a203ac02100ea035c96990d70ce23d8403f826321920ad43388f6104c6432401b812b25263f7c35a870d163642fc01a8557066a13f439384d684c708dc09580371b7236f416590d104aa08fc8438fab185a33ec02c8191013a0ae428e8211878a186a03fd0d7025619c410890c907ae233410890c909fa098c03f90be87af432419ac12b013d084601b812b25263f7c16590d10252149485f8211053d0b2e298812883f730b404e851d0a5e315a086c037025a356a06bd0d7204601d406b812d03f5035e86b902300ea008406b810d03f5098e2ab880e821b14c419a40d78596032e864809f8b72035a03ac02100ea010404f82c9019608dc10040cb92a6398486b86710196043409785390992134c31a926d10a9043686b895321a20b240209293018a3f7c054870d1d5e2d9413183d71f55032e0868107025e04848648eaf009a032a086c2c9008203140548eaf009a172c864810d0195027e03a80411cc20084811809f046e09748f790d0819746a406590bf005e1fe4575409fa046435c04f83358eba434204fd0d7066a408c0208e610ce2305c85f802f07c2172c27e83e51d5e32fc3f891a3129a027a1f2c6711cc2172c296851b09fa305c85f802f0082199c86d83e51f5609a478c43e5809e0d6c41787f700f6077403c43e18182270c261901317a5027e5a18fde80eb398486b80211ec2027c811807503f600b4127843d10461fdc27e8cbf1d5e19c409186670e96436a03ace610042027c0108f612046093c86b843d066a206c8d1867100ea3f7c4a68eaf0246172a03ad023049e10f440e884710461fdc016802107c2041c06081231d5e013403a81df06861d2c1698aa321b50f861658020866b408c86b81fb8ec6432204fd0d71ec23984016867103f6432409782b7087a027c4118c170fee434419a84fd0e8a436c6138eaf009a102219ad0c9059719c42e542b79ec239846dc8dbd046e296c11e82531f56421c2e385cb0dc2414c5da84f10c360f14315409fa17e432409786711cc2172c27e809f21a20b2c7a7804d056d0b2e864867102120ade7578c27053f1d1486d409f83d2208c3fb802d053e3d3c026804f013d0a7e14f8fab06fe0424757429f809e077403d41fb9ec239840fd90bf053e08dc52d823d0d82479c7d5429f8b223984016843d10461fdc2dc829f0d820ad63ad90d0853f010c730921d23ae13f431a8079009601340278eaf1f560dfc184883d095d07ee7b086b51cc200b4283855715d6203c441823714b608f412988231f56421c3a481fb0dc2436c1858d7f076e0a9451342058d920b2c1024211984e25647578fab041708fc0f3cf05103607a20bfc2c124220ad415b8fc5234d04c63a890da824f049c04e40d78b5a035a094c1310b95035e2d98a1c8197142c28390d1190242fa04fceaf06fe3eaa03fc2870a4a43443ad90c88043027c6dc8dbd0042030490840218042027c03f8db91b7a484406580d70cfe25c48118e7901423984094824f048609747b08fab21a21b243804129998625c481182a71fbe06a420f87b9128e25440bf81291035035e06582a705a6107c1668fdf1cf2435c33c883b230e19fc0508e6105923d8421e870514b5032e6dc8dbd242239e40d4841f0196408c06b8fdf12e219fc0508cc31cc21ee44a38129103625447b0824f02ff3d840f48f6f217d04a66dc8dbd0cba468c9468eaf0b0615dc089d0db0eae4322073c493066a276a06bc2c712e1032e73c835d0cfe0b9405087050592296a03fc021013e035c03f83491dcd01fe065807f0cfe04a206bc02101ae039c66f84c281cf035c811809f004201fc73c811301ce26b419d8afc81cf206455740d7813e008403f80e70226035c089809f0042039c03f81299cf222f491f89af217d044e04f80cb0041039e6dc8dbd069e484206bc6830202035c75740cb80fe124c33f84d480ff39e40d4914f0d02181c3198639036e48fc5358e2112f62224054803f241e031473090bf1b7236f42e2908f0aee436c21b80e71fbd0086010809f103e027c0bf8021018205fc03f80cb0352120c07c82a72266237a065c0cb0252079c5e49023022605ec076820b210e0f841fb8c8a841708dc1418277050a09ac7308f6121a23eac027802d0bb6208c3fb807b17a213f466e4113822615120f3c0cb199104a61ae82f72045032e0bf8b5d2212032c1a78a330831044e54c83e90421008604f8021018205fa010c09f004204a4811820b0f4e0bdc1f28113216a079c208849b1425044e81182f7013e05fc1538fdf083e044c7578325063e436c7d5829f107647941ad87570801044e81182f7197a044c085840087cb26d41a08b3c85ef0bdc1a0833f17250bde5c18a16841704a47738020825305fc01081a9068e1e9c094913c83cf17d4664412982fe0a9c7ef807f0ace06a4186830f060e3abc86d920d1f5601445d3807f036e04240f38e6101120f92010c1290042408c5e48a170676) (ReplayFast.packedGroup 6 0xba636d84410e7a2ffc38e920323950a5e28e800d024e0a5c165c34f13d90a5e093800d0a3a1f243db8483025e171c2e587cd1cfa0fa44b88b730cae193432982e916de0a5c16e83510a5e035c0db818d224e10645798b990e790a5e0068127059607bc14b85468907151428586db146a0d2439e42e9825e171c2e584f1001a0d6417480bb018614b40f782a512760a5c36e856115e50fa609785c70b9613c4006834706923a641f4862d05ba0d4401b8099181a06da1f4c12f068e3dd42e385cb09e20fa47e2848285d30d6405d80c30b0218b417482dd00aa02648f892ae8b0312cc1a882e48ac30ec473645578b6e16022a4c54923b63e522a4c549047a22347a145499bf608ec72045478a8e1d1c7ad8fa5047a396a2a3cfa71eba08f472e450b8a161d7c3b290ca8a8b15148628747218515163a9875f21a5147676d800c8a17430c3ac90c08a0b017c3d2444f8cde1e9a1a8c351089e41fc11d8f58895f017c25742f585ea42e42858e5485d30ba428e42f58a0a141c72c42efa1823d5c12b8e5685d30bbc74482e91d150bbe17a82ef1efd14767528f9f05d63f42227c44f06a1146e74c80a925ae2164062451182be0fcc1fc8ab28a1b43347eb82f31d51113e124823f1e850806164820085bb0b74227823f049637ea26bc6590907456c062444f9eb2396411e8fa286a33e8c78082551f290be617c8fa71efe0bcc74442f985f20d441768eac85f33f6c17c8e8a87d31ed40f789d086bf45e40db431d909e122a093c35f001a049c1f4831d07d21f243da87cd203a135c3ac901a87d33b6c22783e90905140e11e8e28890725c42414015a4ae00545c44483889e1c7c5db435f824e00341af831d0f9a1f243da835f0906135e366871b0db609fc14089d10e7644bc264890709ab130c76d435f86be07bc241435f92e2113c3e4871b176e0c6c3da87cd09820d7a25ec4bd047209147ac44bd9e0209447d1449ba0aa3d5c1c48ee889071d843b390ca876319bc1d8443b8c8a362a0e6c645039910265c981d715ad101e8c8803285b30b6474582d51d11100619284c085b30b6448a43e9863613021f2c03b1a6d0f660b883d887c303f402e91de87af30b426143cd9cf219fc050435f86be1e5202ec05d01f90ebe8d1903286bf22f476d4335822a144218ec04124ae1f32178c9d905b60b6475642d7908a48d20fdc059006e04b40fd42b7856e37ec12e8f58856f09441278e58856b0c4c506419d833a093c11c8e0e84c713f42e242058236430a0f6c6570f9105fe13884c282970b84611413189fa139207dc10701f504a609a814a824f0034093901d0e8e407a093c7610eaa434a089c1e92175036e23d84bc81af00dc0958c2c819700b45a388230fee013c055c11718d10296182871f00fd028e095835906be10ec259833080ff0afc1e6407984ea3fa203bc055024d01d602c82750219008629191a8801b008403a800d00f201dc1028f6080ef36f46dc8079059a003401b812b018a01fc86880af0152069c03b90c90146027c2e6920322b1028e08990c880ff1af4055407780f20b340068037025603140548eaf015e4a4c7ef83330e4a19c46dc8dbd0b220b2c13180770252171c86886a90d8a2aa427e920d21ba42fc3978959006a3eac36b91730eda20a441888d9103a21fc4569143206a413c26c8a910ded01e6339800d014a030403c90c9204601fc05180ca80ff432403f9022814b003403c90c91ec2408c05280cb8ed24342052c75721b6029411b8a06814b027c27e8b1b01ae42fa03ccf61204600dc39286710b2204b490c90d104a2036c93480c51fbe029405480791d5e436c16c8bcd0b962aa427e80ca81b719c4096921921a209442c88725058e3f7c03c90db0cce172c75784fd0a4a0b6405380cba17e07b4432880f1036197c5f391a3116e0a8444987110ac101e690c875121a10036339800c80ef0b3409780ab0189003600682cd1cc23d8401680cb219201dc8688a5b0a161ac406d810702423abc02680790fe621fc89090bf0d8e2f34089c74f21b5036e03b80cb219200341668db91b7a3dd404f853900861b1c45485fd09e645f203bc0cb219239847b0802d001a0b346dc8dbd0d7a2f3417882d70156436c4ea87170e2a3f7c0d281b51de2045c0be811302422044757858b009615a417980a7165e036c27e87ff0fea01da089c671013e031428180430c7a2cac29b40cb9cc23d84016800d059a0ccc39286711b7236f42c8812f056e172c2e385cd09fa13c40bf80cb21a2044c3978713179a2aa485f853b0c3a1cf4169830b1f56101c3b688bb1415044e730802d09fa13c46de8db902fe032c86882cd02261b1455490dd0f8e42fc32b920d0152031401f8ef1209e496c286411389e20b346dc8dbd01561cb406287150a92004c01f8043034603ec1d7831d15ba0d243d340cb859a36e46de86bd179a0bc486d87150a9206d41bf8ef11f56455c0be804f194e1e8c03d400d8ce6044c868800d0182032c86487692045044e00680c10196408c35e90c9179a01fa065c1071cc2408c0918eaf0196434408986c7179a04c2089cf611cc20134811824f217e3dec7a740cb9ec2408c35e8c170e5a2f3485f871921b61aec7ef8d3b179d00367308db91b7a003408980cb0a7213240218e830d8e22a427984f522921c544c04113a046))) (q (q (ReplayFast.packedGroup 6 0xbd21b5c6f3106d0d9663c83d886ab05b4208819686a70d4c00f85de86a7177c28d801300aa10ea1a6cbbf14ad0d2e4348c70869318ec92343278c7648a20e1c1c319950c8634a88a485f72be450c42f995ae073c52e42f585f631ca178c5b70dde01bc2fd8b6081c3038464442ef83b628920f8c1d103e10b2e0ed8a8685832a1c0ed89ee846b08d44d381db148908d60e881d51321087618783d284230f041df41f183b626e20f1c16d1f8d070e1b28b40825b2abc524412b83a22d6a093d1390cf9048e0ed81d5147d048609081db03aa2952090c99f03a226da08cc11900da01c455e4119944601cc4cf40db9332262a055c7f70155003600680838106036c08c812b024e0c2416691dc823304ac09380db01060c2408c81211519046609580db01060c2402f826b06aa046496b847b097d046606d834f010604ac093830900be173411a40db8106036c0958edb0986046426040db8106036c13884d481b73b6c041812d0256017c17c812325ae036c20682350dce1ba434f80530ba219bc36a80a9024e1a1c0f185cb0b0e2bbc26081c30e7e17a41ea41e3a4a218d4448864481b7036c08141239db604ac0918083098609cc1a9417f85ea1512096cedb010604ac18f84c08257020c0f1817f04da04b4093812b1519078e096812b024e078c54682c083c704b40958083024e05fc13782cd0d0e0dac6d4840119f905fe0bf812d05e2049a0bfc321025b3b6c041817f060e04ac1a38349025a020c67d812703c6103c25f412d82fe04b4093834912a204ac316834701060c2c1b582ca83c7173474c823282ff05fc76d418b878608420bfc17f025a04ac04181270c5a078c02c8951006e46fc10e914507ae18f40f8818b24e60ae20f8c1f11b0105fe76d808302fe0b06095833506e508766d78d8304a234fa0f1c951056d04b60968127089a020a096cedb010609bc285412b824e020c10e81e305820c9c097812b09d236a44a882cb080204b2165c4c705dd0b060f1834d1db5078e09381e31b52020c07282c10595078e10e80830a5a078c1d343278dca1c4c185873c843b020c093821d04de0d541a5812f1b520c9c24a84018a1a131c3a690c4864f08741a5832181061a1c093421d824e020c10e80e505820bc66d482cb85e233f2160c7130dca2ffc47186a6843b3b6c04181e31572087424084c283c7020c19084c11db5061e08f8fae8147069432e40838582049c05187131db611d4041818709ce23e4220873d0b0a1a7c37181e3023e151a0f1c0a90986104c02986730ba20a3c02a8037013618d42b04187810611d476d84010145020e23a8edb0582078c4ca8475024e020c67e8da90595020e76d82c108ea135c146805312c610340f180a3024e020c163832708fa03041a985c71b6e15e42e587390c6a14943cf85ef030e1e3a041cedb058211d426b828d03c6028c093805308262f3434c85ed240a020c42a44d783c611d476d84d70581078e23a82c10146049c0f185478ce60a3a0f1c71311f21b6c39d8601066a078c1b9447581460b0476d8349024e0d3c38984748a8b430472b8509216d0d4e1a9876b0eca406a1a9d0190ece4302160c1270146281c31682c112a20802160cedb0e260b041a9834d08eb173439e42c18c5a281c166895106a20b7401b80c51eea3a648a4907120e50aee0d1896a814711d41d3812701460b0438c82bb0e5a1b144a3451b803649d225ec577016911d676d84bd08ea049a25ec12725be028a23acf2f01450e9e1d3901f0e9a406a1d3c7550ece433217cc673024d028e0938673014603044f640a381460be467e854506760dce2a38a3a81473b6c17c832908fa11d40518bfb097a014c20984eb12c60dcc598889b074e1f441b08c8c897b3b6c26182f981460be41aa834b097a125217cc0a30b02162417c834f0a350be62c082f919f916266328126898f1d943a990cc86d72bcc263865706d5160605183491db5131e396871715e512f609082f8825b2dac3e88b6c814718b4051819d098e04b425e87530ed6407a263c0a3033a00dc1008edb024e0f5c2638201033a338421992d90b021b7c25e87e51a3e36046da858d13c1131e6a9810d098d160621987050a66158a2b7c7d115a5151e3e88a3c8147049c166854705ba028c1a84547859a44aa263c03706560ca423e8d53015232b495080fd0a3e131c32c9071098515167c38fbd05da407a25ed01916ce3e82100c4bd1f0e29dc80d419d840206747c3452f8b62339a0c5c0590316103c0c882b88a5b1b8451a451d8dca0c5c38442f185e2235215bc2b71e4e38a412b901a8a1709cc261426984d214c401d91448a07186461244d78512130a218c4311ef90cd62b7833502123a3a1f4c4fd0b950d7e08b90c286b3015c46742d994e630b42b142cb85b2474a14bc03b24ad08060ce85031e4d07b617490cb0e8e4332093c127001a08040f683551db507b609381ed059201047ba8e9922920d7c3e6420183da0104100812683db0a5c26b83e9024e147400682cb03d90ba63a6875921a507b626b812705d204bc28e829706b202ec29781ec89af049c174812f0b8e172c278851d052e0d1c185830915e63f1426b42e9852e049c006852d0a8a142c1bf826f05d114be6778b5d0ad907b60f68af287d31b941f4452d86161512241c06f14b10fa63e4871b0e79) (ReplayFast.packedGroup 6 0x35fc75044a5a35a232c0a2858d13ed036e06d80730a8a280223ec63b010e211223cc0c30f1911be87089a088d72264916441990de2682209c06d1c92073c38343ed92e631421b5cce919ea336c1b58bac830b04642c5407387460fb46ec8705001601cc6a5909e82c7058c0c2440d881a21821e6c00b11d101ce00583a31bb20fb40398aa48747002c17284c286c3002c1a3910685ab3e64848824b1c8d06ae02a8845035509f665782bc84a71d6c80d418f905645ec0b04149811649b2043c08723e50416082861709f22312082ce3b0b1e19640e64015802a3cb2059cd871b0a11ba029cf77213e094c73f404587de08342358f96801703040a483d5028a030c05d81a316ba19bc08280b300a613ac209834f132e054c1b880450982115c23c847d079a063c0058729059e0e8c1b082d5144e09f4041436199ca27f44c2833b0b62191421d8b810b8e3fea13ec631191a32cc655836110ae129490f81151e460e747ff400b82a6030c05d87cd0f921a2c2f487b71e5a09fc13e92250b961414322843b1702287c0058ad100de33620c7c10502922d741ea80b300a613ac209834f132e0dc402284c108f211f41e68153031e07741d1c5870745063e082814916ba0f54059805309d6104c1a7899706e20114260847908fa0f3405d818f03ba15ba1e6c15301760dcc1d1818f14750e8e06180bb034619bc39482cf144e0b563e18eeb17fa191421d8b810a9d063e3e687c90d1617a43db82bd1e5a09fc132827d244a027c2e58fe7206e0b547d940458292030c05d84b5223601143e08eeb0c8901161ea84b5039201140298153069e030c082899307b21a8c79640b382922d74059841881d340042128fc0816702cc0a481a307aa2d74337810523e246ac4cd922d02d203b40c7818d06e212d4259847d074633bc1e6868b055e03a491288b30b962e7431689c7170e16dc7f240b382922d7420c86710292068c1ea8b5d0cde04148f891ab245a05a4076818f031a0dc425a84b308fa0e8c67783cd110e1a2c1578f2d244a22cc39587c3013e172c31687950166373c257c7770c350f363e38a270ca612bc31641bf8cc2197c6714149837e05240298997045f08bc4dc8dbb16b108be25c81d709f634720a4c1bf029208bc4cb8bb10cea1f6c31c9053079a4b8c38389b91162351c737422f82922d640a489b9037e36ea0a4c1bf029208bc4cb8bb10cea1f6c31c9053079a4ad497185890232073c2c5cac315962af437990288b131bc40e783379b4a0cdc55f422f837e05240eb822f09f7073c2c34149837e13ec4cb8bb10cea28dc31c85910292272a2b6ca370293131c4d089f7145a28940a48073106d13ee0df84b983ca0e462b08a38837f02ec082840f06e2266c0df84b309720d1c17284fb071a0e44646893d06c241a41b98b5919fa03347c7856d1d2d0e462c585890a1a0e44580458986c2119c0eb837320d106fe06180bb133604140df838d871a12565888c5f189a4aec056438d962a075c4fb41bf8826103c4cd84fb06e212546468361071a06340df8b5714722ea46728985067e119c42285b11ff638947fb85c70212124407b8e8c837f32341b0856116b206fc084810f1c490e3664681b7071a495c67b83610ac234a40418b59037e043c791839b1d9515861b98511984226d224ac413081e266c27d83df0a2205140ab8589092a158450185b911fe075c58f45898b1216342ce81d70a1916763cc855507ae2b6c67185b90de23d522c6c3730aaa28da288c371036e0e343c185110b17280c0eb8b248a230f7c2888589947a075c5ad45118c521e6428881d713d22d32288c373244e23ac4298147137113ee7708cb2871b45d48f5838c88e738cc0878dea845f073c117440d82ae1f84206446d946e28ac51184c720511036643914886e345ec3d0837087af2df4540436787ae4992082c0c102090abe4878be2820b1ee40d485110b120abc22282bf02090abe23984b5235a25c40ff8bd6820b130411887b90b1206a4221899310b61dec22282af0a22103420f84930fb6240409e88f12222030c1d2840f221a0eec1db8367239e1e4c2f4804b0d4e1b445cc84fb020211042e3861b020a162c10c8829105a218c43884511b563384530846c8b1735646a78d5d13c234622c4c1a90f724b322c3c56f15a116161a68ad2873319ac7b98398845f2b3c54a8a52845b08bc116869d15ed160666d8cf523f233a22b0cb2303ae28022abca5703ae26822a3c1cf15a515164d480ad13f510360d487b9081a240496581ff259914b65ef80e48a372a9c5bf86f3188d14463dc92868a1b1f445ad4379803a0de226bc0f709ad0a5e4788297032512de25b90868a170cfc19d8b688a0b1a7c351873d13a913a63ee910a89af13e457644d5a1d2108c7f344c7a32e3012257c8b30ac610cc37f86951e5912563e88c8e81d303a42ce91b117fa221a138c2370a2107ee13881fa8903235c0fe40bf817e21a21a5cddb069511ee08385568147175c051417782ee2b8a23ac6b511a110063258c2887cb0c542824267861212ba099c26707c9047e08f813281af0a0c06b4045896a0112059c60f0165091e11b824687b303e4049923881071f3c04143d7906a23da130c3ef0f561bd403888f3106609821e9c7d918810f0e11f8e18877f075452643a795661f4c56942f598da)) (q (ReplayFast.packedGroup 6 0x83610684a7095a4202106d01d094640320f2c3d90a0906fe48281bf126106ae0d58905037f078449b41ab939e263a0cfc019004a0f649164185870e058e253901082b305647f984a72081056625684a31fe9053600c80250046007c401914312f225bc0b98ac08233301c5998463193102f622e845b160101ae03580df17a6078405e89d681bf037c05e8bc300d627b45ae89d71796077453a91ab17da2fcc669855481bf02f40358af503ae275a05ec0bd01be053205ec06b13da25f45f6894502b202f4904811882b32f0c3c48bf2817b01ac4be8bed0cbe02f44f681450afe450c45b8be70c4e16845ed85e117d105366ea806a82332f942d38bda81b7068c0cf80930f5d03361588da880d701ac5f840b3902e0f640e4409f87820eec21f406580ca062a03dc445076a1ef2003ceb900f6001c16685cc80f7174431b816d00f603345a940919cfe08f47db407b813e440a003c16d0c6e174400384a900f602cc0488563029902460b685d10c6e02cc5cc866b1a6227b45b2814d05161be4048859f0b92374475c87dc81671e74114822317662d9203dc00709521e740b686370ba2103c208807b0e7e08a437083bd076e19343278443168a350c0598dc104a22d9203dc411000e12a431b807b01b604646788cb5031a14ac2f74119800e10445b240db89522d943828cb4800f01ec0058007019b19346d187c880f7027c2e8863702da01ea003c2cf0016027c0b686370ba20b1c0038bbb019a223a003c09f02da18dc0bd85d10f8a001c03dcb532205001e163800b0da20e943358edb1a9236646bc80db1bc20b6c38781190dc2357c11c8213211620a44178d25103a46e43fb8c7d03d20a8468b8dc90006001c44784fd00f504666f0860f0f3a48543758ddd0452094464f40db9b3235243688c6b0dca37746af86b1186e345c76487691ba103365a9864d1b461f1a04fc16d02b1011662f8b091621002e060800a805311ec04f89171441002e02287cf001600a44cd8681229e265c33f92e1074616443038dd90e0a02842e2923f068e033406d8b5d1b160b341648cef0afa1dc408c840507c60fe461541198e8e426206dc0a10e0a036c08c816308260fe494741638e0a11b206dc0a10e0a1014209856c819b028438289a1030a297c19b4029808a1f3c0059105008a00a42c380cd06e6077467b4029808a083c0df87cf0016030c26183a301760d3c450829701b605a45ae83d5245a46ac1b8815119de31641578b81035611ac2e38a1f178a00a416a40db808a03341b980db03ae33da066c045041e0dcc0df87cf001603342c3863103ca2d741ea83a3097e051422b81dd19663234655926b02c5079602280cd0b0e0dcc0e780da819b011410781bf0f9e002c06184c3074602ec1a783fb019a05a45ae83d5245a46ac1b882c902a233bc41582af18b221145c081ab218e171c50f82d4819b01143e7800b098602ec25f8cfd06e606fc06d8491019a3ae4166852d1cfa1f343e481b70cae1ed43ca8bff108a431c2e5847b193a3a7a0e9ce35070637e20dfc0450f9e25c40058f3681b714345ac4073a2fa248a022c00b01b6011468d8cf70cd64b845d886750fb619fc1a782e50bfe18143038541014204647288e7f04aa0b24703404581b60114005820d00e619ac9708bb10cea1f6c33f834f05ca17fc30286070a82028437882c900a501ce022807301b6083405d800b16b22d741ea836103a6030c0f2833b04c20b940a28c8d15a2261c29783f1087640242e389f918c2054c0df42618de208dc6468ad117560d9c2e7420d933634545ae83d52356051407681bfa52e3234673836d19e5036e03980450016036c6ab83610b722c945a68b5b0cc218a433288b9115e144c5708dbb164a424c5aa899d1629036e06d83d5028a02ec039800b037e26240ee8ad3235621148638580837f2d741ea81d3037e07964a58955223d06fe1ea80c30b7206fc0e98b5d001608341e682e503ba0cec1ea85b9037e18a45ae8a9d158a282c45c88af0cee0dc40f2420d8b721bc40ee8a9d25322b141f78f54837f18a40a28949245a46ac0b48151018e06fc076866511fe22d44c18ce3112e2e043238cea81b701145ad8073008a16e406d852d1b76002c05d816d1d722d545f38b4d116e22e48a1916f104e23245a440db80e601146dd8073008a036c2488901084e05145928b150aaa2d5206dc0c30176011400584bb079a14b45808b250666083413080db169107961f39227096e051e1c38ff280e7051c02289b9123628ec5ae886f0fb6265c33f841900e6280a0a3c045028e0d844dc41d3846244920a3c671008a002c4dc891b147a2d741ea8629140628b488f8a0b08ae129423b88b5134228444298cab13ed0116022814703ae33dc4cd8546828f28f4022c147008a02b40e981b9039e0d320e9c99b19cd051e6a2804583ae002c0228d57017606e429681d303ca05b475c8a370cbe051c5128627116e22e48a1916f104e28b20a3c46f17e901160dc800b008a4b843ed8347097e21742484045808a075c68e40dba18e0b5a022c1b9008a19c44cd87db132e19fc06d4045947a002c0228dd703720e44501862903a606e42ab8a11028e144c4e5909307ae27da0a3c8eb10a6051c4fb4045940606e42b081d3001606e429689e50aae129425d83cd008a0d3c37883ef19de) (q (ReplayFast.packedGroup 6 0x26a0b9c17323f6157a1fec3fd043106fe11d81be80f71ee403d44c7846e131a282cb1d029913ee2c988ee842700d4398408d87764a42040c08d0102098410981b689df098432e42d985120b621aac8a3112a1344331859882c7058c84242bb8caa0aec0b68355032a065c01b809d07823002275c423084a3fda266c23f1c21132e8a589b31485132611f878686f3149c1bc88e688c7118c60f8b01098702b430143ff8436105c14a436585b6283a0c7c3ab031e0dbc415415d82ba0ffa092c287024a0d72175c0a900be009a14bcd031a021972138cd8d1b1e19720afc57522c50576138815e827f0e941c180390036012c02c83651f164b143ce805702ba17ac822813f054a412209fc23f23ea20a440e81e880af0e0c02a8e9500b23e2c02b801b1b3a366c14b808913a6411409f82eb209208fc4df844b004a2702175c6bf0e0504fe08781111fe6411c09f8fc305d6029c166904b1a4620ec8c381e9047e4b6482444c187123bcc11f8ec6897f402c3a2900e87f319bc1fc44bb849a38ba25cc4b9047e3b441c48ffc89733e0c1c48ec4896f083c08c422d876e08b225ac05f124112a642584a904ae3c92259c3af10350dce1b9832c895b41841c590ee8953097442544a587b20dc224ac26705210dce1de832a8287050c013415b82b6174416d837100c20dca248c1df03ba27aa23ec01f137511ee1b081c488f30f540ba8d8b02a6056c054915d00c2009a200c90102a21ee40d4863b037619ac05d8419054e09e48ec8c33228e44443e587170a9e15dc200869d0efa0b3426b868d065511de5d282128853068c89f922d07aa0fb4244406b885201aa237c8a100d511b68ce806a87630ec40354015802a01aa1d4c3a900d50e8e1d1806a86db0db4035446b971e01aa22ecb8900d5116e873806a88773c840354337866e01aa20cccb100d5104e8a8806a881f44f40354231846201aa206c72900d50b0e161806a85930b2403542cd859a01aa163c2c700d5030e061806a857f0afc03542ab855601aa154c2a900d51016395806a868b0d1403542a7854e01aa156c2ad00d50fe60ba8b5280e701cc03543f385a21a021f8c347032d0ece73e83b314d10fbe041908687db03cc13c42e3835224043dc8445255236a40ff913480ff48b40aa80a902a2009c02f8391030e46ac0b481a30cde06ec31d8327082a01fc4b4861b097a4a443de407f98661ef46d4913523fa221c171807f051d0f9e02a80a904f10f8e1ea82f4875f466c1d743d78106435a00cc01908f90f3600c840c8763006423c43a98032152a039c01900e50e8e00c928281e300640784105803204121c8c01913f10d9600c836481c30064070437380320ec21b8c0190875073600c81cc86db006463341af803206ba1b3c01923310d8600c8644869f0064813434d803245fa1a3c01915c9068600c81a0866f006496a42e58032447a16dc01922a505c600c8170836300640d842d78032215216ac01910110b4600c9168859f006491a42b1803247a2150c01922f90a5e00c8d0e84f30064422426180324522118c019225108a600c86a6804f0064013421380322b52029c0530426095412b8e508427445c7a8416197162e440678b8c81830e74854400b831e44d40b0882b222204f4109815d031e1eec0d486130c0e230c005925917fa1a841148019015e0304322854f1ee61e9a114d1852221002e350869700161cb2109c161105644440c780190f762b92107c8751681057e0af83f3172907963c58cb8837f0df41d441ab983219f20cfcff51e4e0e2c810414d85a201aa05dc0bb00d503ae7f1806a81cb00644c940df803249ba06dd1cd23aa460204dc09b018b03b424a409b9cf21f3c076809387da318a011cc4b18aa133c5864019804a1fec01189670032002c06d8c7f1ee9008e04d802303b607440498987003213243198a6f1225024e00c8093126e1bec482409b8046124c00c84c915be24a4319891314de083a011c01909922b7c536401981ca006433880c50136008c66689648047039400c8023013607543388919015a244200cc0c5004600640df80c500461f5401180190355031606280238046009600580de8047006404d8023004a39e4109822901cb006449c402581d61f72011c019013603ac496821304521ec200cc019003f0304035401992363dd400581a304c207940db814501ca0b240a6819f148200640ed89248033026c00c80250046007c301892d18ba2b020cfc00b04621a9431d819f23e229bc1ae80ed091210441d5414d813625944b0895f12ba033c4a740e59eea002c13082791212079404d84c901ca3b4c81840e584c2024c7ba82790a0a164407280c7001624240d181b7028a079477582310cda006435185d3004a132c011801f0cf61f047968ca123e205a43c284890c36104453c814d246509e60d18025033e3f32130cf750016259c0f0898683cb024c00c84cd004a16ec0f29136845313bc13c4213930a240c49b420f923e249c49584cf1239026e04d869f0d4a1a643518ed70f9e083c4bb87d312bd083e0498625018b006401180c481371f3c04980190d461a94011869f0d323b5c34186fd0c4a39e4107809b018b002c062420f8d3e1a9434c86a31dae024c3e78e790c4a1f4c52089188137006400f809b099225944b0895d123e243437784d1178d) (ReplayFast.packedGroup 6 0x15a04dd2f30c7601dc15787831cf206ec1ae8019082a104c0b68005017611f419983df0f9e16443388067036e445415f80c3059209840348587190e0f04198872f0136024c0ac8707041202b45d684c70de6075465b41598ede238446d8807115e17dc5d681590b4204740de8b5a82b31304830409b8032105431d91150b0e0f0473c87cf0ce2024c043c09b0e0e2adc0438ebd070a3d4a04dcec11eb20e1479d4087837a2adc7428c351d01019e0aa8151081609e42e48066800b026c03b80bb027e09e4025801902a24bcc2058087226239e40dd835d061205b4236890b02aa03c406d83a506220c0c23e82d30f9e05ec33882c90b8a13f40ac87cb05421aa4002809302c2066c0b1823d037e0e0c1c58fa8837f3e341ce8f928337066c7998a97093232620cdc19b0932108464c419b9eba3d6c7898f010e1610bc36c8219237a2a4a0b0c1611bf638141c38df682c3058471f839d1c6d05861c1838b1cbd00160b088fb037e066c7348e6b1ca6387c71c870f073a109400241bf9e063d8c78a8f6d1e6a3da47b586d9098a1c341fe419b8ce2058c11e8e2d0125058e0168bd9168d0586266816102c612b45ee8e6482c7321473487451ccd05867a98f031e2a3cd47b48425087105661578c0c827f18ec0db911501860154130409b80ee105400c4077803218ec208828300ee021c04d834522be04fc05d9245056104fe0dd807700321044141808701363044979828504ee09ac11b8e7902f604042478f730aee170c23680bb247e118413c804b019a036c33581b5057e19743df813f075a418c8578e6721d63f2487183870a1230c209fc13f1cca43b47d68f671fc212cc21e413f8e8a42c48728e6921ee41947b58509070e2f72066cdbf1b8a1d146e1409b87aa11f403f85a6810f06ec73d80610af605540a886d507b22fda03bc019050606ec03b8e7b02aa02ec2e4827880ef006413582830c7642f402bc0bb01860ac200cc52d02aa05442b0863b003214b423b805702aa06ec00d816b010e431c2e4836706ba171458b8077059a1f2c2e686570f6a19a42c7821d18ed015e29680190c7611dc0aa92930032165429692f30c760abc04d84770176152c0dd815506ce01dc58b827924ae39e41ae87bf0f8a0ccc0a887cf0cd606d406683590cba1ddc0af879506621a4c23f829b13ce3bd409f835102b205841c7805682c33d241bd8f3a82b31d14297413f88ae1e0c5d6816107ee0564225813f170a1bbc7a4415985661d1484040cd8a5a055400c859524ae39e43e281b5037618ec23b80bb0a96171413c85c906ce01dc58b835d08fa182c328858f061e1eb41ed80db037d006631d8e7925e614b40a2815508ee03343df8347033601a405d80190a960abc92b8b1702b221f40b141599cf203343df87c525e614b431d847702aa1f3c1a3819b017600642a59257162e0d3443e8bad02b205845ea870703aa465a0accbad02c208341fb84a711150336296815102aa03342b04147828e0e4c1c08ff4819b18ec863852d010e06ec73c87cf25e605140aa8477019a006c1b392d9162e01dc03482470b9a056491681858ce2024a0acc59102b206141b5433d867a0cfc50d4147828e400a0c2c7890de20fec51b855f201505665d681610f120fdc0ac862f030a41fa123c24702c62eb40b0878907ee28dc2af862f2015058e5bf8b7716f63f745bc40cd82c616040dd852d02aa03340768e790f9e19c4293907709160d2405d80190a964b6428d90390942433a066c1a90f7a033489a45818a5a058c07681550c7639e43e781bb0ce217342ca80bb06ce152c29392d9162e146c1239039068226f20b1c52d02aa4bcc31d8e790f9e06ec2c085cd0b2a02ec1b3854b25b22c5c65681628b9b44d406d4163848e2eb40b183f702c116562ca852c8b0314b431d85810b2b02ec00c4581905619cc0aa91ef017642741b3854b195a160481090d50eba433a0b1c16320221654751458186f6128c7ff85951d3514b631d866b036e43fc86c81930a5a16022cac10f143512862508162899b13342ca41bf8ca2194c2c78447061e0bd46d08d551a8206fc6d345878c7619ac0c680370b0e06da2e4c01d09f223942e245c39cf21f3c33881c28a4f2c1c2938c388b7b32540eb8b268b6703c49298026884f109c3d345a7815210a22d2c0a3072111fe23f890103fe10622d1c1b71122098204ccd53013116866a88a1a888707fc0da84428b3f092c77d459d80864a4a2ccc5991f0208f4711459984ae08fc70444cd899a3eb411e8e64899b095c26645959ece3c0c1258dfc8b272c640eb8c6e8b1b3ddc786824b1c0d13260ef89a088fb47c4186922c84bf092412f8df087130e2423e8d2b073634e223ec3850706349a138c2711b01039e0738339068211f2138c65504e235346be8d35070613222c5c71f0e2605321c4cd9f1a7a0e24697458980aa009a2c3c6550b030d6413041ad82d240940d6857f84f20f522b7c5d50ba20a622b6c5d109a5158605d80268abf0cfc1a08b908aaf165c626455584be16522a5d0c704f1151e4668ba10b62271a2a0c35901310ff63ba83fc8a5f14bc7a5823f1f3914be12482551e121d1478542df85be4052296c037007e064a293c0ad1881124633884910f65144e4f984930b461eca286c0b511820532248c0ed0ce21244558409b8ce2))))) (q (q (q (ReplayFast.packedGroup 6 0xd4887429b846e09b414d42c598f6035e11f92d92195035615d8e5b057e3f64755868f0e9e432c143883b23ca461c01280371eb6007c6d88db306ba03543708d2d2442147c299852b031642ec152894104250356755872f003e36c46d98fa5066231ec11d908101ae29cc06a881311010aee0348eab004a396c0848eab009a0aec16282e085e7107c8c742e1803e0afc7ec8ba70ace15a42e390c2858b1f3c026801f0ce200144d082bf1fb2029c179868f107e200406c81b903a20bea15dceab07ae007c02682bf1fb22e9c2b3856910da430a158c9d31dd90a8e29580d4853731ec7d242998ea2432a13ac27503110a5e27e870484e3094c1eb42438486013c170869084bf42044a09171195106ae0da81aa80ff01fc24d4253804a1f72118c2d702a6006c3f540f781ee08c2078c4a901e1091e7a28f97047e4232118c8dd046229946fc423184ae24fa116c36112f508ae01b80a90b11087680c8ad9203d08260128005020e08d20fbc4930922144a0f2c605249106fe05d82db0b45069e6c8889f1b1a1d146c9419f8f221e4c114419b83361d8c129419ba1821d7480c4189a03a432c3a890d282c7017c96b41618f8219720acc13d1f9904fe1cf83a11eb5026e668809b0eba1d2c876409b813643aa095c66d177903de46e825504bd03c67248b4b1bf1039e00e8f410daa190a04dc75121e5024e1c88370811b04e46888a90810f401c80585091c4d01fe03f8ed907363ce203fc38507063afa035c66b089d019e0d3854d17f901961a786428097123c22140199cb61d1c72e40159db600543e780191cf20e9a00ccedb002a006402581db1479012e3e783f30255006666580158f9e1f4c76d80150dde19fc65c40158fa6213460187d30032331476d87cf1cf22ad433f801519721e0c1514019a2ce3b6a00ac7d31db61f3c73c8ab50cfe156c65c814500de2142002c01f037601940aa80bb02a2009c2e480191cf2012c3e288a70816005416381b5000a0d342e2806b00ce122a035c3bd00f642f407b848c800b01940da804b0ce606ec31d8155000a02ec0a880270b9239e43e288a7248200640c4840b0f821f3c33586711ee614ec460865d0baa08c41b686d10dc210541d2806b048e3d04073850b143501ae30582971b1234d46cb8d4d0d6e30da032c015017618ec33581b70576030c0d28c87004d012e00a863b0cd6030c02581b70576321c130404b80ca006400280c3002a02ec73c81bb02a209e42e480870f7e012c03384290915019e200807f091d012e0dd82790b92012c0a6815108620624979863b0cd60e9420883c1077a03c4157861b00ce01ac328908f03ee09c2043c0190c7610ec89a87cb094a0c72032c019000a030c9798015017618ec0dd80b70136134c0a8840b031209e42e481630a7644d43e5834d0639005600c91f1011a066c208816d017618ec0dd866b002a0cdc2c3911502aa054413c85c90c361754118822b058e2ba44854015803247c4046819b082205b403292f3000a0f7c31d8e790f9e06ec2c8866b0ce2067c06181b71202065409f8655034a09848ba85a1012601a40fd92d9190e1e0c4438015231e0cbc043872f02b22e5c19e84b882b305840ea870702b1066e17a87b90335067e14d81bb011a001403280c3017609e42e4801902a24bcc20591f11cf21f3c338841102c206fc04980db01e212640cf40f18822102c44382af181a00542e280f117c106fe33887b9226a03ac8d982af045a118c4598ae080cb023497991f10176001400c863b037619ac02080b701360544205818904f2134c2e4853b0b8a19cc0b181bf226a1f2c17a865300ca42f407b84b6837f06ec31d801902a24bcc2058041016e134c29d85c5031247c43358163226a1f2c2e682f50b42194c63a841100ca42f407b846903ca046424c80710891058e33581be811b02ec00280190c7606ec335808d00824bcc04d818904f20a6c2e48163037f0a642b784ae82c709e400c815125e6102c0a28041016e47c400283df0c7639e43e781bb0ce2134c2e4853b0b8a06fc208826509ae42f417186af22f6082480a8cd11fee40ac162838702c508261588362837f01048f880050ce247ac0df81610b9a40547fb83872055026e31d81b70ce631d404d845d22e9058619e821c811b47c405d800500320f7c31d8e790f9e06ec0bd867125e6030c1048415046e026c0db814502a2102c13c804b0b920234293816106823ca471581d517ba2c4c58785f91615023600c81b70312051497991f1000a0f7c31d8e790f9e19ac338829b0562361480a8f290c360e0c0468ff685630d0419c8a37056228f42a284cf16fa277c3d68a08856326c44d492a5136d0a6e8f885c2841347c400280191cf21f3c3388411037e0824123c33d043a2e5458280ad15ad08761a089c9138a133c4d1420982da06ec31d866b1b0a4054794839b07063b3c7fb82790776172430d41bfa3e239e40c2c7cf0309066e07582e282c747c40028e790f9e19c42938161068240547df84eb15f505864fa89a7099e27ba04dc0c3036a49141304005859a001203bc0771eda0e1c79a4077873a0e0c8334005800a01dc05d81bb06ba006420a92f302da058404d87cb00ce49f204dc019037601dc1ae841502c2104c0b692f3000a02ec033809b036e463c1b7916c82c318ec11383c50b0e) (ReplayFast.packedGroup 6 0x2fbc08a8e5a807300c4102901c8067043c7554031804a00c47d2800921a600cc72d803921860444755803b05920c4400f80550daa0d741419081019616dc86590c302223aac01b801f0b721d9486b8075241e06ec62240759ee61f7201dc311024900e61648f5b0012434c0528fd9003e00e4755803b00ea028462490bb01ae079a03ac5310a4a432c10590ba80773d6c11b82831e0a14fc840881b12820e540f48eed217614944e9403980aa0c442be86d48067002486981170212430c8558eaa8063002486989591cb600c44e681091d5500c600490d312b20d7c72d40098012430c01981f28013009401c8e5b006640742c880310012007c08a8075010601e401d89c1138e127c0ec81df215e268c4d0922d2356306c51b8fa50c3e197c5f38243116e00ac01788fc807716440198039004a01d401d80798106396c80e8115003e42041068183142e26840c98b29028a27ac51b88ff143101d601c8e5b0066407408a8025003e01d48408183000a268203ac03300121cbc02080b7031100ee004872f04fe062201cc00900661cbc01c8281031100e601c805500661cbc0868188807300cc01c8009203a007c01d8fa504d20a6201dceab1fb21c3c01886d9211500e61618008806300c4019c2c9001100c611b8009203a00c472d825d21960b0c23540318012010480e80311d5608dc397801f006604cc0508fa5048a432c16185310132430c1bc89e08067002411b91b7006642040c88237003e00240208c2d203a00c43978db11b663f6401c90cb048a3e9402c88ab06e60ae201cc033210206347768191046e007c0048041185a495c86a80311d5636c46d986c305b21a3c76a8703107642ec27e840680670024020901d006208dc397801f1b6236cc12d82590482432c72d8fa5058604cc69686e1228a145c196863d02da147c1e8861a806300240188e5b00660b2480e4033846e097453190ca8063002411b82c9203a02a411580330062432a019c01f046e00ec950816700aa027431e8db11b66096c12290811f4a306c15c8817031613c45f7403194c600267ad8075006600240188e5b00aa08dc6d88db3021a432c11f825505763e92018c257049e08f403c4009806205340198075003e36c46d980b100123e9401c80c305d500e61f2857702c602ac40b4009816201d401c8e5b00122a8201cc031203a00cc7ad803906b5002601880b100ea407400490af029a00cc6d88db3030e15dc055400988ae127c0048e5b0456205c55040b18062053480e803300ea3d6c39782d3062a0c641538fa5215e127c0048e5b0456205c14d801f203a127c05880091cb61b64012872f0172059484080d515ae0a240c440d583ae073c2338a9f000a3252058c025068626b4502884908ce479405c4009822a0022055c0b1038210dc13e4031815600c472d803300ea3d6c397801f004a0b1415f881b104a3f6445683af1f4a017c1bf826702c6432c35886d306ae09ac17490d701aa1bdc3ee9081004a396c2dd832703062a1455640d58152007c27e85092176010c27183650b9502ae7ad80311cb600cc03a82d306123e946538039821620a2018c07500aa00cc01890cb050e0432018cf5b0d6201d401890810196009400f81f5103600e41ae826d1f4a0ebc0a54069883e09f201cc30906063e941d78fd88063009401980751eb6007c89382831dda00c41ae830906063e947ec83af25b2206c53390ca806701d439780691cb600e4055828300663cc2055c1f3218500ce7ad91271dda00c400f8db11b660a8c85d86bb006e32b416c84fd054a435409f925d006500e603a8f5b210200e41268255047601e680e90cb06fe3e9201cc07500d2396c84080cb00aa3d6c00f80391dda00c403c911d0156413c0fc90d50d7642ec2958b2d007a484c2f280df02ce065a055c0691cb601d47ad8eed0062032c410880b253608ac0948eec80f33d6c01c8eed006201a472d872f1e6205ec40d80aa807301d40348e5b00aa3d6c00f803901aa432c03c881b02820534143809d0a56044a0a0c0691cb601d4861814103e71d5c80e4141804a0c0c092407981aa432c0348e5b00ea42048618f5b233605ec03c8fa5028242bc18c8757203a0094092417ba346466c03a8fd9029a0dfc8198fa481ab1d3c86140cb9eb632a41ca8eed027a08aa055d0811eb607a453381f32176432c4a083950a560ac2034d0c300ea3d6c034802d04ea407488e837f01aa3e94840854901961aa435d86b92176435405581f3072a3bb42f5825e8157013c7ad802d0156208a06ac275203a430c03a8f5b06fe3e9406a814b857e3f6206ac23d004a00b406a817b0f5103561768ca7105e1fdc0278bd080eb035480e807504e9042e40e82c480eb3aac06a80751cb63d6c0a6901d0216093c02682e70e5e0b1440d881d2336211c0a583431f4a062480e820d093e0ad485742c58bb607a48658c1721750aee0fd908080eb035480e807504eb1d5c861407581aa1cbc03a827500ea08dc06a901d1d563d6c3978fa500a2052c14dc829103a07a485d8c17031101d606a901d1d563d6c00f80751f4a014411c814b105220740f490bb0a4a3124050407581aa1cbc03a818881ab3aac7ad801f1b6236cc15d8e5b006e0afc7ec868f1076461c8f280d521860a6c1628fa500ea48840fd90cb0a4a420435890bb04aa)) (q (ReplayFast.packedGroup 6 0x8241464039800a19ac0d487b900723dcc10b80bb120206a40ff91351182451a01cc901000a00e403a841903fe44d420287d7009501d60cb82e2809724040d48159083100e605d8901007e1ee4335822d007217142bb85a4807300141a980bb1202116c0a087b90352008c34081ab0fc61f3c91f803910e609c40258075118202d489a81ff0f7901d605d8901007e08b40d4839102b604f404382bf0f79012e05d8901007e08b422d81a906421c142a7839102b604f43de82bf18ea040a01cc9010282051405f825f0bf24a7c1788acc804702340d481b7028a008c00289a1147a00e4201805103e2050402587e3146e17e412f404b8046023400281a9036e01d40f8866b009644d420282c70fae05643de404b817606a40db803f0f7207fc20c87bd2552012c11684bd239e02aa0f8c023011a01d4002866b017606a40db87b91ee607c489a81ff042f1ef48e7839883e30b1c46091470f7901d6011808d0ce2014401c881f00e9008e51e8217011a07c40118946842f02340d481b703e244d416387bd027a04fc05d803f103e08b407a88c106e9008e3e7808d0a2206a40db814500460e3412e8a370b5a23fa0f8c0bb011a06a40f8841904a64a2a0f8c08d035206dc0ff81f1076a00e4058825312e20b3480941f1811a2ba4163825312e1076644385b482ab47c4119922c811b07c401c8a3b099207644dc81f1016228ec01c91ab01da48b41ea81ad146e05140a88155146208ac054802700c228f41fb88ff011a16442cd86ed232a05020ecc1f11476076401c41f1800a268401c8a3d00a2100c10b8a0303e2284407283d5242e3d0422b803f17720aec7b98391028227dc0a986ef0896115451b42bba42e3d044f28a3100722ee406380e508ae00144d08a3d0806014412f8647113a21e415d84b0842f0b0410b42c59ee60502160c03914220aee22589f6842f00e41d28005134207c450880e507aa07d401f80bb094a04f44fb815b042d0ae62788140856b055c31b92450b450ac6129800c854b2f0445c42a38c720502119c3d501520fb40fa40838466073c0f94025804a020a035c02500d50a7e012850a853b009419e429b804a1022002c02500090a6601285bc851b0094293404b804a012a144c0250b250a1e01289f082bb00940ae4281804a0ffa13fc02507c5083e012820e8233009408c4275804a0bd204cc025013102fe01280be84e300941a5426d804a18fa0e1c025038504b6012812c84d3009417b4267804a1f9a12fc025180509760128dcc84b300946e94251804a368a127c02508290936012835c8487009461c4241804a32ea11fc025198108f60128cc4847700946494239804a2b5a11ac025172d08ce0128ab28463009455a4219804a325a10ac025185d082e0128c90840b009420e41f9804a31020fbc025091907d6012848883e7009459f41df804a2cf20e8c025167507360128b26838b00945a041c1804a2c1a0dec025149106ee012841a832f00942474193804a121a0c8c025091506360128cca831300946214183804a331a0bdc025181d05ce0128cc882cb009464c415b804a105a011c025084d00662f880bb02b5005600a8019003e07da00cc025002a30fc00f8490802b19c400c8023004a0054293402380320f540a28164803300948a786070cfe1a0400288bd004608d40d181c507aa0d4c0a2923f003229fc54440198d5e0b040a084d102e61c9400c8e71217e45ac25185f880331f4c255916b0031008e33f81410d02164445e867105a216fc011817b030605b40a283b3036d060e58784cf18b505ee62788f5161505b627d85510e8a2dc20b2c0250cfe050434088bd0ce230f40b282d10b7e149c61c850118750596012867f07a6001454188bd187a0504340859113d601bc41b8c3882c7009488c4097812e05020a5c025016211042744143817614320a0c01f144a05040a18cd8828300940028abf0282007c177414383c205060128cb8827f030c2b04133a03238a42839016825300c47c382511e01019603284a4824b0edc57b8232822f009417c411383460732085c2610285037e14680d9862e053206bcf4520860e0c83d40d58c6a08c2065c1a3036e160c05cc03f06e102c60128eda814f002414f90d0813b047c1b84099972e1a145704083800a1f7203cc81705d60b52020c30f088100ee321830d102d00ce16f8f86806329dc80d82391eb100b613c910080130024869802d00760c6c187814d00820c9413886710062007c02890d70fb6286c0198075947a130c4dc4051804a005201dc031003e00e41388493000a00b4018800921a6007c6d88db300762ffc220812107aa068c7b980bb007e453490e8a2306a60dc49008af102fd00ee00f803104e2124c00289a1007607444dc403b8012434c22082710062007c6d88db30346453439e8f730db6432c3778a24805b00c4857801f005a00e60128a1a805b124c016403381760dc2016c01f093e127480e908100660d7411b8285050609ac13b90cb1cb63e947ad86d7009e00b453386b1103630dc8cd845f042900ce24f901d0062002486982d306220c2c1828eab1f4a3f640de8051014e03643ff87fd23ca46e445f829d0d12116410c40318062407401980390062407400490d30afa00ec1ea82e5022a0c940c38e5a807700e400490d30afa00c480e801f0152) (ReplayFast.packedGroup 6 0x1f8c058806b0a82094c1d490a513561b8c3a1405b811606fa022c00b0f9a01144a18252808b002c3e6801f008a028429287e304a501162f3800b0f9619342e880bb05b60d643cb805b007a054c1158371028a007c08f8b1b0116139411781410f96195c3e687cf004619c43f185c50b1e2ffc1a280df07be020c178858480530eec1dc400b97461464292803d026e103408f8b1b00161f14345819f240e02c4014804504e20fbc7a88ee307360052022d207016218d42e8833707f2011404a80e102ba0fbc84b8f511dc60e6c08a810c808b481c11740298f8a481c206819f0c6a1744102815b012a0fe4117400b801600a431a80d50be100a60ad833700d61e3c05d8170801718d42f885d100520114011806b010a20ac0058b9e810b09c40428341016a0b3480440b58b620b2a042c1f9048616c48488f4720fa425435686f11829011604282d68053101431a85d1066e048404a80e102ba458405880291ea20ea41f7909721520e741fc80b50089048619b86350ba201ac1ac81be823f19cc8d4811f2386022c34584d30c6a168a08fc8850f9a017602e82528107008c09080828233076c0e14115816a155a086c0b518a503c62dd814080ef01dc8598f530716414205ec051009502061558080816b16b45d740af822a042474940a78c7a050204eca2700290206206814c80db03c42aa884b0976380202cc1a9088d00de01b820f023100de05e8118805b00b40044033815e057a018c1ed014d00be29d814080534584129400f8592000e00f8029058619cc004802d005e38a480d8f871f7a013c35581eb0dae1c348458e8f15e200cc80a887b108220a441791b90fee348c33c8003001e107c21788c71fea1dcc8c08ecd0d5e13f454d402f803e00a4339800900461d7408a8e58805b02d480f875d219900a61478016804b0f7413a4017803e008c0128251005e00b400b81db03aa26341298a5707aa00fc382863925ba02ec01c802906c23d0440f8d8116be141200bc0250462007c011801703ba08d403687cf067e38a406180bb0052070a016c02d046a007c0178009002e00c2016c017003e008c012802f0012076c018898d02060f54072803f01760dc40868029849a00ec2524017803e00dc011809d0102001400b8029022e015402c922d0402217a014c005004600dc126847d10be058c0148089022d00a60a085cb00521bd4860401781020014011811f10be48b48f88169034602a4115805504f200b400b83b5049d047e14e8081006e047c08bc261022d047e00280890592172c0149018810346fc02c8081013a047c1028350823f46fc02c8081023e027401182c9026604a410281228267406c0878ea88253096c1248f86824741fc80182451f290276012809d0141045e0db8111817609e2086c19b20362bc43a2901e8063008c19f810d066a406c3a280310646407a086c023049a0b2416e8309061604343a28e5d02123ab2086ce5902123aa2018c75d1c52092c7c3402f805e0b34018833501af007c0114031859a2544018801f237e028402c808104020276298853320e600dc04e867d045d02068398023006e0274081403181020014017922d12a2008c42f829d1b063a3c018811124324062018c0311e4e3604747901b1f0e044412a80d7203100be01782cd12a2043408f8116821b00bc00f82cd12a2045c14e8d81021a048c80d821d064604a2091ccad0c7a31f401b84330f820d1c2b14117856e11340ce410d9b0636047938055021a406c12a812901af07ec801402f803e008c054802f023e0154002857f10bd00be00f82cd004602a44a8802f1d06010c16380d702061f1445340d78ba219bc0d181b702a60e44043402f803e0b3401180a912a2035c6db82c7005e045468687c1022e068c9598086822f008c08180050536078413441038246045a017c0d7058e007c6db82cd12a23c9c714901703d220844058d811e4e02a43e287c1005e06d478b8577010d00be8109017005e3b3483c817d0742053a06bc01f059a008c06b81410a721af401180d7028214e4081853709e61bfa081c0230c7218f42a3877904d2406206bc1330236045472b40b58e961d1480d40758a7205fc0a0405d8fc6134a01cc0bb007200143358671004618e433f8f730f9e01d41ea827f036e064432a81a50186035c02e82eb02022fbc1f080b502060a1c7218edf1f2e04540be9005025a0b245cd8122820719541a2828b052619cc2b189e722e9035e1ea819104fe001406b815b04e2023206bc1b7034a18e433e80050a4a14c405a813f255601641438f9721123a740879005057e0b247e5824703ce3d1205ac00502b5023674e81091c85021e0a6850d02c101d603a81b5007e18e433e867f1ee602ec01c80050cd6008c8bd815b239e09c4043867305920234072836106e207d482e84a502a602fc3e587b5016a06241068341214612fa05ac0d7020602d4004874b210502d605a84a702c9040e826874b2095035e0a39010817f1efc0ec40b59bbe10947dd874b1f9d02363e780050ce2064413a8fcb20ee41ec821812d084a073c0e64087800a09c48e7815b0cfe1f3c7b9866b010e064413a80d70095021e05d80e506e207d4186814302c2053203ac1b5007e19fc3e78f73017600e4002866b004631d405a815b239e09f432e87b50f7e0eac032804b8ce2))) (q (q (ReplayFast.packedGroup 6 0x2c08388fb02a6174400780e1017604fc45e809309f244d4002866b02760ddc0118345030a0eac0ad8211006e01da011c12102ba081401180351056120a005c00f0086035409886cb0176305c06b86330be222f43e7815300860014005843b0b9a0a0425282051056012a02ac05501fd01c60578472808315f409140038006273419a40358de601c471e8e59084a388a011c10f0592043c0a180411c96008c72687491c8e1d1472480351c9e39046fc839d021e0ccc06b8d051a12305c7228213103620840b491a310ce15642a9868f08a60474216842b100a1922011c0351c9e39046fc839d021e035c08a8e43061e047c11b84971042219c229841f014a386c0b484250b6238d4723802305220f1c0fa40a5821e035c08a8e43061e029408f4115806a393c72080411c9637e41ce810f01ae045408f8237092e208443384530846386c052c0a50a3a0a4208ace41021e0c141888e1b1bc6108c6908c9a80830b340874035821e0b3472580351c92045470d81190e8a1d6c7268e47006601046858d07023725a409d4041821e342c7208d07083e108c2128e431c6a0104129830f03ea15e433d83c8823300d47248e4b0eb2394208ac2bf021d00d601a80b104a6394201ac6bf021e00d416687c9125e1c6c3da86db045100d601a811b0ce2035c6858d070f9e1f143df8e4b022a0a5c96e80f1000a02ec2a7865d034604640964115806a043c720823704f637e435a8c15022a0e6c6f691cd0d16107c722883908a100d608d86bf021e00d455d82970db61b8411b827b1c9a383415f8df91c360ebc60b881b03d2391201ac11b01e202440b2803500a2394201ac10f01ae047c08d80911c8a1afc72087c5086a243c72586b30932390c180830d0406058c6fc883b006a46442ec84d882cb3914087823704f60d141378df9088238340f48e4d10360ebc0a1c2bf1c35046e06b8e470b6e050a087ce2702e2043c726811b0e96392a08dc11b1c8e05c40878e4d1c4e035c720833f0682305c3398e451bf21aec0b28e4f073a305208dce270236035a0b8c1711c4e035c08d8e4682e305c4339817882e3392414a806d02e105e67138e490eba392a0b8ce2701ae042c3a88e4d02e2035c1928c8301ca00140814169904a1fa41668ae71c950296052810e804705a46f18df91c36043c60b80231c8a047c11b826f03ce38320b4d0ab021f389c0b481790b16035c0878de30afa39da0bcc1691c8219cc1618e1b0d8600cc36d8d0b1a0e0a844b480a30f9604ec8c784251c6905c60878de282d3389c72387631c961dac72887c50b22391c0b480d71c4e05e4339817082f3389c7278e411bf21ae41ce833f068230520b8c7631c9505a672380d71c9e39044a98df9073a16c472782cd1c9639046fc80a51c362b9c4698475230e0b4c24b8167846e047a0b2c74b0eaa392c3e28e5082c7378c70d868f1c9903061c780c082c3064c13387410135056640f813a826f05ac09b415188b604ea0a7c16b02ce04fa0a4c3190f961e440cf83a30e4602ac0fb4143854619f2092c6970d26049209dc1650276076c06b40a18142002c05a413b955604ec0028cb2827704ec5554141817615fa09dc0d703c2082c06b81e1042a19c414c91ab047602c42d78be7116e450c1ea81451522086209bc0490c3504ce0ab8637056a2184448824f0cb60fc2097c0b520ae027a083c10704c504a608383e88247041c2e340fd820e03f207fc10701fd0486083813a823f041c1264101820e0402011c12f004502ae18c80aa822b074c72040e784e6093a00fc01f01cd043612b8c8481d303a4811410b86820a7a070c12f0b39037e27e84e081ab13f427140b58a7a0502050c5350281027e29b8140812b13740a040918a460502047c5250281022e28a81408113136c0a0408589be0502041c521028101ae044814080cf023c0a0404989ea0502022c4f7194500f62c6809104ae0f0a00cc1410b82008a007c0490032134c36780b7238600f48d486350ada056c0078781008a027c03d864f036606c40b88564808b0e8c15682a709e648540b884e716a5003e3398019007a056c022800f09a646a431a86cf0ada0ea41d88b52801f003c129405d8cb206da022c64d0c9e00e63e580218d1606da007c00b0d9e134c8d48049007a006405b91c3046e0994007866b02b618d41d88565037d003e338815b0c2a07943ce83c10a1e0ea401187cf01ca012c00780210386076c2258a46804307540e7812c803346a400c91c30df2134c36783a90042017200cc2c9007a134c367800b00720ea402287c70c9a134c2f991a90c6a15b48e1829304461b9c112873f003205e2022d1a90d9e134c01c83a90c6a0b24005868b23860a4c11285a28073134c8d4863500721a2c8e180450292168a022c00b059200e48e1829309a61a2c02491a90a2a011431a825322ba018c2d14045808a0a4a02dd0a1097e1d2c3ae909a808b1b9c0cf86110c321efc03389e704420f3c08540398d9e0124164800b007219cc3e582a10dce0a4c10340398016134c8d486cf0ce618d43e5864d05421f7c12985f30b8202ec0d08038807b134c1e691a88017002c01e886b011201140a88560808b002c01e886b01120b3a005c03d0016138c29481fd12fe19f4129400b80162c6c01e85d1003e011436591230bca120402d820502ba) (ReplayFast.packedGroup 6 0x272000c237001a009c010800b0cd60244045808f0106003c00081a7018201b2000c237005a009c001800b01220c1c17f80330ca619540668001088a04ec2118016806700340018307001e0c2411b80210016006433580910116023c041803316c603040464033801e000c0218237001a00b4010800b003203c4335808b0106030418380790cd600cc113803504c206fc09f80bf031e02f201ac1b1081d00ce2368274805b002c0068083229d009e005800d01e219ac041800f1d060b1c16680bb005a22f2001c00d0042002c00c80f1011e003c05d8003004e110413691cf006600e41ea8901020200dc01a40398d160b9421d8101007a00d675881091cd100ce00680bb001603c433580910116023c041800f006a00e4019819703ee0f240d486090f7900e6286829512d208440fa40358016003407884410106453c05d80190cd6023c007811f021614340a68e31087625a415e81090d961efc944869b02923a42013c00b010600348a780bb01e219ac00780268007002c041800d229e02ec078866b001e000c013c8c1006a0b3401340359d0617444b440278fda009c016c5d1010e06d43e285f08007002c041800d229e02ec00c80f10cd60244045808f001e00d40a680030882069c251849900b6026c108860902c2068c13e4003856e000c01640358016003400c811f0106008407880910116023c0078033006a110401c81db099500f622b846d006d00e6080834103b607545278a430c8e1cd444e8eb31bd23a1c7568843021a126402782fc806b076c1df403387aa0b9434591350f9607d44278495242d0086002800c802b30cc1c4400d807a035c010800d11da46ac42f400d8042002c04485d101ae022c0478083006600340ad83b1024619b45cc861b04a61e6c039400d8016008406b808f001e0244091866d0522025404485d10116020c00681a5036a09841758bf900c605dc11289e70c350036005802101ae023c0078091024619b414880bb012a1744006808b010600542bb805f05d6197416d80fb02de1fbc33483cf096900560058021011e003c041808b006606fc0db81770d1609c412980148067055c581813280430f2c1298aa8801b003c01a8043001602440068021011e0c541478319007a035c059885e80430034005808f0122003c01a8033051e0c5c01080d70116048c2c7865707961b1c36587ca8067035c09180210016010c70591d70d96022c01992230b1d00ce06b803d001a010c154831b006500d6010800b006a02141e54035807a0d14006830306020aa401980d68043003415f800b0122003c041808f01ae00f400682ab0552022404a8035024600e4025828f004100e600580d70246020c00682ab0552022401a808b062a163c32c81b7058e1a2c911403582be048c39c80e0801b035c0058091011e003c00681230cda15d439c8035068a15ac0a680270d8e010c2e882a109dd00d600680d702461ce439b85750cda002c04180350ba20224150819f1e2e17c201ac03d001e035c0068041004e0c3c05d80430067044c42f40279d060532006c03d01ae00341a2802700ee217a013c00b0116035c00681230b1e196401e8345004e0f2c010c0210069009e005808b01ae048c2c786c70d96488a006c00d0656003c021814d1d061b1c040800b0122023c04180bb006615ac10f8261004e0b6c11485f10ef644041404033801e0534741803d01ae00d4007814d01ae02c4005808f0f8a01c2006c00f01ae002c041808f029a3a0c048800d00660c7c14781bf007a03cc42f403381520534058832900be0b6c2f887c5205a43c43a890f8801b003c005808308ae00cc0228039029a0cb419480bb1d06017c16d85f10f8a003201cc345007a115c06b8ae9007201dc04c4039808a035c091800b0116163c32b8659059a00e2022c03308ae00f406b800b011e017464183348067003c06b800b0106014c06f8081029a1b1c6418e830066048c02280e18cda0a840cf8bfd036a17c206fc05308ae00f402ec34506222ba40e4809880a7014c22b80b100ba035c0918345007a115c021885f00ee041202ec00f00160244041814d065a0ca405d8e8300be0b6c2f887c51f823fbc3a88fea80a7115c02e403d81ae002c048808f001e08dc02988b305ba047c01e8305061e0274266805d88462ba409d403d80160244047800f00a622cc11b80d7023e0b7401e805d06060c34266809d084602be480813a813b16646f9859f1e35017600580d7007a022c02e407781f2048a029c0530016022c06b816706160c2401e805d824601742c7405380160244047800f015e003c0058083011e022c048803d00a6053c0ca405388e201b40c58237037500f611b80d700160244045808f0106003c01e833f00a6047c0368471013a01da029c03d01ae002c045805306120c2c34581230b1e195c16687ca80a7014c01e823700160244045808f0106003c0368471239e03060c581ba815f060404ecd8d1a6a095c680405382ae00f411b80b100160244047800f0d160da41298053024a027201ec0b100160244047800f04a600f2052c20501ed0056058800d1ea2030400a407783164b42005c00b01ad012e32c81a50b6500d645388ec801704a400586c70262037c31988908017035c00586cb008604c2005c00b0047010c06a400b8c6617c402381310d2e)) (q (ReplayFast.packedGroup 6 0x5640d1921701ea03bc2be81b708de0b3412987c90f6a035c000802905b600d43ca81ef00610016129815902ea035c01f8123000a12140a5803908c9001606b803f2192373c0219037034619bc0e584d501520c0c03440018082035c0278005016200fc0258009002600740b58007001a029c02480270dda003c000812315be06b45a88b1116ae034c008400f814e0014097809f114e055c00780c505e601fa006c007000a003407680350561001e004816b003a004c0278005000e04a4011800d00421194017400d800a04a401180090026013c5888b4f16ea2d4406a8046800f002400e8013009600fc0278005014e01240068037013e229c0ab8007001e03148ec807e801b0024024804b014e009c376804f000a02c4000812315be06b45a88b11001a05145ab8011808a188c01687890ae604e2006c00115be00140918049014e009c006816b0036004c0cc80b700222c0c00c8033023e0abc163843a802301240538027002605ac0cc80b7002a19b402480a7004e04dc08d80e70aee140a004c111015e0444002804f02822c440258035001204a40294009817624d44998043007e008c06e90191dd22d3c07e802b1d4e04fc15f82cd009a032406881351faa0024008883f1a45014e05380570097012c91683e707a9012e027800516b1011e0228621008e014c0258059073e1772027c03901ad001e0028006803f1cd4027400b8016007a02cc35504bd014e0b6825e809f01f412f404b9e3a097a023c4d104bd0116331825e80870d0400f403f8b62097a01dc1db003d00d6225801e805b0fdc00f402587d6007a011c01f004a008c06b82c503c2076c568402580460ae40538025013e019c0358116804b008c05382b925e23cfc0504023803e009406b802301da00145174025803e097c06b8023000a02c402081ad16ea07845a880cf16ad008e00f825f01ae16c41a080410076008c1ea812703b61f8c016803f072204f4547896d003e42dc817844b004900a600f81e11515008e12f801f01ae010401d81a30b6202ec0db81e103b600d401f847b0126012c06a80f9027a2b2453d84d1004642dc15f844b005100ee01d801f03b6097c00f8a55148a1f4c06787e314a1010606b81d5003d00ee00f81e103aa076c529403983c2007a011c25f09a2097c2d480d700460cec094902e803f007c021801f037200e200fc03b038a035c00f8173035a0774118403b84be007c33880050072063411880d707aa051401f82c50dde01bc428823d0176012a00fc25f003e001401d804107aa3d0401f80bb031a01441188259094a054c0c48f710479010600f8671007100f615180268077007c338803904be02ec00f80d707aa00fc0c68051047e05ec136837110ee034419d805501fe0184151807d0dda009a01cc0510385007e06b817304be048c2d881dd007a00ec058823104a6373c01c801e807b097c33085b1007602c401e828903ae07cc40692f311720744457899d038100ee01d8045008206e40234045847e097c01d8597008a077c023c03d01ad011606b8f41024609b40a5403b84be02c401d823f008a165c979804f047a011c7a08253088209b406b811f021640f2023c0b103be07cc11c81c117ce1bc41fd82a4808b08fc979823d01ae097c27685430b52198c31084d109fe157201dc043008100be12f80d70b6206b422081231b96007a013c0b5000200ba00fc1a3036e030c05d847b01ca19bc00b8159004e007c01d4037814e04ba01ac1d503b615c4588402d808e0352012c00d057e00a200fc13d22220e44022400b800a112c00f800b006e00941418277050a09ac7298f53215a3e7c35886d7186e0e940ad402588960b24012401f88960b3400480e50006115c1648005239e02ec1ea866b068200d4028801f0b5600b40658ef50e8a014c15981db15a5014e1fa83f715a5007e06180bb06c2068c23d8005239e03941418285078211e47e6801f00a6008c03a80e30cf604aa016c7b5005a1efc82f8f6106fa421a029c2a301e2014a027c0a7009d014e15c80a0809f025c0f14007914e001c3c982530751012e0a98092808b1a843bf85b48087075c06b4041816209040568182807b075c0ee81bc8077016409d4037883e00da01cc41f02a900d620f80da806701ec09d402d883e0eaa014c7bd0275009e304813a804b107c1cb4021835e04ea00cc4130275005e3dc813a801b06a409d400b883e07da001c41f03e90006007800b011e024400680190042000c01380010176005c012814d00860a9c032810304360a3c1898275013500960018345001a000405d80210016006408183d50076011c2524017801a000400180210016006400b83451e9a040a00bc00f0006009c00b8029001a0004010800b00320244047828f01ca040a00bc30f06360532000c0270006002c048808f001e000400b813b005222cc187802480530c2c06c402591660b7426683050846027200bc001001608dc013800300420244047800f054e053418580a48003003c013800b0122023c0008017099a0034010808b010600942e8865325121f2a012c23701ee19ac10881ba802f00040018457002e183430585d50ca619540e380eb036e460401240178016023c048800d001e000422b80f7046e000c010866b0116020c00b82a7087e00a40dd401785ba22cc09d8423057e) (q (ReplayFast.packedGroup 3 0x14406180bb06e2000c0a883d505ca001406b804300020c3454e8ad3004a056c54780352005000e00383d505ca02ec00280d70002000c05c80c70016015407f806100121bb401e86ef15a5002e05d83d50172005c06182e50046024c2eb8bea800f035c01c800115a1001606b80051e82485c05d80c7000e061c07f806100121bb400586ef0079002e0008ad28013010c0008a7d003e2b1a003c005018602ec86f921702b23d041ea80d7008619bc00080230af615dc04985d7027a028c54780ab000e002c08f4007806a03a43df867b2042213c0a3400581ae010c000825302b20014811803500510016002802304a6) (ReplayFast.packedGroup 0 0x200ec06b40018082000c0008a568007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32997 : (runProg 6 (evenMask 217) (s32997,get4 s32997 0) p32997).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1954 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 24] [40] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6529 := (m.poolC false [24, 63] [40] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6681 := (m.poolC false [51, 57] [40] 0 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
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
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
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
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h56 h63 h70 h78 h81 h90 h94 h102 h120 h124 h126 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s32997 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3388,Z7642,(R u1 Z3 1)⟩,⟨(R (R Z930 u81 81) u90 90),(R Z4846 u124 124),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨Z1431,Z5522,Z1431,Z1431⟩,⟨(R u107 Z2227 107),Z6788,(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨Z172,Z3635,(R Z7737 u94 94),Z172⟩,⟨Z1031,(R Z4980 u90 90),Z1031,Z1031⟩,⟨Z1610,(R (R (R Z5686 u63 63) u102 102) u127 127),Z1610,Z1610⟩,⟨(R (R Z2485 u80 80) u110 110),Z7038,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩⟩,⟨⟨Z350,Z3892,Z7833,Z350⟩,⟨Z1176,(R (R Z5234 u63 63) u127 127),Z1176,Z1176⟩,⟨Z1841,Z5982,Z1841,Z1841⟩,⟨(R Z2677 u120 120),(R Z7402 u94 94),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z579,(R (R Z4691 u63 63) u127 127),Z579,Z579⟩,⟨Z1311,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1311,Z1311⟩,⟨Z2035,(R Z6458 u94 94),Z2035,Z2035⟩,⟨Z2942,Z7496,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3493,(R Z7658 u94 94),(R u65 Z28 65)⟩,⟨Z970,Z4871,Z970,Z970⟩,⟨Z1467,(R Z5588 u90 90),Z1467,Z1467⟩,⟨(R u43 Z2244 43),Z6812,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z192,Z3708,Z7763,Z192⟩,⟨(R Z1065 u22 22),Z5003,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1636,(R Z5725 u102 102),Z1636,Z1636⟩,⟨(R u113 Z2515 113),Z7132,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u70 Z382 70),Z4085,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1192,Z5253,Z1192,Z1192⟩,⟨Z1874,Z6140,Z1874,Z1874⟩,⟨(R u113 Z2725 113),Z7422,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4750 u63 63) u127 127),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1327,(R Z5392 u102 102),Z1327,Z1327⟩,⟨(R u56 Z2057 56),Z6502,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z3063,(R Z7533 u94 94),Z3063,Z3063⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3525,(R Z7688 u94 94),(R u70 (R u65 Z67 65) 70)⟩,⟨Z994,(R Z4922 u22 22),Z994,Z994⟩,⟨(R Z1514 u94 94),(R (R Z5614 u90 90) u124 124),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2297 45),(R Z6839 u94 94),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z3765,(R Z7782 u94 94),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1125,(R Z5031 u102 102),Z1125,Z1125⟩,⟨(R (R Z1675 u80 80) u94 94),(R (R Z5773 u63 63) u127 127),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2551 113),Z7197,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4352 u22 22),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u56 Z1221 56),(R (R Z5276 u63 63) u127 127),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1890,Z6318,Z1890,Z1890⟩,⟨(R (R Z2837 u120 120) u127 127),Z7443,(R (R Z2837 u120 120) u127 127),(R (R Z2837 u120 120) u127 127)⟩⟩,⟨⟨Z764,Z4789,Z764,Z764⟩,⟨Z1393,(R (R (R Z5440 u22 22) u90 90) u124 124),Z1393,Z1393⟩,⟨Z2093,Z6612,Z2093,Z2093⟩,⟨(R u126 Z3186 126),Z7577,(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3598,Z7707,(R u65 Z127 65)⟩,⟨Z1014,Z4947,Z1014,Z1014⟩,⟨Z1578,(R (R (R Z5646 u63 63) u90 90) u127 127),Z1578,Z1578⟩,⟨(R u45 Z2331 45),(R Z6855 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z330,Z3831,Z7798,Z330⟩,⟨Z1155,(R (R Z5207 u63 63) u127 127),Z1155,Z1155⟩,⟨(R Z1778 u102 102),(R Z5823 u102 102),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2605 113),Z7255,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u43 Z519 43),Z4568,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1255,(R Z5317 u22 22),Z1255,Z1255⟩,⟨(R Z1967 u6 6),Z6402,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u56 Z2855 56),(R Z7460 u94 94),(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨(R u16 Z797 16),Z4819,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1414,(R (R Z5483 u22 22) u102 102),Z1414,Z1414⟩,⟨Z2178,Z6708,Z2178,Z2178⟩,⟨Z3320,Z7607,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3401,Z7646,(R u1 Z9 1)⟩,⟨(R (R Z934 u81 81) u90 90),(R Z4851 u102 102),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨Z1435,Z5544,Z1435,Z1435⟩,⟨(R u107 Z2232 107),Z6793,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z176,Z3652,Z7741,Z176⟩,⟨Z1035,(R Z4985 u90 90),Z1035,Z1035⟩,⟨(R Z1620 u127 127),(R (R Z5697 u63 63) u127 127),(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨(R u49 Z2495 49),(R Z7086 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u16 Z358 16),Z3996,Z7840,(R u16 Z358 16)⟩,⟨Z1180,(R Z5238 u90 90),Z1180,Z1180⟩,⟨Z1853,Z5991,Z1853,Z1853⟩,⟨Z2681,Z7407,Z2681,Z2681⟩⟩,⟨⟨Z594,(R (R (R Z4728 u63 63) u124 124) u127 127),Z594,Z594⟩,⟨Z1315,(R (R Z5372 u63 63) u127 127),Z1315,Z1315⟩,⟨Z2044,Z6466,Z2044,Z2044⟩,⟨Z2962,Z7507,Z2962,Z2962⟩⟩⟩,⟨⟨⟨Z35,Z3500,Z7664,Z35⟩,⟨Z980,(R Z4878 u102 102),Z980,Z980⟩,⟨Z1473,(R Z5593 u90 90),Z1473,Z1473⟩,⟨(R u43 Z2248 43),(R Z6820 u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3721,Z7768,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1071,(R Z5009 u124 124),Z1071,Z1071⟩,⟨Z1640,(R (R (R Z5731 u63 63) u102 102) u127 127),Z1640,Z1640⟩,⟨Z2522,(R Z7140 u94 94),Z2522,Z2522⟩⟩,⟨⟨Z389,Z4104,Z389,Z389⟩,⟨Z1196,Z5259,Z1196,Z1196⟩,⟨Z1878,Z6182,Z1878,Z1878⟩,⟨(R u126 Z2769 126),Z7426,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4772,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1362,(R Z5409 u124 124),Z1362,Z1362⟩,⟨(R u56 Z2061 56),Z6552,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z3073,(R Z7537 u94 94),Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3547,Z7692,(R u65 Z71 65)⟩,⟨Z998,Z4927,Z998,Z998⟩,⟨Z1518,(R (R (R Z5624 u63 63) u90 90) u127 127),Z1518,Z1518⟩,⟨(R u45 Z2312 45),Z6843,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z304,Z3793,(R Z7786 u94 94),Z304⟩,⟨(R u70 Z1133 70),Z5042,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5782 u63 63) u127 127),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2555 113),Z7220,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z475,Z4384,Z475,Z475⟩,⟨Z1232,(R (R Z5284 u63 63) u127 127),Z1232,Z1232⟩,⟨(R u109 Z1930 109),Z6348,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u56 Z2843 56),Z7448,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4796 u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1398,(R (R Z5451 u22 22) u124 124),Z1398,Z1398⟩,⟨(R Z2100 u120 120),Z6652,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),Z7584,(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨Z141,Z3603,Z7711,Z141⟩,⟨Z1019,(R Z4955 u22 22),Z1019,Z1019⟩,⟨Z1586,Z5657,Z1586,Z1586⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6860,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z335,Z3854,Z7807,Z335⟩,⟨Z1159,(R Z5212 u22 22),Z1159,Z1159⟩,⟨(R Z1782 u102 102),(R (R (R (R Z5836 u63 63) u102 102) u124 124) u127 127),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2617 113),(R Z7259 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4592 u102 102),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1278,Z5330,Z1278,Z1278⟩,⟨Z2006,Z6418,Z2006,Z2006⟩,⟨(R u56 Z2859 56),Z7464,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4827 u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1419,(R (R (R Z5493 u22 22) u63 63) u127 127),Z1419,Z1419⟩,⟨Z2197,Z6745,Z2197,Z2197⟩,⟨Z3328,Z7625,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3437,Z7650,(R u1 Z18 1)⟩,⟨Z957,(R (R Z4858 u63 63) u127 127),Z957,Z957⟩,⟨Z1447,(R (R Z5558 u63 63) u127 127),Z1447,Z1447⟩,⟨(R u107 Z2236 107),Z6798,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z184,Z3671,Z7754,Z184⟩,⟨Z1039,Z4992,Z1039,Z1039⟩,⟨(R Z1624 u127 127),(R Z5709 u102 102),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u49 Z2505 49),Z7115,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u16 Z362 16),(R Z4020 u102 102),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1184,(R Z5242 u90 90),Z1184,Z1184⟩,⟨Z1862,Z6008,Z1862,Z1862⟩,⟨(R u49 Z2700 49),Z7412,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z611,(R Z4738 u90 90),Z611,Z611⟩,⟨Z1319,Z5376,Z1319,Z1319⟩,⟨Z2049,Z6478,Z2049,Z2049⟩,⟨(R u126 Z2978 126),Z7516,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3506,Z7672,(R u1 Z43 1)⟩,⟨(R Z985 u81 81),(R (R Z4888 u63 63) u127 127),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1503,(R Z5599 u90 90),Z1503,Z1503⟩,⟨(R u43 Z2252 43),Z6826,(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨(R u65 Z232 65),Z3738,(R Z7773 u94 94),(R u65 Z232 65)⟩,⟨Z1082,Z5016,Z1082,Z1082⟩,⟨Z1647,(R Z5744 u124 124),Z1647,Z1647⟩,⟨(R u49 Z2526 49),Z7149,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z398,Z4216,Z398,Z398⟩,⟨Z1200,(R Z5265 u124 124),Z1200,Z1200⟩,⟨Z1882,Z6296,Z1882,Z1882⟩,⟨(R u56 Z2790 56),Z7434,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4776 u102 102),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1382,(R Z5420 u22 22),Z1382,Z1382⟩,⟨(R u56 Z2065 56),(R Z6586 u94 94),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z3077,Z7552,Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3564,(R Z7697 u94 94),(R u1 Z100 1)⟩,⟨Z1002,Z4931,Z1002,Z1002⟩,⟨(R (R (R Z1543 u14 14) u22 22) u62 62),(R (R (R (R Z5631 u63 63) u90 90) u102 102) u127 127),(R (R (R Z1543 u14 14) u22 22) u62 62),(R (R (R Z1543 u14 14) u22 22) u62 62)⟩,⟨(R u109 Z2322 109),Z6847,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z310,Z3810,(R Z7790 u94 94),Z310⟩,⟨(R Z1143 u94 94),(R (R Z5050 u63 63) u127 127),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1742,(R (R Z5793 u102 102) u124 124),Z1742,Z1742⟩,⟨Z2575,Z7233,Z2575,Z2575⟩⟩,⟨⟨(R u78 Z486 78),(R Z4436 u90 90),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1239,Z5298,Z1239,Z1239⟩,⟨Z1944,Z6364,Z1944,Z1944⟩,⟨(R u56 Z2847 56),Z7452,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4806 u22 22),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1404,(R (R (R Z5463 u22 22) u63 63) u127 127),Z1404,Z1404⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6672,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u56 Z3281 56),(R Z7597 u94 94),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨Z160,Z3610,Z7725,Z160⟩,⟨Z1023,(R Z4960 u22 22),Z1023,Z1023⟩,⟨(R Z1597 u63 63),(R Z5669 u124 124),(R Z1597 u63 63),(R Z1597 u63 63)⟩,⟨Z2435,Z6868,Z2435,Z2435⟩⟩,⟨⟨Z342,Z3861,Z7811,Z342⟩,⟨Z1163,(R Z5216 u22 22),Z1163,Z1163⟩,⟨(R u107 Z1815 107),(R Z5854 u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u56 Z2646 56),(R Z7264 u94 94),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4624 u102 102),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1301 u81 81) u90 90),(R Z5340 u90 90),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z2021,Z6434,Z2021,Z2021⟩,⟨(R u56 Z2866 56),Z7477,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z883,(R Z4832 u90 90),Z883,Z883⟩,⟨Z1423,(R (R (R Z5502 u22 22) u63 63) u127 127),Z1423,Z1423⟩,⟨(R Z2204 u110 110),Z6779,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3351,Z7632,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3473,(R Z7654 u94 94),(R u65 Z23 65)⟩,⟨Z962,(R Z4865 u124 124),Z962,Z962⟩,⟨(R (R Z1463 u90 90) u124 124),(R (R Z5576 u63 63) u127 127),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u107 Z2240 107),Z6805,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z188,Z3683,Z7759,Z188⟩,⟨Z1057,Z4997,Z1057,Z1057⟩,⟨(R u16 Z1628 16),(R (R Z5716 u63 63) u127 127),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2509 113),Z7122,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z372,(R Z4040 u124 124),Z372,Z372⟩,⟨Z1188,Z5248,Z1188,Z1188⟩,⟨Z1867,Z6116,Z1867,Z1867⟩,⟨(R u113 Z2714 113),Z7417,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z615,(R Z4743 u102 102),Z615,Z615⟩,⟨Z1323,(R Z5382 u102 102),Z1323,Z1323⟩,⟨Z2053,Z6492,Z2053,Z2053⟩,⟨(R u43 Z3009 43),Z7525,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3519,Z7680,(R u65 Z63 65)⟩,⟨Z990,(R Z4895 u124 124),Z990,Z990⟩,⟨Z1507,(R (R Z5609 u90 90) u102 102),Z1507,Z1507⟩,⟨(R u107 Z2273 107),Z6831,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨(R u70 Z276 70),Z3760,(R Z7777 u94 94),(R u70 Z276 70)⟩,⟨(R Z1091 u81 81),Z5023,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1669,(R (R Z5760 u63 63) u127 127),Z1669,Z1669⟩,⟨(R u49 Z2531 49),Z7192,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z429,(R (R Z4252 u63 63) u127 127),Z429,Z429⟩,⟨(R u56 Z1210 56),Z5270,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1886,Z6306,Z1886,Z1886⟩,⟨Z2832,Z7438,Z2832,Z2832⟩⟩,⟨⟨Z724,(R (R Z4783 u63 63) u127 127),Z724,Z724⟩,⟨Z1389,(R (R Z5432 u22 22) u90 90),Z1389,Z1389⟩,⟨(R u56 Z2069 56),(R Z6598 u94 94),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u126 (R u109 Z3141 109) 126),Z7562,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3579,(R Z7701 u94 94),(R u65 Z117 65)⟩,⟨Z1006,(R Z4939 u90 90),Z1006,Z1006⟩,⟨Z1573,(R Z5638 u90 90),Z1573,Z1573⟩,⟨(R u109 Z2326 109),(R Z6851 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z321,Z3827,(R Z7794 u94 94),Z321⟩,⟨Z1151,Z5199,Z1151,Z1151⟩,⟨Z1755,(R (R Z5810 u63 63) u127 127),Z1755,Z1755⟩,⟨(R u49 Z2588 49),Z7242,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z500,Z4492,Z500,Z500⟩,⟨(R Z1250 u120 120),(R (R Z5306 u63 63) u127 127),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z1960,Z6380,Z1960,Z1960⟩,⟨(R u56 Z2851 56),(R Z7456 u94 94),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R u16 Z787 16),(R Z4813 u90 90),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1410,(R (R Z5478 u22 22) u124 124),Z1410,Z1410⟩,⟨Z2155,Z6685,Z2155,Z2155⟩,⟨(R (R Z3287 u62 62) u63 63),(R Z7601 u94 94),(R (R Z3287 u62 62) u63 63),(R (R Z3287 u62 62) u63 63)⟩⟩⟩,⟨⟨⟨Z164,Z3619,Z7732,Z164⟩,⟨Z1027,Z4972,Z1027,Z1027⟩,⟨Z1603,(R Z5677 u124 124),Z1603,Z1603⟩,⟨Z2456,Z6872,Z2456,Z2456⟩⟩,⟨⟨Z346,Z3866,Z7816,Z346⟩,⟨Z1167,Z5223,Z1167,Z1167⟩,⟨(R u107 Z1828 107),Z5970,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2664,Z7286,Z2664,Z2664⟩⟩,⟨⟨Z559,(R (R (R Z4648 u63 63) u102 102) u127 127),Z559,Z559⟩,⟨(R Z1306 u81 81),(R (R Z5344 u90 90) u102 102),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2028,Z6448,Z2028,Z2028⟩,⟨(R u113 Z2924 113),Z7484,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z907,Z4840,Z907,Z907⟩,⟨Z1427,(R Z5511 u90 90),Z1427,Z1427⟩,⟨(R u43 Z2222 43),Z6783,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3359,Z7636,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3393,(R Z7643 u94 94),(R u1 Z4 1)⟩,⟨(R (R Z931 u81 81) u90 90),(R (R Z4848 u63 63) u127 127),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨Z1432,(R (R Z5531 u63 63) u127 127),Z1432,Z1432⟩,⟨(R u107 Z2228 107),Z6790,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z173,Z3639,(R Z7738 u94 94),Z173⟩,⟨Z1032,(R Z4981 u90 90),Z1032,Z1032⟩,⟨Z1612,(R (R Z5692 u63 63) u127 127),Z1612,Z1612⟩,⟨(R Z2486 u80 80),Z7071,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z351,Z3976,Z7834,Z351⟩,⟨Z1177,(R Z5235 u90 90),Z1177,Z1177⟩,⟨Z1847,Z5984,Z1847,Z1847⟩,⟨(R Z2678 u124 124),Z7403,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4692 u63 63) u127 127),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1312,(R (R Z5362 u63 63) u127 127),Z1312,Z1312⟩,⟨Z2038,(R Z6460 u94 94),Z2038,Z2038⟩,⟨Z2946,Z7501,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3495,(R Z7659 u94 94),(R u65 Z30 65)⟩,⟨Z971,(R Z4873 u124 124),Z971,Z971⟩,⟨Z1468,(R Z5589 u90 90),Z1468,Z1468⟩,⟨(R u43 Z2245 43),Z6813,(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨Z193,Z3712,Z7764,Z193⟩,⟨(R Z1067 u22 22),(R Z5004 u102 102),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u16 Z1637 16),(R Z5726 u102 102),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2516 113),Z7135,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u70 Z383 70),Z4087,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1193,(R Z5255 u124 124),Z1193,Z1193⟩,⟨Z1875,Z6160,Z1875,Z1875⟩,⟨(R u113 Z2726 113),Z7423,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4768,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1331,(R (R (R Z5396 u63 63) u102 102) u127 127),Z1331,Z1331⟩,⟨Z2058,Z6529,Z2058,Z2058⟩,⟨Z3065,(R Z7534 u94 94),Z3065,Z3065⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3543,Z7689,(R u70 (R u65 Z68 65) 70)⟩,⟨Z995,Z4923,Z995,Z995⟩,⟨(R Z1515 u94 94),(R (R (R Z5616 u63 63) u90 90) u127 127),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2299 45),Z6840,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3769,(R Z7783 u94 94),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u70 Z1127 70),(R (R Z5033 u102 102) u124 124),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R (R Z1677 u80 80) u94 94),(R Z5776 u124 124),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u113 Z2552 113),Z7200,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z455,(R (R Z4360 u22 22) u124 124),Z455,Z455⟩,⟨(R Z1222 u22 22),(R Z5277 u102 102),(R Z1222 u22 22),(R Z1222 u22 22)⟩,⟨(R u45 Z1892 45),Z6320,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R Z2838 u120 120) u127 127),(R Z7444 u94 94),(R (R Z2838 u120 120) u127 127),(R (R Z2838 u120 120) u127 127)⟩⟩,⟨⟨Z767,Z4790,Z767,Z767⟩,⟨Z1394,(R (R (R (R Z5442 u22 22) u63 63) u90 90) u127 127),Z1394,Z1394⟩,⟨(R (R Z2096 u102 102) u120 120),Z6614,(R (R Z2096 u102 102) u120 120),(R (R Z2096 u102 102) u120 120)⟩,⟨(R u126 Z3189 126),Z7578,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3599,Z7708,(R u65 Z128 65)⟩,⟨Z1016,(R Z4949 u124 124),Z1016,Z1016⟩,⟨Z1580,(R (R (R (R Z5651 u63 63) u90 90) u124 124) u127 127),Z1580,Z1580⟩,⟨(R u45 Z2334 45),Z6857,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z331,Z3843,Z7799,Z331⟩,⟨Z1156,(R Z5208 u22 22),Z1156,Z1156⟩,⟨(R Z1779 u102 102),(R (R (R Z5827 u63 63) u102 102) u127 127),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2612 113),Z7256,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u43 Z522 43),Z4572,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1258,(R (R Z5324 u22 22) u124 124),Z1258,Z1258⟩,⟨(R Z1968 u6 6),Z6406,(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨(R u56 Z2856 56),Z7461,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u16 (R Z800 u14 14) 16),Z4821,(R u16 (R Z800 u14 14) 16),(R u16 (R Z800 u14 14) 16)⟩,⟨Z1415,(R (R (R Z5485 u22 22) u102 102) u124 124),Z1415,Z1415⟩,⟨Z2179,Z6738,Z2179,Z2179⟩,⟨Z3322,Z7608,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3417,Z7647,(R u1 Z11 1)⟩,⟨Z936,Z4853,Z936,Z936⟩,⟨Z1439,Z5546,Z1439,Z1439⟩,⟨(R u107 Z2233 107),Z6794,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z177,Z3653,Z7742,Z177⟩,⟨Z1036,(R Z4986 u90 90),Z1036,Z1036⟩,⟨(R Z1621 u127 127),(R Z5699 u124 124),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u49 Z2496 49),(R Z7098 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z359,(R Z4000 u90 90),Z7841,Z359⟩,⟨Z1181,(R (R Z5239 u90 90) u102 102),Z1181,Z1181⟩,⟨Z1856,Z5992,Z1856,Z1856⟩,⟨(R u49 Z2682 49),Z7408,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z599,Z4734,Z599,Z599⟩,⟨Z1316,Z5373,Z1316,Z1316⟩,⟨Z2046,Z6468,Z2046,Z2046⟩,⟨(R Z2968 u62 62),Z7512,(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3501,Z7665,(R u1 Z37 1)⟩,⟨Z982,(R (R Z4880 u102 102) u124 124),Z982,Z982⟩,⟨Z1474,(R (R Z5595 u90 90) u124 124),Z1474,Z1474⟩,⟨(R u43 Z2249 43),Z6821,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3722,(R Z7770 u94 94),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1072,(R (R Z5011 u63 63) u127 127),Z1072,Z1072⟩,⟨(R u16 Z1641 16),Z5738,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u49 Z2523 49),(R Z7141 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u70 Z391 70),(R Z4112 u124 124),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1197,(R Z5260 u102 102),Z1197,Z1197⟩,⟨Z1879,Z6190,Z1879,Z1879⟩,⟨(R u126 Z2778 126),Z7429,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u109 Z657 109),Z4773,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1365,(R (R Z5411 u63 63) u127 127),Z1365,Z1365⟩,⟨Z2062,(R Z6572 u94 94),Z2062,Z2062⟩,⟨Z3074,(R Z7538 u94 94),Z3074,Z3074⟩⟩⟩,⟨⟨⟨Z88,Z3553,Z7693,Z88⟩,⟨Z999,Z4928,Z999,Z999⟩,⟨Z1520,(R (R Z5625 u90 90) u102 102),Z1520,Z1520⟩,⟨(R u109 Z2319 109),Z6844,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z305,Z3794,(R Z7787 u94 94),Z305⟩,⟨Z1134,(R Z5044 u124 124),Z1134,Z1134⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5787 u63 63) u124 124) u127 127),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2556 113),Z7227,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z480 u14 14),(R (R Z4420 u63 63) u127 127),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1233,(R (R Z5289 u102 102) u124 124),Z1233,Z1233⟩,⟨(R u109 Z1931 109),Z6350,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u56 Z2844 56),Z7449,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4798 u63 63) u127 127),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1399,(R (R (R Z5453 u22 22) u63 63) u127 127),Z1399,Z1399⟩,⟨(R (R Z2101 u102 102) u120 120),Z6662,(R (R Z2101 u102 102) u120 120),(R (R Z2101 u102 102) u120 120)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),Z7589,(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨Z157,Z3606,Z7715,Z157⟩,⟨Z1020,(R Z4956 u22 22),Z1020,Z1020⟩,⟨Z1589,(R Z5660 u124 124),Z1589,Z1589⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6861,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z336,Z3858,Z7808,Z336⟩,⟨Z1160,(R Z5213 u22 22),Z1160,Z1160⟩,⟨Z1784,(R (R Z5842 u63 63) u127 127),Z1784,Z1784⟩,⟨Z2626,(R Z7260 u94 94),Z2626,Z2626⟩⟩,⟨⟨(R u107 Z547 107),Z4596,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1279,Z5335,Z1279,Z1279⟩,⟨Z2017,Z6422,Z2017,Z2017⟩,⟨(R u56 Z2860 56),Z7465,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4828 u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1420,(R Z5494 u22 22),Z1420,Z1420⟩,⟨Z2201,Z6747,Z2201,Z2201⟩,⟨Z3335,Z7626,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3439,Z7651,(R u65 Z19 65)⟩,⟨Z958,(R Z4860 u102 102),Z958,Z958⟩,⟨Z1456,(R Z5561 u102 102),Z1456,Z1456⟩,⟨(R u107 Z2237 107),Z6800,(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z185,Z3672,Z7755,Z185⟩,⟨Z1040,Z4993,Z1040,Z1040⟩,⟨Z1625,Z5711,Z1625,Z1625⟩,⟨(R u113 Z2506 113),Z7117,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z363,Z4024,Z363,Z363⟩,⟨Z1185,(R (R Z5244 u90 90) u124 124),Z1185,Z1185⟩,⟨Z1863,Z6010,Z1863,Z1863⟩,⟨(R u113 Z2708 113),(R Z7414 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z612 u80 80),Z4740,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1320,Z5377,Z1320,Z1320⟩,⟨Z2050,Z6482,Z2050,Z2050⟩,⟨(R u126 Z2989 126),Z7520,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3512,Z7673,(R u1 Z44 1)⟩,⟨(R Z986 u81 81),Z4889,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1504,(R Z5603 u90 90),Z1504,Z1504⟩,⟨(R u107 Z2269 107),Z6828,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨(R u65 Z233 65),Z3756,(R Z7774 u94 94),(R u65 Z233 65)⟩,⟨Z1083,(R Z5018 u124 124),Z1083,Z1083⟩,⟨Z1656,(R (R Z5746 u63 63) u127 127),Z1656,Z1656⟩,⟨(R u49 Z2528 49),Z7164,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z404 u80 80),Z4233,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1201,(R (R Z5267 u63 63) u127 127),Z1201,Z1201⟩,⟨Z1883,Z6298,Z1883,Z1883⟩,⟨(R u56 Z2793 56),(R Z7435 u94 94),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R u109 Z664 109),Z4778,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1383,(R Z5426 u22 22),Z1383,Z1383⟩,⟨(R u56 Z2066 56),(R Z6588 u94 94),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z3078,Z7556,Z3078,Z3078⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3572,(R Z7698 u94 94),(R u1 Z104 1)⟩,⟨Z1003,Z4932,Z1003,Z1003⟩,⟨(R (R (R Z1544 u14 14) u22 22) u62 62),(R Z5633 u90 90),(R (R (R Z1544 u14 14) u22 22) u62 62),(R (R (R Z1544 u14 14) u22 22) u62 62)⟩,⟨(R u109 Z2323 109),(R Z6848 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z315,Z3813,(R Z7791 u94 94),Z315⟩,⟨Z1148,(R (R (R Z5055 u63 63) u124 124) u127 127),Z1148,Z1148⟩,⟨Z1748,(R (R (R Z5795 u63 63) u102 102) u127 127),Z1748,Z1748⟩,⟨(R u49 Z2576 49),Z7238,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4452 u90 90),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1241,(R Z5300 u124 124),Z1241,Z1241⟩,⟨Z1949,(R Z6368 u94 94),Z1949,Z1949⟩,⟨(R u56 Z2848 56),(R Z7453 u94 94),(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4808 u22 22),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1407,(R (R (R Z5472 u22 22) u63 63) u127 127),Z1407,Z1407⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6674,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u56 Z3282 56),(R Z7598 u94 94),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨Z161,Z3613,Z7726,Z161⟩,⟨Z1024,(R (R Z4963 u22 22) u124 124),Z1024,Z1024⟩,⟨Z1599,(R (R Z5671 u63 63) u127 127),Z1599,Z1599⟩,⟨(R u16 Z2451 16),Z6869,(R u16 Z2451 16),(R u16 Z2451 16)⟩⟩,⟨⟨Z343,Z3862,Z7812,Z343⟩,⟨Z1164,(R (R Z5219 u22 22) u124 124),Z1164,Z1164⟩,⟨(R u107 Z1818 107),(R (R Z5856 u63 63) u127 127),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u56 Z2647 56),Z7267,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4628 u102 102),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1302 u81 81) u90 90),(R Z5341 u90 90),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨Z2023,Z6438,Z2023,Z2023⟩,⟨Z2893,Z7480,Z2893,Z2893⟩⟩,⟨⟨(R Z904 u22 22),(R Z4833 u90 90),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1424,(R (R (R (R Z5507 u22 22) u63 63) u124 124) u127 127),Z1424,Z1424⟩,⟨(R Z2206 u110 110),Z6780,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3352,Z7633,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3488,(R Z7655 u94 94),(R u65 Z24 65)⟩,⟨Z967,(R (R Z4867 u63 63) u127 127),Z967,Z967⟩,⟨(R Z1464 u124 124),(R Z5578 u124 124),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u107 Z2241 107),Z6808,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z189,Z3686,Z7760,Z189⟩,⟨Z1062,(R Z4999 u124 124),Z1062,Z1062⟩,⟨Z1630,Z5719,Z1630,Z1630⟩,⟨(R u113 Z2511 113),Z7126,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u16 Z373 16),(R (R Z4048 u63 63) u127 127),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1189,Z5249,Z1189,Z1189⟩,⟨Z1869,Z6118,Z1869,Z1869⟩,⟨(R u113 Z2718 113),Z7418,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z616 u80 80),Z4745,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1324,Z5384,Z1324,Z1324⟩,⟨Z2054,Z6494,Z2054,Z2054⟩,⟨(R u107 Z3041 107),Z7526,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3521,Z7681,(R u65 Z64 65)⟩,⟨Z991,(R (R Z4897 u63 63) u127 127),Z991,Z991⟩,⟨Z1509,(R Z5610 u90 90),Z1509,Z1509⟩,⟨(R u107 Z2275 107),Z6833,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3761,(R Z7778 u94 94),(R u78 (R u70 Z281 70) 78)⟩,⟨(R Z1093 u81 81),Z5024,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R (R Z1672 u80 80) u94 94),(R Z5763 u102 102),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u49 Z2532 49),(R Z7193 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4296,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u56 Z1211 56),Z5271,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1887,Z6312,Z1887,Z1887⟩,⟨(R (R Z2834 u120 120) u127 127),Z7439,(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨(R u16 Z729 16),Z4785,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1390,(R (R Z5433 u22 22) u90 90),Z1390,Z1390⟩,⟨Z2080,(R Z6599 u94 94),Z2080,Z2080⟩,⟨(R u109 Z3150 109),Z7568,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3581,(R Z7702 u94 94),(R u65 Z118 65)⟩,⟨Z1007,Z4940,Z1007,Z1007⟩,⟨Z1574,(R (R Z5640 u90 90) u124 124),Z1574,Z1574⟩,⟨(R u109 Z2327 109),(R Z6852 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z323,Z3828,(R Z7795 u94 94),Z323⟩,⟨Z1152,Z5202,Z1152,Z1152⟩,⟨Z1771,(R (R (R Z5815 u63 63) u124 124) u127 127),Z1771,Z1771⟩,⟨(R u113 Z2602 113),Z7246,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u78 Z503 78),Z4496,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1251 u120 120),(R (R (R Z5311 u63 63) u124 124) u127 127),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1964,Z6384,Z1964,Z1964⟩,⟨(R u56 Z2852 56),(R Z7457 u94 94),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u16 Z794 16),Z4816,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1411,(R (R (R Z5480 u22 22) u63 63) u127 127),Z1411,Z1411⟩,⟨Z2175,Z6686,Z2175,Z2175⟩,⟨(R u126 Z3306 126),(R Z7602 u94 94),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨Z165,Z3620,(R Z7733 u94 94),Z165⟩,⟨Z1028,Z4974,Z1028,Z1028⟩,⟨Z1604,(R (R Z5679 u63 63) u127 127),Z1604,Z1604⟩,⟨Z2478,Z6873,Z2478,Z2478⟩⟩,⟨⟨Z347,Z3868,Z7822,Z347⟩,⟨Z1168,Z5224,Z1168,Z1168⟩,⟨(R u107 Z1830 107),Z5972,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2670,Z7398,Z2670,Z2670⟩⟩,⟨⟨Z565,Z4656,Z565,Z565⟩,⟨Z1308,(R Z5346 u90 90),Z1308,Z1308⟩,⟨Z2029,Z6449,Z2029,Z2029⟩,⟨(R u113 Z2928 113),Z7486,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z908 u22 22),(R Z4841 u102 102),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1428,(R Z5515 u90 90),Z1428,Z1428⟩,⟨(R u43 Z2223 43),(R Z6784 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3382,Z7637,Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3395,Z7644,(R u1 Z5 1)⟩,⟨(R Z932 u81 81),Z4849,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1433,Z5532,Z1433,Z1433⟩,⟨(R u107 Z2229 107),Z6791,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z174,Z3641,(R Z7739 u94 94),Z174⟩,⟨Z1033,(R Z4982 u90 90),Z1033,Z1033⟩,⟨Z1615,Z5693,Z1615,Z1615⟩,⟨(R u49 Z2490 49),(R Z7073 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z352,Z3984,Z7835,Z352⟩,⟨Z1178,(R Z5236 u90 90),Z1178,Z1178⟩,⟨Z1849,Z5989,Z1849,Z1849⟩,⟨(R (R Z2679 u120 120) u124 124),Z7405,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z589,(R Z4700 u124 124),Z589,Z589⟩,⟨Z1313,Z5364,Z1313,Z1313⟩,⟨Z2041,Z6462,Z2041,Z2041⟩,⟨Z2950,Z7502,Z2950,Z2950⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3496,Z7662,(R u65 Z32 65)⟩,⟨Z972,(R (R Z4875 u63 63) u127 127),Z972,Z972⟩,⟨Z1471,(R (R Z5590 u90 90) u102 102),Z1471,Z1471⟩,⟨(R u43 Z2246 43),Z6818,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z194,Z3715,Z7765,Z194⟩,⟨Z1068,Z5006,Z1068,Z1068⟩,⟨Z1638,(R Z5727 u102 102),Z1638,Z1638⟩,⟨(R u113 Z2518 113),(R Z7137 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z385,Z4088,Z385,Z385⟩,⟨Z1194,(R (R Z5257 u63 63) u127 127),Z1194,Z1194⟩,⟨Z1876,Z6168,Z1876,Z1876⟩,⟨Z2734,Z7424,Z2734,Z2734⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4769 u22 22),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1360,(R (R Z5402 u63 63) u127 127),Z1360,Z1360⟩,⟨(R u56 Z2059 56),(R Z6536 u94 94),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z3067,(R Z7535 u94 94),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3545,Z7690,(R u65 Z69 65)⟩,⟨Z996,(R Z4924 u90 90),Z996,Z996⟩,⟨(R Z1516 u94 94),(R Z5620 u90 90),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2303 45),Z6841,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R (R u70 Z296 70) u102 102),Z3773,(R Z7784 u94 94),(R (R u70 Z296 70) u102 102)⟩,⟨Z1128,(R (R (R Z5035 u63 63) u102 102) u127 127),Z1128,Z1128⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5778 u63 63) u127 127),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2553 113),Z7203,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z459,(R (R (R Z4368 u22 22) u63 63) u127 127),Z459,Z459⟩,⟨Z1228,Z5279,Z1228,Z1228⟩,⟨(R u45 Z1898 45),Z6330,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u56 Z2841 56),Z7445,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4791 u102 102),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1395,(R Z5443 u22 22),Z1395,Z1395⟩,⟨(R (R Z2098 u102 102) u120 120),Z6618,(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,⟨(R u126 Z3195 126),(R Z7579 u94 94),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3601,Z7709,(R u65 Z130 65)⟩,⟨Z1017,(R (R Z4951 u63 63) u127 127),Z1017,Z1017⟩,⟨Z1583,Z5653,Z1583,Z1583⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6858,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z332,Z3847,Z7800,Z332⟩,⟨Z1157,(R (R Z5209 u22 22) u90 90),Z1157,Z1157⟩,⟨(R Z1780 u102 102),(R (R Z5829 u102 102) u124 124),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2614 113),(R Z7257 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4580 u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1260,(R (R (R Z5326 u22 22) u63 63) u127 127),Z1260,Z1260⟩,⟨(R Z1969 u6 6),Z6410,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u56 Z2857 56),Z7462,(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨(R u16 (R Z801 u14 14) 16),(R (R Z4825 u63 63) u127 127),(R u16 (R Z801 u14 14) 16),(R u16 (R Z801 u14 14) 16)⟩,⟨Z1416,(R (R (R (R Z5487 u22 22) u63 63) u102 102) u127 127),Z1416,Z1416⟩,⟨Z2195,(R Z6739 u94 94),Z2195,Z2195⟩,⟨Z3325,Z7616,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3418,Z7648,(R u1 Z12 1)⟩,⟨Z941,Z4854,Z941,Z941⟩,⟨Z1444,(R Z5548 u124 124),Z1444,Z1444⟩,⟨(R u107 Z2234 107),Z6796,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z178,Z3654,Z7743,Z178⟩,⟨Z1037,(R (R Z4988 u90 90) u124 124),Z1037,Z1037⟩,⟨(R Z1622 u127 127),(R (R Z5701 u63 63) u127 127),(R Z1622 u127 127),(R Z1622 u127 127)⟩,⟨(R u49 Z2497 49),Z7107,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z360,Z4012,Z7842,Z360⟩,⟨Z1182,(R Z5240 u90 90),Z1182,Z1182⟩,⟨Z1858,(R Z5994 u94 94),Z1858,Z1858⟩,⟨(R u49 Z2688 49),Z7410,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z605,Z4735,Z605,Z605⟩,⟨Z1317,(R Z5374 u102 102),Z1317,Z1317⟩,⟨Z2047,Z6474,Z2047,Z2047⟩,⟨(R Z2971 u62 62),(R Z7513 u94 94),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3503,Z7666,(R u1 Z38 1)⟩,⟨(R Z983 u81 81),(R (R (R Z4882 u63 63) u102 102) u127 127),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1475,(R (R (R Z5597 u63 63) u90 90) u127 127),Z1475,Z1475⟩,⟨(R u43 Z2250 43),Z6823,(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3724,(R Z7771 u94 94),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1076,Z5012,Z1076,Z1076⟩,⟨(R u16 Z1642 16),(R Z5740 u124 124),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u49 Z2524 49),(R Z7142 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u70 Z392 70),(R (R Z4120 u63 63) u127 127),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1198,Z5262,Z1198,Z1198⟩,⟨Z1880,Z6191,Z1880,Z1880⟩,⟨(R (R Z2783 u102 102) u120 120),Z7432,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R u109 Z659 109),Z4774,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1371,(R (R (R Z5416 u63 63) u124 124) u127 127),Z1371,Z1371⟩,⟨(R u56 Z2063 56),(R Z6582 u94 94),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z3075,Z7541,Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3555,Z7694,(R u1 Z89 1)⟩,⟨Z1000,(R Z4929 u102 102),Z1000,Z1000⟩,⟨(R (R Z1540 u14 14) u22 22),(R (R Z5627 u90 90) u102 102),(R (R Z1540 u14 14) u22 22),(R (R Z1540 u14 14) u22 22)⟩,⟨(R u109 Z2320 109),Z6845,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z308,Z3799,(R Z7788 u94 94),Z308⟩,⟨(R u70 Z1137 70),(R (R Z5046 u63 63) u127 127),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5789 u102 102),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2557 113),(R Z7229 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z484 u14 14),(R Z4424 u90 90),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1235,(R (R (R Z5291 u63 63) u102 102) u127 127),Z1235,Z1235⟩,⟨(R u109 Z1936 109),Z6354,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u56 Z2845 56),Z7450,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z776,(R Z4804 u22 22),Z776,Z776⟩,⟨Z1400,(R Z5454 u22 22),Z1400,Z1400⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6668,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z7593,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨Z158,Z3608,Z7721,Z158⟩,⟨Z1021,(R (R Z4958 u22 22) u102 102),Z1021,Z1021⟩,⟨Z1593,(R (R Z5662 u63 63) u127 127),Z1593,Z1593⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6863,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z340,Z3859,Z7809,Z340⟩,⟨Z1161,(R (R Z5214 u22 22) u102 102),Z1161,Z1161⟩,⟨(R u43 Z1789 43),(R (R Z5846 u63 63) u127 127),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2628,(R Z7261 u94 94),Z2628,Z2628⟩⟩,⟨⟨(R u107 Z548 107),Z4604,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1293,(R Z5337 u124 124),Z1293,Z1293⟩,⟨Z2018,Z6426,Z2018,Z2018⟩,⟨(R u56 Z2864 56),Z7466,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4829 u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1421,(R (R (R Z5498 u22 22) u63 63) u127 127),Z1421,Z1421⟩,⟨(R Z2202 u110 110),Z6754,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3337,Z7628,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3465,(R Z7652 u94 94),(R u65 Z20 65)⟩,⟨Z959,Z4861,Z959,Z959⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R Z5563 u102 102) u124 124),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 Z2238 107),Z6801,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z186,Z3675,Z7757,Z186⟩,⟨Z1041,(R Z4994 u102 102),Z1041,Z1041⟩,⟨Z1626,Z5712,Z1626,Z1626⟩,⟨(R u113 Z2507 113),Z7118,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u16 Z370 16),Z4028,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1186,(R (R (R Z5246 u63 63) u90 90) u127 127),Z1186,Z1186⟩,⟨Z1864,Z6012,Z1864,Z1864⟩,⟨(R u113 Z2712 113),Z7415,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z613 u80 80),Z4741,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1321,(R Z5379 u124 124),Z1321,Z1321⟩,⟨Z2051,Z6484,Z2051,Z2051⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7522 u94 94),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3515,Z7676,(R u1 Z45 1)⟩,⟨(R Z988 u81 81),(R Z4891 u124 124),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1505,(R (R (R Z5607 u63 63) u90 90) u127 127),Z1505,Z1505⟩,⟨(R u107 Z2270 107),Z6829,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R u65 Z239 65),Z3758,(R Z7775 u94 94),(R u65 Z239 65)⟩,⟨(R Z1089 u81 81),(R (R Z5020 u63 63) u127 127),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1658,(R (R (R Z5751 u63 63) u124 124) u127 127),Z1658,Z1658⟩,⟨(R u49 Z2529 49),Z7165,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z406,Z4235,Z406,Z406⟩,⟨Z1206,Z5268,Z1206,Z1206⟩,⟨Z1884,Z6302,Z1884,Z1884⟩,⟨(R u56 Z2797 56),Z7436,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4779,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1387,(R (R (R Z5430 u22 22) u63 63) u127 127),Z1387,Z1387⟩,⟨Z2067,(R Z6590 u94 94),Z2067,Z2067⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7558,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3574,(R Z7699 u94 94),(R u65 Z115 65)⟩,⟨Z1004,(R Z4934 u124 124),Z1004,Z1004⟩,⟨(R (R (R Z1545 u14 14) u22 22) u62 62),(R (R Z5635 u90 90) u124 124),(R (R (R Z1545 u14 14) u22 22) u62 62),(R (R (R Z1545 u14 14) u22 22) u62 62)⟩,⟨(R u109 Z2324 109),(R Z6849 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z318,Z3817,(R Z7792 u94 94),Z318⟩,⟨Z1149,(R Z5195 u90 90),Z1149,Z1149⟩,⟨Z1749,Z5802,Z1749,Z1749⟩,⟨(R u49 Z2578 49),(R Z7239 u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4460 u90 90) u124 124),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1244,(R (R Z5302 u63 63) u127 127),Z1244,Z1244⟩,⟨Z1954,Z6370,Z1954,Z1954⟩,⟨(R u56 Z2849 56),(R Z7454 u94 94),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R u16 Z785 16),(R (R Z4810 u22 22) u124 124),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1408,(R Z5474 u22 22),Z1408,Z1408⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6678,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3283,(R Z7599 u94 94),Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z162,Z3614,Z7728,Z162⟩,⟨Z1025,(R (R (R Z4965 u22 22) u63 63) u127 127),Z1025,Z1025⟩,⟨Z1600,(R Z5672 u102 102),Z1600,Z1600⟩,⟨(R u16 Z2454 16),Z6870,(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨Z344,Z3863,Z7813,Z344⟩,⟨Z1165,(R (R (R Z5221 u22 22) u63 63) u127 127),Z1165,Z1165⟩,⟨(R u107 Z1819 107),(R (R (R Z5861 u63 63) u124 124) u127 127),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2648,Z7273,Z2648,Z2648⟩⟩,⟨⟨(R u107 Z557 107),(R Z4632 u102 102),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1304 u81 81) u90 90),(R Z5342 u90 90),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2025,Z6442,Z2025,Z2025⟩,⟨(R u49 Z2902 49),Z7481,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z905 u22 22),(R (R Z4835 u90 90) u124 124),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1425,(R Z5509 u90 90),Z1425,Z1425⟩,⟨(R u43 Z2211 43),Z6781,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3353,(R Z7634 u94 94),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,(R Z7656 u94 94),(R u65 Z25 65)⟩,⟨Z968,(R Z4868 u102 102),Z968,Z968⟩,⟨(R (R Z1465 u90 90) u124 124),(R (R Z5580 u63 63) u127 127),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨Z2242,(R Z6809 u94 94),Z2242,Z2242⟩⟩,⟨⟨Z190,Z3688,Z7761,Z190⟩,⟨(R Z1063 u22 22),(R (R Z5001 u63 63) u127 127),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R u16 Z1631 16),(R Z5722 u124 124),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2512 113),Z7129,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z376 u6 6),Z4056,(R Z376 u6 6),(R Z376 u6 6)⟩,⟨Z1190,(R Z5250 u102 102),Z1190,Z1190⟩,⟨Z1870,Z6124,Z1870,Z1870⟩,⟨(R u113 Z2719 113),Z7420,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z617 u80 80),Z4746,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1325,Z5385,Z1325,Z1325⟩,⟨(R u56 Z2055 56),Z6496,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u107 Z3045 107),Z7527,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3522,Z7686,(R u65 Z65 65)⟩,⟨Z992,(R (R (R Z4902 u63 63) u124 124) u127 127),Z992,Z992⟩,⟨Z1510,(R Z5611 u90 90),Z1510,Z1510⟩,⟨(R u107 Z2277 107),Z6834,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z3762,(R Z7780 u94 94),(R u78 (R u70 Z284 70) 78)⟩,⟨(R Z1094 u81 81),(R Z5026 u124 124),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R Z1673 u94 94),(R (R Z5765 u102 102) u124 124),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2549 113),Z7194,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4312 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u56 Z1219 56),Z5272,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1888,(R Z6314 u94 94),Z1888,Z1888⟩,⟨(R (R Z2835 u120 120) u127 127),Z7441,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4786 u90 90),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1391,(R (R Z5437 u22 22) u90 90),Z1391,Z1391⟩,⟨Z2082,(R Z6600 u94 94),Z2082,Z2082⟩,⟨(R u109 Z3151 109),(R Z7569 u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3582,(R Z7703 u94 94),(R u65 Z125 65)⟩,⟨Z1008,Z4942,Z1008,Z1008⟩,⟨Z1575,(R (R (R Z5642 u63 63) u90 90) u127 127),Z1575,Z1575⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z6853 u94 94),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩⟩,⟨⟨Z326,Z3829,(R Z7796 u94 94),Z326⟩,⟨Z1153,Z5203,Z1153,Z1153⟩,⟨Z1772,(R Z5818 u102 102),Z1772,Z1772⟩,⟨(R u113 Z2603 113),(R Z7248 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z509 u90 90),Z4556,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R Z1252 u120 120),(R (R Z5314 u22 22) u90 90),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R Z1965 u6 6),Z6392,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u56 Z2853 56),(R Z7458 u94 94),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u16 Z795 16),Z4817,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1412,(R (R Z5481 u22 22) u102 102),Z1412,Z1412⟩,⟨Z2176,Z6688,Z2176,Z2176⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R Z7603 u94 94),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z166,Z3632,(R Z7735 u94 94),Z166⟩,⟨Z1029,(R (R Z4978 u63 63) u127 127),Z1029,Z1029⟩,⟨Z1606,(R Z5682 u102 102),Z1606,Z1606⟩,⟨(R (R Z2483 u80 80) u110 110),Z6875,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩⟩,⟨⟨Z348,Z3875,Z7825,Z348⟩,⟨Z1173,Z5225,Z1173,Z1173⟩,⟨Z1837,Z5976,Z1837,Z1837⟩,⟨(R (R Z2675 u120 120) u124 124),Z7399,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u16 Z576 16),Z4676,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1309,(R Z5347 u90 90),Z1309,Z1309⟩,⟨Z2032,Z6450,Z2032,Z2032⟩,⟨(R u113 Z2934 113),Z7488,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z921,Z4843,Z921,Z921⟩,⟨Z1429,(R (R (R Z5520 u63 63) u90 90) u127 127),Z1429,Z1429⟩,⟨(R u43 Z2225 43),Z6785,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3384,Z7638,Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3397,Z7645,(R u1 Z8 1)⟩,⟨(R (R Z933 u81 81) u90 90),Z4850,(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨Z1434,(R (R Z5541 u63 63) u127 127),Z1434,Z1434⟩,⟨(R u107 Z2230 107),Z6792,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z175,Z3642,(R Z7740 u94 94),Z175⟩,⟨Z1034,(R (R Z4983 u90 90) u102 102),Z1034,Z1034⟩,⟨Z1619,(R Z5695 u124 124),Z1619,Z1619⟩,⟨(R u49 Z2491 49),Z7079,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z353,Z3988,Z7838,Z353⟩,⟨Z1179,(R Z5237 u90 90),Z1179,Z1179⟩,⟨Z1850,Z5990,Z1850,Z1850⟩,⟨(R (R Z2680 u120 120) u124 124),Z7406,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z593,(R (R Z4708 u63 63) u127 127),Z593,Z593⟩,⟨Z1314,Z5368,Z1314,Z1314⟩,⟨Z2043,Z6464,Z2043,Z2043⟩,⟨Z2961,(R Z7503 u94 94),Z2961,Z2961⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3498,Z7663,(R (R u65 Z34 65) u81 81)⟩,⟨Z979,(R Z4876 u102 102),Z979,Z979⟩,⟨Z1472,(R Z5592 u90 90),Z1472,Z1472⟩,⟨(R u43 Z2247 43),Z6819,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨(R u1 Z206 1),Z3716,Z7767,(R u1 Z206 1)⟩,⟨Z1070,Z5007,Z1070,Z1070⟩,⟨(R u16 Z1639 16),(R (R Z5729 u102 102) u124 124),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z7139 u94 94),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨Z386,(R Z4092 u102 102),Z386,Z386⟩,⟨Z1195,Z5258,Z1195,Z1195⟩,⟨Z1877,Z6174,Z1877,Z1877⟩,⟨(R (R Z2759 u22 22) u62 62),(R Z7425 u94 94),(R (R Z2759 u22 22) u62 62),(R (R Z2759 u22 22) u62 62)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4771 u90 90),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1361,(R (R Z5407 u63 63) u127 127),Z1361,Z1361⟩,⟨Z2060,Z6538,Z2060,Z2060⟩,⟨Z3070,(R Z7536 u94 94),Z3070,Z3070⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3546,Z7691,(R u65 Z70 65)⟩,⟨Z997,Z4926,Z997,Z997⟩,⟨(R Z1517 u94 94),(R (R Z5622 u90 90) u124 124),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2306 45),Z6842,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z300,Z3774,(R Z7785 u94 94),Z300⟩,⟨(R u70 Z1131 70),(R (R Z5041 u63 63) u127 127),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5780 u124 124),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2554 113),Z7207,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z469,(R Z4372 u90 90),Z469,Z469⟩,⟨Z1229,(R Z5282 u124 124),Z1229,Z1229⟩,⟨(R u45 Z1899 45),Z6332,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u56 Z2842 56),Z7447,(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨(R Z773 u80 80),Z4794,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1397,(R (R Z5446 u22 22) u102 102),Z1397,Z1397⟩,⟨(R (R Z2099 u102 102) u120 120),Z6620,(R (R Z2099 u102 102) u120 120),(R (R Z2099 u102 102) u120 120)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),Z7582,(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨Z139,Z3602,Z7710,Z139⟩,⟨Z1018,(R Z4952 u22 22),Z1018,Z1018⟩,⟨Z1584,(R Z5655 u102 102),Z1584,Z1584⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6859,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z334,Z3848,Z7803,Z334⟩,⟨Z1158,(R Z5210 u22 22),Z1158,Z1158⟩,⟨Z1781,(R (R (R Z5831 u63 63) u102 102) u127 127),Z1781,Z1781⟩,⟨(R u113 Z2616 113),(R Z7258 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4588 u63 63) u127 127),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1275,(R Z5327 u90 90),Z1275,Z1275⟩,⟨Z1996,(R Z6414 u94 94),Z1996,Z1996⟩,⟨(R u56 Z2858 56),Z7463,(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨(R u16 (R Z803 u14 14) 16),(R Z4826 u90 90),(R u16 (R Z803 u14 14) 16),(R u16 (R Z803 u14 14) 16)⟩,⟨Z1417,(R Z5489 u22 22),Z1417,Z1417⟩,⟨Z2196,Z6742,Z2196,Z2196⟩,⟨Z3326,Z7622,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3432,Z7649,(R u1 Z14 1)⟩,⟨Z953,(R Z4856 u124 124),Z953,Z953⟩,⟨Z1445,(R (R Z5550 u63 63) u127 127),Z1445,Z1445⟩,⟨(R u107 Z2235 107),(R Z6797 u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z182,Z3656,Z7753,Z182⟩,⟨Z1038,(R (R (R Z4990 u63 63) u90 90) u127 127),Z1038,Z1038⟩,⟨(R Z1623 u127 127),(R (R (R Z5706 u63 63) u124 124) u127 127),(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨(R u49 Z2499 49),(R Z7109 u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u16 Z361 16),Z4016,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1183,(R Z5241 u90 90),Z1183,Z1183⟩,⟨Z1859,Z6006,Z1859,Z1859⟩,⟨(R u49 Z2694 49),Z7411,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z607,(R Z4736 u22 22),Z607,Z607⟩,⟨Z1318,Z5375,Z1318,Z1318⟩,⟨Z2048,Z6476,Z2048,Z2048⟩,⟨(R Z2972 u62 62),Z7514,(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3505,Z7667,(R u1 Z39 1)⟩,⟨(R Z984 u81 81),Z4884,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1477,(R Z5598 u90 90),Z1477,Z1477⟩,⟨(R u43 Z2251 43),Z6824,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3733,(R Z7772 u94 94),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1077,(R Z5013 u102 102),Z1077,Z1077⟩,⟨(R u16 Z1644 16),(R (R Z5742 u63 63) u127 127),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u49 Z2525 49),(R Z7144 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u70 Z395 70),(R Z4204 u90 90),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1199,Z5263,Z1199,Z1199⟩,⟨Z1881,(R Z6198 u94 94),Z1881,Z1881⟩,⟨Z2787,Z7433,Z2787,Z2787⟩⟩,⟨⟨(R u109 Z660 109),Z4775,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1381,(R (R Z5418 u22 22) u90 90),Z1381,Z1381⟩,⟨Z2064,(R Z6584 u94 94),Z2064,Z2064⟩,⟨Z3076,Z7544,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3557,Z7695,(R u1 Z91 1)⟩,⟨Z1001,Z4930,Z1001,Z1001⟩,⟨(R (R Z1541 u22 22) u62 62),(R (R (R Z5629 u90 90) u102 102) u124 124),(R (R Z1541 u22 22) u62 62),(R (R Z1541 u22 22) u62 62)⟩,⟨(R u109 Z2321 109),Z6846,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z309,Z3800,(R Z7789 u94 94),Z309⟩,⟨(R u70 Z1140 70),(R Z5048 u124 124),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1731,(R Z5791 u102 102),Z1731,Z1731⟩,⟨(R u113 Z2558 113),Z7230,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z485 u14 14),(R Z4432 u90 90),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1238,Z5293,Z1238,Z1238⟩,⟨(R Z1939 u102 102),Z6356,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u56 Z2846 56),Z7451,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u16 Z782 16),(R (R Z4805 u22 22) u102 102),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1401,(R (R Z5461 u22 22) u124 124),Z1401,Z1401⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6670,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z3264,Z7594,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z159,Z3609,Z7722,Z159⟩,⟨Z1022,(R Z4959 u22 22),Z1022,Z1022⟩,⟨(R Z1594 u63 63),Z5667,(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6864,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z341,Z3860,Z7810,Z341⟩,⟨Z1162,(R Z5215 u22 22),Z1162,Z1162⟩,⟨Z1807,(R (R (R Z5851 u63 63) u124 124) u127 127),Z1807,Z1807⟩,⟨(R u56 Z2645 56),(R Z7263 u94 94),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4620 u63 63) u127 127),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1296,(R (R Z5339 u63 63) u127 127),Z1296,Z1296⟩,⟨Z2020,Z6430,Z2020,Z2020⟩,⟨(R u56 Z2865 56),Z7474,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4830 u90 90) u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1422,(R (R Z5500 u22 22) u124 124),Z1422,Z1422⟩,⟨(R Z2203 u110 110),Z6758,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3339,Z7631,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3472,(R Z7653 u94 94),(R u65 Z21 65)⟩,⟨Z960,Z4863,Z960,Z960⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R (R Z5565 u63 63) u102 102) u127 127),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u107 Z2239 107),Z6803,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z187,Z3680,Z7758,Z187⟩,⟨Z1042,Z4996,Z1042,Z1042⟩,⟨Z1627,(R Z5714 u124 124),Z1627,Z1627⟩,⟨(R u113 Z2508 113),Z7120,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u16 Z371 16),Z4032,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1187,Z5247,Z1187,Z1187⟩,⟨Z1866,Z6028,Z1866,Z1866⟩,⟨(R u113 Z2713 113),Z7416,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z614 u80 80),Z4742,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1322,(R (R Z5381 u63 63) u127 127),Z1322,Z1322⟩,⟨(R u56 Z2052 56),Z6486,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z2999,Z7523,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3517,Z7677,(R u70 (R u65 Z62 65) 70)⟩,⟨Z989,(R (R Z4893 u63 63) u127 127),Z989,Z989⟩,⟨Z1506,(R Z5608 u90 90),Z1506,Z1506⟩,⟨(R u107 Z2272 107),(R Z6830 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3759,(R Z7776 u94 94),(R u78 (R u70 Z275 70) 78)⟩,⟨(R Z1090 u81 81),(R Z5021 u102 102),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1660,(R Z5758 u124 124),Z1660,Z1660⟩,⟨(R u49 Z2530 49),Z7191,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4236,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u56 Z1208 56),(R Z5269 u102 102),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1885,Z6304,Z1885,Z1885⟩,⟨Z2829,Z7437,Z2829,Z2829⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R Z4781 u124 124),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1388,(R (R Z5431 u22 22) u90 90),Z1388,Z1388⟩,⟨(R u56 Z2068 56),(R Z6597 u94 94),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7560,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3578,(R Z7700 u94 94),(R u65 Z116 65)⟩,⟨Z1005,(R (R Z4936 u63 63) u127 127),Z1005,Z1005⟩,⟨Z1572,(R (R (R Z5637 u63 63) u90 90) u127 127),Z1572,Z1572⟩,⟨(R u109 Z2325 109),(R Z6850 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z320,Z3823,(R Z7793 u94 94),Z320⟩,⟨Z1150,Z5198,Z1150,Z1150⟩,⟨Z1754,(R (R Z5806 u63 63) u127 127),Z1754,Z1754⟩,⟨(R u49 Z2579 49),Z7241,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u78 Z498 78),(R (R (R Z4468 u63 63) u90 90) u127 127),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1249 u120 120),(R Z5304 u124 124),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z1955,Z6372,Z1955,Z1955⟩,⟨(R u56 Z2850 56),(R Z7455 u94 94),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u16 Z786 16),(R (R (R Z4812 u22 22) u63 63) u127 127),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1409,(R Z5476 u22 22),Z1409,Z1409⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6681,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u56 Z3284 56),(R Z7600 u94 94),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨Z163,Z3616,Z7730,Z163⟩,⟨Z1026,Z4969,Z1026,Z1026⟩,⟨Z1601,Z5675,Z1601,Z1601⟩,⟨(R u16 Z2455 16),Z6871,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z345,Z3864,Z7815,Z345⟩,⟨Z1166,(R Z5222 u90 90),Z1166,Z1166⟩,⟨(R u107 Z1827 107),(R (R (R Z5867 u63 63) u124 124) u127 127),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2652,Z7285,Z2652,Z2652⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4640 u102 102) u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1305 u81 81) u90 90),(R Z5343 u90 90),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨Z2026,Z6446,Z2026,Z2026⟩,⟨(R u113 Z2921 113),Z7482,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z906 u22 22),(R (R (R Z4837 u63 63) u90 90) u127 127),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1426,(R Z5510 u90 90),Z1426,Z1426⟩,⟨(R u43 Z2213 43),Z6782,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3357,Z7635,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3491,(R Z7657 u94 94),(R u65 Z27 65)⟩,⟨Z969,Z4869,Z969,Z969⟩,⟨Z1466,(R (R (R Z5585 u63 63) u124 124) u127 127),Z1466,Z1466⟩,⟨(R u43 Z2243 43),Z6810,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z191,Z3707,Z7762,Z191⟩,⟨(R Z1064 u22 22),Z5002,(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨(R u16 Z1633 16),(R (R Z5724 u63 63) u127 127),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2513 113),Z7131,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u70 Z380 70),Z4084,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1191,Z5252,Z1191,Z1191⟩,⟨Z1873,(R Z6134 u94 94),Z1873,Z1873⟩,⟨(R u113 Z2720 113),Z7421,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z618,(R Z4748 u124 124),Z618,Z618⟩,⟨Z1326,(R (R Z5389 u63 63) u127 127),Z1326,Z1326⟩,⟨Z2056,(R Z6498 u94 94),Z2056,Z2056⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7531 u94 94),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3524,Z7687,(R u70 (R u65 Z66 65) 70)⟩,⟨Z993,Z4921,Z993,Z993⟩,⟨(R Z1513 u94 94),(R Z5612 u90 90),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R Z2294 u124 124),Z6837,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R u70 Z285 70),Z3763,(R Z7781 u94 94),(R u70 Z285 70)⟩,⟨(R u70 Z1124 70),(R (R Z5028 u63 63) u127 127),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R (R Z1674 u80 80) u94 94),(R (R (R Z5767 u63 63) u102 102) u127 127),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u113 Z2550 113),Z7196,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4336 u22 22),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u56 Z1220 56),(R Z5274 u124 124),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1889,(R Z6316 u94 94),Z1889,Z1889⟩,⟨(R Z2836 u120 120),Z7442,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z750,Z4788,Z750,Z750⟩,⟨Z1392,(R (R Z5438 u22 22) u90 90),Z1392,Z1392⟩,⟨Z2084,Z6610,Z2084,Z2084⟩,⟨(R u126 Z3185 126),Z7570,(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3585,(R Z7704 u94 94),(R u65 Z126 65)⟩,⟨Z1009,Z4943,Z1009,Z1009⟩,⟨Z1577,(R (R Z5644 u90 90) u124 124),Z1577,Z1577⟩,⟨(R u45 Z2330 45),(R Z6854 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z328,Z3830,Z7797,Z328⟩,⟨Z1154,(R Z5205 u124 124),Z1154,Z1154⟩,⟨Z1773,(R (R (R Z5822 u63 63) u102 102) u127 127),Z1773,Z1773⟩,⟨(R u113 Z2604 113),Z7249,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z512,(R Z4560 u102 102),Z512,Z512⟩,⟨(R Z1253 u120 120),(R Z5316 u22 22),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R Z1966 u6 6),Z6400,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u56 Z2854 56),(R Z7459 u94 94),(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨(R u16 Z796 16),(R Z4818 u102 102),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1413,(R (R Z5482 u22 22) u102 102),Z1413,Z1413⟩,⟨Z2177,Z6690,Z2177,Z2177⟩,⟨Z3318,(R Z7604 u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z167,Z3633,(R Z7736 u94 94),Z167⟩,⟨Z1030,(R Z4979 u90 90),Z1030,Z1030⟩,⟨Z1609,(R (R Z5684 u102 102) u124 124),Z1609,Z1609⟩,⟨(R (R Z2484 u80 80) u110 110),Z6877,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩⟩,⟨⟨Z349,Z3881,Z7826,Z349⟩,⟨Z1175,Z5230,Z1175,Z1175⟩,⟨Z1840,Z5978,Z1840,Z1840⟩,⟨(R (R Z2676 u120 120) u124 124),Z7401,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4689 u63 63) u127 127),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1310,(R (R Z5349 u90 90) u124 124),Z1310,Z1310⟩,⟨Z2034,Z6456,Z2034,Z2034⟩,⟨(R u113 Z2937 113),(R Z7492 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z922,Z4844,Z922,Z922⟩,⟨Z1430,Z5521,Z1430,Z1430⟩,⟨(R u107 Z2226 107),Z6787,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3385,Z7641,Z3385,Z3385⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32997 ok32997)
